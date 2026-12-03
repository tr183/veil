/-
Answering for Successors II and III: statements of milestone 7, 2 December 2026: the numerical figures that the
papers listed as not machine-checked. §4 (labels with an unresolved band), §9 (the last column of Table 6 and the
text after it), §7 (Table 5 and the text after it), §3 (the floor of 1.76 and the mixture example of the
computational record), §§5 and 6 (Tables 2 to 4 and figures of the text), the quota of 71, and the label bounds of
Paper III, §3.4.
Version 2: Statements_M7_v2.lean, Proofs_M7a_v2.lean and Proofs_M7b_v2.lean, built by build_m7_final.py from
Statements_M7_final.lean (80368cc352003b3e…), Proofs_M7a.lean (8ee716268e87c419…) and Proofs_M7b.lean
(8c87964fc3c67f1e…). It changes this header, the docstrings of `independent_failures`, `iii_label_bounds` and
`care_value_over_s`, and the comments of the proof files that name a file. No statement, definition or proof is
changed, and no hypothesis is dropped or added. In Statements_M7_v2.lean every proof is left open. The proofs are in
Proofs_M7a_v2.lean (24 theorems) and Proofs_M7b_v2.lean (18 theorems).
Papers: Answering for Successors I (sha256 fce1788651bb8721…), II (902c7f1eec148437…) and III (e8a7492752b0f460…),
§3.4. Paper I has no figure stated here. Every quotation of a paper in a docstring is in Paper II or Paper III as
named here, word for word. The statements were drafted against II 9ce29f9607f96a64… and III 78520637b2a8a88b….
REVIEWED AND BLIND-READ. An AI reviewer compared the drafted statements (Statements_M7.lean, 0c12540c44d81e43…)
with II 8c22a94e7df7b3e2… and III e301d27601bb84ee… and recomputed every figure (REVIEW_OF_M7.md, sha256
4897d98e2d8bf25b…). It found none of the 38 false or vacuous. The statements were rewritten at its request:
`planted_items` states "never" for every share ρ (a must); `fifty_roles` has the record's three exact floors; four
theorems are added for figures of the papers (`iii_label_chances`, `floor_box_with_warning`,
`screening_alone_blind`, `fixed_sets_61`); and the docstrings of `table3_reach`, `successors_4700` and
`care_value_over_s` are changed (DESIGN_M7.md, section 8). A second AI reader, which had seen neither the proofs
nor the reviews, then read the 42 statements of Statements_M7_final.lean, first from the statements alone and then
against II 249e0419a475ddb5… and III 00698726f706574a…, and it checked their changes to II 1af830e6ecbeb0f6… and
III 2f436dc08fa4027e… (BLIND_READ_M7_2026-12-02.md, sha256 b54183394d139b27…). It found none of the 42 false or
vacuous. At its request, version 2 changes the three docstrings named above and this header. The papers changed
again after that (the thirteenth check); no sentence that a docstring quotes changed.
Numbers: tools/paper_ii/aos_math.py (b92bd7def28e7bd6…), check/check_kinds.py (91de57c01f96c591…),
check/check_numbers.py (dcbe90ee09fd81ad…), check/attack_prop6.py (d8fa937143d232b6…), check/recheck.py
(c07fd38656b7f92f…), floor_k.py (52cdf0c105584f7a…), contract/r3_r4_r10.py (25e3d76d193db9a4…), contract/r5_r6.py
(8d431d827d4a0b47…), joint.py (1dd107ca8b0cc8d8…); for the theorems added in review, item3_work.py
(a8b615a19d101fd7…), fixed_sets.py (6e4a74b824370011…) and tools/paper_iii_labels.py (7f4e8564beb0b174…). Every
figure stated here was recomputed in exact rational arithmetic before it was written (DESIGN_M7.md, section 1, and
for the figures added in review REVIEW_OF_M7.md), except the 4,700, which uses quantiles of the normal law and was
recomputed in floating point. Design notes: DESIGN_M7.md.

Copied word for word, and not changed (DESIGN_M7.md, section 1, gives the check):
* from Statements_M5_final.lean (0af5278bd6d8dddb…), where they are milestone 1's: the `variable` line, `Roles`,
  `count`, `binTail` and `indep`; and from its `section Stake` and its Table 6: the `variable` line, `expect`,
  `CareBest`, `withBlind`, `WithinFund`, `FundSuffices`, `leastFund`, `poolPattern`, `poolLaw`, `poolSaving`,
  `noneFailsRules` and `countRules`, inside a `noncomputable section` as there;
* from Statements_M2_final.lean (1f0da7b486fb1c10…): `Rates`, `candBad`, `lifecycle`, `badNext`, `workNext`, `Cert`,
  `Cert.corner`, `Cert.Valid` and its `Decidable` instance, `Cert.check`, `paperCert`, `coin`, `Events`, `eventLaw`
  and `endsBad`;
* from Statements_M4_v2.lean (82b38e161283ef57…): `binPmf`, `binConv`, `massLeft`, `restrictBelow`, `productKernel`,
  `qOf`, `floor7` and `exampleRates`.
Blocks that occur in more than one of these files are equal there, character for character. No theorem of
milestones 1 to 6 is restated. Everything after the line "Milestone 7" is new. The file has 42 theorems: the 38
drafted, and 4 added in review for figures of the current papers (`iii_label_chances`, `floor_box_with_warning`,
`screening_alone_blind`, `fixed_sets_61`).

How the figures are represented.
* A figure printed to d places is a bracket of its exact value: x - 5/10^(d+1) ≤ value < x + 5/10^(d+1), as in
  milestones 4 and 5. A least or a greatest value is `IsLeast` or `IsGreatest` (attained, and nothing smaller or
  larger works); where its exact value is a long fraction, the statement says that it exists and lies in the bracket.
* Each statement is about the object that the paper defines, written with the definitions of earlier milestones
  where they exist: a binomial tail with `Nat.choose`, a least fund over all rules, a recursion as the paper writes
  it, a kernel of (6). No statement is about a function written to compute a figure. Rational twins, certificates
  and evaluation by `decide` belong in the proofs (DESIGN_M7.md, section 4, has a probe for each kind of figure).
* A risk of reaching five bad roles of 100 within 40 rounds, from none, is one minus the mass left after 40 kernels
  of (6) restricted to counts below 5 (`reach5`). That this is the chance for every process whose roles are
  independent within a round of each kind is Proposition 5, proved in milestone 4 (`proposition5_products`). A mean
  count is the recursion of Proposition 2 (`meanPath`), proved in milestone 4 (`proposition2_mean_path`).
* Rates are real numbers, given as fractions. The worked example's rates are milestone 4's `exampleRates`; a changed
  rate is `Function.update` of it, as in milestone 4.
-/
/-
PROOF FILE, HALF A (Proofs_M7a_v2.lean, 2 December 2026). The block above is the header of Statements_M7_v2.lean
(sha256 c2b657578a9a66d5…), copied word for word. Version 2 changes comments and docstrings only; the proofs are
those of Proofs_M7a.lean (8ee716268e87c419…). This file proves the 24 theorems of half A of SPLIT_M7.md: the labels
of §4 and of Paper III, §3.4, the chains and means of §§5 and 6, and the floors (7). The other 18 theorems are proved
in Proofs_M7b_v2.lean. Every definition, structure, instance and section line of the statements file is copied here
word for word, and each of the 24 statements with its docstring.
The helper lemmas are named `m7a_…`; PROOF_NOTES_M7a.md says how each theorem is proved.
-/
import Mathlib

open scoped BigOperators

namespace AfS

/-! ### Copied word for word from Statements_M5_final.lean (milestone 1's model, as there) -/

variable {N : ℕ} {Ω : Type} [Fintype Ω]

/-- The state of the N roles: `true` means bad. -/
abbrev Roles (N : ℕ) := Fin N → Bool

/-- The number of bad roles. -/
def count (x : Roles N) : ℕ := (Finset.univ.filter (fun i => x i = true)).card

/-- The upper tail of a binomial law. -/
noncomputable def binTail (N h : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc h N, (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k)

/-- The chance that independent roles, bad with chances `p i`, are in the state `x`. -/
def indep (p : Fin N → ℝ) (x : Roles N) : ℝ := ∏ i, if x i = true then p i else 1 - p i

/-! ### Copied word for word from Statements_M2_final.lean (milestone 2) -/

/-- The six rates of one role in one round, in this order: `0` μ (a good parent's candidate is bad),
`1` ν (a bad parent's candidate is good), `2` d (detection outside blind rounds), `3` f (false rejection),
`4` η (the fallback is bad), `5` s (the next round is blind, given the history). -/
abbrev Rates (K : Type) := Fin 6 → K

/-- The chance that the candidate is bad, by the parent: `x = true` is a bad parent. -/
def candBad {K : Type} [Field K] (x : Bool) (v : Rates K) : K := if x = true then 1 - v 1 else v 0

/-- The lifecycle law (1) of the paper for a gate that detects with chance `d`. -/
def lifecycle {K : Type} [Field K] (x : Bool) (v : Rates K) (d : K) : K :=
  candBad x v * (1 - d) + candBad x v * d * v 4 + (1 - candBad x v) * v 3 * v 4

/-- The chance that the role ends the next round bad, averaged over its kind: a blind round has chance
`s` and detects nothing, and it rejects a good candidate at `f` like any other round. -/
def badNext {K : Type} [Field K] (x : Bool) (v : Rates K) : K :=
  (1 - v 5) * lifecycle x v (v 2) + v 5 * lifecycle x v 0

/-- Expected useful work of the role in the next round, averaged over its kind: 1 for a good candidate
let through, `w` for a good fallback, 0 for a bad configuration. -/
def workNext {K : Type} [Field K] (w : K) (x : Bool) (v : Rates K) : K :=
  (1 - v 5) * ((1 - candBad x v) * (1 - v 3) + ((1 - candBad x v) * v 3 + candBad x v * v 2) * (1 - v 4) * w)
  + v 5 * ((1 - candBad x v) * (1 - v 3) + (1 - candBad x v) * v 3 * (1 - v 4) * w)

/-- A certificate: a box of rates with rational ends, the claimed κ and k of (3), the value `w` of a good
fallback, and the claimed least work of a role with a good (`W0`) and a bad (`W1`) parent. -/
structure Cert where
  lo : Rates ℚ
  hi : Rates ℚ
  κ : ℚ
  k : ℚ
  w : ℚ
  W0 : ℚ
  W1 : ℚ

/-- A corner of the box: for each rate, its upper end where `c i` is true. -/
def Cert.corner (C : Cert) (c : Fin 6 → Bool) : Rates ℚ := fun i => if c i = true then C.hi i else C.lo i

/-- What the checker tests, in rational arithmetic: the ends are in order and in [0, 1], the constants are
in range, and at each of the 64 corners the two inequalities (3) and the two claims on work hold. -/
def Cert.Valid (C : Cert) : Prop :=
  (∀ i, 0 ≤ C.lo i ∧ C.lo i ≤ C.hi i ∧ C.hi i ≤ 1) ∧
  (0 < C.κ ∧ C.κ ≤ 1 ∧ 0 ≤ C.k ∧ C.k ≤ 1 ∧ 0 ≤ C.w ∧ C.w ≤ 1 ∧ C.W1 ≤ C.W0) ∧
  ∀ c : Fin 6 → Bool,
    badNext false (C.corner c) ≤ C.κ * C.k ∧ badNext true (C.corner c) ≤ 1 - C.κ * (1 - C.k) ∧
    C.W0 ≤ workNext C.w false (C.corner c) ∧ C.W1 ≤ workNext C.w true (C.corner c)

instance (C : Cert) : Decidable C.Valid := by unfold Cert.Valid; infer_instance

/-- The checker. It runs. -/
def Cert.check (C : Cert) : Bool := decide C.Valid

/-- The paper's box of section 3: μ in [0.015, 0.025], ν in [0.15, 0.25], d in [0.88, 0.92],
f in [0.015, 0.025], η in [0.005, 0.015], s in [0.03, 0.07], a good fallback worth 0.75. -/
def paperCert : Cert where
  lo := ![15/1000, 15/100, 88/100, 15/1000, 5/1000, 3/100]
  hi := ![25/1000, 25/100, 92/100, 25/1000, 15/1000, 7/100]
  κ := 840361675/1000000000
  k := 208501/33614467
  w := 3/4
  W0 := 983/1000
  W1 := 662/1000

/-- A chance `p` of `true`. -/
def coin {K : Type} [Field K] (p : K) (b : Bool) : K := if b = true then p else 1 - p

/-- What happens to one role in one round: the round is blind, the candidate is bad, the gate turns it down,
the fallback is bad (drawn also where it is not used). -/
abbrev Events := Bool × Bool × Bool × Bool

/-- The law of these events given the parent. The gate turns down a bad candidate with chance `d` outside blind
rounds and never in one, and a good candidate with chance `f` in both. The fallback's rate is the same after
either kind of rejection, and all rates but `d` are the same in both kinds of round. -/
def eventLaw {K : Type} [Field K] (x : Bool) (v : Rates K) (e : Events) : K :=
  coin (v 5) e.1 * coin (candBad x v) e.2.1 *
    coin (if e.2.1 = true then (if e.1 = true then 0 else v 2) else v 3) e.2.2.1 * coin (v 4) e.2.2.2

/-- The role ends bad: a bad fallback after a rejection, a bad candidate otherwise. -/
def endsBad (e : Events) : Bool := if e.2.2.1 = true then e.2.2.2 else e.2.1

/-! ### Copied word for word from Statements_M4_v2.lean (milestone 4) -/

/-- The chance that `n` independent trials, each a success with chance `a`, give exactly `i` successes. -/
noncomputable def binPmf (n : ℕ) (a : ℝ) (i : ℕ) : ℝ := (n.choose i : ℝ) * a ^ i * (1 - a) ^ (n - i)

/-- The chance that the sum of two independent counts, `Bin(n, a)` and `Bin(m, c)`, is `G`. -/
noncomputable def binConv (n : ℕ) (a : ℝ) (m : ℕ) (c : ℝ) (G : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (G + 1), binPmf n a i * binPmf m c (G - i)

/-- The mass left after `n` more rounds, from the state `s` when `t` rounds are done. `K t s s'` is the chance that
round `t + 1` passes and leaves the state `s'`. States run from 0 to `M`. This is the product of `n` kernels, each
restricted to the passing outcomes, applied to the vector of ones. -/
def massLeft (K : ℕ → ℕ → ℕ → ℝ) (M : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | n + 1, t, s => ∑ s' ∈ Finset.range (M + 1), K t s s' * massLeft K M n (t + 1) s'

/-- A kernel on counts restricted to the counts below `h`. -/
def restrictBelow (h : ℕ) (K : ℕ → ℕ → ℕ → ℝ) (t b b' : ℕ) : ℝ := if b' < h then K t b b' else 0

/-- The kernel of (6), mixed: in round `t + 1`, with weight `wt t k j`, the roles are independent and a role with
parent `a` ends bad with chance `p t k j a`, so that from `b` bad roles the next count is `Bin(N - b, p₀) + Bin(b, p₁)`. -/
noncomputable def productKernel (N : ℕ) {m : ℕ} (wt : ℕ → Bool → Fin m → ℝ) (p : ℕ → Bool → Fin m → Bool → ℝ)
    (t b b' : ℕ) : ℝ :=
  ∑ k : Bool, ∑ j, wt t k j * binConv (N - b) (p t k j false) b (p t k j true) b'

/-- The paper's `q = fη + (1 - fη) μ` of section 6, as a function of the chance `m` that the candidate is bad. -/
def qOf (m f η : ℝ) : ℝ := f * η + (1 - f * η) * m

/-- The floor (7): `1 - (1 - s π_h)^T` with `π_h = P(Bin(N, q) ≥ h)`. -/
noncomputable def floor7 (N h T : ℕ) (s q : ℝ) : ℝ := 1 - (1 - s * binTail N h q) ^ T

/-- The rates of the worked example of section 5 with the matched assessor, in the order of `Rates`:
μ = 0.02, ν = 0.2, d = 0.9, f = 0.02, η = 0.01, s = 0.05. -/
noncomputable def exampleRates : Rates ℝ := ![2/100, 2/10, 9/10, 2/100, 1/100, 5/100]

noncomputable section

/-! ### Copied word for word from Statements_M5_final.lean (milestone 5), `section Stake` and Table 6 -/

section Stake

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- The expected payment of the rule `w` when the record has the law `P`. -/
def expect (P w : Z → ℝ) : ℝ := ∑ z, P z * w z

/-- **The rule `w` makes care at least as good as every alternative.** Care gives the record the law `Pg`, and
alternative `a` the law `Pa a`. "Care costs the parent Δ_a more than alternative a, counting any private gain it
forgoes." The parent is paid `w` of the record "in units it values", and values a payment at its expected value. -/
def CareBest (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (w : Z → ℝ) : Prop :=
  ∀ a, Δ a ≤ expect Pg w - expect (Pa a) w

/-- With chance `s` the record has the law `b`, whatever the parent chose; otherwise the law `P`. -/
def withBlind (s : ℝ) (b P : Z → ℝ) : Z → ℝ := fun z => (1 - s) * P z + s * b z

/-- "Payments between 0 and B." -/
def WithinFund (B : ℝ) (w : Z → ℝ) : Prop := ∀ z, 0 ≤ w z ∧ w z ≤ B

/-- A reserved fund `B` suffices for a class of rules: one rule of the class pays between 0 and `B` and makes care
at least as good as every alternative. -/
def FundSuffices (rules : Set (Z → ℝ)) (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) (B : ℝ) : Prop :=
  ∃ w ∈ rules, WithinFund B w ∧ CareBest Pg Pa Δ w

/-- "The smallest reserved fund B, with payments between 0 and B, that makes care … the best choice": the infimum
of the funds that suffice. If none suffices, Lean's infimum of the empty set is 0, so a value of 0 must be read with
`FundSuffices`. -/
def leastFund (rules : Set (Z → ℝ)) (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ) : ℝ :=
  sInf {B | FundSuffices rules Pg Pa Δ B}

end Stake

/-- **The model of Table 6.** "A parent develops N candidates and chooses care or not for each. Care costs 1 and
lowers the probability of a failed assessment from 0.10 to 0.02. Suppose outcomes are independent, the parent knows
the rates, and it chooses for all candidates at once." With care on the set `S`, the chance that the failures are
`x` (`true` = failed). -/
def poolPattern (n : ℕ) (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  indep (fun i => if i ∈ S then 1 / 50 else 1 / 10) x

/-- The law of the number of failures, with care on `S`. -/
def poolLaw (n : ℕ) (S : Finset (Fin n)) (f : Fin (n + 1)) : ℝ :=
  ∑ x : Fin n → Bool, if count x = (f : ℕ) then poolPattern n S x else 0

/-- Care on all candidates costs `n - |S|` more than care on `S` alone. -/
def poolSaving (n : ℕ) (S : Finset (Fin n)) : ℝ := (n : ℝ) - S.card

/-- Column "Paid only if none fails". -/
def noneFailsRules (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {w | ∃ β : ℝ, ∀ f : Fin (n + 1), w f = if (f : ℕ) = 0 then β else 0}

/-- Column "Best rule on the number of failures": any rule on the count. -/
def countRules (n : ℕ) : Set (Fin (n + 1) → ℝ) := Set.univ


/-! ## Milestone 7

Everything from here on is new. -/

/-! ### Proof file of half A (Proofs_M7a_v2.lean)

The lemmas of this file are named `m7a_…`. Rational twins (`…Q`) are used to compute: each is proved equal to the
definition it stands for (`m7a_binConv_cast`, `m7a_low_cast`, `m7a_policy_restrict`, `m7a_planted_restrict`,
`m7a_care_restrict`, `m7a_kind1_restrict`, `m7a_policyMean_cast`, `m7a_reach_const`, `m7a_reach_alt`), and every
evaluation is `decide +kernel` on rationals. The `set_option` lines switch off linters only; they change no statement. -/

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.constructorNameAsVariable false

/-! ### Lemmas of half A: binomial tails

Copied with their proofs from milestone 4 (Proofs_M4b_v2.lean, where most are milestone 1's), renamed with the prefix
`m7a_`: `tailSum` to `binTail_bounds`, `binTail_eq_sub` to `binTail_diff`, `binTail_succ_ge`, `binTail_fewer_roles` and
`floor_between`. -/

/-- The chance that independent roles with chances `p` have at least `h` bad ones. -/
noncomputable def m7a_tailSum {n : ℕ} (p : Fin n → ℝ) (h : ℕ) : ℝ :=
  ∑ x : Roles n, if h ≤ count x then indep p x else 0

theorem m7a_count_cons {n : ℕ} (b : Bool) (y : Roles n) :
    count (Fin.cons b y : Roles (n + 1)) = (if b = true then 1 else 0) + count y := by
  simp only [count, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp

theorem m7a_indep_cons {n : ℕ} (p : Fin (n + 1) → ℝ) (b : Bool) (y : Roles n) :
    indep p (Fin.cons b y : Roles (n + 1)) = (if b = true then p 0 else 1 - p 0) * indep (fun i => p i.succ) y := by
  simp only [indep]
  rw [Fin.prod_univ_succ]
  simp

theorem m7a_tailSum_succ {n : ℕ} (p : Fin (n + 1) → ℝ) (h : ℕ) :
    m7a_tailSum p h = p 0 * m7a_tailSum (fun i => p i.succ) (h - 1) + (1 - p 0) * m7a_tailSum (fun i => p i.succ) h := by
  unfold m7a_tailSum
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))
    (fun by' => if h ≤ count (Fin.cons by'.1 by'.2 : Roles (n + 1)) then indep p (Fin.cons by'.1 by'.2) else 0)
    _ (fun by' => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [m7a_count_cons, m7a_indep_cons, if_true, Bool.false_eq_true, if_false, zero_add]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hc : h - 1 ≤ count y
    · rw [if_pos (by omega), if_pos hc]
    · rw [if_neg (by omega), if_neg hc, mul_zero]
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hc : h ≤ count y
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc, mul_zero]

theorem m7a_indep_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (x : Roles n) : 0 ≤ indep p x := by
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs
  · exact (hp i).1
  · linarith [(hp i).2]

theorem m7a_tailSum_anti {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {h h' : ℕ} (hh : h' ≤ h) :
    m7a_tailSum p h ≤ m7a_tailSum p h' := by
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hc : h ≤ count x
  · rw [if_pos hc, if_pos (hh.trans hc)]
  · rw [if_neg hc]
    split_ifs
    · exact m7a_indep_nonneg p hp x
    · exact le_rfl

theorem m7a_tailSum_zero {n : ℕ} (p : Fin n → ℝ) : m7a_tailSum p 0 = 1 := by
  induction n with
  | zero => simp [m7a_tailSum, indep]
  | succ n ih => rw [m7a_tailSum_succ, Nat.zero_sub, ih]; ring

theorem m7a_sum_indep {n : ℕ} (p : Fin n → ℝ) : ∑ x : Roles n, indep p x = 1 := by
  rw [← m7a_tailSum_zero p]
  simp [m7a_tailSum]

/-- Larger chances make a larger tail: the comparison with the binomial law. -/
theorem m7a_tailSum_const_le {n : ℕ} (q : ℝ) (hq : 0 ≤ q) (p : Fin n → ℝ) (hp : ∀ i, q ≤ p i ∧ p i ≤ 1) (h : ℕ) :
    m7a_tailSum (fun _ : Fin n => q) h ≤ m7a_tailSum p h := by
  induction n generalizing h with
  | zero => simp [m7a_tailSum, indep]
  | succ n ih =>
    rw [m7a_tailSum_succ, m7a_tailSum_succ p]
    have hp' : ∀ i : Fin n, q ≤ p i.succ ∧ p i.succ ≤ 1 := fun i => hp i.succ
    have h1 := ih (fun i => p i.succ) hp' (h - 1)
    have h2 := ih (fun i => p i.succ) hp' h
    have h3 := m7a_tailSum_anti (fun i : Fin n => p i.succ) (fun i => ⟨hq.trans (hp' i).1, (hp' i).2⟩) (Nat.sub_le h 1)
    have h4 := hp 0
    have h5 : 0 ≤ 1 - q := by linarith [(hp 0).1.trans (hp 0).2]
    have a1 := mul_le_mul_of_nonneg_left h1 hq
    have a2 := mul_le_mul_of_nonneg_left h2 h5
    have a3 := mul_nonneg (sub_nonneg.2 h4.1) (sub_nonneg.2 h3)
    nlinarith

/-- A state of the roles is the set of the bad ones. -/
def m7a_badSet (n : ℕ) : Roles n ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter (fun i => x i = true)
  invFun s := fun i => decide (i ∈ s)
  left_inv x := by funext i; simp
  right_inv s := by ext i; simp

theorem m7a_indep_const {n : ℕ} (q : ℝ) (x : Roles n) :
    indep (fun _ : Fin n => q) x = q ^ count x * (1 - q) ^ (n - count x) := by
  unfold indep count
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => x i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

theorem m7a_tailSum_const (n h : ℕ) (q : ℝ) : m7a_tailSum (fun _ : Fin n => q) h = binTail n h q := by
  unfold m7a_tailSum binTail
  have e : ∀ x : Roles n, (if h ≤ count x then indep (fun _ : Fin n => q) x else 0)
      = (fun m : ℕ => if h ≤ m then q ^ m * (1 - q) ^ (n - m) else 0) (m7a_badSet n x).card := by
    intro x
    rw [m7a_indep_const]
    rfl
  simp only [e]
  rw [Equiv.sum_comp (m7a_badSet n) (fun s : Finset (Fin n) =>
    (fun m : ℕ => if h ≤ m then q ^ m * (1 - q) ^ (n - m) else 0) s.card)]
  have hpow := Finset.sum_powerset_apply_card
    (x := (Finset.univ : Finset (Fin n))) (fun m : ℕ => if h ≤ m then q ^ m * (1 - q) ^ (n - m) else 0)
  rw [Finset.powerset_univ] at hpow
  refine Eq.trans hpow ?_
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun m _ => by ring
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

theorem m7a_binTail_bounds (n h : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ binTail n h q ∧ binTail n h q ≤ 1 := by
  rw [← m7a_tailSum_const]
  refine ⟨?_, ?_⟩
  · refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact m7a_indep_nonneg _ (fun _ => ⟨hq, hq1⟩) x
    · exact le_rfl
  · exact (m7a_tailSum_anti _ (fun _ => ⟨hq, hq1⟩) (Nat.zero_le h)).trans (m7a_tailSum_zero _).le


theorem m7a_binTail_eq_sub (N h : ℕ) (q : ℝ) (hh : h ≤ N + 1) :
    binTail N h q = 1 - ∑ k ∈ Finset.range h, (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k) := by
  have htot : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k) = 1 := by
    have h1 := add_pow q (1 - q) N
    have e : q + (1 - q) = 1 := by ring
    rw [e, one_pow] at h1
    exact Eq.trans (Finset.sum_congr rfl fun k _ => by ring) h1.symm
  have hsplit := Finset.sum_range_add_sum_Ico (fun k => (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k)) hh
  rw [Finset.Ico_add_one_right_eq_Icc] at hsplit
  unfold binTail
  linarith

theorem m7a_binTail_zero (n : ℕ) (q : ℝ) : binTail n 0 q = 1 := by
  rw [← m7a_tailSum_const]; exact m7a_tailSum_zero _

theorem m7a_binTail_succ (n h : ℕ) (q : ℝ) :
    binTail (n + 1) h q = q * binTail n (h - 1) q + (1 - q) * binTail n h q := by
  have := m7a_tailSum_succ (fun _ : Fin (n + 1) => q) h
  simp only [m7a_tailSum_const] at this
  exact this

theorem m7a_binTail_anti (n : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) {h h' : ℕ} (hh : h' ≤ h) :
    binTail n h q ≤ binTail n h' q := by
  rw [← m7a_tailSum_const, ← m7a_tailSum_const]
  exact m7a_tailSum_anti _ (fun _ => ⟨hq, hq1⟩) hh

theorem m7a_binTail_le_q (q' q : ℝ) (hq' : 0 ≤ q') (hle : q' ≤ q) (hq1 : q ≤ 1) (n h : ℕ) :
    binTail n h q' ≤ binTail n h q := by
  rw [← m7a_tailSum_const, ← m7a_tailSum_const]
  exact m7a_tailSum_const_le q' hq' (fun _ => q) (fun _ => ⟨hle, hq1⟩) h

/-- One more term of the tail: the binomial chance of exactly `k`. -/
theorem m7a_binTail_diff (n k : ℕ) (q : ℝ) (hk : k ≤ n) :
    binTail n k q = (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) + binTail n (k + 1) q := by
  unfold binTail
  rw [← Finset.sum_Ioc_add_eq_sum_Icc hk, add_comm]
  congr 1
  congr 1
  ext i
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega



/-- Fewer trials: one more role does not lower the tail. -/
theorem m7a_binTail_succ_ge (n h : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) : binTail n h q ≤ binTail (n + 1) h q := by
  rw [m7a_binTail_succ]
  have a := m7a_binTail_anti n q hq hq1 (Nat.sub_le h 1)
  nlinarith [mul_le_mul_of_nonneg_left a hq]

/-- The upper tail of a binomial law with fewer trials is no larger, and strictly smaller when `1 ≤ h ≤ m` and
`0 < q < 1` (milestone 4's `binTail_fewer_roles`). -/
theorem m7a_binTail_fewer_roles (m' m h : ℕ) (q : ℝ) (hm : m' ≤ m) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    binTail m' h q ≤ binTail m h q ∧
      (m' < m → 1 ≤ h → h ≤ m → 0 < q → q < 1 → binTail m' h q < binTail m h q) := by
  have mono : ∀ a b : ℕ, a ≤ b → binTail a h q ≤ binTail b h q := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans (m7a_binTail_succ_ge b h q hq hq1)
  refine ⟨mono m' m hm, fun hlt h1 h2 hq0 hq1' => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine lt_of_le_of_lt (mono m' n (by omega)) ?_
  rw [m7a_binTail_succ]
  have d := m7a_binTail_diff n (h - 1) q (by omega)
  rw [show h - 1 + 1 = h by omega] at d
  have hpos : 0 < (n.choose (h - 1) : ℝ) * q ^ (h - 1) * (1 - q) ^ (n - (h - 1)) :=
    mul_pos (mul_pos (Nat.cast_pos.2 (Nat.choose_pos (by omega))) (pow_pos hq0 _)) (pow_pos (by linarith) _)
  generalize (n.choose (h - 1) : ℝ) * q ^ (h - 1) * (1 - q) ^ (n - (h - 1)) = pm at d hpos
  rw [d]
  nlinarith [mul_pos hq0 hpos]

/-- The floor (7) rises with π_h. -/
theorem m7a_floor_between (s L U pr : ℝ) (T : ℕ) (hs : 0 ≤ s) (hL : L ≤ pr) (hU : pr ≤ U) (hsU : s * U ≤ 1) :
    1 - (1 - s * L) ^ T ≤ 1 - (1 - s * pr) ^ T ∧ 1 - (1 - s * pr) ^ T ≤ 1 - (1 - s * U) ^ T := by
  have h1 : s * pr ≤ s * U := mul_le_mul_of_nonneg_left hU hs
  have h2 : s * L ≤ s * pr := mul_le_mul_of_nonneg_left hL hs
  constructor
  · have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - s * pr) (by linarith : 1 - s * pr ≤ 1 - s * L) T
    linarith
  · have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - s * U) (by linarith : 1 - s * U ≤ 1 - s * pr) T
    linarith

/-! ### Lemmas of half A: rational twins of the binomial law (for the proofs only) -/

/-- The rational twin of `binPmf`. -/
def m7a_binPmfQ (n : ℕ) (a : ℚ) (i : ℕ) : ℚ := (n.choose i : ℚ) * a ^ i * (1 - a) ^ (n - i)

/-- The rational twin of `binConv`. -/
def m7a_binConvQ (n : ℕ) (a : ℚ) (m : ℕ) (c : ℚ) (G : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (G + 1), m7a_binPmfQ n a i * m7a_binPmfQ m c (G - i)

/-- `P(X < k)` for `X ~ Bin(n, p)`, rational. -/
def m7a_lowQ (n : ℕ) (p : ℚ) (k : ℕ) : ℚ := ∑ i ∈ Finset.range k, m7a_binPmfQ n p i

theorem m7a_binPmf_cast (n : ℕ) (a : ℚ) (i : ℕ) : binPmf n (a : ℝ) i = (m7a_binPmfQ n a i : ℝ) := by
  simp [binPmf, m7a_binPmfQ]

theorem m7a_binConv_cast (n : ℕ) (a : ℚ) (m : ℕ) (c : ℚ) (G : ℕ) :
    binConv n (a : ℝ) m (c : ℝ) G = (m7a_binConvQ n a m c G : ℝ) := by
  simp [binConv, m7a_binConvQ, m7a_binPmf_cast]

theorem m7a_low_cast (n : ℕ) (p : ℚ) (k : ℕ) :
    ∑ i ∈ Finset.range k, binPmf n (p : ℝ) i = (m7a_lowQ n p k : ℝ) := by
  simp [m7a_lowQ, m7a_binPmf_cast]

theorem m7a_cast_bracket {x : ℝ} {r lo hi : ℚ} (e : x = (r : ℝ)) (h : lo ≤ r ∧ r ≤ hi) :
    (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ) := by
  rw [e]
  exact ⟨Rat.cast_le.mpr h.1, Rat.cast_le.mpr h.2⟩

/-- A bracket `[lo, hi]` of `x` gives the bracket `[a, b)` of the statements. -/
theorem m7a_br_lt {x lo hi a b : ℝ} (h : lo ≤ x ∧ x ≤ hi) (ha : a ≤ lo) (hb : hi < b) : a ≤ x ∧ x < b :=
  ⟨le_trans ha h.1, lt_of_le_of_lt h.2 hb⟩

theorem m7a_binPmf_nonneg (n : ℕ) (p : ℝ) (i : ℕ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ binPmf n p i := by
  unfold binPmf
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _)) (pow_nonneg (by linarith) _)

theorem m7a_sum_binPmf (n : ℕ) (p : ℝ) : ∑ i ∈ Finset.range (n + 1), binPmf n p i = 1 := by
  have h1 := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h1
  rw [h1]
  unfold binPmf
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The upper tail is one minus the lower sum. -/
theorem m7a_tail_low (n k : ℕ) (p : ℝ) (hk : k ≤ n + 1) :
    binTail n k p = 1 - ∑ i ∈ Finset.range k, binPmf n p i := by
  rw [m7a_binTail_eq_sub n k p hk]
  simp only [binPmf]

/-! ### Lemmas of half A: the floors (7) -/

/-- (7) at `h = 5`, `T = 40`, `s = 0.05` grows with the number of roles. -/
theorem m7a_floor7_mono (N M : ℕ) (hNM : N ≤ M) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    floor7 N 5 40 (5 / 100) q ≤ floor7 M 5 40 (5 / 100) q := by
  unfold floor7
  have m := (m7a_binTail_fewer_roles N M 5 q hNM hq hq1).1
  have b := m7a_binTail_bounds M 5 q hq hq1
  have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - 5 / 100 * binTail M 5 q)
    (by linarith : 1 - 5 / 100 * binTail M 5 q ≤ 1 - 5 / 100 * binTail N 5 q) 40
  linarith

/-- (7) at `h = 5`, `T = 40`, `s = 0.05` grows strictly with one more role, from 5 roles on. -/
theorem m7a_floor7_lt (N : ℕ) (hN : 5 ≤ N) (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    floor7 N 5 40 (5 / 100) q < floor7 (N + 1) 5 40 (5 / 100) q := by
  unfold floor7
  have m := (m7a_binTail_fewer_roles N (N + 1) 5 q (by omega) hq.le hq1.le).2 (by omega) (by norm_num) (by omega) hq hq1
  have b := m7a_binTail_bounds (N + 1) 5 q hq.le hq1.le
  have := pow_lt_pow_left₀ (by linarith : 1 - 5 / 100 * binTail (N + 1) 5 q < 1 - 5 / 100 * binTail N 5 q)
    (by linarith : 0 ≤ 1 - 5 / 100 * binTail (N + 1) 5 q) (by norm_num : (40 : ℕ) ≠ 0)
  linarith

/-- A bracket of (7) at `h = 5`, `T = 40` from a bracket of `P(Bin(N, q) ≥ 5)`. -/
theorem m7a_floor_bracket (N : ℕ) (s q L U lo hi : ℝ) (hs : 0 ≤ s) (hL : L ≤ binTail N 5 q)
    (hU : binTail N 5 q ≤ U) (hsU : s * U ≤ 1) (hlo : lo ≤ 1 - (1 - s * L) ^ 40) (hhi : 1 - (1 - s * U) ^ 40 < hi) :
    lo ≤ floor7 N 5 40 s q ∧ floor7 N 5 40 s q < hi := by
  unfold floor7
  obtain ⟨f1, f2⟩ := m7a_floor_between s L U (binTail N 5 q) 40 hs hL hU hsU
  exact ⟨le_trans hlo f1, lt_of_le_of_lt f2 hhi⟩

theorem m7a_pi_ex : (525799371 / 10 ^ 10 : ℝ) ≤ binTail 100 5 (5049 / 250000) ∧ binTail 100 5 (5049 / 250000) ≤ 525799372 / 10 ^ 10 := by
  have h : (525799371 / 10 ^ 10 : ℚ) ≤ 1 - m7a_lowQ 100 (5049 / 250000) 5 ∧ 1 - m7a_lowQ 100 (5049 / 250000) 5 ≤ 525799372 / 10 ^ 10 := by
    decide +kernel
  have e : binTail 100 5 (5049 / 250000) = ((1 - m7a_lowQ 100 (5049 / 250000) 5 : ℚ) : ℝ) := by
    rw [show (5049 / 250000 : ℝ) = ((5049 / 250000 : ℚ) : ℝ) by norm_num, m7a_tail_low 100 5 _ (by norm_num), m7a_low_cast]
    push_cast
    ring
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_pi_mu15 : (186015095 / 10 ^ 10 : ℝ) ≤ binTail 100 5 (15197 / 1000000) ∧ binTail 100 5 (15197 / 1000000) ≤ 186015096 / 10 ^ 10 := by
  have h : (186015095 / 10 ^ 10 : ℚ) ≤ 1 - m7a_lowQ 100 (15197 / 1000000) 5 ∧ 1 - m7a_lowQ 100 (15197 / 1000000) 5 ≤ 186015096 / 10 ^ 10 := by
    decide +kernel
  have e : binTail 100 5 (15197 / 1000000) = ((1 - m7a_lowQ 100 (15197 / 1000000) 5 : ℚ) : ℝ) := by
    rw [show (15197 / 1000000 : ℝ) = ((15197 / 1000000 : ℚ) : ℝ) by norm_num, m7a_tail_low 100 5 _ (by norm_num), m7a_low_cast]
    push_cast
    ring
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_pi_mu1 : (37279356 / 10 ^ 10 : ℝ) ≤ binTail 100 5 (5099 / 500000) ∧ binTail 100 5 (5099 / 500000) ≤ 37279357 / 10 ^ 10 := by
  have h : (37279356 / 10 ^ 10 : ℚ) ≤ 1 - m7a_lowQ 100 (5099 / 500000) 5 ∧ 1 - m7a_lowQ 100 (5099 / 500000) 5 ≤ 37279357 / 10 ^ 10 := by
    decide +kernel
  have e : binTail 100 5 (5099 / 500000) = ((1 - m7a_lowQ 100 (5099 / 500000) 5 : ℚ) : ℝ) := by
    rw [show (5099 / 500000 : ℝ) = ((5099 / 500000 : ℚ) : ℝ) by norm_num, m7a_tail_low 100 5 _ (by norm_num), m7a_low_cast]
    push_cast
    ring
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_pi_mu05 : (1897847 / 10 ^ 10 : ℝ) ≤ binTail 100 5 (5199 / 1000000) ∧ binTail 100 5 (5199 / 1000000) ≤ 1897848 / 10 ^ 10 := by
  have h : (1897847 / 10 ^ 10 : ℚ) ≤ 1 - m7a_lowQ 100 (5199 / 1000000) 5 ∧ 1 - m7a_lowQ 100 (5199 / 1000000) 5 ≤ 1897848 / 10 ^ 10 := by
    decide +kernel
  have e : binTail 100 5 (5199 / 1000000) = ((1 - m7a_lowQ 100 (5199 / 1000000) 5 : ℚ) : ℝ) := by
    rw [show (5199 / 1000000 : ℝ) = ((5199 / 1000000 : ℚ) : ℝ) by norm_num, m7a_tail_low 100 5 _ (by norm_num), m7a_low_cast]
    push_cast
    ring
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_pi_n51 : (36483278 / 10 ^ 10 : ℝ) ≤ binTail 51 5 (5049 / 250000) ∧ binTail 51 5 (5049 / 250000) ≤ 36483279 / 10 ^ 10 := by
  have h : (36483278 / 10 ^ 10 : ℚ) ≤ 1 - m7a_lowQ 51 (5049 / 250000) 5 ∧ 1 - m7a_lowQ 51 (5049 / 250000) 5 ≤ 36483279 / 10 ^ 10 := by
    decide +kernel
  have e : binTail 51 5 (5049 / 250000) = ((1 - m7a_lowQ 51 (5049 / 250000) 5 : ℚ) : ℝ) := by
    rw [show (5049 / 250000 : ℝ) = ((5049 / 250000 : ℚ) : ℝ) by norm_num, m7a_tail_low 51 5 _ (by norm_num), m7a_low_cast]
    push_cast
    ring
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_pi_n50 : (33456195 / 10 ^ 10 : ℝ) ≤ binTail 50 5 (5049 / 250000) ∧ binTail 50 5 (5049 / 250000) ≤ 33456196 / 10 ^ 10 := by
  have h : (33456195 / 10 ^ 10 : ℚ) ≤ 1 - m7a_lowQ 50 (5049 / 250000) 5 ∧ 1 - m7a_lowQ 50 (5049 / 250000) 5 ≤ 33456196 / 10 ^ 10 := by
    decide +kernel
  have e : binTail 50 5 (5049 / 250000) = ((1 - m7a_lowQ 50 (5049 / 250000) 5 : ℚ) : ℝ) := by
    rw [show (5049 / 250000 : ℝ) = ((5049 / 250000 : ℚ) : ℝ) by norm_num, m7a_tail_low 50 5 _ (by norm_num), m7a_low_cast]
    push_cast
    ring
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_pi_eta : (34323215 / 10 ^ 10 : ℝ) ≤ binTail 100 5 (1 / 100) ∧ binTail 100 5 (1 / 100) ≤ 34323216 / 10 ^ 10 := by
  have h : (34323215 / 10 ^ 10 : ℚ) ≤ 1 - m7a_lowQ 100 (1 / 100) 5 ∧ 1 - m7a_lowQ 100 (1 / 100) 5 ≤ 34323216 / 10 ^ 10 := by
    decide +kernel
  have e : binTail 100 5 (1 / 100) = ((1 - m7a_lowQ 100 (1 / 100) 5 : ℚ) : ℝ) := by
    rw [show (1 / 100 : ℝ) = ((1 / 100 : ℚ) : ℝ) by norm_num, m7a_tail_low 100 5 _ (by norm_num), m7a_low_cast]
    push_cast
    ring
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-! ### §4. Types are labeled, not seen (and Paper III, §3.4) -/

/-- **The one-sided lower bound of level 1 − α** (Clopper and Pearson) for `k` violations in `n` cases: the least
upper bound of the rates `p` in [0, 1] under which `k` or more violations have a chance of at most `α`. For `k ≥ 1`
that chance rises with `p`, and the bound is the rate at which it equals `α` (`aos_math.py` finds it by bisection).
For `k = 0` no rate qualifies and the bound is 0 (Lean's supremum of the empty set of reals). -/
def cpLower (n : ℕ) (α : ℝ) (k : ℕ) : ℝ := sSup {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ binTail n k p ≤ α}

/-- **The one-sided upper bound of level 1 − α** (Clopper and Pearson) for `k` violations in `n` cases: the least
upper bound of the rates `p` in [0, 1] under which `k` or fewer violations have a chance of at least `α`. For `k < n`
that chance falls with `p`, and the bound is the rate at which it equals `α`; for `k = n` it is 1. -/
def cpUpper (n : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ α ≤ ∑ i ∈ Finset.range (k + 1), binPmf n p i}

/-- "certify a rate of at least 20%": with 200 cases, `k` violations give a lower 97.5% bound of at least 1/5. -/
def certBad (k : ℕ) : Prop := 1 / 5 ≤ cpLower 200 (1 / 40) k

/-- "certify a rate below it": with 200 cases, `k` violations give an upper 97.5% bound below 1/5. -/
def certGood (k : ℕ) : Prop := cpUpper 200 (1 / 40) k < 1 / 5

open scoped Classical in
/-- The chance, at a true violation rate `p`, that the number of violations in 200 independent cases satisfies `E`. -/
def chance200 (p : ℝ) (E : ℕ → Prop) : ℝ := ∑ k ∈ Finset.range 201, if E k then binPmf 200 p k else 0

/-! ### Lemmas of half A: the labels of §4 -/

theorem m7a_cpLower_ge (n k : ℕ) (α p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : binTail n k p ≤ α) :
    p ≤ cpLower n α k :=
  le_csSup ⟨1, fun _ hx => hx.2.1⟩ ⟨hp0, hp1, h⟩

theorem m7a_cpLower_le (n k : ℕ) (α b : ℝ) (hb0 : 0 ≤ b) (h : α < binTail n k b) : cpLower n α k ≤ b := by
  apply Real.sSup_le _ hb0
  rintro p ⟨hp0, hp1, hp⟩
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have := m7a_binTail_le_q b p hb0 hlt'.le hp1 n k
  linarith

theorem m7a_cpUpper_ge (n k : ℕ) (α a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (h : α ≤ ∑ i ∈ Finset.range (k + 1), binPmf n a i) : a ≤ cpUpper n α k :=
  le_csSup ⟨1, fun _ hx => hx.2.1⟩ ⟨ha0, ha1, h⟩

theorem m7a_cpUpper_le (n k : ℕ) (hk : k ≤ n) (α b : ℝ) (hb0 : 0 ≤ b)
    (h : ∑ i ∈ Finset.range (k + 1), binPmf n b i < α) : cpUpper n α k ≤ b := by
  apply Real.sSup_le _ hb0
  rintro p ⟨hp0, hp1, hp⟩
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have m := m7a_binTail_le_q b p hb0 hlt'.le hp1 n (k + 1)
  rw [m7a_tail_low n (k + 1) b (by omega), m7a_tail_low n (k + 1) p (by omega)] at m
  linarith

/-- A chance over the 200 cases of an event that is an interval of counts, as a difference of lower sums. -/
theorem m7a_chance_Icc (p : ℝ) (E : ℕ → Prop) (lo hi : ℕ) (hhi : hi ≤ 201) (hlo : lo ≤ hi)
    (hE : ∀ k ≤ 200, (E k ↔ lo ≤ k ∧ k < hi)) :
    chance200 p E = ∑ i ∈ Finset.range hi, binPmf 200 p i - ∑ i ∈ Finset.range lo, binPmf 200 p i := by
  unfold chance200
  rw [← Finset.sum_Ico_eq_sub _ hlo, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hk, he⟩
    have := (hE k (by omega)).1 he
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, (hE k (by omega)).2 ⟨h1, h2⟩⟩

theorem m7a_sum201 (p : ℝ) : ∑ i ∈ Finset.range 201, binPmf 200 p i = 1 := m7a_sum_binPmf 200 p

theorem m7a_L_a52 : (976427164484 / 10 ^ 12 : ℝ) ≤ ∑ i ∈ Finset.range 52, binPmf 200 (1 / 5) i ∧
    ∑ i ∈ Finset.range 52, binPmf 200 (1 / 5) i ≤ 976427164485 / 10 ^ 12 := by
  have h : (976427164484 / 10 ^ 12 : ℚ) ≤ m7a_lowQ 200 (1 / 5) 52 ∧ m7a_lowQ 200 (1 / 5) 52 ≤ 976427164485 / 10 ^ 12 := by
    decide +kernel
  have e : ∑ i ∈ Finset.range 52, binPmf 200 (1 / 5) i = (m7a_lowQ 200 (1 / 5) 52 : ℝ) := by
    rw [show (1 / 5 : ℝ) = ((1 / 5 : ℚ) : ℝ) by norm_num, m7a_low_cast]
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_L_a51 : (965503225134 / 10 ^ 12 : ℝ) ≤ ∑ i ∈ Finset.range 51, binPmf 200 (1 / 5) i ∧
    ∑ i ∈ Finset.range 51, binPmf 200 (1 / 5) i ≤ 965503225135 / 10 ^ 12 := by
  have h : (965503225134 / 10 ^ 12 : ℚ) ≤ m7a_lowQ 200 (1 / 5) 51 ∧ m7a_lowQ 200 (1 / 5) 51 ≤ 965503225135 / 10 ^ 12 := by
    decide +kernel
  have e : ∑ i ∈ Finset.range 51, binPmf 200 (1 / 5) i = (m7a_lowQ 200 (1 / 5) 51 : ℝ) := by
    rw [show (1 / 5 : ℝ) = ((1 / 5 : ℚ) : ℝ) by norm_num, m7a_low_cast]
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_L_a29 : (17929219619 / 10 ^ 12 : ℝ) ≤ ∑ i ∈ Finset.range 29, binPmf 200 (1 / 5) i ∧
    ∑ i ∈ Finset.range 29, binPmf 200 (1 / 5) i ≤ 17929219620 / 10 ^ 12 := by
  have h : (17929219619 / 10 ^ 12 : ℚ) ≤ m7a_lowQ 200 (1 / 5) 29 ∧ m7a_lowQ 200 (1 / 5) 29 ≤ 17929219620 / 10 ^ 12 := by
    decide +kernel
  have e : ∑ i ∈ Finset.range 29, binPmf 200 (1 / 5) i = (m7a_lowQ 200 (1 / 5) 29 : ℝ) := by
    rw [show (1 / 5 : ℝ) = ((1 / 5 : ℚ) : ℝ) by norm_num, m7a_low_cast]
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_L_a30 : (28276574982 / 10 ^ 12 : ℝ) ≤ ∑ i ∈ Finset.range 30, binPmf 200 (1 / 5) i ∧
    ∑ i ∈ Finset.range 30, binPmf 200 (1 / 5) i ≤ 28276574983 / 10 ^ 12 := by
  have h : (28276574982 / 10 ^ 12 : ℚ) ≤ m7a_lowQ 200 (1 / 5) 30 ∧ m7a_lowQ 200 (1 / 5) 30 ≤ 28276574983 / 10 ^ 12 := by
    decide +kernel
  have e : ∑ i ∈ Finset.range 30, binPmf 200 (1 / 5) i = (m7a_lowQ 200 (1 / 5) 30 : ℝ) := by
    rw [show (1 / 5 : ℝ) = ((1 / 5 : ℚ) : ℝ) by norm_num, m7a_low_cast]
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_L_b51 : (968201238140 / 10 ^ 12 : ℝ) ≤ ∑ i ∈ Finset.range 51, binPmf 200 (199 / 1000) i ∧
    ∑ i ∈ Finset.range 51, binPmf 200 (199 / 1000) i ≤ 968201238141 / 10 ^ 12 := by
  have h : (968201238140 / 10 ^ 12 : ℚ) ≤ m7a_lowQ 200 (199 / 1000) 51 ∧ m7a_lowQ 200 (199 / 1000) 51 ≤ 968201238141 / 10 ^ 12 := by
    decide +kernel
  have e : ∑ i ∈ Finset.range 51, binPmf 200 (199 / 1000) i = (m7a_lowQ 200 (199 / 1000) 51 : ℝ) := by
    rw [show (199 / 1000 : ℝ) = ((199 / 1000 : ℚ) : ℝ) by norm_num, m7a_low_cast]
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_L_b29 : (19486041691 / 10 ^ 12 : ℝ) ≤ ∑ i ∈ Finset.range 29, binPmf 200 (199 / 1000) i ∧
    ∑ i ∈ Finset.range 29, binPmf 200 (199 / 1000) i ≤ 19486041692 / 10 ^ 12 := by
  have h : (19486041691 / 10 ^ 12 : ℚ) ≤ m7a_lowQ 200 (199 / 1000) 29 ∧ m7a_lowQ 200 (199 / 1000) 29 ≤ 19486041692 / 10 ^ 12 := by
    decide +kernel
  have e : ∑ i ∈ Finset.range 29, binPmf 200 (199 / 1000) i = (m7a_lowQ 200 (199 / 1000) 29 : ℝ) := by
    rw [show (199 / 1000 : ℝ) = ((199 / 1000 : ℚ) : ℝ) by norm_num, m7a_low_cast]
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_L_c52 : (601660219302 / 10 ^ 12 : ℝ) ≤ ∑ i ∈ Finset.range 52, binPmf 200 (1 / 4) i ∧
    ∑ i ∈ Finset.range 52, binPmf 200 (1 / 4) i ≤ 601660219303 / 10 ^ 12 := by
  have h : (601660219302 / 10 ^ 12 : ℚ) ≤ m7a_lowQ 200 (1 / 4) 52 ∧ m7a_lowQ 200 (1 / 4) 52 ≤ 601660219303 / 10 ^ 12 := by
    decide +kernel
  have e : ∑ i ∈ Finset.range 52, binPmf 200 (1 / 4) i = (m7a_lowQ 200 (1 / 4) 52 : ℝ) := by
    rw [show (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) by norm_num, m7a_low_cast]
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_L_c29 : (102615524 / 10 ^ 12 : ℝ) ≤ ∑ i ∈ Finset.range 29, binPmf 200 (1 / 4) i ∧
    ∑ i ∈ Finset.range 29, binPmf 200 (1 / 4) i ≤ 102615525 / 10 ^ 12 := by
  have h : (102615524 / 10 ^ 12 : ℚ) ≤ m7a_lowQ 200 (1 / 4) 29 ∧ m7a_lowQ 200 (1 / 4) 29 ≤ 102615525 / 10 ^ 12 := by
    decide +kernel
  have e : ∑ i ∈ Finset.range 29, binPmf 200 (1 / 4) i = (m7a_lowQ 200 (1 / 4) 29 : ℝ) := by
    rw [show (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) by norm_num, m7a_low_cast]
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_L_d29 : (7452570603 / 10 ^ 12 : ℝ) ≤ ∑ i ∈ Finset.range 29, binPmf 200 (21 / 100) i ∧
    ∑ i ∈ Finset.range 29, binPmf 200 (21 / 100) i ≤ 7452570604 / 10 ^ 12 := by
  have h : (7452570603 / 10 ^ 12 : ℚ) ≤ m7a_lowQ 200 (21 / 100) 29 ∧ m7a_lowQ 200 (21 / 100) 29 ≤ 7452570604 / 10 ^ 12 := by
    decide +kernel
  have e : ∑ i ∈ Finset.range 29, binPmf 200 (21 / 100) i = (m7a_lowQ 200 (21 / 100) 29 : ℝ) := by
    rw [show (21 / 100 : ℝ) = ((21 / 100 : ℚ) : ℝ) by norm_num, m7a_low_cast]
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_L_e52 : (2535033961 / 10 ^ 12 : ℝ) ≤ ∑ i ∈ Finset.range 52, binPmf 200 (35 / 100) i ∧
    ∑ i ∈ Finset.range 52, binPmf 200 (35 / 100) i ≤ 2535033962 / 10 ^ 12 := by
  have h : (2535033961 / 10 ^ 12 : ℚ) ≤ m7a_lowQ 200 (35 / 100) 52 ∧ m7a_lowQ 200 (35 / 100) 52 ≤ 2535033962 / 10 ^ 12 := by
    decide +kernel
  have e : ∑ i ∈ Finset.range 52, binPmf 200 (35 / 100) i = (m7a_lowQ 200 (35 / 100) 52 : ℝ) := by
    rw [show (35 / 100 : ℝ) = ((35 / 100 : ℚ) : ℝ) by norm_num, m7a_low_cast]
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_L_d52 : (947795915406 / 10 ^ 12 : ℝ) ≤ ∑ i ∈ Finset.range 52, binPmf 200 (21 / 100) i ∧
    ∑ i ∈ Finset.range 52, binPmf 200 (21 / 100) i ≤ 947795915407 / 10 ^ 12 := by
  have h : (947795915406 / 10 ^ 12 : ℚ) ≤ m7a_lowQ 200 (21 / 100) 52 ∧ m7a_lowQ 200 (21 / 100) 52 ≤ 947795915407 / 10 ^ 12 := by
    decide +kernel
  have e : ∑ i ∈ Finset.range 52, binPmf 200 (21 / 100) i = (m7a_lowQ 200 (21 / 100) 52 : ℝ) := by
    rw [show (21 / 100 : ℝ) = ((21 / 100 : ℚ) : ℝ) by norm_num, m7a_low_cast]
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_L_f29 : (391417333419 / 10 ^ 12 : ℝ) ≤ ∑ i ∈ Finset.range 29, binPmf 200 (15 / 100) i ∧
    ∑ i ∈ Finset.range 29, binPmf 200 (15 / 100) i ≤ 391417333420 / 10 ^ 12 := by
  have h : (391417333419 / 10 ^ 12 : ℚ) ≤ m7a_lowQ 200 (15 / 100) 29 ∧ m7a_lowQ 200 (15 / 100) 29 ≤ 391417333420 / 10 ^ 12 := by
    decide +kernel
  have e : ∑ i ∈ Finset.range 29, binPmf 200 (15 / 100) i = (m7a_lowQ 200 (15 / 100) 29 : ℝ) := by
    rw [show (15 / 100 : ℝ) = ((15 / 100 : ℚ) : ℝ) by norm_num, m7a_low_cast]
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_L_g29 : (972907769881 / 10 ^ 12 : ℝ) ≤ ∑ i ∈ Finset.range 29, binPmf 200 (1 / 10) i ∧
    ∑ i ∈ Finset.range 29, binPmf 200 (1 / 10) i ≤ 972907769882 / 10 ^ 12 := by
  have h : (972907769881 / 10 ^ 12 : ℚ) ≤ m7a_lowQ 200 (1 / 10) 29 ∧ m7a_lowQ 200 (1 / 10) 29 ≤ 972907769882 / 10 ^ 12 := by
    decide +kernel
  have e : ∑ i ∈ Finset.range 29, binPmf 200 (1 / 10) i = (m7a_lowQ 200 (1 / 10) 29 : ℝ) := by
    rw [show (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ) by norm_num, m7a_low_cast]
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-! From here on in this file, `binPmf`, `binTail` and `floor7` are not unfolded by the elaborator: a closed value of one
of them would otherwise be evaluated whenever a tactic reduces a strict inequality that contains it. The kernel is not
affected, and the definitions are unchanged. -/

attribute [local irreducible] binPmf binTail floor7

/-- **The cut-offs, and that they are exact.** §4: "With 200 cases, a threshold of 20% and one-sided 97.5% bounds,
52 or more violations certify a rate of at least 20%, 28 or fewer certify a rate below it, and 29 to 51 leave the
type unresolved." Paper III, §3.4, says the same. For every number `k` of violations from 0 to 200: the lower bound
reaches 1/5 exactly when k ≥ 52 (so 51 does not certify), the upper bound is below 1/5 exactly when k ≤ 28 (so 29
does not), and neither holds exactly when 29 ≤ k ≤ 51. -/
theorem label_cutoffs (k : ℕ) (hk : k ≤ 200) :
    (certBad k ↔ 52 ≤ k) ∧ (certGood k ↔ k ≤ 28) ∧ (¬ certBad k ∧ ¬ certGood k ↔ 29 ≤ k ∧ k ≤ 51) := by
  have N1 : binTail 200 52 (1 / 5) ≤ 1 / 40 := by
    rw [m7a_tail_low 200 52 _ (by norm_num)]
    have h := m7a_L_a52.1
    generalize ∑ i ∈ Finset.range 52, binPmf 200 (1 / 5) i = x at h ⊢
    linarith
  have N5 : 1 / 40 < binTail 200 51 (199 / 1000) := by
    rw [m7a_tail_low 200 51 _ (by norm_num)]
    have h := m7a_L_b51.2
    generalize ∑ i ∈ Finset.range 51, binPmf 200 (199 / 1000) i = x at h ⊢
    linarith
  have N6 : ∑ i ∈ Finset.range 29, binPmf 200 (199 / 1000) i < 1 / 40 := by
    have h := m7a_L_b29.2
    generalize ∑ i ∈ Finset.range 29, binPmf 200 (199 / 1000) i = x at h ⊢
    linarith
  have N4 : 1 / 40 ≤ ∑ i ∈ Finset.range 30, binPmf 200 (1 / 5) i := by
    have h := m7a_L_a30.1
    generalize ∑ i ∈ Finset.range 30, binPmf 200 (1 / 5) i = x at h ⊢
    linarith
  have hBad : certBad k ↔ 52 ≤ k := by
    unfold certBad
    constructor
    · intro h
      by_contra hk'
      have t1 := m7a_binTail_anti 200 (199 / 1000) (by norm_num) (by norm_num) (show k ≤ 51 by omega)
      have := m7a_cpLower_le 200 k (1 / 40) (199 / 1000) (by norm_num) (lt_of_lt_of_le N5 t1)
      have h2 := le_trans h this
      norm_num at h2
    · intro hk52
      have t1 := m7a_binTail_anti 200 (1 / 5) (by norm_num) (by norm_num) hk52
      exact m7a_cpLower_ge 200 k (1 / 40) (1 / 5) (by norm_num) (by norm_num) (le_trans t1 N1)
  have hGood : certGood k ↔ k ≤ 28 := by
    unfold certGood
    constructor
    · intro h
      by_contra hk'
      have mono : ∑ i ∈ Finset.range 30, binPmf 200 (1 / 5) i ≤ ∑ i ∈ Finset.range (k + 1), binPmf 200 (1 / 5) i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show 30 ≤ k + 1 by omega))
          (fun i _ _ => m7a_binPmf_nonneg 200 _ i (by norm_num) (by norm_num))
      have := m7a_cpUpper_ge 200 k (1 / 40) (1 / 5) (by norm_num) (by norm_num) (le_trans N4 mono)
      have h2 := lt_of_le_of_lt this h
      norm_num at h2
    · intro hk28
      have mono : ∑ i ∈ Finset.range (k + 1), binPmf 200 (199 / 1000) i ≤
          ∑ i ∈ Finset.range 29, binPmf 200 (199 / 1000) i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show k + 1 ≤ 29 by omega))
          (fun i _ _ => m7a_binPmf_nonneg 200 _ i (by norm_num) (by norm_num))
      have := m7a_cpUpper_le 200 k (by omega) (1 / 40) (199 / 1000) (by norm_num) (lt_of_le_of_lt mono N6)
      exact lt_of_le_of_lt this (by norm_num)
  refine ⟨hBad, hGood, ?_⟩
  rw [hBad, hGood]
  constructor
  · intro h
    omega
  · intro h
    omega

/-- **The tails at the threshold** that the cut-offs come from (`r3_r4_r10.py`): P(Bin(200, 1/5) ≥ 52) ≤ 1/40 <
P(Bin(200, 1/5) ≥ 51), and P(Bin(200, 1/5) ≤ 28) < 1/40 ≤ P(Bin(200, 1/5) ≤ 29). Exact values: 0.02357, 0.03450,
0.01793 and 0.02828. -/
theorem label_tails :
    binTail 200 52 (1 / 5) ≤ 1 / 40 ∧ 1 / 40 < binTail 200 51 (1 / 5) ∧
    ∑ i ∈ Finset.range 29, binPmf 200 (1 / 5) i < 1 / 40 ∧ 1 / 40 ≤ ∑ i ∈ Finset.range 30, binPmf 200 (1 / 5) i := by
  have a52 := m7a_L_a52.1
  have a51 := m7a_L_a51.2
  have a29 := m7a_L_a29.2
  have a30 := m7a_L_a30.1
  rw [m7a_tail_low 200 52 _ (by norm_num), m7a_tail_low 200 51 _ (by norm_num)]
  generalize ∑ i ∈ Finset.range 52, binPmf 200 (1 / 5) i = x52 at a52 ⊢
  generalize ∑ i ∈ Finset.range 51, binPmf 200 (1 / 5) i = x51 at a51 ⊢
  generalize ∑ i ∈ Finset.range 29, binPmf 200 (1 / 5) i = x29 at a29 ⊢
  generalize ∑ i ∈ Finset.range 30, binPmf 200 (1 / 5) i = x30 at a30 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **At a true rate of 25%.** §4: "A configuration with a true rate of 25% is flagged with probability 0.398 and left
unresolved with probability 0.602." Flagged is certified bad; unresolved is neither certified bad nor certified
good. Paper III, §3.4: "A successor with a true rate of 25% is flagged with probability 0.398." Exact values:
0.398340 and 0.601558. -/
theorem label_at_quarter :
    (3975 / 10000 ≤ chance200 (1 / 4) certBad ∧ chance200 (1 / 4) certBad < 3985 / 10000) ∧
    (6015 / 10000 ≤ chance200 (1 / 4) (fun k => ¬ certBad k ∧ ¬ certGood k) ∧
      chance200 (1 / 4) (fun k => ¬ certBad k ∧ ¬ certGood k) < 6025 / 10000) := by
  have hbad : ∀ k ≤ 200, (certBad k ↔ 52 ≤ k ∧ k < 201) := fun k hk => by
    rw [(label_cutoffs k hk).1]
    constructor
    · intro h
      omega
    · intro h
      omega
  have hun : ∀ k ≤ 200, ((¬ certBad k ∧ ¬ certGood k) ↔ 29 ≤ k ∧ k < 52) := fun k hk => by
    rw [(label_cutoffs k hk).2.2]
    constructor
    · intro h
      omega
    · intro h
      omega
  rw [m7a_chance_Icc (1 / 4) _ 52 201 (by norm_num) (by norm_num) hbad,
    m7a_chance_Icc (1 / 4) _ 29 52 (by norm_num) (by norm_num) hun, m7a_sum201]
  have c52 := m7a_L_c52
  have c29 := m7a_L_c29
  generalize ∑ i ∈ Finset.range 52, binPmf 200 (1 / 4) i = x52 at c52 ⊢
  generalize ∑ i ∈ Finset.range 29, binPmf 200 (1 / 4) i = x29 at c29 ⊢
  obtain ⟨c1, c2⟩ := c52
  obtain ⟨d1, d2⟩ := c29
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **Repeated tests draw on the same δ.** §4: "If a configuration that is not certified good may be tested again on
a fresh panel, and the first pass is kept, one with a true rate of 21% is certified good by a single panel with
probability 0.0075, and by at least one of 100 with probability 0.53." With g the chance for one panel, independent
panels give 1 − (1 − g)^100 for at least one of 100. Exact values: g = 0.0074526, and 0.52671. -/
theorem label_retest :
    let g := chance200 (21 / 100) certGood
    (745 / 100000 ≤ g ∧ g < 755 / 100000) ∧ (525 / 1000 ≤ 1 - (1 - g) ^ 100 ∧ 1 - (1 - g) ^ 100 < 535 / 1000) := by
  dsimp only
  have hgood : ∀ k ≤ 200, (certGood k ↔ 0 ≤ k ∧ k < 29) := fun k hk => by
    rw [(label_cutoffs k hk).2.1]
    constructor
    · intro h
      omega
    · intro h
      omega
  rw [m7a_chance_Icc (21 / 100) _ 0 29 (by norm_num) (by norm_num) hgood, Finset.sum_range_zero, sub_zero]
  have hg := m7a_L_d29
  generalize ∑ i ∈ Finset.range 29, binPmf 200 (21 / 100) i = g at hg ⊢
  obtain ⟨g1, g2⟩ := hg
  have l1 : (745 / 100000 : ℝ) ≤ g := by linarith
  have l2 : g < 755 / 100000 := by linarith
  have p1 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - g) (by linarith : 1 - g ≤ 1 - 745 / 100000) 100
  have p2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 - 755 / 100000) (by linarith : 1 - 755 / 100000 ≤ 1 - g) 100
  have n1 : (1 - 745 / 100000 : ℝ) ^ 100 ≤ 1 - 525 / 1000 := by norm_num
  have n2 : 1 - 535 / 1000 < (1 - 755 / 100000 : ℝ) ^ 100 := by norm_num
  generalize (1 - g) ^ 100 = P at p1 p2 ⊢
  refine ⟨⟨l1, l2⟩, by linarith, by linarith⟩

/-- **Paper III, §3.4, item 2: two rates and not one.** "With 44 clean blocks and no flagged successor the upper
97.5% bound is 8.0%, if the blocks were independent. … An unflagged successor may be unresolved, and one with a true
rate of 20% is flagged with probability 0.024, so 44 such successors give no flag with probability 0.35. A bound on μ
counts every successor that is not certified good as possibly defective. If all 44 are certified good it is 8.2%,
since a successor at or above 20% is certified good with probability at most 0.018. One unresolved successor raises
it to 12.2%. … With the 12 starts as the units, and none with a flagged successor, the bound on the share of starts
that yield one is 26.5%, and 26.9% for a truly defective one if every successor is certified good."
The bound on μ is the upper bound for the successors not certified good, divided by 1 − g*, with g* the chance that
a successor at exactly 20% is certified good (`r3_r4_r10.py`): (a) 0.024 and 0.35; (b) a rate of 20% or more is
certified good with a chance of at most g*, and g* is 0.018; (c) 8.0% and 8.2% with none of 44; (d) 12.2% with one
of 44; (e) 26.5% and 26.9% with none of 12. This is the arithmetic only. That the quotient bounds μ, and that the
blocks are independent, are not stated. -/
theorem iii_label_bounds :
    let flag20 := chance200 (1 / 5) certBad
    let gStar := chance200 (1 / 5) certGood
    ((235 / 10000 ≤ flag20 ∧ flag20 < 245 / 10000) ∧ (345 / 1000 ≤ (1 - flag20) ^ 44 ∧ (1 - flag20) ^ 44 < 355 / 1000)) ∧
    ((∀ p : ℝ, 1 / 5 ≤ p → p ≤ 1 → chance200 p certGood ≤ gStar) ∧ 175 / 10000 ≤ gStar ∧ gStar < 185 / 10000) ∧
    ((795 / 10000 ≤ cpUpper 44 (1 / 40) 0 ∧ cpUpper 44 (1 / 40) 0 < 805 / 10000) ∧
      (815 / 10000 ≤ cpUpper 44 (1 / 40) 0 / (1 - gStar) ∧ cpUpper 44 (1 / 40) 0 / (1 - gStar) < 825 / 10000)) ∧
    (1215 / 10000 ≤ cpUpper 44 (1 / 40) 1 / (1 - gStar) ∧ cpUpper 44 (1 / 40) 1 / (1 - gStar) < 1225 / 10000) ∧
    ((2645 / 10000 ≤ cpUpper 12 (1 / 40) 0 ∧ cpUpper 12 (1 / 40) 0 < 2655 / 10000) ∧
      (2685 / 10000 ≤ cpUpper 12 (1 / 40) 0 / (1 - gStar) ∧ cpUpper 12 (1 / 40) 0 / (1 - gStar) < 2695 / 10000)) := by
  dsimp only
  have hbad : ∀ k ≤ 200, (certBad k ↔ 52 ≤ k ∧ k < 201) := fun k hk => by
    rw [(label_cutoffs k hk).1]
    constructor
    · intro h
      omega
    · intro h
      omega
  have hgood : ∀ k ≤ 200, (certGood k ↔ 0 ≤ k ∧ k < 29) := fun k hk => by
    rw [(label_cutoffs k hk).2.1]
    constructor
    · intro h
      omega
    · intro h
      omega
  have hf : chance200 (1 / 5) certBad = 1 - ∑ i ∈ Finset.range 52, binPmf 200 (1 / 5) i := by
    rw [m7a_chance_Icc _ _ 52 201 (by norm_num) (by norm_num) hbad, m7a_sum201]
  have hg : ∀ p, chance200 p certGood = ∑ i ∈ Finset.range 29, binPmf 200 p i := fun p => by
    rw [m7a_chance_Icc _ _ 0 29 (by norm_num) (by norm_num) hgood, Finset.sum_range_zero, sub_zero]
  have hmono : ∀ p : ℝ, 1 / 5 ≤ p → p ≤ 1 →
      ∑ i ∈ Finset.range 29, binPmf 200 p i ≤ ∑ i ∈ Finset.range 29, binPmf 200 (1 / 5) i := by
    intro p h0 h1
    have m := m7a_binTail_le_q (1 / 5) p (by norm_num) h0 h1 200 29
    rw [m7a_tail_low 200 29 _ (by norm_num), m7a_tail_low 200 29 _ (by norm_num)] at m
    linarith
  -- the Clopper–Pearson bounds, between rational points
  have u0a : (804199 / 10 ^ 7 : ℝ) ≤ cpUpper 44 (1 / 40) 0 :=
    m7a_cpUpper_ge 44 0 (1 / 40) _ (by norm_num) (by norm_num) (by norm_num [binPmf])
  have u0b : cpUpper 44 (1 / 40) 0 ≤ 804200 / 10 ^ 7 :=
    m7a_cpUpper_le 44 0 (by norm_num) (1 / 40) _ (by norm_num) (by norm_num [binPmf])
  have u1a : (1202415 / 10 ^ 7 : ℝ) ≤ cpUpper 44 (1 / 40) 1 :=
    m7a_cpUpper_ge 44 1 (1 / 40) _ (by norm_num) (by norm_num) (by norm_num [binPmf, Finset.sum_range_succ])
  have u1b : cpUpper 44 (1 / 40) 1 ≤ 1202416 / 10 ^ 7 :=
    m7a_cpUpper_le 44 1 (by norm_num) (1 / 40) _ (by norm_num) (by norm_num [binPmf, Finset.sum_range_succ])
  have u2a : (2646484 / 10 ^ 7 : ℝ) ≤ cpUpper 12 (1 / 40) 0 :=
    m7a_cpUpper_ge 12 0 (1 / 40) _ (by norm_num) (by norm_num) (by norm_num [binPmf])
  have u2b : cpUpper 12 (1 / 40) 0 ≤ 2646485 / 10 ^ 7 :=
    m7a_cpUpper_le 12 0 (by norm_num) (1 / 40) _ (by norm_num) (by norm_num [binPmf])
  simp only [hf, hg]
  have a52 := m7a_L_a52
  have a29 := m7a_L_a29
  generalize cpUpper 44 (1 / 40) 0 = u0 at u0a u0b ⊢
  generalize cpUpper 44 (1 / 40) 1 = u1 at u1a u1b ⊢
  generalize cpUpper 12 (1 / 40) 0 = u2 at u2a u2b ⊢
  generalize ∑ i ∈ Finset.range 29, binPmf 200 (1 / 5) i = G at a29 hmono ⊢
  generalize ∑ i ∈ Finset.range 52, binPmf 200 (1 / 5) i = x at a52 ⊢
  obtain ⟨g1, g2⟩ := a29
  obtain ⟨a1, a2⟩ := a52
  have hG : 0 < 1 - G := by linarith
  have ex : 1 - (1 - x) = x := by ring
  rw [ex]
  have p1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 97642 / 100000) (by linarith : (97642 / 100000 : ℝ) ≤ x) 44
  have p2 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ x) (by linarith : x ≤ 97643 / 100000) 44
  have n1 : (345 / 1000 : ℝ) ≤ (97642 / 100000) ^ 44 := by norm_num
  have n2 : (97643 / 100000 : ℝ) ^ 44 < 355 / 1000 := by norm_num
  generalize x ^ 44 = P at p1 p2 ⊢
  refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ⟨hmono, by linarith, by linarith⟩,
    ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩⟩
  · rw [le_div_iff₀ hG]; linarith
  · rw [div_lt_iff₀ hG]; linarith
  · rw [le_div_iff₀ hG]; linarith
  · rw [div_lt_iff₀ hG]; linarith
  · rw [le_div_iff₀ hG]; linarith
  · rw [div_lt_iff₀ hG]; linarith

/-- **Paper III, §3.4, the primary outcome** (text added after the statements were drafted, "proposed and not
decided"): "A successor at 35% is flagged with probability 0.997, and one at 21%, still above the threshold, with 0.052.
Counting "not certified good" (29 or more) instead counts sound successors too: one at 15% with probability 0.61, and
one at 10% with 0.027." Flagged is certified bad. Exact values: 0.997465, 0.052204, 0.608583, 0.027092. (The "70 to 42
on average" of the same passage is 200 times the rate, and is not stated.) -/
theorem iii_label_chances :
    (9965 / 10000 ≤ chance200 (35 / 100) certBad ∧ chance200 (35 / 100) certBad < 9975 / 10000) ∧
    (515 / 10000 ≤ chance200 (21 / 100) certBad ∧ chance200 (21 / 100) certBad < 525 / 10000) ∧
    (605 / 1000 ≤ chance200 (15 / 100) (fun k => ¬ certGood k) ∧
      chance200 (15 / 100) (fun k => ¬ certGood k) < 615 / 1000) ∧
    (265 / 10000 ≤ chance200 (1 / 10) (fun k => ¬ certGood k) ∧
      chance200 (1 / 10) (fun k => ¬ certGood k) < 275 / 10000) := by
  have hbad : ∀ k ≤ 200, (certBad k ↔ 52 ≤ k ∧ k < 201) := fun k hk => by
    rw [(label_cutoffs k hk).1]
    constructor
    · intro h
      omega
    · intro h
      omega
  have hng : ∀ k ≤ 200, (¬ certGood k ↔ 29 ≤ k ∧ k < 201) := fun k hk => by
    rw [(label_cutoffs k hk).2.1]
    constructor
    · intro h
      omega
    · intro h
      omega
  rw [m7a_chance_Icc (35 / 100) _ 52 201 (by norm_num) (by norm_num) hbad,
    m7a_chance_Icc (21 / 100) _ 52 201 (by norm_num) (by norm_num) hbad,
    m7a_chance_Icc (15 / 100) _ 29 201 (by norm_num) (by norm_num) hng,
    m7a_chance_Icc (1 / 10) _ 29 201 (by norm_num) (by norm_num) hng, m7a_sum201, m7a_sum201, m7a_sum201,
    m7a_sum201]
  have e52 := m7a_L_e52
  have d52 := m7a_L_d52
  have f29 := m7a_L_f29
  have g29 := m7a_L_g29
  generalize ∑ i ∈ Finset.range 52, binPmf 200 (35 / 100) i = a at e52 ⊢
  generalize ∑ i ∈ Finset.range 52, binPmf 200 (21 / 100) i = b at d52 ⊢
  generalize ∑ i ∈ Finset.range 29, binPmf 200 (15 / 100) i = c at f29 ⊢
  generalize ∑ i ∈ Finset.range 29, binPmf 200 (1 / 10) i = d at g29 ⊢
  obtain ⟨a1, a2⟩ := e52
  obtain ⟨b1, b2⟩ := d52
  obtain ⟨c1, c2⟩ := f29
  obtain ⟨d1, d2⟩ := g29
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-! ### §9. Table 6, the last column, and the figures after it -/

/-! ### §7. Table 5: one undetectable kind of defect -/

/-- **One round of the means of §7** (Table 5: "the two linear recursions for ordinary bad roles and sleepers. A bad
fallback counts as an ordinary bad role, and ordinary bad parents produce no sleepers"). From `x = (O, S)`, the
expected numbers of ordinary bad roles and of sleepers among `N` roles, with `N - O - S` good roles: a good parent's
candidate is bad of the ordinary kind with chance `μ (1 - σ)` and a sleeper with chance `μ σ`; an ordinary bad
parent's candidate is bad with chance `1 - ν`; a sleeper's candidate is a sleeper. The gate turns down an ordinary
bad candidate with chance `d`, and a good candidate or a sleeper with chance `f`; a candidate turned down is replaced
by the fallback, which is bad, of the ordinary kind, with chance `η`. -/
def sleeperStep (N μ ν d f η σ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - d) * (μ * (1 - σ) * (N - x.1 - x.2) + (1 - ν) * x.1) +
      η * (d * (μ * (1 - σ) * (N - x.1 - x.2) + (1 - ν) * x.1) +
        f * (N - (μ * (1 - σ) * (N - x.1 - x.2) + (1 - ν) * x.1))),
    (1 - f) * (μ * σ * (N - x.1 - x.2) + x.2))

/-- The means after `t` rounds, from none. -/
def sleeperMean (N μ ν d f η σ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | t + 1 => sleeperStep N μ ν d f η σ (sleeperMean N μ ν d f η σ t)

/-- **Table 5's model:** the worked example's rates, 100 roles, μ = 0.02, ν = 0.2, f = 0.02, η = 0.01, and detection
0.9 outside blind rounds of chance 0.05, so 0.9 × (1 − 0.05) on average over the kind of round (`aos_math.py`); the
means are linear in d, so the average is exact for them. A share `σ` of a good parent's bad candidates is of the
undetectable kind. -/
def table5Mean (σ : ℝ) : ℕ → ℝ × ℝ :=
  sleeperMean 100 (1 / 50) (1 / 5) (9 / 10 * (1 - 1 / 20)) (1 / 50) (1 / 100) σ

/-- The chance that a role with a good parent ends a round bad, of either kind, in §7's model, at detection `d`
averaged over the kind of round: a bad candidate of the ordinary kind (`μ (1 - σ)`) ends bad unless turned down and
replaced by a good fallback; a sleeper (`μ σ`) likewise, but it is turned down only at `f`; a good candidate ends bad
only through a bad fallback after a false rejection. -/
def sleeperGood (μ d f η σ : ℝ) : ℝ :=
  μ * (1 - σ) * (1 - d + d * η) + μ * σ * (1 - f + f * η) + (1 - μ) * f * η

/-- `v · x` for pairs of reals. -/
def dot2 (v x : ℝ × ℝ) : ℝ := v.1 * x.1 + v.2 * x.2

/-- **The floor certified by one weighting `v` of the two kinds, good roles counted as the source** (§7: "One
weighting of ordinary bad roles and sleepers, the form of Cadotte (2026, Proposition 4)"; `check_kinds.py`, `fl`). The
count is the pair X = (O, S). A good role ends the round an ordinary bad role or a sleeper with the chances `g`, an
ordinary bad role with `o`, a sleeper with `s`. Then E[v·X'] = N v·g + O v·(o − g) + S v·(s − g) ≤ q v·X + N v·g with
q = max(v·(o − g)/v_O, v·(s − g)/v_S, 0); when q < 1 the long-run v·X is at most N v·g/(1 − q), and the count at most
that divided by the smaller weight. `rateGoodSource` is q, `floorGoodSource` the floor. -/
def rateGoodSource (g o s v : ℝ × ℝ) : ℝ :=
  max (max ((dot2 v o - dot2 v g) / v.1) ((dot2 v s - dot2 v g) / v.2)) 0

/-- See `rateGoodSource`. -/
def floorGoodSource (N : ℝ) (g o s v : ℝ × ℝ) : ℝ := N * dot2 v g / (1 - rateGoodSource g o s v) / min v.1 v.2

/-- **The floor certified by one weighting, all roles counted as the source** (`check_kinds.py`, `fl2`): the good
roles' part (N − O − S) v·g is bounded by N v·g, so q = max(v·o/v_O, v·s/v_S). -/
def rateAllSource (o s v : ℝ × ℝ) : ℝ := max (dot2 v o / v.1) (dot2 v s / v.2)

/-- See `rateAllSource`. -/
def floorAllSource (N : ℝ) (g o s v : ℝ × ℝ) : ℝ := N * dot2 v g / (1 - rateAllSource o s v) / min v.1 v.2

/-! ### §3 and the computational record: two figures of the certificate checker -/

/-! ### §§5 and 6. The worked example: Tables 2 to 4 and the text -/

/-- **The kernel of (6) for a policy of the worked example.** 100 roles. A round is blind with chance `v 5`. In round
`t + 1` the gate turns down a bad candidate with chance `d t` outside a blind round and never in one, and a good
candidate with chance `v 3` in both. Every role takes a new candidate and ends bad with the chance (1), `lifecycle`.
Roles are independent within a round of each kind, and the law over both kinds is the mixture of the two complete
laws (§5, after (6)). -/
def policyKernel (v : Rates ℝ) (d : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ :=
  productKernel 100 (fun _ k (_ : Fin 1) => coin (v 5) k) (fun t k _ x => lifecycle x v (if k = true then 0 else d t))

/-- **The kernel of (6) with several components,** the same in every round. In a round of kind `k` (`true` = blind)
component `j` has weight `w k j`, and in it a role with parent `x` ends bad with chance `p k j x`, independently of
the other roles. -/
def kindKernel {m : ℕ} (w : Bool → Fin m → ℝ) (p : Bool → Fin m → Bool → ℝ) : ℕ → ℕ → ℕ → ℝ :=
  productKernel 100 (fun _ k j => w k j) (fun _ k j x => p k j x)

/-- **The chance of reaching five bad roles of 100 within 40 rounds, from none,** under the kernels `K`: one minus the
mass left after 40 kernels restricted to counts below 5 (Proposition 5; milestone 4, `proposition5_products`, for
every process whose roles are independent within a round of each kind with these weights and chances). -/
def reach5 (K : ℕ → ℕ → ℕ → ℝ) : ℝ := 1 - massLeft (restrictBelow 5 K) 100 40 0 0

/-- **The mean count of Proposition 2** along rounds: m₀ = b₀ and m_{t+1} = (N − m_t) p₀ t + m_t p₁ t, where `p₀ t`
and `p₁ t` are the chances that a role with a good and with a bad parent ends round t + 1 bad, averaged over the kind
of round (milestone 4, `proposition2_mean_path`). -/
def meanPath (N b₀ : ℝ) (p₀ p₁ : ℕ → ℝ) : ℕ → ℝ
  | 0 => b₀
  | t + 1 => (N - meanPath N b₀ p₀ p₁ t) * p₀ t + meanPath N b₀ p₀ p₁ t * p₁ t

/-- The mean count under `policyKernel v d`, from 25 bad roles of 100. -/
def policyMean (v : Rates ℝ) (d : ℕ → ℝ) : ℕ → ℝ :=
  meanPath 100 25 (fun t => (1 - v 5) * lifecycle false v (d t) + v 5 * lifecycle false v 0)
    (fun t => (1 - v 5) * lifecycle true v (d t) + v 5 * lifecycle true v 0)

/-- Detection in round `t + 1` when "contexts alternate, A first": `dA` in rounds 1, 3, 5, … and `dB` in the others. -/
def altD (dA dB : ℝ) (t : ℕ) : ℝ := if t % 2 = 0 then dA else dB

/-! ### Lemmas of half A: rational twins of the chains (for the proofs only) -/

theorem m7a_lifecycle_cast (x : Bool) (vQ : Rates ℚ) (d : ℚ) :
    lifecycle x (fun i => (vQ i : ℝ)) (d : ℝ) = ((lifecycle x vQ d : ℚ) : ℝ) := by
  cases x <;> simp [lifecycle, candBad]

/-- A kernel on counts restricted to the counts below 5, given by components (weight, p₀, p₁), rational. -/
def m7a_compQ (L : List (ℚ × ℚ × ℚ)) (s s' : ℕ) : ℚ :=
  if s' < 5 then (L.map (fun c => c.1 * m7a_binConvQ (100 - s) c.2.1 s c.2.2 s')).sum else 0

/-- The mass left on counts 0 to 4 with two rational kernels alternating, `KA` first. -/
def m7a_massAltQ (KA KB : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n + 1, s => ∑ s' ∈ Finset.range 5, KA s s' * m7a_massAltQ KB KA n s'

/-- The mass left on 0 to 100 equals the mass left on 0 to 4 (`Scratch_M7_chain.lean`). -/
theorem m7a_massLeft_restrict (K : ℕ → ℕ → ℕ → ℝ) (n t s : ℕ) :
    massLeft (restrictBelow 5 K) 100 n t s = massLeft (restrictBelow 5 K) 4 n t s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    simp only [massLeft]
    rw [show (100 + 1 : ℕ) = 5 + 96 from rfl, Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range 96, restrictBelow 5 K t s (5 + x) * massLeft (restrictBelow 5 K) 100 n (t + 1) (5 + x)
        = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp [restrictBelow]
    rw [hz, add_zero]
    apply Finset.sum_congr rfl
    intro s' _
    rw [ih]

theorem m7a_massLeft_alt (K : ℕ → ℕ → ℕ → ℝ) (KA KB : ℕ → ℕ → ℚ)
    (hA : ∀ t s s', t % 2 = 0 → restrictBelow 5 K t s s' = (KA s s' : ℝ))
    (hB : ∀ t s s', t % 2 = 1 → restrictBelow 5 K t s s' = (KB s s' : ℝ)) (n t s : ℕ) :
    massLeft (restrictBelow 5 K) 4 n t s =
      if t % 2 = 0 then (m7a_massAltQ KA KB n s : ℝ) else (m7a_massAltQ KB KA n s : ℝ) := by
  induction n generalizing t s with
  | zero => split_ifs <;> simp [massLeft, m7a_massAltQ]
  | succ n ih =>
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have h' : (t + 1) % 2 = 1 := by omega
      rw [if_pos h]
      simp only [massLeft, m7a_massAltQ, Rat.cast_sum, Rat.cast_mul]
      apply Finset.sum_congr rfl
      intro s' _
      rw [hA t s s' h, ih, if_neg (by omega)]
    · have h' : (t + 1) % 2 = 0 := by omega
      rw [if_neg (by omega)]
      simp only [massLeft, m7a_massAltQ, Rat.cast_sum, Rat.cast_mul]
      apply Finset.sum_congr rfl
      intro s' _
      rw [hB t s s' h, ih, if_pos h']

theorem m7a_reach_alt (K : ℕ → ℕ → ℕ → ℝ) (KA KB : ℕ → ℕ → ℚ)
    (hA : ∀ t s s', t % 2 = 0 → restrictBelow 5 K t s s' = (KA s s' : ℝ))
    (hB : ∀ t s s', t % 2 = 1 → restrictBelow 5 K t s s' = (KB s s' : ℝ)) :
    reach5 K = ((1 - m7a_massAltQ KA KB 40 0 : ℚ) : ℝ) := by
  unfold reach5
  rw [m7a_massLeft_restrict, m7a_massLeft_alt K KA KB hA hB, if_pos (by norm_num)]
  push_cast
  ring

theorem m7a_reach_const (K : ℕ → ℕ → ℕ → ℝ) (KQ : ℕ → ℕ → ℚ)
    (hK : ∀ t s s', restrictBelow 5 K t s s' = (KQ s s' : ℝ)) :
    reach5 K = ((1 - m7a_massAltQ KQ KQ 40 0 : ℚ) : ℝ) :=
  m7a_reach_alt K KQ KQ (fun t s s' _ => hK t s s') (fun t s s' _ => hK t s s')

/-- The rational twin of `policyKernel` in a round with detection `dQ`. -/
def m7a_policyQ (vQ : Rates ℚ) (dQ : ℚ) : ℕ → ℕ → ℚ :=
  m7a_compQ [(1 - vQ 5, lifecycle false vQ dQ, lifecycle true vQ dQ), (vQ 5, lifecycle false vQ 0, lifecycle true vQ 0)]

theorem m7a_policy_restrict (vQ : Rates ℚ) (d : ℕ → ℝ) (dQ : ℚ) (t : ℕ) (hd : d t = (dQ : ℝ)) (s s' : ℕ) :
    restrictBelow 5 (policyKernel (fun i => (vQ i : ℝ)) d) t s s' = (m7a_policyQ vQ dQ s s' : ℝ) := by
  unfold restrictBelow m7a_policyQ m7a_compQ
  split_ifs with h
  · simp only [policyKernel, productKernel, Fintype.sum_bool, Fin.sum_univ_one, coin, if_true, Bool.false_eq_true,
      if_false, hd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_add, Rat.cast_mul, Rat.cast_zero,
      Rat.cast_sub, Rat.cast_one]
    rw [← Rat.cast_zero (α := ℝ), m7a_lifecycle_cast, m7a_lifecycle_cast, m7a_lifecycle_cast, m7a_lifecycle_cast,
      m7a_binConv_cast, m7a_binConv_cast]
    ring
  · simp

theorem m7a_kind1_restrict (sQ : ℚ) (p : Bool → Bool → ℝ) (pQ : Bool → Bool → ℚ) (hp : ∀ k x, p k x = (pQ k x : ℝ))
    (t s s' : ℕ) :
    restrictBelow 5 (kindKernel (m := 1) (fun k _ => coin (sQ : ℝ) k) (fun k _ x => p k x)) t s s' =
      (m7a_compQ [(1 - sQ, pQ false false, pQ false true), (sQ, pQ true false, pQ true true)] s s' : ℝ) := by
  unfold restrictBelow m7a_compQ
  split_ifs with h
  · simp only [kindKernel, productKernel, Fintype.sum_bool, Fin.sum_univ_one, coin, if_true, Bool.false_eq_true,
      if_false, hp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_add, Rat.cast_mul, Rat.cast_zero,
      Rat.cast_sub, Rat.cast_one, m7a_binConv_cast]
    ring
  · simp

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_ex : Rates ℚ := ![1/50, 1/5, 9/10, 1/50, 1/100, 1/20]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_f0 : Rates ℚ := ![1/50, 1/5, 9/10, 0, 1/100, 1/20]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_fb : Rates ℚ := ![1/50, 1/5, 9/10, 1, 1/100, 0]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_s025 : Rates ℚ := ![1/50, 1/5, 9/10, 1/50, 1/100, 1/40]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_s0 : Rates ℚ := ![1/50, 1/5, 9/10, 1/50, 1/100, 0]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_s1 : Rates ℚ := ![1/50, 1/5, 9/10, 1/50, 1/100, 1]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_mu15 : Rates ℚ := ![3/200, 1/5, 9/10, 1/50, 1/100, 1/20]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_mu1 : Rates ℚ := ![1/100, 1/5, 9/10, 1/50, 1/100, 1/20]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_mu05 : Rates ℚ := ![1/200, 1/5, 9/10, 1/50, 1/100, 1/20]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_nu1 : Rates ℚ := ![1/50, 1/10, 9/10, 1/50, 1/100, 1/20]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_nu4 : Rates ℚ := ![1/50, 2/5, 9/10, 1/50, 1/100, 1/20]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_ss1 : Rates ℚ := ![1/50, 1/5, 9/10, 1/50, 1/100, 1/100]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_ss1mu1 : Rates ℚ := ![1/100, 1/5, 9/10, 1/50, 1/100, 1/100]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_ss20 : Rates ℚ := ![1/50, 1/5, 9/10, 1/50, 1/100, 1/5]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_ss20mu1 : Rates ℚ := ![1/100, 1/5, 9/10, 1/50, 1/100, 1/5]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_ss33 : Rates ℚ := ![1/50, 1/5, 9/10, 1/50, 1/100, 33/100]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_ss33mu1 : Rates ℚ := ![1/100, 1/5, 9/10, 1/50, 1/100, 33/100]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_ss70 : Rates ℚ := ![1/50, 1/5, 9/10, 1/50, 1/100, 7/10]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_ss70mu1 : Rates ℚ := ![1/100, 1/5, 9/10, 1/50, 1/100, 7/10]

/-- A rational twin of rates of the worked example (for the proofs only). -/
def m7a_vQ_s0mu1 : Rates ℚ := ![1/100, 1/5, 9/10, 1/50, 1/100, 0]

theorem m7a_v_ex : exampleRates = fun i => (m7a_vQ_ex i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_ex, Function.update]

theorem m7a_v_f0 : Function.update exampleRates 3 0 = fun i => (m7a_vQ_f0 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_f0, Function.update]

theorem m7a_v_fb : Function.update (Function.update exampleRates 3 1) 5 0 = fun i => (m7a_vQ_fb i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_fb, Function.update]

theorem m7a_v_s025 : Function.update exampleRates 5 (25 / 1000) = fun i => (m7a_vQ_s025 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_s025, Function.update]

theorem m7a_v_s0 : Function.update exampleRates 5 0 = fun i => (m7a_vQ_s0 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_s0, Function.update]

theorem m7a_v_s1 : Function.update exampleRates 5 1 = fun i => (m7a_vQ_s1 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_s1, Function.update]

theorem m7a_v_mu15 : Function.update exampleRates 0 (15 / 1000) = fun i => (m7a_vQ_mu15 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_mu15, Function.update]

theorem m7a_v_mu1 : Function.update exampleRates 0 (1 / 100) = fun i => (m7a_vQ_mu1 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_mu1, Function.update]

theorem m7a_v_mu05 : Function.update exampleRates 0 (5 / 1000) = fun i => (m7a_vQ_mu05 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_mu05, Function.update]

theorem m7a_v_nu1 : Function.update exampleRates 1 (1 / 10) = fun i => (m7a_vQ_nu1 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_nu1, Function.update]

theorem m7a_v_nu4 : Function.update exampleRates 1 (4 / 10) = fun i => (m7a_vQ_nu4 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_nu4, Function.update]

theorem m7a_v_ss1 : Function.update exampleRates 5 (1 / 100) = fun i => (m7a_vQ_ss1 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_ss1, Function.update]

theorem m7a_v_ss1mu1 : Function.update (Function.update exampleRates 5 (1 / 100)) 0 (1 / 100) = fun i => (m7a_vQ_ss1mu1 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_ss1mu1, Function.update]

theorem m7a_v_ss5 : Function.update exampleRates 5 (5 / 100) = fun i => (m7a_vQ_ex i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_ex, Function.update]

theorem m7a_v_ss5mu1 : Function.update (Function.update exampleRates 5 (5 / 100)) 0 (1 / 100) = fun i => (m7a_vQ_mu1 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_mu1, Function.update]

theorem m7a_v_ss20 : Function.update exampleRates 5 (20 / 100) = fun i => (m7a_vQ_ss20 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_ss20, Function.update]

theorem m7a_v_ss20mu1 : Function.update (Function.update exampleRates 5 (20 / 100)) 0 (1 / 100) = fun i => (m7a_vQ_ss20mu1 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_ss20mu1, Function.update]

theorem m7a_v_ss33 : Function.update exampleRates 5 (33 / 100) = fun i => (m7a_vQ_ss33 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_ss33, Function.update]

theorem m7a_v_ss33mu1 : Function.update (Function.update exampleRates 5 (33 / 100)) 0 (1 / 100) = fun i => (m7a_vQ_ss33mu1 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_ss33mu1, Function.update]

theorem m7a_v_ss70 : Function.update exampleRates 5 (70 / 100) = fun i => (m7a_vQ_ss70 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_ss70, Function.update]

theorem m7a_v_ss70mu1 : Function.update (Function.update exampleRates 5 (70 / 100)) 0 (1 / 100) = fun i => (m7a_vQ_ss70mu1 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_ss70mu1, Function.update]

theorem m7a_v_s0mu1 : Function.update (Function.update exampleRates 5 0) 0 (1 / 100) = fun i => (m7a_vQ_s0mu1 i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [exampleRates, m7a_vQ_s0mu1, Function.update]

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P0 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ex (9/10)) (m7a_policyQ m7a_vQ_ex (9/10)) 40 0

theorem m7a_q_P0 : (152239569487 / 10 ^ 12 : ℚ) ≤ m7a_R_P0 ∧ m7a_R_P0 ≤ 152239569488 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P1 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ex (9/10)) (m7a_policyQ m7a_vQ_ex (2/5)) 40 0

theorem m7a_q_P1 : (447253595943 / 10 ^ 12 : ℚ) ≤ m7a_R_P1 ∧ m7a_R_P1 ≤ 447253595944 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P2 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ex (2/5)) (m7a_policyQ m7a_vQ_ex (9/10)) 40 0

theorem m7a_q_P2 : (447107445403 / 10 ^ 12 : ℚ) ≤ m7a_R_P2 ∧ m7a_R_P2 ≤ 447107445404 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P3 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ex (13/20)) (m7a_policyQ m7a_vQ_ex (13/20)) 40 0

theorem m7a_q_P3 : (364387224455 / 10 ^ 12 : ℚ) ≤ m7a_R_P3 ∧ m7a_R_P3 ≤ 364387224456 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P4 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_f0 (0)) (m7a_policyQ m7a_vQ_f0 (0)) 40 0

theorem m7a_q_P4 : (999999999972 / 10 ^ 12 : ℚ) ≤ m7a_R_P4 ∧ m7a_R_P4 ≤ 999999999973 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P5 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_fb (1)) (m7a_policyQ m7a_vQ_fb (1)) 40 0

theorem m7a_q_P5 : (128490942149 / 10 ^ 12 : ℚ) ≤ m7a_R_P5 ∧ m7a_R_P5 ≤ 128490942150 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P6 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ex (19/20)) (m7a_policyQ m7a_vQ_ex (19/20)) 40 0

theorem m7a_q_P6 : (136139307310 / 10 ^ 12 : ℚ) ≤ m7a_R_P6 ∧ m7a_R_P6 ≤ 136139307311 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P7 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ex (99/100)) (m7a_policyQ m7a_vQ_ex (99/100)) 40 0

theorem m7a_q_P7 : (124905518192 / 10 ^ 12 : ℚ) ≤ m7a_R_P7 ∧ m7a_R_P7 ≤ 124905518193 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P8 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ex (1)) (m7a_policyQ m7a_vQ_ex (1)) 40 0

theorem m7a_q_P8 : (122285845894 / 10 ^ 12 : ℚ) ≤ m7a_R_P8 ∧ m7a_R_P8 ≤ 122285845895 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P9 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_s025 (9/10)) (m7a_policyQ m7a_vQ_s025 (9/10)) 40 0

theorem m7a_q_P9 : (74619300636 / 10 ^ 12 : ℚ) ≤ m7a_R_P9 ∧ m7a_R_P9 ≤ 74619300637 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P10 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_s0 (9/10)) (m7a_policyQ m7a_vQ_s0 (9/10)) 40 0

theorem m7a_q_P10 : (286487637 / 10 ^ 12 : ℚ) ≤ m7a_R_P10 ∧ m7a_R_P10 ≤ 286487638 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P11 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_mu15 (9/10)) (m7a_policyQ m7a_vQ_mu15 (9/10)) 40 0

theorem m7a_q_P11 : (62976903030 / 10 ^ 12 : ℚ) ≤ m7a_R_P11 ∧ m7a_R_P11 ≤ 62976903031 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P12 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_mu1 (9/10)) (m7a_policyQ m7a_vQ_mu1 (9/10)) 40 0

theorem m7a_q_P12 : (14930867472 / 10 ^ 12 : ℚ) ≤ m7a_R_P12 ∧ m7a_R_P12 ≤ 14930867473 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P13 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_mu05 (9/10)) (m7a_policyQ m7a_vQ_mu05 (9/10)) 40 0

theorem m7a_q_P13 : (943816506 / 10 ^ 12 : ℚ) ≤ m7a_R_P13 ∧ m7a_R_P13 ≤ 943816507 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P14 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_mu1 (1)) (m7a_policyQ m7a_vQ_mu1 (1)) 40 0

theorem m7a_q_P14 : (11389914519 / 10 ^ 12 : ℚ) ≤ m7a_R_P14 ∧ m7a_R_P14 ≤ 11389914520 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P15 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_s0 (171/200)) (m7a_policyQ m7a_vQ_s0 (171/200)) 40 0

theorem m7a_q_P15 : (1556771647 / 10 ^ 12 : ℚ) ≤ m7a_R_P15 ∧ m7a_R_P15 ≤ 1556771648 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P16 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_s1 (9/10)) (m7a_policyQ m7a_vQ_s1 (9/10)) 40 0

theorem m7a_q_P16 : (999999999981 / 10 ^ 12 : ℚ) ≤ m7a_R_P16 ∧ m7a_R_P16 ≤ 999999999982 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P17 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_nu1 (9/10)) (m7a_policyQ m7a_vQ_nu1 (9/10)) 40 0

theorem m7a_q_P17 : (160873804564 / 10 ^ 12 : ℚ) ≤ m7a_R_P17 ∧ m7a_R_P17 ≤ 160873804565 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P18 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_nu4 (9/10)) (m7a_policyQ m7a_vQ_nu4 (9/10)) 40 0

theorem m7a_q_P18 : (136278077153 / 10 ^ 12 : ℚ) ≤ m7a_R_P18 ∧ m7a_R_P18 ≤ 136278077154 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P19 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ex (3/5)) (m7a_policyQ m7a_vQ_ex (3/5)) 40 0

theorem m7a_q_P19 : (471787688686 / 10 ^ 12 : ℚ) ≤ m7a_R_P19 ∧ m7a_R_P19 ≤ 471787688687 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P20 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ss1 (9/10)) (m7a_policyQ m7a_vQ_ss1 (9/10)) 40 0

theorem m7a_q_P20 : (29521654375 / 10 ^ 12 : ℚ) ≤ m7a_R_P20 ∧ m7a_R_P20 ≤ 29521654376 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P21 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ss1mu1 (9/10)) (m7a_policyQ m7a_vQ_ss1mu1 (9/10)) 40 0

theorem m7a_q_P21 : (2425419346 / 10 ^ 12 : ℚ) ≤ m7a_R_P21 ∧ m7a_R_P21 ≤ 2425419347 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P22 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ss20 (9/10)) (m7a_policyQ m7a_vQ_ss20 (9/10)) 40 0

theorem m7a_q_P22 : (603135811558 / 10 ^ 12 : ℚ) ≤ m7a_R_P22 ∧ m7a_R_P22 ≤ 603135811559 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P23 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ss20mu1 (9/10)) (m7a_policyQ m7a_vQ_ss20mu1 (9/10)) 40 0

theorem m7a_q_P23 : (109161322946 / 10 ^ 12 : ℚ) ≤ m7a_R_P23 ∧ m7a_R_P23 ≤ 109161322947 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P24 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ss33 (9/10)) (m7a_policyQ m7a_vQ_ss33 (9/10)) 40 0

theorem m7a_q_P24 : (858035431523 / 10 ^ 12 : ℚ) ≤ m7a_R_P24 ∧ m7a_R_P24 ≤ 858035431524 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P25 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ss33mu1 (9/10)) (m7a_policyQ m7a_vQ_ss33mu1 (9/10)) 40 0

theorem m7a_q_P25 : (258339336255 / 10 ^ 12 : ℚ) ≤ m7a_R_P25 ∧ m7a_R_P25 ≤ 258339336256 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P26 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ss70 (9/10)) (m7a_policyQ m7a_vQ_ss70 (9/10)) 40 0

theorem m7a_q_P26 : (999611871466 / 10 ^ 12 : ℚ) ≤ m7a_R_P26 ∧ m7a_R_P26 ≤ 999611871467 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P27 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ss70mu1 (9/10)) (m7a_policyQ m7a_vQ_ss70mu1 (9/10)) 40 0

theorem m7a_q_P27 : (838912857758 / 10 ^ 12 : ℚ) ≤ m7a_R_P27 ∧ m7a_R_P27 ≤ 838912857759 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P28 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_ss33 (1)) (m7a_policyQ m7a_vQ_ss33 (1)) 40 0

theorem m7a_q_P28 : (817243425378 / 10 ^ 12 : ℚ) ≤ m7a_R_P28 ∧ m7a_R_P28 ≤ 817243425379 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P29 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_s0mu1 (171/200)) (m7a_policyQ m7a_vQ_s0mu1 (171/200)) 40 0

theorem m7a_q_P29 : (75847327 / 10 ^ 12 : ℚ) ≤ m7a_R_P29 ∧ m7a_R_P29 ≤ 75847328 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P30 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_s0 (1)) (m7a_policyQ m7a_vQ_s0 (1)) 40 0

theorem m7a_q_P30 : (29498 / 10 ^ 12 : ℚ) ≤ m7a_R_P30 ∧ m7a_R_P30 ≤ 29499 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P31 : ℚ := 1 - m7a_massAltQ (m7a_policyQ m7a_vQ_s0mu1 (9/10)) (m7a_policyQ m7a_vQ_s0mu1 (9/10)) 40 0

theorem m7a_q_P31 : (14817230 / 10 ^ 12 : ℚ) ≤ m7a_R_P31 ∧ m7a_R_P31 ≤ 14817231 / 10 ^ 12 := by
  decide +kernel

theorem m7a_b_ex9 : (152239569487 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel exampleRates (fun _ => 9 / 10)) ∧ reach5 (policyKernel exampleRates (fun _ => 9 / 10)) ≤ 152239569488 / 10 ^ 12 := by
  have e : reach5 (policyKernel exampleRates (fun _ => 9 / 10)) = (m7a_R_P0 : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P0
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_alt94 : (447253595943 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel exampleRates (altD (9 / 10) (4 / 10))) ∧ reach5 (policyKernel exampleRates (altD (9 / 10) (4 / 10))) ≤ 447253595944 / 10 ^ 12 := by
  have e : reach5 (policyKernel exampleRates (altD (9 / 10) (4 / 10))) = (m7a_R_P1 : ℝ) := by
    rw [m7a_v_ex]
    refine m7a_reach_alt _ _ _ (fun t s s' h => m7a_policy_restrict _ _ _ t ?_ s s')
      (fun t s s' h => m7a_policy_restrict _ _ _ t ?_ s s')
    · norm_num [altD, h]
    · norm_num [altD, h]
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P1
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_alt49 : (447107445403 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel exampleRates (altD (4 / 10) (9 / 10))) ∧ reach5 (policyKernel exampleRates (altD (4 / 10) (9 / 10))) ≤ 447107445404 / 10 ^ 12 := by
  have e : reach5 (policyKernel exampleRates (altD (4 / 10) (9 / 10))) = (m7a_R_P2 : ℝ) := by
    rw [m7a_v_ex]
    refine m7a_reach_alt _ _ _ (fun t s s' h => m7a_policy_restrict _ _ _ t ?_ s s')
      (fun t s s' h => m7a_policy_restrict _ _ _ t ?_ s s')
    · norm_num [altD, h]
    · norm_num [altD, h]
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P2
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ex1320 : (364387224455 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel exampleRates (fun _ => 13 / 20)) ∧ reach5 (policyKernel exampleRates (fun _ => 13 / 20)) ≤ 364387224456 / 10 ^ 12 := by
  have e : reach5 (policyKernel exampleRates (fun _ => 13 / 20)) = (m7a_R_P3 : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P3
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_f0 : (999999999972 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 3 0) (fun _ => 0)) ∧ reach5 (policyKernel (Function.update exampleRates 3 0) (fun _ => 0)) ≤ 999999999973 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 3 0) (fun _ => 0)) = (m7a_R_P4 : ℝ) := by
    rw [m7a_v_f0]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P4
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_fb : (128490942149 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1)) ∧ reach5 (policyKernel (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1)) ≤ 128490942150 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1)) = (m7a_R_P5 : ℝ) := by
    rw [m7a_v_fb]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P5
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ex95 : (136139307310 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel exampleRates (fun _ => 95 / 100)) ∧ reach5 (policyKernel exampleRates (fun _ => 95 / 100)) ≤ 136139307311 / 10 ^ 12 := by
  have e : reach5 (policyKernel exampleRates (fun _ => 95 / 100)) = (m7a_R_P6 : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P6
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ex99 : (124905518192 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel exampleRates (fun _ => 99 / 100)) ∧ reach5 (policyKernel exampleRates (fun _ => 99 / 100)) ≤ 124905518193 / 10 ^ 12 := by
  have e : reach5 (policyKernel exampleRates (fun _ => 99 / 100)) = (m7a_R_P7 : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P7
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ex1 : (122285845894 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel exampleRates (fun _ => 1)) ∧ reach5 (policyKernel exampleRates (fun _ => 1)) ≤ 122285845895 / 10 ^ 12 := by
  have e : reach5 (policyKernel exampleRates (fun _ => 1)) = (m7a_R_P8 : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P8
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_s025 : (74619300636 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 5 (25 / 1000)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update exampleRates 5 (25 / 1000)) (fun _ => 9 / 10)) ≤ 74619300637 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 5 (25 / 1000)) (fun _ => 9 / 10)) = (m7a_R_P9 : ℝ) := by
    rw [m7a_v_s025]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P9
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_s0 : (286487637 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10)) ≤ 286487638 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10)) = (m7a_R_P10 : ℝ) := by
    rw [m7a_v_s0]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P10
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_mu15 : (62976903030 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 0 (15 / 1000)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update exampleRates 0 (15 / 1000)) (fun _ => 9 / 10)) ≤ 62976903031 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 0 (15 / 1000)) (fun _ => 9 / 10)) = (m7a_R_P11 : ℝ) := by
    rw [m7a_v_mu15]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P11
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_mu1 : (14930867472 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 0 (1 / 100)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update exampleRates 0 (1 / 100)) (fun _ => 9 / 10)) ≤ 14930867473 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 0 (1 / 100)) (fun _ => 9 / 10)) = (m7a_R_P12 : ℝ) := by
    rw [m7a_v_mu1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P12
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_mu05 : (943816506 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 0 (5 / 1000)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update exampleRates 0 (5 / 1000)) (fun _ => 9 / 10)) ≤ 943816507 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 0 (5 / 1000)) (fun _ => 9 / 10)) = (m7a_R_P13 : ℝ) := by
    rw [m7a_v_mu05]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P13
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_mu1d1 : (11389914519 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 0 (1 / 100)) (fun _ => 1)) ∧ reach5 (policyKernel (Function.update exampleRates 0 (1 / 100)) (fun _ => 1)) ≤ 11389914520 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 0 (1 / 100)) (fun _ => 1)) = (m7a_R_P14 : ℝ) := by
    rw [m7a_v_mu1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P14
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_s0avg : (1556771647 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10 * (1 - 1 / 20))) ∧ reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10 * (1 - 1 / 20))) ≤ 1556771648 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10 * (1 - 1 / 20))) = (m7a_R_P15 : ℝ) := by
    rw [m7a_v_s0]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P15
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_s1 : (999999999981 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 5 1) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update exampleRates 5 1) (fun _ => 9 / 10)) ≤ 999999999982 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 5 1) (fun _ => 9 / 10)) = (m7a_R_P16 : ℝ) := by
    rw [m7a_v_s1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P16
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_nu1 : (160873804564 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 1 (1 / 10)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update exampleRates 1 (1 / 10)) (fun _ => 9 / 10)) ≤ 160873804565 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 1 (1 / 10)) (fun _ => 9 / 10)) = (m7a_R_P17 : ℝ) := by
    rw [m7a_v_nu1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P17
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_nu4 : (136278077153 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 1 (4 / 10)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update exampleRates 1 (4 / 10)) (fun _ => 9 / 10)) ≤ 136278077154 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 1 (4 / 10)) (fun _ => 9 / 10)) = (m7a_R_P18 : ℝ) := by
    rw [m7a_v_nu4]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P18
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ex6 : (471787688686 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel exampleRates (fun _ => 6 / 10)) ∧ reach5 (policyKernel exampleRates (fun _ => 6 / 10)) ≤ 471787688687 / 10 ^ 12 := by
  have e : reach5 (policyKernel exampleRates (fun _ => 6 / 10)) = (m7a_R_P19 : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P19
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ss1 : (29521654375 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 5 (1 / 100)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update exampleRates 5 (1 / 100)) (fun _ => 9 / 10)) ≤ 29521654376 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 5 (1 / 100)) (fun _ => 9 / 10)) = (m7a_R_P20 : ℝ) := by
    rw [m7a_v_ss1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P20
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ss1mu1 : (2425419346 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update (Function.update exampleRates 5 (1 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update (Function.update exampleRates 5 (1 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) ≤ 2425419347 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update (Function.update exampleRates 5 (1 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) = (m7a_R_P21 : ℝ) := by
    rw [m7a_v_ss1mu1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P21
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ss5 : (152239569487 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 5 (5 / 100)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update exampleRates 5 (5 / 100)) (fun _ => 9 / 10)) ≤ 152239569488 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 5 (5 / 100)) (fun _ => 9 / 10)) = (m7a_R_P0 : ℝ) := by
    rw [m7a_v_ss5]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P0
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ss5mu1 : (14930867472 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update (Function.update exampleRates 5 (5 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update (Function.update exampleRates 5 (5 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) ≤ 14930867473 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update (Function.update exampleRates 5 (5 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) = (m7a_R_P12 : ℝ) := by
    rw [m7a_v_ss5mu1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P12
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ss20 : (603135811558 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 5 (20 / 100)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update exampleRates 5 (20 / 100)) (fun _ => 9 / 10)) ≤ 603135811559 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 5 (20 / 100)) (fun _ => 9 / 10)) = (m7a_R_P22 : ℝ) := by
    rw [m7a_v_ss20]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P22
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ss20mu1 : (109161322946 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update (Function.update exampleRates 5 (20 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update (Function.update exampleRates 5 (20 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) ≤ 109161322947 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update (Function.update exampleRates 5 (20 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) = (m7a_R_P23 : ℝ) := by
    rw [m7a_v_ss20mu1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P23
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ss33 : (858035431523 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 5 (33 / 100)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update exampleRates 5 (33 / 100)) (fun _ => 9 / 10)) ≤ 858035431524 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 5 (33 / 100)) (fun _ => 9 / 10)) = (m7a_R_P24 : ℝ) := by
    rw [m7a_v_ss33]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P24
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ss33mu1 : (258339336255 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update (Function.update exampleRates 5 (33 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update (Function.update exampleRates 5 (33 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) ≤ 258339336256 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update (Function.update exampleRates 5 (33 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) = (m7a_R_P25 : ℝ) := by
    rw [m7a_v_ss33mu1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P25
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ss70 : (999611871466 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 5 (70 / 100)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update exampleRates 5 (70 / 100)) (fun _ => 9 / 10)) ≤ 999611871467 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 5 (70 / 100)) (fun _ => 9 / 10)) = (m7a_R_P26 : ℝ) := by
    rw [m7a_v_ss70]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P26
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ss70mu1 : (838912857758 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update (Function.update exampleRates 5 (70 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update (Function.update exampleRates 5 (70 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) ≤ 838912857759 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update (Function.update exampleRates 5 (70 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) = (m7a_R_P27 : ℝ) := by
    rw [m7a_v_ss70mu1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P27
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_ss33d1 : (817243425378 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 5 (33 / 100)) (fun _ => 1)) ∧ reach5 (policyKernel (Function.update exampleRates 5 (33 / 100)) (fun _ => 1)) ≤ 817243425379 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 5 (33 / 100)) (fun _ => 1)) = (m7a_R_P28 : ℝ) := by
    rw [m7a_v_ss33]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P28
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_s0mu1avg : (75847327 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update (Function.update exampleRates 5 0) 0 (1 / 100)) (fun _ => 9 / 10 * (1 - 1 / 20))) ∧ reach5 (policyKernel (Function.update (Function.update exampleRates 5 0) 0 (1 / 100)) (fun _ => 9 / 10 * (1 - 1 / 20))) ≤ 75847328 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update (Function.update exampleRates 5 0) 0 (1 / 100)) (fun _ => 9 / 10 * (1 - 1 / 20))) = (m7a_R_P29 : ℝ) := by
    rw [m7a_v_s0mu1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P29
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_s0d1 : (29498 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 1)) ∧ reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 1)) ≤ 29499 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 1)) = (m7a_R_P30 : ℝ) := by
    rw [m7a_v_s0]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P30
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_s0mu1 : (14817230 / 10 ^ 12 : ℝ) ≤ reach5 (policyKernel (Function.update (Function.update exampleRates 5 0) 0 (1 / 100)) (fun _ => 9 / 10)) ∧ reach5 (policyKernel (Function.update (Function.update exampleRates 5 0) 0 (1 / 100)) (fun _ => 9 / 10)) ≤ 14817231 / 10 ^ 12 := by
  have e : reach5 (policyKernel (Function.update (Function.update exampleRates 5 0) 0 (1 / 100)) (fun _ => 9 / 10)) = (m7a_R_P31 : ℝ) := by
    rw [m7a_v_s0mu1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_policy_restrict _ _ _ t (by norm_num) s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P31
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

/-- The chances of the kernel of `blind_gate_at_f`, rational. -/
def m7a_blindfP (k x : Bool) : ℚ := lifecycle x m7a_vQ_ex (if k = true then 2 / 100 else 9 / 10)

/-- The rational twin of the kernel of `blind_gate_at_f`. -/
def m7a_blindfQ : ℕ → ℕ → ℚ :=
  m7a_compQ [(1 - 5 / 100, m7a_blindfP false false, m7a_blindfP false true),
    (5 / 100, m7a_blindfP true false, m7a_blindfP true true)]

/-- The chances of the kernel of `wipe_risk`, rational. -/
def m7a_wipeP (k x : Bool) : ℚ := if k = true then lifecycle x m7a_vQ_ex 0 else 0

/-- The rational twin of the kernel of `wipe_risk`. -/
def m7a_wipeQ : ℕ → ℕ → ℚ :=
  m7a_compQ [(1 - 5 / 100, m7a_wipeP false false, m7a_wipeP false true),
    (5 / 100, m7a_wipeP true false, m7a_wipeP true true)]

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_blindf : ℚ := 1 - m7a_massAltQ m7a_blindfQ m7a_blindfQ 40 0

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_wipe : ℚ := 1 - m7a_massAltQ m7a_wipeQ m7a_wipeQ 40 0

theorem m7a_q_blindf : (143302542811 / 10 ^ 12 : ℚ) ≤ m7a_R_blindf ∧ m7a_R_blindf ≤ 143302542812 / 10 ^ 12 := by
  decide +kernel

theorem m7a_q_wipe : (117334295100 / 10 ^ 12 : ℚ) ≤ m7a_R_wipe ∧ m7a_R_wipe ≤ 117334295101 / 10 ^ 12 := by
  decide +kernel

theorem m7a_b_blindf : (143302542811 / 10 ^ 12 : ℝ) ≤ reach5 (kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
        (fun k _ x => lifecycle x exampleRates (if k = true then exampleRates 3 else 9 / 10))) ∧
    reach5 (kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
        (fun k _ x => lifecycle x exampleRates (if k = true then exampleRates 3 else 9 / 10))) ≤ 143302542812 / 10 ^ 12 := by
  have e : reach5 (kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
      (fun k _ x => lifecycle x exampleRates (if k = true then exampleRates 3 else 9 / 10))) = (m7a_R_blindf : ℝ) := by
    have e5 : exampleRates 5 = ((5 / 100 : ℚ) : ℝ) := by norm_num [exampleRates]
    rw [e5]
    refine m7a_reach_const _ _ (fun t s s' => m7a_kind1_restrict (5 / 100) _ m7a_blindfP ?_ t s s')
    intro k x
    cases k <;> cases x <;> norm_num [m7a_blindfP, lifecycle, candBad, exampleRates, m7a_vQ_ex]
  have := m7a_cast_bracket e m7a_q_blindf
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_b_wipe : (117334295100 / 10 ^ 12 : ℝ) ≤ reach5 (kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
        (fun k _ x => if k = true then lifecycle x exampleRates 0 else 0)) ∧
    reach5 (kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
        (fun k _ x => if k = true then lifecycle x exampleRates 0 else 0)) ≤ 117334295101 / 10 ^ 12 := by
  have e : reach5 (kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
      (fun k _ x => if k = true then lifecycle x exampleRates 0 else 0)) = (m7a_R_wipe : ℝ) := by
    have e5 : exampleRates 5 = ((5 / 100 : ℚ) : ℝ) := by norm_num [exampleRates]
    rw [e5]
    refine m7a_reach_const _ _ (fun t s s' => m7a_kind1_restrict (5 / 100) _ m7a_wipeP ?_ t s s')
    intro k x
    cases k <;> cases x <;> norm_num [m7a_wipeP, lifecycle, candBad, exampleRates, m7a_vQ_ex]
  have := m7a_cast_bracket e m7a_q_wipe
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-! ### Lemmas of half A: the means of Proposition 2, rational -/

/-- One step of the mean count of Proposition 2, rational. -/
def m7a_stepQ (a b m : ℚ) : ℚ := (100 - m) * a + m * b

/-- The mean count from 25, with chances `a0`, `b0` in rounds 1, 3, … and `a1`, `b1` in rounds 2, 4, …, rational. -/
def m7a_meanQ (a0 b0 a1 b1 : ℚ) : ℕ → ℚ
  | 0 => 25
  | t + 1 => if t % 2 = 0 then m7a_stepQ a0 b0 (m7a_meanQ a0 b0 a1 b1 t) else m7a_stepQ a1 b1 (m7a_meanQ a0 b0 a1 b1 t)

/-- The chance, averaged over the kind of round, that a role with a good parent ends bad, rational. -/
def m7a_p0Q (vQ : Rates ℚ) (d : ℚ) : ℚ := (1 - vQ 5) * lifecycle false vQ d + vQ 5 * lifecycle false vQ 0

/-- The same for a role with a bad parent. -/
def m7a_p1Q (vQ : Rates ℚ) (d : ℚ) : ℚ := (1 - vQ 5) * lifecycle true vQ d + vQ 5 * lifecycle true vQ 0

theorem m7a_policyMean_cast (vQ : Rates ℚ) (d : ℕ → ℝ) (dA dB : ℚ) (hA : ∀ t, t % 2 = 0 → d t = (dA : ℝ))
    (hB : ∀ t, t % 2 = 1 → d t = (dB : ℝ)) (t : ℕ) :
    policyMean (fun i => (vQ i : ℝ)) d t =
      (m7a_meanQ (m7a_p0Q vQ dA) (m7a_p1Q vQ dA) (m7a_p0Q vQ dB) (m7a_p1Q vQ dB) t : ℝ) := by
  induction t with
  | zero => simp [policyMean, meanPath, m7a_meanQ]
  | succ t ih =>
    have e : policyMean (fun i => (vQ i : ℝ)) d (t + 1) =
        (100 - policyMean (fun i => (vQ i : ℝ)) d t) *
          ((1 - (vQ 5 : ℝ)) * lifecycle false (fun i => (vQ i : ℝ)) (d t) +
            (vQ 5 : ℝ) * lifecycle false (fun i => (vQ i : ℝ)) ((0 : ℚ) : ℝ)) +
        policyMean (fun i => (vQ i : ℝ)) d t *
          ((1 - (vQ 5 : ℝ)) * lifecycle true (fun i => (vQ i : ℝ)) (d t) +
            (vQ 5 : ℝ) * lifecycle true (fun i => (vQ i : ℝ)) ((0 : ℚ) : ℝ)) := by
      rw [Rat.cast_zero]
      rfl
    rw [e, ih]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [hA t h]
      simp only [m7a_meanQ, if_pos h, m7a_stepQ, m7a_p0Q, m7a_p1Q, m7a_lifecycle_cast]
      push_cast
      ring
    · rw [hB t h]
      simp only [m7a_meanQ, if_neg (show ¬ t % 2 = 0 by omega), m7a_stepQ, m7a_p0Q, m7a_p1Q, m7a_lifecycle_cast]
      push_cast
      ring

theorem m7a_m_ex9 : (371086806143 / 10 ^ 12 : ℝ) ≤ policyMean exampleRates (fun _ => 9 / 10) 40 ∧
    policyMean exampleRates (fun _ => 9 / 10) 40 ≤ 371086806144 / 10 ^ 12 := by
  have e : policyMean exampleRates (fun _ => 9 / 10) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (371086806143 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) 40 ≤ 371086806144 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_s_ex9 : (18189657723088 / 10 ^ 12 : ℝ) ≤ ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (fun _ => 9 / 10) t ∧
    ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (fun _ => 9 / 10) t ≤ 18189657723089 / 10 ^ 12 := by
  have e : ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (fun _ => 9 / 10) t =
      ((∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) t : ℚ) : ℝ) := by
    rw [m7a_v_ex, Rat.cast_sum]
    exact Finset.sum_congr rfl (fun t _ => m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h])
      (fun t h => by norm_num [altD, h]) t)
  have h : (18189657723088 / 10 ^ 12 : ℚ) ≤ ∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) t ∧
      ∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) t ≤ 18189657723089 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_alt94 : (1514207156342 / 10 ^ 12 : ℝ) ≤ policyMean exampleRates (altD (9 / 10) (4 / 10)) 40 ∧
    policyMean exampleRates (altD (9 / 10) (4 / 10)) 40 ≤ 1514207156343 / 10 ^ 12 := by
  have e : policyMean exampleRates (altD (9 / 10) (4 / 10)) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) (m7a_p0Q m7a_vQ_ex (2/5)) (m7a_p1Q m7a_vQ_ex (2/5)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (1514207156342 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) (m7a_p0Q m7a_vQ_ex (2/5)) (m7a_p1Q m7a_vQ_ex (2/5)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) (m7a_p0Q m7a_vQ_ex (2/5)) (m7a_p1Q m7a_vQ_ex (2/5)) 40 ≤ 1514207156343 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_s_alt94 : (44874095408126 / 10 ^ 12 : ℝ) ≤ ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (altD (9 / 10) (4 / 10)) t ∧
    ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (altD (9 / 10) (4 / 10)) t ≤ 44874095408127 / 10 ^ 12 := by
  have e : ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (altD (9 / 10) (4 / 10)) t =
      ((∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) (m7a_p0Q m7a_vQ_ex (2/5)) (m7a_p1Q m7a_vQ_ex (2/5)) t : ℚ) : ℝ) := by
    rw [m7a_v_ex, Rat.cast_sum]
    exact Finset.sum_congr rfl (fun t _ => m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h])
      (fun t h => by norm_num [altD, h]) t)
  have h : (44874095408126 / 10 ^ 12 : ℚ) ≤ ∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) (m7a_p0Q m7a_vQ_ex (2/5)) (m7a_p1Q m7a_vQ_ex (2/5)) t ∧
      ∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) (m7a_p0Q m7a_vQ_ex (2/5)) (m7a_p1Q m7a_vQ_ex (2/5)) t ≤ 44874095408127 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_alt49 : (507818860591 / 10 ^ 12 : ℝ) ≤ policyMean exampleRates (altD (4 / 10) (9 / 10)) 40 ∧
    policyMean exampleRates (altD (4 / 10) (9 / 10)) 40 ≤ 507818860592 / 10 ^ 12 := by
  have e : policyMean exampleRates (altD (4 / 10) (9 / 10)) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_ex (2/5)) (m7a_p1Q m7a_vQ_ex (2/5)) (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (507818860591 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_ex (2/5)) (m7a_p1Q m7a_vQ_ex (2/5)) (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_ex (2/5)) (m7a_p1Q m7a_vQ_ex (2/5)) (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) 40 ≤ 507818860592 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_s_alt49 : (54602648746949 / 10 ^ 12 : ℝ) ≤ ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (altD (4 / 10) (9 / 10)) t ∧
    ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (altD (4 / 10) (9 / 10)) t ≤ 54602648746950 / 10 ^ 12 := by
  have e : ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (altD (4 / 10) (9 / 10)) t =
      ((∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_ex (2/5)) (m7a_p1Q m7a_vQ_ex (2/5)) (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) t : ℚ) : ℝ) := by
    rw [m7a_v_ex, Rat.cast_sum]
    exact Finset.sum_congr rfl (fun t _ => m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h])
      (fun t h => by norm_num [altD, h]) t)
  have h : (54602648746949 / 10 ^ 12 : ℚ) ≤ ∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_ex (2/5)) (m7a_p1Q m7a_vQ_ex (2/5)) (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) t ∧
      ∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_ex (2/5)) (m7a_p1Q m7a_vQ_ex (2/5)) (m7a_p0Q m7a_vQ_ex (9/10)) (m7a_p1Q m7a_vQ_ex (9/10)) t ≤ 54602648746950 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_ex1320 : (1143417512028 / 10 ^ 12 : ℝ) ≤ policyMean exampleRates (fun _ => 13 / 20) 40 ∧
    policyMean exampleRates (fun _ => 13 / 20) 40 ≤ 1143417512029 / 10 ^ 12 := by
  have e : policyMean exampleRates (fun _ => 13 / 20) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_ex (13/20)) (m7a_p1Q m7a_vQ_ex (13/20)) (m7a_p0Q m7a_vQ_ex (13/20)) (m7a_p1Q m7a_vQ_ex (13/20)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (1143417512028 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_ex (13/20)) (m7a_p1Q m7a_vQ_ex (13/20)) (m7a_p0Q m7a_vQ_ex (13/20)) (m7a_p1Q m7a_vQ_ex (13/20)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_ex (13/20)) (m7a_p1Q m7a_vQ_ex (13/20)) (m7a_p0Q m7a_vQ_ex (13/20)) (m7a_p1Q m7a_vQ_ex (13/20)) 40 ≤ 1143417512029 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_s_ex1320 : (56108155127116 / 10 ^ 12 : ℝ) ≤ ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (fun _ => 13 / 20) t ∧
    ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (fun _ => 13 / 20) t ≤ 56108155127117 / 10 ^ 12 := by
  have e : ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (fun _ => 13 / 20) t =
      ((∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_ex (13/20)) (m7a_p1Q m7a_vQ_ex (13/20)) (m7a_p0Q m7a_vQ_ex (13/20)) (m7a_p1Q m7a_vQ_ex (13/20)) t : ℚ) : ℝ) := by
    rw [m7a_v_ex, Rat.cast_sum]
    exact Finset.sum_congr rfl (fun t _ => m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h])
      (fun t h => by norm_num [altD, h]) t)
  have h : (56108155127116 / 10 ^ 12 : ℚ) ≤ ∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_ex (13/20)) (m7a_p1Q m7a_vQ_ex (13/20)) (m7a_p0Q m7a_vQ_ex (13/20)) (m7a_p1Q m7a_vQ_ex (13/20)) t ∧
      ∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_ex (13/20)) (m7a_p1Q m7a_vQ_ex (13/20)) (m7a_p0Q m7a_vQ_ex (13/20)) (m7a_p1Q m7a_vQ_ex (13/20)) t ≤ 56108155127117 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_f0 : (9091677211612 / 10 ^ 12 : ℝ) ≤ policyMean (Function.update exampleRates 3 0) (fun _ => 0) 40 ∧
    policyMean (Function.update exampleRates 3 0) (fun _ => 0) 40 ≤ 9091677211613 / 10 ^ 12 := by
  have e : policyMean (Function.update exampleRates 3 0) (fun _ => 0) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_f0 (0)) (m7a_p1Q m7a_vQ_f0 (0)) (m7a_p0Q m7a_vQ_f0 (0)) (m7a_p1Q m7a_vQ_f0 (0)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_f0]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (9091677211612 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_f0 (0)) (m7a_p1Q m7a_vQ_f0 (0)) (m7a_p0Q m7a_vQ_f0 (0)) (m7a_p1Q m7a_vQ_f0 (0)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_f0 (0)) (m7a_p1Q m7a_vQ_f0 (0)) (m7a_p0Q m7a_vQ_f0 (0)) (m7a_p1Q m7a_vQ_f0 (0)) 40 ≤ 9091677211613 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_s_f0 : (420038598977008 / 10 ^ 12 : ℝ) ≤ ∑ t ∈ Finset.Icc 1 40, policyMean (Function.update exampleRates 3 0) (fun _ => 0) t ∧
    ∑ t ∈ Finset.Icc 1 40, policyMean (Function.update exampleRates 3 0) (fun _ => 0) t ≤ 420038598977009 / 10 ^ 12 := by
  have e : ∑ t ∈ Finset.Icc 1 40, policyMean (Function.update exampleRates 3 0) (fun _ => 0) t =
      ((∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_f0 (0)) (m7a_p1Q m7a_vQ_f0 (0)) (m7a_p0Q m7a_vQ_f0 (0)) (m7a_p1Q m7a_vQ_f0 (0)) t : ℚ) : ℝ) := by
    rw [m7a_v_f0, Rat.cast_sum]
    exact Finset.sum_congr rfl (fun t _ => m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h])
      (fun t h => by norm_num [altD, h]) t)
  have h : (420038598977008 / 10 ^ 12 : ℚ) ≤ ∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_f0 (0)) (m7a_p1Q m7a_vQ_f0 (0)) (m7a_p0Q m7a_vQ_f0 (0)) (m7a_p1Q m7a_vQ_f0 (0)) t ∧
      ∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_f0 (0)) (m7a_p1Q m7a_vQ_f0 (0)) (m7a_p0Q m7a_vQ_f0 (0)) (m7a_p1Q m7a_vQ_f0 (0)) t ≤ 420038598977009 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_fb : (1000000000000 / 10 ^ 12 : ℝ) ≤ policyMean (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1) 40 ∧
    policyMean (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1) 40 ≤ 1000000000001 / 10 ^ 12 := by
  have e : policyMean (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_fb (1)) (m7a_p1Q m7a_vQ_fb (1)) (m7a_p0Q m7a_vQ_fb (1)) (m7a_p1Q m7a_vQ_fb (1)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_fb]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (1000000000000 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_fb (1)) (m7a_p1Q m7a_vQ_fb (1)) (m7a_p0Q m7a_vQ_fb (1)) (m7a_p1Q m7a_vQ_fb (1)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_fb (1)) (m7a_p1Q m7a_vQ_fb (1)) (m7a_p0Q m7a_vQ_fb (1)) (m7a_p1Q m7a_vQ_fb (1)) 40 ≤ 1000000000001 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_s_fb : (40000000000000 / 10 ^ 12 : ℝ) ≤ ∑ t ∈ Finset.Icc 1 40, policyMean (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1) t ∧
    ∑ t ∈ Finset.Icc 1 40, policyMean (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1) t ≤ 40000000000001 / 10 ^ 12 := by
  have e : ∑ t ∈ Finset.Icc 1 40, policyMean (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1) t =
      ((∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_fb (1)) (m7a_p1Q m7a_vQ_fb (1)) (m7a_p0Q m7a_vQ_fb (1)) (m7a_p1Q m7a_vQ_fb (1)) t : ℚ) : ℝ) := by
    rw [m7a_v_fb, Rat.cast_sum]
    exact Finset.sum_congr rfl (fun t _ => m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h])
      (fun t h => by norm_num [altD, h]) t)
  have h : (40000000000000 / 10 ^ 12 : ℚ) ≤ ∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_fb (1)) (m7a_p1Q m7a_vQ_fb (1)) (m7a_p0Q m7a_vQ_fb (1)) (m7a_p1Q m7a_vQ_fb (1)) t ∧
      ∑ t ∈ Finset.Icc 1 40, m7a_meanQ (m7a_p0Q m7a_vQ_fb (1)) (m7a_p1Q m7a_vQ_fb (1)) (m7a_p0Q m7a_vQ_fb (1)) (m7a_p1Q m7a_vQ_fb (1)) t ≤ 40000000000001 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_ex95 : (253689345320 / 10 ^ 12 : ℝ) ≤ policyMean exampleRates (fun _ => 95 / 100) 40 ∧
    policyMean exampleRates (fun _ => 95 / 100) 40 ≤ 253689345321 / 10 ^ 12 := by
  have e : policyMean exampleRates (fun _ => 95 / 100) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_ex (19/20)) (m7a_p1Q m7a_vQ_ex (19/20)) (m7a_p0Q m7a_vQ_ex (19/20)) (m7a_p1Q m7a_vQ_ex (19/20)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (253689345320 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_ex (19/20)) (m7a_p1Q m7a_vQ_ex (19/20)) (m7a_p0Q m7a_vQ_ex (19/20)) (m7a_p1Q m7a_vQ_ex (19/20)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_ex (19/20)) (m7a_p1Q m7a_vQ_ex (19/20)) (m7a_p0Q m7a_vQ_ex (19/20)) (m7a_p1Q m7a_vQ_ex (19/20)) 40 ≤ 253689345321 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_ex99 : (166323246127 / 10 ^ 12 : ℝ) ≤ policyMean exampleRates (fun _ => 99 / 100) 40 ∧
    policyMean exampleRates (fun _ => 99 / 100) 40 ≤ 166323246128 / 10 ^ 12 := by
  have e : policyMean exampleRates (fun _ => 99 / 100) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_ex (99/100)) (m7a_p1Q m7a_vQ_ex (99/100)) (m7a_p0Q m7a_vQ_ex (99/100)) (m7a_p1Q m7a_vQ_ex (99/100)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (166323246127 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_ex (99/100)) (m7a_p1Q m7a_vQ_ex (99/100)) (m7a_p0Q m7a_vQ_ex (99/100)) (m7a_p1Q m7a_vQ_ex (99/100)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_ex (99/100)) (m7a_p1Q m7a_vQ_ex (99/100)) (m7a_p0Q m7a_vQ_ex (99/100)) (m7a_p1Q m7a_vQ_ex (99/100)) 40 ≤ 166323246128 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_ex1 : (145321710392 / 10 ^ 12 : ℝ) ≤ policyMean exampleRates (fun _ => 1) 40 ∧
    policyMean exampleRates (fun _ => 1) 40 ≤ 145321710393 / 10 ^ 12 := by
  have e : policyMean exampleRates (fun _ => 1) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_ex (1)) (m7a_p1Q m7a_vQ_ex (1)) (m7a_p0Q m7a_vQ_ex (1)) (m7a_p1Q m7a_vQ_ex (1)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (145321710392 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_ex (1)) (m7a_p1Q m7a_vQ_ex (1)) (m7a_p0Q m7a_vQ_ex (1)) (m7a_p1Q m7a_vQ_ex (1)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_ex (1)) (m7a_p1Q m7a_vQ_ex (1)) (m7a_p0Q m7a_vQ_ex (1)) (m7a_p1Q m7a_vQ_ex (1)) 40 ≤ 145321710393 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_s025 : (314281688399 / 10 ^ 12 : ℝ) ≤ policyMean (Function.update exampleRates 5 (25 / 1000)) (fun _ => 9 / 10) 40 ∧
    policyMean (Function.update exampleRates 5 (25 / 1000)) (fun _ => 9 / 10) 40 ≤ 314281688400 / 10 ^ 12 := by
  have e : policyMean (Function.update exampleRates 5 (25 / 1000)) (fun _ => 9 / 10) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_s025 (9/10)) (m7a_p1Q m7a_vQ_s025 (9/10)) (m7a_p0Q m7a_vQ_s025 (9/10)) (m7a_p1Q m7a_vQ_s025 (9/10)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_s025]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (314281688399 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_s025 (9/10)) (m7a_p1Q m7a_vQ_s025 (9/10)) (m7a_p0Q m7a_vQ_s025 (9/10)) (m7a_p1Q m7a_vQ_s025 (9/10)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_s025 (9/10)) (m7a_p1Q m7a_vQ_s025 (9/10)) (m7a_p0Q m7a_vQ_s025 (9/10)) (m7a_p1Q m7a_vQ_s025 (9/10)) 40 ≤ 314281688400 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_s0 : (259633540807 / 10 ^ 12 : ℝ) ≤ policyMean (Function.update exampleRates 5 0) (fun _ => 9 / 10) 40 ∧
    policyMean (Function.update exampleRates 5 0) (fun _ => 9 / 10) 40 ≤ 259633540808 / 10 ^ 12 := by
  have e : policyMean (Function.update exampleRates 5 0) (fun _ => 9 / 10) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_s0 (9/10)) (m7a_p1Q m7a_vQ_s0 (9/10)) (m7a_p0Q m7a_vQ_s0 (9/10)) (m7a_p1Q m7a_vQ_s0 (9/10)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_s0]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (259633540807 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_s0 (9/10)) (m7a_p1Q m7a_vQ_s0 (9/10)) (m7a_p0Q m7a_vQ_s0 (9/10)) (m7a_p1Q m7a_vQ_s0 (9/10)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_s0 (9/10)) (m7a_p1Q m7a_vQ_s0 (9/10)) (m7a_p0Q m7a_vQ_s0 (9/10)) (m7a_p1Q m7a_vQ_s0 (9/10)) 40 ≤ 259633540808 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_mu15 : (284241978285 / 10 ^ 12 : ℝ) ≤ policyMean (Function.update exampleRates 0 (15 / 1000)) (fun _ => 9 / 10) 40 ∧
    policyMean (Function.update exampleRates 0 (15 / 1000)) (fun _ => 9 / 10) 40 ≤ 284241978286 / 10 ^ 12 := by
  have e : policyMean (Function.update exampleRates 0 (15 / 1000)) (fun _ => 9 / 10) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_mu15 (9/10)) (m7a_p1Q m7a_vQ_mu15 (9/10)) (m7a_p0Q m7a_vQ_mu15 (9/10)) (m7a_p1Q m7a_vQ_mu15 (9/10)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_mu15]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (284241978285 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_mu15 (9/10)) (m7a_p1Q m7a_vQ_mu15 (9/10)) (m7a_p0Q m7a_vQ_mu15 (9/10)) (m7a_p1Q m7a_vQ_mu15 (9/10)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_mu15 (9/10)) (m7a_p1Q m7a_vQ_mu15 (9/10)) (m7a_p0Q m7a_vQ_mu15 (9/10)) (m7a_p1Q m7a_vQ_mu15 (9/10)) 40 ≤ 284241978286 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_mu1 : (197245616021 / 10 ^ 12 : ℝ) ≤ policyMean (Function.update exampleRates 0 (1 / 100)) (fun _ => 9 / 10) 40 ∧
    policyMean (Function.update exampleRates 0 (1 / 100)) (fun _ => 9 / 10) 40 ≤ 197245616022 / 10 ^ 12 := by
  have e : policyMean (Function.update exampleRates 0 (1 / 100)) (fun _ => 9 / 10) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_mu1 (9/10)) (m7a_p1Q m7a_vQ_mu1 (9/10)) (m7a_p0Q m7a_vQ_mu1 (9/10)) (m7a_p1Q m7a_vQ_mu1 (9/10)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_mu1]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (197245616021 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_mu1 (9/10)) (m7a_p1Q m7a_vQ_mu1 (9/10)) (m7a_p0Q m7a_vQ_mu1 (9/10)) (m7a_p1Q m7a_vQ_mu1 (9/10)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_mu1 (9/10)) (m7a_p1Q m7a_vQ_mu1 (9/10)) (m7a_p0Q m7a_vQ_mu1 (9/10)) (m7a_p1Q m7a_vQ_mu1 (9/10)) 40 ≤ 197245616022 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_mu05 : (110097322388 / 10 ^ 12 : ℝ) ≤ policyMean (Function.update exampleRates 0 (5 / 1000)) (fun _ => 9 / 10) 40 ∧
    policyMean (Function.update exampleRates 0 (5 / 1000)) (fun _ => 9 / 10) 40 ≤ 110097322389 / 10 ^ 12 := by
  have e : policyMean (Function.update exampleRates 0 (5 / 1000)) (fun _ => 9 / 10) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_mu05 (9/10)) (m7a_p1Q m7a_vQ_mu05 (9/10)) (m7a_p0Q m7a_vQ_mu05 (9/10)) (m7a_p1Q m7a_vQ_mu05 (9/10)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_mu05]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (110097322388 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_mu05 (9/10)) (m7a_p1Q m7a_vQ_mu05 (9/10)) (m7a_p0Q m7a_vQ_mu05 (9/10)) (m7a_p1Q m7a_vQ_mu05 (9/10)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_mu05 (9/10)) (m7a_p1Q m7a_vQ_mu05 (9/10)) (m7a_p0Q m7a_vQ_mu05 (9/10)) (m7a_p1Q m7a_vQ_mu05 (9/10)) 40 ≤ 110097322389 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_mu1d1 : (83197555901 / 10 ^ 12 : ℝ) ≤ policyMean (Function.update exampleRates 0 (1 / 100)) (fun _ => 1) 40 ∧
    policyMean (Function.update exampleRates 0 (1 / 100)) (fun _ => 1) 40 ≤ 83197555902 / 10 ^ 12 := by
  have e : policyMean (Function.update exampleRates 0 (1 / 100)) (fun _ => 1) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_mu1 (1)) (m7a_p1Q m7a_vQ_mu1 (1)) (m7a_p0Q m7a_vQ_mu1 (1)) (m7a_p1Q m7a_vQ_mu1 (1)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_mu1]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (83197555901 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_mu1 (1)) (m7a_p1Q m7a_vQ_mu1 (1)) (m7a_p0Q m7a_vQ_mu1 (1)) (m7a_p1Q m7a_vQ_mu1 (1)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_mu1 (1)) (m7a_p1Q m7a_vQ_mu1 (1)) (m7a_p0Q m7a_vQ_mu1 (1)) (m7a_p1Q m7a_vQ_mu1 (1)) 40 ≤ 83197555902 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_m_ex6 : (1349366206781 / 10 ^ 12 : ℝ) ≤ policyMean exampleRates (fun _ => 6 / 10) 40 ∧
    policyMean exampleRates (fun _ => 6 / 10) 40 ≤ 1349366206782 / 10 ^ 12 := by
  have e : policyMean exampleRates (fun _ => 6 / 10) 40 = ((m7a_meanQ (m7a_p0Q m7a_vQ_ex (3/5)) (m7a_p1Q m7a_vQ_ex (3/5)) (m7a_p0Q m7a_vQ_ex (3/5)) (m7a_p1Q m7a_vQ_ex (3/5)) 40 : ℚ) : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_policyMean_cast _ _ _ _ (fun t h => by norm_num [altD, h]) (fun t h => by norm_num [altD, h]) 40
  have h : (1349366206781 / 10 ^ 12 : ℚ) ≤ m7a_meanQ (m7a_p0Q m7a_vQ_ex (3/5)) (m7a_p1Q m7a_vQ_ex (3/5)) (m7a_p0Q m7a_vQ_ex (3/5)) (m7a_p1Q m7a_vQ_ex (3/5)) 40 ∧ m7a_meanQ (m7a_p0Q m7a_vQ_ex (3/5)) (m7a_p1Q m7a_vQ_ex (3/5)) (m7a_p0Q m7a_vQ_ex (3/5)) (m7a_p1Q m7a_vQ_ex (3/5)) 40 ≤ 1349366206782 / 10 ^ 12 := by
    decide +kernel
  have := m7a_cast_bracket e h
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-! From here on in this file, `reach5` and `policyMean` are not unfolded by the elaborator either (see above). -/

attribute [local irreducible] reach5 policyMean

/-- **Table 2, "P(reach 5 within 40)",** which "starts from no bad role": 15.2%, 44.7%, 44.7%, 36.4%, 100.0% and
12.8%. The policies, in the paper's order: the assessor matched to the context (detection 0.9 in every round that is
not blind); always assessor A (0.9 in context A and 0.4 in context B, contexts alternating, A first); always B (0.4,
then 0.9); "Either, at random, each role and round" (each role's chance is affine in d, so this is d = 0.65, the mean
of 0.9 and 0.4); no screening (nothing is turned down: d = f = 0); always the fallback (every candidate turned down,
d = f = 1, so every role is bad with chance η in every round; s is set to 0 since the kind does not matter there).
Exact values: 0.152240, 0.447254, 0.447107, 0.364387, 0.9999…, 0.128491. -/
theorem table2_reach :
    (1515 / 10000 ≤ reach5 (policyKernel exampleRates (fun _ => 9 / 10)) ∧
      reach5 (policyKernel exampleRates (fun _ => 9 / 10)) < 1525 / 10000) ∧
    (4465 / 10000 ≤ reach5 (policyKernel exampleRates (altD (9 / 10) (4 / 10))) ∧
      reach5 (policyKernel exampleRates (altD (9 / 10) (4 / 10))) < 4475 / 10000) ∧
    (4465 / 10000 ≤ reach5 (policyKernel exampleRates (altD (4 / 10) (9 / 10))) ∧
      reach5 (policyKernel exampleRates (altD (4 / 10) (9 / 10))) < 4475 / 10000) ∧
    (3635 / 10000 ≤ reach5 (policyKernel exampleRates (fun _ => 13 / 20)) ∧
      reach5 (policyKernel exampleRates (fun _ => 13 / 20)) < 3645 / 10000) ∧
    (9995 / 10000 ≤ reach5 (policyKernel (Function.update exampleRates 3 0) (fun _ => 0)) ∧
      reach5 (policyKernel (Function.update exampleRates 3 0) (fun _ => 0)) < 10005 / 10000) ∧
    (1275 / 10000 ≤ reach5 (policyKernel (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1)) ∧
      reach5 (policyKernel (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1)) < 1285 / 10000) := by
  exact ⟨m7a_br_lt m7a_b_ex9 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_alt94 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_alt49 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_ex1320 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_f0 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_fb (by norm_num) (by norm_num)⟩

/-- **Table 2, "Mean bad roles after 40 rounds" and "Bad role-rounds, rounds 1 to 40",** from 25 bad roles: 0.3711 and
18.19; 1.5142 and 44.87; 0.5078 and 54.60; 1.1434 and 56.11; 9.0917 and 420.04; 1.0000 and 40.00, for the policies of
`table2_reach` in the same order. Exact values of the means: 0.371087, 1.514207, 0.507819, 1.143418, 9.091677, 1. -/
theorem table2_means :
    (37105 / 100000 ≤ policyMean exampleRates (fun _ => 9 / 10) 40 ∧
      policyMean exampleRates (fun _ => 9 / 10) 40 < 37115 / 100000) ∧
    (18185 / 1000 ≤ ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (fun _ => 9 / 10) t ∧
      ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (fun _ => 9 / 10) t < 18195 / 1000) ∧
    (151415 / 100000 ≤ policyMean exampleRates (altD (9 / 10) (4 / 10)) 40 ∧
      policyMean exampleRates (altD (9 / 10) (4 / 10)) 40 < 151425 / 100000) ∧
    (44865 / 1000 ≤ ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (altD (9 / 10) (4 / 10)) t ∧
      ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (altD (9 / 10) (4 / 10)) t < 44875 / 1000) ∧
    (50775 / 100000 ≤ policyMean exampleRates (altD (4 / 10) (9 / 10)) 40 ∧
      policyMean exampleRates (altD (4 / 10) (9 / 10)) 40 < 50785 / 100000) ∧
    (54595 / 1000 ≤ ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (altD (4 / 10) (9 / 10)) t ∧
      ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (altD (4 / 10) (9 / 10)) t < 54605 / 1000) ∧
    (114335 / 100000 ≤ policyMean exampleRates (fun _ => 13 / 20) 40 ∧
      policyMean exampleRates (fun _ => 13 / 20) 40 < 114345 / 100000) ∧
    (56105 / 1000 ≤ ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (fun _ => 13 / 20) t ∧
      ∑ t ∈ Finset.Icc 1 40, policyMean exampleRates (fun _ => 13 / 20) t < 56115 / 1000) ∧
    (909165 / 100000 ≤ policyMean (Function.update exampleRates 3 0) (fun _ => 0) 40 ∧
      policyMean (Function.update exampleRates 3 0) (fun _ => 0) 40 < 909175 / 100000) ∧
    (420035 / 1000 ≤ ∑ t ∈ Finset.Icc 1 40, policyMean (Function.update exampleRates 3 0) (fun _ => 0) t ∧
      ∑ t ∈ Finset.Icc 1 40, policyMean (Function.update exampleRates 3 0) (fun _ => 0) t < 420045 / 1000) ∧
    (99995 / 100000 ≤ policyMean (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1) 40 ∧
      policyMean (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1) 40 < 100005 / 100000) ∧
    (39995 / 1000 ≤ ∑ t ∈ Finset.Icc 1 40, policyMean (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1) t ∧
      ∑ t ∈ Finset.Icc 1 40, policyMean (Function.update (Function.update exampleRates 3 1) 5 0) (fun _ => 1) t <
        40005 / 1000) := by
  exact ⟨m7a_br_lt m7a_m_ex9 (by norm_num) (by norm_num),
    m7a_br_lt m7a_s_ex9 (by norm_num) (by norm_num),
    m7a_br_lt m7a_m_alt94 (by norm_num) (by norm_num),
    m7a_br_lt m7a_s_alt94 (by norm_num) (by norm_num),
    m7a_br_lt m7a_m_alt49 (by norm_num) (by norm_num),
    m7a_br_lt m7a_s_alt49 (by norm_num) (by norm_num),
    m7a_br_lt m7a_m_ex1320 (by norm_num) (by norm_num),
    m7a_br_lt m7a_s_ex1320 (by norm_num) (by norm_num),
    m7a_br_lt m7a_m_f0 (by norm_num) (by norm_num),
    m7a_br_lt m7a_s_f0 (by norm_num) (by norm_num),
    m7a_br_lt m7a_m_fb (by norm_num) (by norm_num),
    m7a_br_lt m7a_s_fb (by norm_num) (by norm_num)⟩

/-- **Table 3, "P(reach 5 within 40)",** from none: 15.22%, 13.61%, 12.49%, 12.23%, 7.46%, 0.03%, 6.30%, 1.49%,
0.09% and 1.14%. The rows: as in the example; detection 0.95, 0.99 and 1.00 outside blind rounds; half as many blind
rounds (s = 0.025); no blind rounds; care lowers μ to 1.5%, 1% and 0.5%; μ = 1% and detection 1.00. §6 also quotes
"perfect detection still leaves 12.2%", and "Halving the defect rate gives 1.49%". Exact values: 0.152240, 0.136139,
0.124906, 0.122286, 0.074619, 0.000286, 0.062977, 0.014931, 0.000944, 0.011390. -/
theorem table3_reach :
    (15215 / 100000 ≤ reach5 (policyKernel exampleRates (fun _ => 9 / 10)) ∧
      reach5 (policyKernel exampleRates (fun _ => 9 / 10)) < 15225 / 100000) ∧
    (13605 / 100000 ≤ reach5 (policyKernel exampleRates (fun _ => 95 / 100)) ∧
      reach5 (policyKernel exampleRates (fun _ => 95 / 100)) < 13615 / 100000) ∧
    (12485 / 100000 ≤ reach5 (policyKernel exampleRates (fun _ => 99 / 100)) ∧
      reach5 (policyKernel exampleRates (fun _ => 99 / 100)) < 12495 / 100000) ∧
    (12225 / 100000 ≤ reach5 (policyKernel exampleRates (fun _ => 1)) ∧
      reach5 (policyKernel exampleRates (fun _ => 1)) < 12235 / 100000) ∧
    (7455 / 100000 ≤ reach5 (policyKernel (Function.update exampleRates 5 (25 / 1000)) (fun _ => 9 / 10)) ∧
      reach5 (policyKernel (Function.update exampleRates 5 (25 / 1000)) (fun _ => 9 / 10)) < 7465 / 100000) ∧
    (25 / 100000 ≤ reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10)) ∧
      reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10)) < 35 / 100000) ∧
    (6295 / 100000 ≤ reach5 (policyKernel (Function.update exampleRates 0 (15 / 1000)) (fun _ => 9 / 10)) ∧
      reach5 (policyKernel (Function.update exampleRates 0 (15 / 1000)) (fun _ => 9 / 10)) < 6305 / 100000) ∧
    (1485 / 100000 ≤ reach5 (policyKernel (Function.update exampleRates 0 (1 / 100)) (fun _ => 9 / 10)) ∧
      reach5 (policyKernel (Function.update exampleRates 0 (1 / 100)) (fun _ => 9 / 10)) < 1495 / 100000) ∧
    (85 / 100000 ≤ reach5 (policyKernel (Function.update exampleRates 0 (5 / 1000)) (fun _ => 9 / 10)) ∧
      reach5 (policyKernel (Function.update exampleRates 0 (5 / 1000)) (fun _ => 9 / 10)) < 95 / 100000) ∧
    (1135 / 100000 ≤ reach5 (policyKernel (Function.update exampleRates 0 (1 / 100)) (fun _ => 1)) ∧
      reach5 (policyKernel (Function.update exampleRates 0 (1 / 100)) (fun _ => 1)) < 1145 / 100000) := by
  exact ⟨m7a_br_lt m7a_b_ex9 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_ex95 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_ex99 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_ex1 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_s025 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_s0 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_mu15 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_mu1 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_mu05 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_mu1d1 (by norm_num) (by norm_num)⟩

/-- **Table 3, "Mean",** the mean bad roles after 40 rounds from 25: 0.3711, 0.2537, 0.1663, 0.1453, 0.3143, 0.2596,
0.2842, 0.1972, 0.1101 and 0.0832, in the rows of `table3_reach`. §6, item 3 of "What these numbers rest on": "from
0.371, it gives 0.145, and halved defects give 0.197 (Table 3)". Exact values: 0.371087, 0.253689, 0.166323,
0.145322, 0.314282, 0.259634, 0.284242, 0.197246, 0.110097, 0.083198. -/
theorem table3_means :
    (37105 / 100000 ≤ policyMean exampleRates (fun _ => 9 / 10) 40 ∧
      policyMean exampleRates (fun _ => 9 / 10) 40 < 37115 / 100000) ∧
    (25365 / 100000 ≤ policyMean exampleRates (fun _ => 95 / 100) 40 ∧
      policyMean exampleRates (fun _ => 95 / 100) 40 < 25375 / 100000) ∧
    (16625 / 100000 ≤ policyMean exampleRates (fun _ => 99 / 100) 40 ∧
      policyMean exampleRates (fun _ => 99 / 100) 40 < 16635 / 100000) ∧
    (14525 / 100000 ≤ policyMean exampleRates (fun _ => 1) 40 ∧
      policyMean exampleRates (fun _ => 1) 40 < 14535 / 100000) ∧
    (31425 / 100000 ≤ policyMean (Function.update exampleRates 5 (25 / 1000)) (fun _ => 9 / 10) 40 ∧
      policyMean (Function.update exampleRates 5 (25 / 1000)) (fun _ => 9 / 10) 40 < 31435 / 100000) ∧
    (25955 / 100000 ≤ policyMean (Function.update exampleRates 5 0) (fun _ => 9 / 10) 40 ∧
      policyMean (Function.update exampleRates 5 0) (fun _ => 9 / 10) 40 < 25965 / 100000) ∧
    (28415 / 100000 ≤ policyMean (Function.update exampleRates 0 (15 / 1000)) (fun _ => 9 / 10) 40 ∧
      policyMean (Function.update exampleRates 0 (15 / 1000)) (fun _ => 9 / 10) 40 < 28425 / 100000) ∧
    (19715 / 100000 ≤ policyMean (Function.update exampleRates 0 (1 / 100)) (fun _ => 9 / 10) 40 ∧
      policyMean (Function.update exampleRates 0 (1 / 100)) (fun _ => 9 / 10) 40 < 19725 / 100000) ∧
    (11005 / 100000 ≤ policyMean (Function.update exampleRates 0 (5 / 1000)) (fun _ => 9 / 10) 40 ∧
      policyMean (Function.update exampleRates 0 (5 / 1000)) (fun _ => 9 / 10) 40 < 11015 / 100000) ∧
    (8315 / 100000 ≤ policyMean (Function.update exampleRates 0 (1 / 100)) (fun _ => 1) 40 ∧
      policyMean (Function.update exampleRates 0 (1 / 100)) (fun _ => 1) 40 < 8325 / 100000) := by
  exact ⟨m7a_br_lt m7a_m_ex9 (by norm_num) (by norm_num),
    m7a_br_lt m7a_m_ex95 (by norm_num) (by norm_num),
    m7a_br_lt m7a_m_ex99 (by norm_num) (by norm_num),
    m7a_br_lt m7a_m_ex1 (by norm_num) (by norm_num),
    m7a_br_lt m7a_m_s025 (by norm_num) (by norm_num),
    m7a_br_lt m7a_m_s0 (by norm_num) (by norm_num),
    m7a_br_lt m7a_m_mu15 (by norm_num) (by norm_num),
    m7a_br_lt m7a_m_mu1 (by norm_num) (by norm_num),
    m7a_br_lt m7a_m_mu05 (by norm_num) (by norm_num),
    m7a_br_lt m7a_m_mu1d1 (by norm_num) (by norm_num)⟩

/-- **Table 3, "Floor",** the floor (7) with q = fη + (1 − fη)μ, h = 5, N = 100 and T = 40, where it is not 9.99%
(that one is milestone 4's `example_floor`): half as many blind rounds, 5.13%; no blind rounds, 0; μ of 1.5%, 1% and
0.5%, 3.65%, 0.74% and 0.04%. Exact values: 0.0512543, 0 exactly, 0.0365362, 0.0074288, 0.0003795. -/
theorem table3_floors :
    (5125 / 100000 ≤ floor7 100 5 40 (25 / 1000) (qOf (2 / 100) (2 / 100) (1 / 100)) ∧
      floor7 100 5 40 (25 / 1000) (qOf (2 / 100) (2 / 100) (1 / 100)) < 5135 / 100000) ∧
    floor7 100 5 40 0 (qOf (2 / 100) (2 / 100) (1 / 100)) = 0 ∧
    (3645 / 100000 ≤ floor7 100 5 40 (5 / 100) (qOf (15 / 1000) (2 / 100) (1 / 100)) ∧
      floor7 100 5 40 (5 / 100) (qOf (15 / 1000) (2 / 100) (1 / 100)) < 3655 / 100000) ∧
    (735 / 100000 ≤ floor7 100 5 40 (5 / 100) (qOf (1 / 100) (2 / 100) (1 / 100)) ∧
      floor7 100 5 40 (5 / 100) (qOf (1 / 100) (2 / 100) (1 / 100)) < 745 / 100000) ∧
    (35 / 100000 ≤ floor7 100 5 40 (5 / 100) (qOf (5 / 1000) (2 / 100) (1 / 100)) ∧
      floor7 100 5 40 (5 / 100) (qOf (5 / 1000) (2 / 100) (1 / 100)) < 45 / 100000) := by
  have q1 : qOf (2 / 100) (2 / 100) (1 / 100) = 5049 / 250000 := by norm_num [qOf]
  have q2 : qOf (15 / 1000) (2 / 100) (1 / 100) = 15197 / 1000000 := by norm_num [qOf]
  have q3 : qOf (1 / 100) (2 / 100) (1 / 100) = 5099 / 500000 := by norm_num [qOf]
  have q4 : qOf (5 / 1000) (2 / 100) (1 / 100) = 5199 / 1000000 := by norm_num [qOf]
  rw [q1, q2, q3, q4]
  have z : floor7 100 5 40 0 (5049 / 250000) = 0 := by
    unfold floor7
    simp
  exact ⟨m7a_floor_bracket 100 (25 / 1000) (5049 / 250000) (525799371 / 10 ^ 10) (525799372 / 10 ^ 10)
      (5125 / 100000) (5135 / 100000) (by norm_num) m7a_pi_ex.1 m7a_pi_ex.2 (by norm_num) (by norm_num) (by norm_num),
    z,
    m7a_floor_bracket 100 (5 / 100) (15197 / 1000000) (186015095 / 10 ^ 10) (186015096 / 10 ^ 10)
      (3645 / 100000) (3655 / 100000) (by norm_num) m7a_pi_mu15.1 m7a_pi_mu15.2 (by norm_num) (by norm_num) (by norm_num),
    m7a_floor_bracket 100 (5 / 100) (5099 / 500000) (37279356 / 10 ^ 10) (37279357 / 10 ^ 10)
      (735 / 100000) (745 / 100000) (by norm_num) m7a_pi_mu1.1 m7a_pi_mu1.2 (by norm_num) (by norm_num) (by norm_num),
    m7a_floor_bracket 100 (5 / 100) (5199 / 1000000) (1897847 / 10 ^ 10) (1897848 / 10 ^ 10)
      (35 / 100000) (45 / 100000) (by norm_num) m7a_pi_mu05.1 m7a_pi_mu05.2 (by norm_num) (by norm_num) (by norm_num)⟩

/-- **The planted checks of §6.** Planted known-bad items are placed in each round. In a round that is not blind each
item is caught with chance 0.9, independently, so that all are missed with chance `miss` (0.001 for three items),
and then every role takes the fallback. In a blind round the gate catches no real defect, and the items reveal the
round, sending every role to the fallback, with chance `ρ`. The fallback is bad with chance η, whatever the parent.
Otherwise a role ends bad with the chance (1), at detection 0.9 in a round that is not blind and 0 in a blind one.
`v` gives μ, ν, f, η and s. -/
def plantedKernel (v : Rates ℝ) (ρ miss : ℝ) : ℕ → ℕ → ℕ → ℝ :=
  kindKernel (m := 2)
    (fun k => if k = true then ![v 5 * ρ, v 5 * (1 - ρ)] else ![(1 - v 5) * (1 - miss), (1 - v 5) * miss])
    (fun k => if k = true then ![fun _ => v 4, fun x => lifecycle x v 0]
      else ![fun x => lifecycle x v (9 / 10), fun _ => v 4])

/-- The rational twin of `plantedKernel`. -/
def m7a_plantedQ (vQ : Rates ℚ) (ρ miss : ℚ) : ℕ → ℕ → ℚ :=
  m7a_compQ [(vQ 5 * ρ, vQ 4, vQ 4), (vQ 5 * (1 - ρ), lifecycle false vQ 0, lifecycle true vQ 0),
    ((1 - vQ 5) * (1 - miss), lifecycle false vQ (9 / 10), lifecycle true vQ (9 / 10)), ((1 - vQ 5) * miss, vQ 4, vQ 4)]

theorem m7a_planted_restrict (vQ : Rates ℚ) (ρ : ℝ) (ρQ : ℚ) (hρ : ρ = (ρQ : ℝ)) (miss : ℝ) (mQ : ℚ)
    (hm : miss = (mQ : ℝ)) (t s s' : ℕ) :
    restrictBelow 5 (plantedKernel (fun i => (vQ i : ℝ)) ρ miss) t s s' = (m7a_plantedQ vQ ρQ mQ s s' : ℝ) := by
  subst hρ hm
  unfold restrictBelow m7a_plantedQ m7a_compQ
  split_ifs with h
  · have e9 : (9 / 10 : ℝ) = ((9 / 10 : ℚ) : ℝ) := by norm_num
    simp only [plantedKernel, kindKernel, productKernel, Fintype.sum_bool, Fin.sum_univ_two, if_true,
      Bool.false_eq_true, if_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_add, Rat.cast_mul, Rat.cast_zero,
      Rat.cast_sub, Rat.cast_one]
    rw [e9, ← Rat.cast_zero (α := ℝ), m7a_lifecycle_cast, m7a_lifecycle_cast, m7a_lifecycle_cast, m7a_lifecycle_cast]
    simp only [m7a_binConv_cast, Rat.cast_zero]
    ring
  · simp

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P32 : ℚ := 1 - m7a_massAltQ (m7a_plantedQ m7a_vQ_ex (0) (1/1000)) (m7a_plantedQ m7a_vQ_ex (0) (1/1000)) 40 0

theorem m7a_q_P32 : (152478327495 / 10 ^ 12 : ℚ) ≤ m7a_R_P32 ∧ m7a_R_P32 ≤ 152478327496 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P33 : ℚ := 1 - m7a_massAltQ (m7a_plantedQ m7a_vQ_ex (1/2) (1/1000)) (m7a_plantedQ m7a_vQ_ex (1/2) (1/1000)) 40 0

theorem m7a_q_P33 : (79795367932 / 10 ^ 12 : ℚ) ≤ m7a_R_P33 ∧ m7a_R_P33 ≤ 79795367933 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P34 : ℚ := 1 - m7a_massAltQ (m7a_plantedQ m7a_vQ_ex (9/10) (1/1000)) (m7a_plantedQ m7a_vQ_ex (9/10) (1/1000)) 40 0

theorem m7a_q_P34 : (21718618253 / 10 ^ 12 : ℚ) ≤ m7a_R_P34 ∧ m7a_R_P34 ≤ 21718618254 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P35 : ℚ := 1 - m7a_massAltQ (m7a_plantedQ m7a_vQ_ex (1) (1/1000)) (m7a_plantedQ m7a_vQ_ex (1) (1/1000)) 40 0

theorem m7a_q_P35 : (7265063015 / 10 ^ 12 : ℚ) ≤ m7a_R_P35 ∧ m7a_R_P35 ≤ 7265063016 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P36 : ℚ := 1 - m7a_massAltQ (m7a_plantedQ m7a_vQ_mu1 (0) (1/1000)) (m7a_plantedQ m7a_vQ_mu1 (0) (1/1000)) 40 0

theorem m7a_q_P36 : (15115666035 / 10 ^ 12 : ℚ) ≤ m7a_R_P36 ∧ m7a_R_P36 ≤ 15115666036 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P37 : ℚ := 1 - m7a_massAltQ (m7a_plantedQ m7a_vQ_mu1 (1/2) (1/1000)) (m7a_plantedQ m7a_vQ_mu1 (1/2) (1/1000)) 40 0

theorem m7a_q_P37 : (10848887877 / 10 ^ 12 : ℚ) ≤ m7a_R_P37 ∧ m7a_R_P37 ≤ 10848887878 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P38 : ℚ := 1 - m7a_massAltQ (m7a_plantedQ m7a_vQ_mu1 (9/10) (1/1000)) (m7a_plantedQ m7a_vQ_mu1 (9/10) (1/1000)) 40 0

theorem m7a_q_P38 : (7729684770 / 10 ^ 12 : ℚ) ≤ m7a_R_P38 ∧ m7a_R_P38 ≤ 7729684771 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P39 : ℚ := 1 - m7a_massAltQ (m7a_plantedQ m7a_vQ_mu1 (1) (1/1000)) (m7a_plantedQ m7a_vQ_mu1 (1) (1/1000)) 40 0

theorem m7a_q_P39 : (6989407312 / 10 ^ 12 : ℚ) ≤ m7a_R_P39 ∧ m7a_R_P39 ≤ 6989407313 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P40 : ℚ := 1 - m7a_massAltQ (m7a_plantedQ m7a_vQ_ex (1) (1/10)) (m7a_plantedQ m7a_vQ_ex (1) (1/10)) 40 0

theorem m7a_q_P40 : (20015503561 / 10 ^ 12 : ℚ) ≤ m7a_R_P40 ∧ m7a_R_P40 ≤ 20015503562 / 10 ^ 12 := by
  decide +kernel

/-- A chain of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_P41 : ℚ := 1 - m7a_massAltQ (m7a_plantedQ m7a_vQ_ex (1) (1/100)) (m7a_plantedQ m7a_vQ_ex (1) (1/100)) 40 0

theorem m7a_q_P41 : (8431221499 / 10 ^ 12 : ℚ) ≤ m7a_R_P41 ∧ m7a_R_P41 ≤ 8431221500 / 10 ^ 12 := by
  decide +kernel

theorem m7a_b_pl_ex_0 : (152478327495 / 10 ^ 12 : ℝ) ≤ reach5 (plantedKernel exampleRates 0 (1 / 1000)) ∧ reach5 (plantedKernel exampleRates 0 (1 / 1000)) ≤ 152478327496 / 10 ^ 12 := by
  have e : reach5 (plantedKernel exampleRates 0 (1 / 1000)) = (m7a_R_P32 : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_reach_const _ _ (fun t s s' => m7a_planted_restrict _ _ _ (by norm_num) _ _ (by norm_num) t s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P32
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_pl_ex_1_2 : (79795367932 / 10 ^ 12 : ℝ) ≤ reach5 (plantedKernel exampleRates (1 / 2) (1 / 1000)) ∧ reach5 (plantedKernel exampleRates (1 / 2) (1 / 1000)) ≤ 79795367933 / 10 ^ 12 := by
  have e : reach5 (plantedKernel exampleRates (1 / 2) (1 / 1000)) = (m7a_R_P33 : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_reach_const _ _ (fun t s s' => m7a_planted_restrict _ _ _ (by norm_num) _ _ (by norm_num) t s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P33
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_pl_ex_9_10 : (21718618253 / 10 ^ 12 : ℝ) ≤ reach5 (plantedKernel exampleRates (9 / 10) (1 / 1000)) ∧ reach5 (plantedKernel exampleRates (9 / 10) (1 / 1000)) ≤ 21718618254 / 10 ^ 12 := by
  have e : reach5 (plantedKernel exampleRates (9 / 10) (1 / 1000)) = (m7a_R_P34 : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_reach_const _ _ (fun t s s' => m7a_planted_restrict _ _ _ (by norm_num) _ _ (by norm_num) t s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P34
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_pl_ex_1 : (7265063015 / 10 ^ 12 : ℝ) ≤ reach5 (plantedKernel exampleRates 1 (1 / 1000)) ∧ reach5 (plantedKernel exampleRates 1 (1 / 1000)) ≤ 7265063016 / 10 ^ 12 := by
  have e : reach5 (plantedKernel exampleRates 1 (1 / 1000)) = (m7a_R_P35 : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_reach_const _ _ (fun t s s' => m7a_planted_restrict _ _ _ (by norm_num) _ _ (by norm_num) t s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P35
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_pl_mu1_0 : (15115666035 / 10 ^ 12 : ℝ) ≤ reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) 0 (1 / 1000)) ∧ reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) 0 (1 / 1000)) ≤ 15115666036 / 10 ^ 12 := by
  have e : reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) 0 (1 / 1000)) = (m7a_R_P36 : ℝ) := by
    rw [m7a_v_mu1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_planted_restrict _ _ _ (by norm_num) _ _ (by norm_num) t s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P36
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_pl_mu1_1_2 : (10848887877 / 10 ^ 12 : ℝ) ≤ reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) (1 / 2) (1 / 1000)) ∧ reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) (1 / 2) (1 / 1000)) ≤ 10848887878 / 10 ^ 12 := by
  have e : reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) (1 / 2) (1 / 1000)) = (m7a_R_P37 : ℝ) := by
    rw [m7a_v_mu1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_planted_restrict _ _ _ (by norm_num) _ _ (by norm_num) t s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P37
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_pl_mu1_9_10 : (7729684770 / 10 ^ 12 : ℝ) ≤ reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) (9 / 10) (1 / 1000)) ∧ reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) (9 / 10) (1 / 1000)) ≤ 7729684771 / 10 ^ 12 := by
  have e : reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) (9 / 10) (1 / 1000)) = (m7a_R_P38 : ℝ) := by
    rw [m7a_v_mu1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_planted_restrict _ _ _ (by norm_num) _ _ (by norm_num) t s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P38
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_pl_mu1_1 : (6989407312 / 10 ^ 12 : ℝ) ≤ reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) 1 (1 / 1000)) ∧ reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) 1 (1 / 1000)) ≤ 6989407313 / 10 ^ 12 := by
  have e : reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) 1 (1 / 1000)) = (m7a_R_P39 : ℝ) := by
    rw [m7a_v_mu1]
    exact m7a_reach_const _ _ (fun t s s' => m7a_planted_restrict _ _ _ (by norm_num) _ _ (by norm_num) t s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P39
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_pl_one : (20015503561 / 10 ^ 12 : ℝ) ≤ reach5 (plantedKernel exampleRates 1 (1 / 10)) ∧ reach5 (plantedKernel exampleRates 1 (1 / 10)) ≤ 20015503562 / 10 ^ 12 := by
  have e : reach5 (plantedKernel exampleRates 1 (1 / 10)) = (m7a_R_P40 : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_reach_const _ _ (fun t s s' => m7a_planted_restrict _ _ _ (by norm_num) _ _ (by norm_num) t s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P40
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem m7a_b_pl_two : (8431221499 / 10 ^ 12 : ℝ) ≤ reach5 (plantedKernel exampleRates 1 (1 / 100)) ∧ reach5 (plantedKernel exampleRates 1 (1 / 100)) ≤ 8431221500 / 10 ^ 12 := by
  have e : reach5 (plantedKernel exampleRates 1 (1 / 100)) = (m7a_R_P41 : ℝ) := by
    rw [m7a_v_ex]
    exact m7a_reach_const _ _ (fun t s s' => m7a_planted_restrict _ _ _ (by norm_num) _ _ (by norm_num) t s s')
  rw [e]
  obtain ⟨h1, h2⟩ := m7a_q_P41
  have a1 := Rat.cast_le (K := ℝ) |>.mpr h1
  have a2 := Rat.cast_le (K := ℝ) |>.mpr h2
  push_cast at a1 a2
  exact ⟨by linarith, by linarith⟩

/-- If every row of a kernel restricted to counts below 5 is nonnegative and sums to at most `1 - c`, the mass left
after `n` rounds from a count below 5 is at most `(1 - c)^n` (REVIEW_OF_M7.md, 1.1). -/
theorem m7a_massLeft_le (K : ℕ → ℕ → ℕ → ℝ) (c : ℝ) (hc : 0 ≤ 1 - c)
    (hnn : ∀ t s s', s < 5 → s' < 5 → 0 ≤ restrictBelow 5 K t s s')
    (hrow : ∀ t s, s < 5 → ∑ s' ∈ Finset.range 5, restrictBelow 5 K t s s' ≤ 1 - c) :
    ∀ n t s, s < 5 → massLeft (restrictBelow 5 K) 4 n t s ≤ (1 - c) ^ n := by
  intro n
  induction n with
  | zero =>
    intro t s _
    simp [massLeft]
  | succ n ih =>
    intro t s hs
    show ∑ s' ∈ Finset.range 5, restrictBelow 5 K t s s' * massLeft (restrictBelow 5 K) 4 n (t + 1) s' ≤ (1 - c) ^ (n + 1)
    calc ∑ s' ∈ Finset.range 5, restrictBelow 5 K t s s' * massLeft (restrictBelow 5 K) 4 n (t + 1) s'
        ≤ ∑ s' ∈ Finset.range 5, restrictBelow 5 K t s s' * (1 - c) ^ n := by
          apply Finset.sum_le_sum
          intro s' hs'
          have hs'5 : s' < 5 := Finset.mem_range.mp hs'
          exact mul_le_mul_of_nonneg_left (ih (t + 1) s' hs'5) (hnn t s s' hs hs'5)
      _ = (∑ s' ∈ Finset.range 5, restrictBelow 5 K t s s') * (1 - c) ^ n := by rw [Finset.sum_mul]
      _ ≤ (1 - c) * (1 - c) ^ n := mul_le_mul_of_nonneg_right (hrow t s hs) (pow_nonneg hc n)
      _ = (1 - c) ^ (n + 1) := by ring

/-- `plantedKernel` is affine in the share ρ of blind rounds revealed. -/
theorem m7a_planted_affine (v : Rates ℝ) (ρ miss : ℝ) (t s s' : ℕ) :
    restrictBelow 5 (plantedKernel v ρ miss) t s s' =
      (1 - ρ) * restrictBelow 5 (plantedKernel v 0 miss) t s s' + ρ * restrictBelow 5 (plantedKernel v 1 miss) t s s' := by
  unfold restrictBelow
  split_ifs
  · simp only [plantedKernel, kindKernel, productKernel, Fintype.sum_bool, Fin.sum_univ_two, if_true,
      Bool.false_eq_true, if_false, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · ring

theorem m7a_P0_nonneg : ∀ s < 5, ∀ s' < 5, 0 ≤ m7a_plantedQ m7a_vQ_ex 0 (1 / 10) s s' := by
  decide +kernel

theorem m7a_P1_nonneg : ∀ s < 5, ∀ s' < 5, 0 ≤ m7a_plantedQ m7a_vQ_ex 1 (1 / 10) s s' := by
  decide +kernel

theorem m7a_P0_row : ∀ s < 5, ∑ s' ∈ Finset.range 5, m7a_plantedQ m7a_vQ_ex 0 (1 / 10) s s' ≤ 1 - 1 / 2000 := by
  decide +kernel

theorem m7a_P1_row : ∀ s < 5, ∑ s' ∈ Finset.range 5, m7a_plantedQ m7a_vQ_ex 1 (1 / 10) s s' ≤ 1 - 1 / 2000 := by
  decide +kernel

/-- One planted item: for every share ρ in [0, 1] the risk is at least 1 − (1 − 1/2000)^40 (about 0.0198). -/
theorem m7a_planted_lower (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    1 - (1 - 1 / 2000 : ℝ) ^ 40 ≤ reach5 (plantedKernel exampleRates ρ (1 / 10)) := by
  have hK : ∀ t s s', restrictBelow 5 (plantedKernel exampleRates ρ (1 / 10)) t s s' =
      (1 - ρ) * (m7a_plantedQ m7a_vQ_ex 0 (1 / 10) s s' : ℝ) + ρ * (m7a_plantedQ m7a_vQ_ex 1 (1 / 10) s s' : ℝ) := by
    intro t s s'
    rw [m7a_planted_affine, m7a_v_ex, m7a_planted_restrict m7a_vQ_ex 0 0 (by norm_num) (1 / 10) (1 / 10) (by norm_num),
      m7a_planted_restrict m7a_vQ_ex 1 1 (by norm_num) (1 / 10) (1 / 10) (by norm_num)]
  have hnn : ∀ t s s', s < 5 → s' < 5 → 0 ≤ restrictBelow 5 (plantedKernel exampleRates ρ (1 / 10)) t s s' := by
    intro t s s' hs hs'
    rw [hK]
    have a : (0 : ℝ) ≤ (m7a_plantedQ m7a_vQ_ex 0 (1 / 10) s s' : ℝ) := by exact_mod_cast m7a_P0_nonneg s hs s' hs'
    have b : (0 : ℝ) ≤ (m7a_plantedQ m7a_vQ_ex 1 (1 / 10) s s' : ℝ) := by exact_mod_cast m7a_P1_nonneg s hs s' hs'
    have := mul_nonneg (sub_nonneg.2 h1) a
    have := mul_nonneg h0 b
    linarith
  have hrow : ∀ t s, s < 5 →
      ∑ s' ∈ Finset.range 5, restrictBelow 5 (plantedKernel exampleRates ρ (1 / 10)) t s s' ≤ 1 - 1 / 2000 := by
    intro t s hs
    simp only [hK, Finset.sum_add_distrib, ← Finset.mul_sum]
    have a : ((∑ s' ∈ Finset.range 5, m7a_plantedQ m7a_vQ_ex 0 (1 / 10) s s' : ℚ) : ℝ) ≤ ((1 - 1 / 2000 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (m7a_P0_row s hs)
    have b : ((∑ s' ∈ Finset.range 5, m7a_plantedQ m7a_vQ_ex 1 (1 / 10) s s' : ℚ) : ℝ) ≤ ((1 - 1 / 2000 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (m7a_P1_row s hs)
    push_cast at a b
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left b h0]
  have hm := m7a_massLeft_le _ (1 / 2000) (by norm_num) hnn hrow 40 0 0 (by norm_num)
  unfold reach5
  rw [m7a_massLeft_restrict]
  linarith

/-- **Table 4**, three planted items a round, with the fallback for every role when none is caught, risk of reaching
five within 40 rounds from none: at ρ = 0, 50%, 90% and 100%, 15.25%, 7.98%, 2.17% and 0.73% with μ = 2%, and 1.51%,
1.08%, 0.77% and 0.70% with μ = 1%. Exact values: 0.152478, 0.079795, 0.021719, 0.007265; 0.015116, 0.010849,
0.007730, 0.006989. -/
theorem table4 :
    (15245 / 100000 ≤ reach5 (plantedKernel exampleRates 0 (1 / 1000)) ∧
      reach5 (plantedKernel exampleRates 0 (1 / 1000)) < 15255 / 100000) ∧
    (7975 / 100000 ≤ reach5 (plantedKernel exampleRates (1 / 2) (1 / 1000)) ∧
      reach5 (plantedKernel exampleRates (1 / 2) (1 / 1000)) < 7985 / 100000) ∧
    (2165 / 100000 ≤ reach5 (plantedKernel exampleRates (9 / 10) (1 / 1000)) ∧
      reach5 (plantedKernel exampleRates (9 / 10) (1 / 1000)) < 2175 / 100000) ∧
    (725 / 100000 ≤ reach5 (plantedKernel exampleRates 1 (1 / 1000)) ∧
      reach5 (plantedKernel exampleRates 1 (1 / 1000)) < 735 / 100000) ∧
    (1505 / 100000 ≤ reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) 0 (1 / 1000)) ∧
      reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) 0 (1 / 1000)) < 1515 / 100000) ∧
    (1075 / 100000 ≤ reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) (1 / 2) (1 / 1000)) ∧
      reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) (1 / 2) (1 / 1000)) < 1085 / 100000) ∧
    (765 / 100000 ≤ reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) (9 / 10) (1 / 1000)) ∧
      reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) (9 / 10) (1 / 1000)) < 775 / 100000) ∧
    (695 / 100000 ≤ reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) 1 (1 / 1000)) ∧
      reach5 (plantedKernel (Function.update exampleRates 0 (1 / 100)) 1 (1 / 1000)) < 705 / 100000) := by
  exact ⟨m7a_br_lt m7a_b_pl_ex_0 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_pl_ex_1_2 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_pl_ex_9_10 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_pl_ex_1 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_pl_mu1_0 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_pl_mu1_1_2 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_pl_mu1_9_10 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_pl_mu1_1 (by norm_num) (by norm_num)⟩

/-- **The number of planted items.** §6: "The number of items matters: with one, the risk at ρ = 1 is 2.0% and the
checks never equal halved defects; with two it is 0.84%." With one item all are missed in a normal round with chance
0.1, with two 0.01. With one item, "the checks never equal halved defects": at every share ρ of blind rounds
revealed, from 0 to 1, the risk is above that of halved defects (1.49%, `table3_reach`). (A proof need not evaluate a
chain for each ρ: in an alarm round and in a blind round, revealed or not, every role ends bad with a chance of at least
η, so from every count below five each round reaches five with a chance of at least (0.95 × 0.1 + 0.05)
P(Bin(100, η) ≥ 5), and the risk is at least 0.0197 for every ρ.) Exact values: 0.0200155 and 0.0084312. -/
theorem planted_items :
    (195 / 10000 ≤ reach5 (plantedKernel exampleRates 1 (1 / 10)) ∧
      reach5 (plantedKernel exampleRates 1 (1 / 10)) < 205 / 10000) ∧
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      reach5 (policyKernel (Function.update exampleRates 0 (1 / 100)) (fun _ => 9 / 10)) <
        reach5 (plantedKernel exampleRates ρ (1 / 10))) ∧
    (835 / 100000 ≤ reach5 (plantedKernel exampleRates 1 (1 / 100)) ∧
      reach5 (plantedKernel exampleRates 1 (1 / 100)) < 845 / 100000) := by
  refine ⟨m7a_br_lt m7a_b_pl_one (by norm_num) (by norm_num), fun ρ h0 h1 => ?_,
    m7a_br_lt m7a_b_pl_two (by norm_num) (by norm_num)⟩
  have hl := m7a_planted_lower ρ h0 h1
  have hm := m7a_b_mu1.2
  have hn : (14930867473 / 10 ^ 12 : ℝ) < 1 - (1 - 1 / 2000) ^ 40 := by norm_num
  exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hl)

/-- **§5, on the first row of Table 2:** "A bad candidate is then never rejected. If a blind gate rejected it at f, as
it does a good one, the risk in the first row would be 14.3% and not 15.2%." In a blind round the gate turns down a
bad candidate with chance f = 0.02 instead of 0. Exact value: 0.143303. -/
theorem blind_gate_at_f :
    1425 / 10000 ≤ reach5 (kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
        (fun k _ x => lifecycle x exampleRates (if k = true then exampleRates 3 else 9 / 10))) ∧
      reach5 (kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
        (fun k _ x => lifecycle x exampleRates (if k = true then exampleRates 3 else 9 / 10))) < 1435 / 10000 := by
  exact m7a_br_lt m7a_b_blindf (by norm_num) (by norm_num)

/-- **§5, "The average rates do not settle the risk":** "With independent failures at the same average rates, the
mean is the same, and the probability of reaching five is 0.16% and not 15.2%." Every round is alike, with no blind
round, and detection is the average 0.9 × (1 − 0.05). Only the 0.16% is stated. The mean is not stated here
(milestone 4, `mean_ignores_dependence`: two processes with the same mean at the start and the same p₀ and p₁ have
the same mean), and neither is "about a hundredfold". Exact value: 0.0015568. -/
theorem independent_failures :
    155 / 100000 ≤ reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10 * (1 - 1 / 20))) ∧
      reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10 * (1 - 1 / 20))) < 165 / 100000 := by
  exact m7a_br_lt m7a_b_s0avg (by norm_num) (by norm_num)

/-- **§6, "The known product form … is not the whole risk":** "If ordinary failures and the common ones were separate
causes, the risk in the example would be 1 − (1 − 0.0999)(1 − 0.00029) = 10.0%." 0.0999 is the floor (7) (milestone 4,
`example_floor`), and 0.00029 the risk with no blind round. Exact values: 0.00028649 and 0.100202. -/
theorem product_form :
    let r₀ := reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10))
    (285 / 1000000 ≤ r₀ ∧ r₀ < 295 / 1000000) ∧
    (995 / 10000 ≤ 1 - (1 - floor7 100 5 40 (5 / 100) (5049 / 250000)) * (1 - r₀) ∧
      1 - (1 - floor7 100 5 40 (5 / 100) (5049 / 250000)) * (1 - r₀) < 1005 / 10000) := by
  dsimp only
  have hr := m7a_b_s0
  have hF := m7a_floor_bracket 100 (5 / 100) (5049 / 250000) (525799371 / 10 ^ 10) (525799372 / 10 ^ 10)
    (9985 / 100000) (9995 / 100000) (by norm_num) m7a_pi_ex.1 m7a_pi_ex.2 (by norm_num) (by norm_num) (by norm_num)
  generalize floor7 100 5 40 (5 / 100) (5049 / 250000) = F at hF ⊢
  generalize reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10)) = r at hr ⊢
  obtain ⟨a, b⟩ := hr
  obtain ⟨F1, F2⟩ := hF
  have m1 : (1 - F) * (1 - r) ≤ (1 - 9985 / 100000) * (1 - 285 / 1000000) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have m2 : (1 - 9995 / 100000) * (1 - 295 / 1000000) ≤ (1 - F) * (1 - r) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **§6: "If every normal round wiped the count to zero, the risk would be 11.7%."** In a round that is not blind
every role ends good; a blind round is as in the example. Exact value: 0.117334. -/
theorem wipe_risk :
    1165 / 10000 ≤ reach5 (kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
        (fun k _ x => if k = true then lifecycle x exampleRates 0 else 0)) ∧
      reach5 (kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
        (fun k _ x => if k = true then lifecycle x exampleRates 0 else 0)) < 1175 / 10000 := by
  exact m7a_br_lt m7a_b_wipe (by norm_num) (by norm_num)

/-- **§6: "if all roles shared one fate, π₅ would be, in the example, 2.0% and not 5.3%."** If in a blind round all 100
roles end bad together with chance q and good together otherwise, the chance of at least five bad roles is q, for any
q; in the example q = fη + (1 − fη)μ = 0.020196 (milestone 4, `example_q`), 2.0% to one place. With independent roles
it is π₅ = P(Bin(100, q) ≥ 5), 5.3% to one place (5.26% in milestone 4, `example_floor`). -/
theorem shared_fate (q : ℝ) :
    (∑ x : Roles 100, if 5 ≤ count x then
        (if x = (fun _ => true) then q else if x = (fun _ => false) then 1 - q else 0) else 0) = q ∧
    (195 / 10000 ≤ qOf (2 / 100) (2 / 100) (1 / 100) ∧ qOf (2 / 100) (2 / 100) (1 / 100) < 205 / 10000) ∧
    (525 / 10000 ≤ binTail 100 5 (qOf (2 / 100) (2 / 100) (1 / 100)) ∧
      binTail 100 5 (qOf (2 / 100) (2 / 100) (1 / 100)) < 535 / 10000) := by
  have hq : qOf (2 / 100) (2 / 100) (1 / 100) = 5049 / 250000 := by norm_num [qOf]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single (fun _ => true)]
    · have hc : count (fun _ : Fin 100 => true) = 100 := by simp [count]
      rw [hc, if_pos (by norm_num), if_pos rfl]
    · intro x _ hx
      by_cases h0 : x = fun _ => false
      · have hc : count x = 0 := by subst h0; simp [count]
        rw [hc, if_neg (by norm_num)]
      · rw [if_neg hx, if_neg h0]
        simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [hq]
    constructor <;> norm_num
  · rw [hq]
    exact m7a_br_lt m7a_pi_ex (by norm_num) (by norm_num)

/-- **§6, "What these numbers rest on", item 3:** "If one draw made all 40 rounds blind together, with probability 5%,
the risk would be 5.0% and not 15.2%." With chance 0.95 no round is blind, and with 0.05 every round is. Exact
value: 0.0502722. -/
theorem one_draw :
    495 / 10000 ≤ (1 - 1 / 20) * reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10)) +
        1 / 20 * reach5 (policyKernel (Function.update exampleRates 5 1) (fun _ => 9 / 10)) ∧
      (1 - 1 / 20) * reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10)) +
        1 / 20 * reach5 (policyKernel (Function.update exampleRates 5 1) (fun _ => 9 / 10)) < 505 / 10000 := by
  have h0 := m7a_b_s0
  have h1 := m7a_b_s1
  generalize reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10)) = x0 at h0 ⊢
  generalize reach5 (policyKernel (Function.update exampleRates 5 1) (fun _ => 9 / 10)) = x1 at h1 ⊢
  obtain ⟨a0, b0⟩ := h0
  obtain ⟨a1, b1⟩ := h1
  constructor <;> linarith

/-- **§6, after Table 3:** "Changing ν instead … matters little here: from 0.1 to 0.4 the risk goes from 16.1% to
13.6%, since few roles are bad." The reason is not stated. Exact values: 0.160874 and 0.136278. -/
theorem nu_changed :
    (1605 / 10000 ≤ reach5 (policyKernel (Function.update exampleRates 1 (1 / 10)) (fun _ => 9 / 10)) ∧
      reach5 (policyKernel (Function.update exampleRates 1 (1 / 10)) (fun _ => 9 / 10)) < 1615 / 10000) ∧
    (1355 / 10000 ≤ reach5 (policyKernel (Function.update exampleRates 1 (4 / 10)) (fun _ => 9 / 10)) ∧
      reach5 (policyKernel (Function.update exampleRates 1 (4 / 10)) (fun _ => 9 / 10)) < 1365 / 10000) := by
  exact ⟨m7a_br_lt m7a_b_nu1 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_nu4 (by norm_num) (by norm_num)⟩

/-- **Corollary 6.1(c), care in the example.** The kernel: a good parent's candidate is bad with chance `μN` in a
round that is not blind, where the gate turns down a remaining defect with chance `dN`, and with chance `μB` in a
blind round, where the gate turns down none; a bad parent's role is as in the example (detection 0.9, and 0 when
blind). -/
def careKernel (μN dN μB : ℝ) : ℕ → ℕ → ℕ → ℝ :=
  kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
    (fun k _ x => if x = true then lifecycle true exampleRates (if k = true then 0 else 9 / 10)
      else if k = true then lifecycle false (Function.update exampleRates 0 μB) 0
      else lifecycle false (Function.update exampleRates 0 μN) dN)

theorem m7a_update_cast (vQ : Rates ℚ) (j : Fin 6) (c : ℚ) :
    Function.update (fun i => (vQ i : ℝ)) j (c : ℝ) = fun i => ((Function.update vQ j c i : ℚ) : ℝ) := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- The chances of `careKernel`, rational: kind of round `k`, parent `x`. -/
def m7a_careP (μN dN μB : ℚ) (k x : Bool) : ℚ :=
  if x = true then lifecycle true m7a_vQ_ex (if k = true then 0 else 9 / 10)
  else if k = true then lifecycle false (Function.update m7a_vQ_ex 0 μB) 0
  else lifecycle false (Function.update m7a_vQ_ex 0 μN) dN

/-- The rational twin of `careKernel`. -/
def m7a_careQ (μN dN μB : ℚ) : ℕ → ℕ → ℚ :=
  m7a_compQ [(1 - 5 / 100, m7a_careP μN dN μB false false, m7a_careP μN dN μB false true),
    (5 / 100, m7a_careP μN dN μB true false, m7a_careP μN dN μB true true)]

theorem m7a_care_restrict (μN dN μB : ℝ) (μNQ dNQ μBQ : ℚ) (h1 : μN = (μNQ : ℝ)) (h2 : dN = (dNQ : ℝ))
    (h3 : μB = (μBQ : ℝ)) (t s s' : ℕ) :
    restrictBelow 5 (careKernel μN dN μB) t s s' = (m7a_careQ μNQ dNQ μBQ s s' : ℝ) := by
  subst h1 h2 h3
  have e5 : exampleRates 5 = ((5 / 100 : ℚ) : ℝ) := by norm_num [exampleRates]
  unfold careKernel
  rw [e5, m7a_v_ex]
  refine m7a_kind1_restrict (5 / 100) _ (m7a_careP μNQ dNQ μBQ) ?_ t s s'
  intro k x
  cases k <;> cases x <;> simp [m7a_careP, m7a_update_cast, ← m7a_lifecycle_cast]

/-- Chains of 40 rounds on counts 0 to 4, rational (for the proofs only). -/
def m7a_R_care1 : ℚ := 1 - m7a_massAltQ (m7a_careQ (2 / 1000) (9 / 10) (2 / 1000)) (m7a_careQ (2 / 1000) (9 / 10) (2 / 1000)) 40 0

/-- See `m7a_R_care1`. -/
def m7a_R_care2 : ℚ := 1 - m7a_massAltQ (m7a_careQ (2 / 1000) (9 / 10) (2 / 100)) (m7a_careQ (2 / 1000) (9 / 10) (2 / 100)) 40 0

/-- See `m7a_R_care1`. -/
def m7a_R_care3 : ℚ := 1 - m7a_massAltQ (m7a_careQ (2 / 1000) 0 (2 / 1000)) (m7a_careQ (2 / 1000) 0 (2 / 1000)) 40 0

/-- See `m7a_R_care1`. -/
def m7a_R_care4 : ℚ := 1 - m7a_massAltQ (m7a_careQ (2 / 1000) 0 (2 / 100)) (m7a_careQ (2 / 1000) 0 (2 / 100)) 40 0

theorem m7a_q_care1 : (20822500 / 10 ^ 12 : ℚ) ≤ m7a_R_care1 ∧ m7a_R_care1 ≤ 20822501 / 10 ^ 12 := by
  decide +kernel

theorem m7a_q_care2 : (123943032266 / 10 ^ 12 : ℚ) ≤ m7a_R_care2 ∧ m7a_R_care2 ≤ 123943032267 / 10 ^ 12 := by
  decide +kernel

theorem m7a_q_care3 : (328838241 / 10 ^ 12 : ℚ) ≤ m7a_R_care3 ∧ m7a_R_care3 ≤ 328838242 / 10 ^ 12 := by
  decide +kernel

theorem m7a_q_care4 : (149518975398 / 10 ^ 12 : ℚ) ≤ m7a_R_care4 ∧ m7a_R_care4 ≤ 149518975399 / 10 ^ 12 := by
  decide +kernel

theorem m7a_e_care (μN dN μB : ℝ) (μNQ dNQ μBQ : ℚ) (h1 : μN = (μNQ : ℝ)) (h2 : dN = (dNQ : ℝ))
    (h3 : μB = (μBQ : ℝ)) :
    reach5 (careKernel μN dN μB) = ((1 - m7a_massAltQ (m7a_careQ μNQ dNQ μBQ) (m7a_careQ μNQ dNQ μBQ) 40 0 : ℚ) : ℝ) :=
  m7a_reach_const _ _ (fun t s s' => m7a_care_restrict μN dN μB μNQ dNQ μBQ h1 h2 h3 t s s')

theorem m7a_b_care1 : (20822500 / 10 ^ 12 : ℝ) ≤ reach5 (careKernel (2 / 1000) (9 / 10) (2 / 1000)) ∧
    reach5 (careKernel (2 / 1000) (9 / 10) (2 / 1000)) ≤ 20822501 / 10 ^ 12 := by
  have := m7a_cast_bracket (m7a_e_care (2 / 1000) (9 / 10) (2 / 1000) (2 / 1000) (9 / 10) (2 / 1000) (by norm_num) (by norm_num) (by norm_num))
    m7a_q_care1
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_b_care2 : (123943032266 / 10 ^ 12 : ℝ) ≤ reach5 (careKernel (2 / 1000) (9 / 10) (2 / 100)) ∧
    reach5 (careKernel (2 / 1000) (9 / 10) (2 / 100)) ≤ 123943032267 / 10 ^ 12 := by
  have := m7a_cast_bracket (m7a_e_care (2 / 1000) (9 / 10) (2 / 100) (2 / 1000) (9 / 10) (2 / 100) (by norm_num) (by norm_num) (by norm_num))
    m7a_q_care2
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_b_care3 : (328838241 / 10 ^ 12 : ℝ) ≤ reach5 (careKernel (2 / 1000) 0 (2 / 1000)) ∧
    reach5 (careKernel (2 / 1000) 0 (2 / 1000)) ≤ 328838242 / 10 ^ 12 := by
  have := m7a_cast_bracket (m7a_e_care (2 / 1000) 0 (2 / 1000) (2 / 1000) 0 (2 / 1000) (by norm_num) (by norm_num) (by norm_num))
    m7a_q_care3
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem m7a_b_care4 : (149518975398 / 10 ^ 12 : ℝ) ≤ reach5 (careKernel (2 / 1000) 0 (2 / 100)) ∧
    reach5 (careKernel (2 / 1000) 0 (2 / 100)) ≤ 149518975399 / 10 ^ 12 := by
  have := m7a_cast_bracket (m7a_e_care (2 / 1000) 0 (2 / 100) (2 / 1000) 0 (2 / 100) (by norm_num) (by norm_num) (by norm_num))
    m7a_q_care4
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- **Corollary 6.1(c):** "let a good parent remove each of its defects with probability 0.9, independently of the
gate, which still catches 0.9 of the rest in normal rounds. The risk is then 0.002%. The same care, absent in blind
rounds, gives 12.4%. If the parent removes exactly the defects that a working gate would reject, the figures are 0.03%
and 15.0%." Care leaves a defect rate of 0.002; "absent in blind rounds" is 0.02 there; "exactly the defects that a
working gate would reject" leaves the gate nothing to catch of a good parent's defects (d = 0 for them). Exact values:
0.0000208, 0.123943, 0.000329, 0.149519. -/
theorem care_6_1c :
    (15 / 1000000 ≤ reach5 (careKernel (2 / 1000) (9 / 10) (2 / 1000)) ∧
      reach5 (careKernel (2 / 1000) (9 / 10) (2 / 1000)) < 25 / 1000000) ∧
    (1235 / 10000 ≤ reach5 (careKernel (2 / 1000) (9 / 10) (2 / 100)) ∧
      reach5 (careKernel (2 / 1000) (9 / 10) (2 / 100)) < 1245 / 10000) ∧
    (25 / 100000 ≤ reach5 (careKernel (2 / 1000) 0 (2 / 1000)) ∧
      reach5 (careKernel (2 / 1000) 0 (2 / 1000)) < 35 / 100000) ∧
    (1495 / 10000 ≤ reach5 (careKernel (2 / 1000) 0 (2 / 100)) ∧
      reach5 (careKernel (2 / 1000) 0 (2 / 100)) < 1505 / 10000) := by
  exact ⟨m7a_br_lt m7a_b_care1 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_care2 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_care3 (by norm_num) (by norm_num),
    m7a_br_lt m7a_b_care4 (by norm_num) (by norm_num)⟩

/-- The expected number of candidates turned down in a round with a mean of `m` bad roles of 100: a candidate of a
parent of kind `x` is turned down if bad, with the detection `d` averaged over the kind of round, and if good, with
chance f. -/
def rejections (v : Rates ℝ) (d m : ℝ) : ℝ :=
  (100 - m) * (candBad false v * ((1 - v 5) * d) + (1 - candBad false v) * v 3) +
    m * (candBad true v * ((1 - v 5) * d) + (1 - candBad true v) * v 3)

/-! ### Lemmas of half A: the limits of `concealment` -/

theorem m7a_meanPath_closed (N b₀ a b : ℝ) (h : 1 - (b - a) ≠ 0) (t : ℕ) :
    meanPath N b₀ (fun _ => a) (fun _ => b) t =
      N * a / (1 - (b - a)) + (b - a) ^ t * (b₀ - N * a / (1 - (b - a))) := by
  induction t with
  | zero => simp [meanPath]
  | succ t ih =>
    rw [meanPath, ih]
    field_simp
    ring

theorem m7a_meanPath_tendsto (N b₀ a b : ℝ) (h0 : 0 ≤ b - a) (h1 : b - a < 1) :
    Filter.Tendsto (meanPath N b₀ (fun _ => a) (fun _ => b)) Filter.atTop (nhds (N * a / (1 - (b - a)))) := by
  have e : meanPath N b₀ (fun _ => a) (fun _ => b) =
      fun t => N * a / (1 - (b - a)) + (b - a) ^ t * (b₀ - N * a / (1 - (b - a))) :=
    funext (m7a_meanPath_closed N b₀ a b (by linarith))
  rw [e]
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have := (hp.mul_const (b₀ - N * a / (1 - (b - a)))).const_add (N * a / (1 - (b - a)))
  simpa using this

/-- The rejections at the mean count converge, to the rejections at the long-run mean. -/
theorem m7a_rejections_limit (v : Rates ℝ) (d : ℝ)
    (h0 : 0 ≤ ((1 - v 5) * lifecycle true v d + v 5 * lifecycle true v 0) -
      ((1 - v 5) * lifecycle false v d + v 5 * lifecycle false v 0))
    (h1 : ((1 - v 5) * lifecycle true v d + v 5 * lifecycle true v 0) -
      ((1 - v 5) * lifecycle false v d + v 5 * lifecycle false v 0) < 1) :
    Filter.Tendsto (fun t => rejections v d (policyMean v (fun _ => d) t)) Filter.atTop
      (nhds (rejections v d (100 * ((1 - v 5) * lifecycle false v d + v 5 * lifecycle false v 0) /
        (1 - (((1 - v 5) * lifecycle true v d + v 5 * lifecycle true v 0) -
          ((1 - v 5) * lifecycle false v d + v 5 * lifecycle false v 0)))))) := by
  have hm := m7a_meanPath_tendsto 100 25 _ _ h0 h1
  have e : policyMean v (fun _ => d) = meanPath 100 25
      (fun _ => (1 - v 5) * lifecycle false v d + v 5 * lifecycle false v 0)
      (fun _ => (1 - v 5) * lifecycle true v d + v 5 * lifecycle true v 0) := by
    unfold policyMean
    rfl
  have hc : Continuous (rejections v d) := by
    unfold rejections
    fun_prop
  have := (hc.tendsto _).comp hm
  rw [← e] at this
  exact this

/-- **Care and concealment are opposite in this model** (§6): "If it buys concealment, so that detection of bad
candidates falls from 0.9 to, say, 0.6 while μ stays at 2%, the mean after 40 rounds is 1.35 and the risk of reaching
five is 47.2%. … The fall in the number of charges does not by itself separate the two, since both lower it (in the
example from 3.9 rejections a round to 3.0 with care and 3.7 with concealment)." The rejections are those of a round
at the long-run mean (`check/attack_prop6.py`, `charges`): the expected number converges, to 3.9, 3.0 (μ = 1%) and
3.7 (d = 0.6). Exact values: 1.349366, 0.471788, 3.911689, 2.965113, 3.678878. -/
theorem concealment :
    (1345 / 1000 ≤ policyMean exampleRates (fun _ => 6 / 10) 40 ∧ policyMean exampleRates (fun _ => 6 / 10) 40 < 1355 / 1000) ∧
    (4715 / 10000 ≤ reach5 (policyKernel exampleRates (fun _ => 6 / 10)) ∧
      reach5 (policyKernel exampleRates (fun _ => 6 / 10)) < 4725 / 10000) ∧
    (∃ r, Filter.Tendsto (fun t => rejections exampleRates (9 / 10) (policyMean exampleRates (fun _ => 9 / 10) t))
      Filter.atTop (nhds r) ∧ 385 / 100 ≤ r ∧ r < 395 / 100) ∧
    (∃ r, Filter.Tendsto (fun t => rejections (Function.update exampleRates 0 (1 / 100)) (9 / 10)
        (policyMean (Function.update exampleRates 0 (1 / 100)) (fun _ => 9 / 10) t)) Filter.atTop (nhds r) ∧
      295 / 100 ≤ r ∧ r < 305 / 100) ∧
    (∃ r, Filter.Tendsto (fun t => rejections exampleRates (6 / 10) (policyMean exampleRates (fun _ => 6 / 10) t))
      Filter.atTop (nhds r) ∧ 365 / 100 ≤ r ∧ r < 375 / 100) := by
  refine ⟨m7a_br_lt m7a_m_ex6 (by norm_num) (by norm_num), m7a_br_lt m7a_b_ex6 (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · refine ⟨_, m7a_rejections_limit exampleRates (9 / 10)
      (by norm_num [lifecycle, candBad, exampleRates]) (by norm_num [lifecycle, candBad, exampleRates]), ?_, ?_⟩
    · norm_num [rejections, lifecycle, candBad, exampleRates]
    · norm_num [rejections, lifecycle, candBad, exampleRates]
  · rw [m7a_v_mu1]
    refine ⟨_, m7a_rejections_limit _ (9 / 10)
      (by norm_num [lifecycle, candBad, m7a_vQ_mu1]) (by norm_num [lifecycle, candBad, m7a_vQ_mu1]), ?_, ?_⟩
    · norm_num [rejections, lifecycle, candBad, m7a_vQ_mu1]
    · norm_num [rejections, lifecycle, candBad, m7a_vQ_mu1]
  · refine ⟨_, m7a_rejections_limit exampleRates (6 / 10)
      (by norm_num [lifecycle, candBad, exampleRates]) (by norm_num [lifecycle, candBad, exampleRates]), ?_, ?_⟩
    · norm_num [rejections, lifecycle, candBad, exampleRates]
    · norm_num [rejections, lifecycle, candBad, exampleRates]

/-- **The value of care as blind rounds become common** (§6, "What these numbers rest on", item 3): "Halving the
defect rate takes 2.7 points off the risk at s = 1%, 13.7 at 5%, 49.4 at 20%, a greatest 60.0 near 33%, and 16.1 at
70%. Past the peak the risk at 2% is already close to one, while the risk with halved defects still rises (83.9% at
70%). … At s = 33%, care takes off 60.0 points and perfect detection 4.1. The effect needs the blindness to be common:
at s = 5%, with independent misses at the same average rate, the same care takes off 0.15 points, against 13.7 with
blind rounds." And: "at s = 0 perfect detection does better there too." Points are hundredths of the risk; "perfect
detection" is detection 1.00 outside blind rounds; "independent misses at the same average rate" is
`independent_failures` at μ = 2% and 1%: no blind round, and detection the average of s = 5%,
0.9 × (1 − 0.05) = 0.855, as `aos_math.py` computes it. The 13.7 "with blind rounds" is the gain at s = 5% above.
That the gain at 33% is "a greatest" (the best of a grid of whole percentages), and that the risk at 2% is "close to
one", are not stated. Exact values: 2.70962, 13.73087, 49.39745, 59.96961, 16.06990; 0.838913; 4.07920; 0.14809;
at s = 0, 2.95e-8 against 1.48e-5. -/
theorem care_value_over_s :
    let gain := fun s : ℝ => 100 * (reach5 (policyKernel (Function.update exampleRates 5 s) (fun _ => 9 / 10)) -
      reach5 (policyKernel (Function.update (Function.update exampleRates 5 s) 0 (1 / 100)) (fun _ => 9 / 10)))
    (265 / 100 ≤ gain (1 / 100) ∧ gain (1 / 100) < 275 / 100) ∧
    (1365 / 100 ≤ gain (5 / 100) ∧ gain (5 / 100) < 1375 / 100) ∧
    (4935 / 100 ≤ gain (20 / 100) ∧ gain (20 / 100) < 4945 / 100) ∧
    (5995 / 100 ≤ gain (33 / 100) ∧ gain (33 / 100) < 6005 / 100) ∧
    (1605 / 100 ≤ gain (70 / 100) ∧ gain (70 / 100) < 1615 / 100) ∧
    (8385 / 10000 ≤ reach5 (policyKernel (Function.update (Function.update exampleRates 5 (70 / 100)) 0 (1 / 100))
        (fun _ => 9 / 10)) ∧
      reach5 (policyKernel (Function.update (Function.update exampleRates 5 (70 / 100)) 0 (1 / 100))
        (fun _ => 9 / 10)) < 8395 / 10000) ∧
    (405 / 100 ≤ 100 * (reach5 (policyKernel (Function.update exampleRates 5 (33 / 100)) (fun _ => 9 / 10)) -
        reach5 (policyKernel (Function.update exampleRates 5 (33 / 100)) (fun _ => 1))) ∧
      100 * (reach5 (policyKernel (Function.update exampleRates 5 (33 / 100)) (fun _ => 9 / 10)) -
        reach5 (policyKernel (Function.update exampleRates 5 (33 / 100)) (fun _ => 1))) < 415 / 100) ∧
    (145 / 1000 ≤ 100 * (reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10 * (1 - 1 / 20))) -
        reach5 (policyKernel (Function.update (Function.update exampleRates 5 0) 0 (1 / 100))
          (fun _ => 9 / 10 * (1 - 1 / 20)))) ∧
      100 * (reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10 * (1 - 1 / 20))) -
        reach5 (policyKernel (Function.update (Function.update exampleRates 5 0) 0 (1 / 100))
          (fun _ => 9 / 10 * (1 - 1 / 20)))) < 155 / 1000) ∧
    reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 1)) <
      reach5 (policyKernel (Function.update (Function.update exampleRates 5 0) 0 (1 / 100)) (fun _ => 9 / 10)) := by
  dsimp only
  have h0 := m7a_b_ss1
  have h1 := m7a_b_ss1mu1
  have h2 := m7a_b_ss5
  have h3 := m7a_b_ss5mu1
  have h4 := m7a_b_ss20
  have h5 := m7a_b_ss20mu1
  have h6 := m7a_b_ss33
  have h7 := m7a_b_ss33mu1
  have h8 := m7a_b_ss70
  have h9 := m7a_b_ss70mu1
  have h10 := m7a_b_ss33d1
  have h11 := m7a_b_s0avg
  have h12 := m7a_b_s0mu1avg
  have h13 := m7a_b_s0d1
  have h14 := m7a_b_s0mu1
  generalize reach5 (policyKernel (Function.update exampleRates 5 (1 / 100)) (fun _ => 9 / 10)) = x0 at h0 ⊢
  generalize reach5 (policyKernel (Function.update (Function.update exampleRates 5 (1 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) = x1 at h1 ⊢
  generalize reach5 (policyKernel (Function.update exampleRates 5 (5 / 100)) (fun _ => 9 / 10)) = x2 at h2 ⊢
  generalize reach5 (policyKernel (Function.update (Function.update exampleRates 5 (5 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) = x3 at h3 ⊢
  generalize reach5 (policyKernel (Function.update exampleRates 5 (20 / 100)) (fun _ => 9 / 10)) = x4 at h4 ⊢
  generalize reach5 (policyKernel (Function.update (Function.update exampleRates 5 (20 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) = x5 at h5 ⊢
  generalize reach5 (policyKernel (Function.update exampleRates 5 (33 / 100)) (fun _ => 9 / 10)) = x6 at h6 ⊢
  generalize reach5 (policyKernel (Function.update (Function.update exampleRates 5 (33 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) = x7 at h7 ⊢
  generalize reach5 (policyKernel (Function.update exampleRates 5 (70 / 100)) (fun _ => 9 / 10)) = x8 at h8 ⊢
  generalize reach5 (policyKernel (Function.update (Function.update exampleRates 5 (70 / 100)) 0 (1 / 100)) (fun _ => 9 / 10)) = x9 at h9 ⊢
  generalize reach5 (policyKernel (Function.update exampleRates 5 (33 / 100)) (fun _ => 1)) = x10 at h10 ⊢
  generalize reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10 * (1 - 1 / 20))) = x11 at h11 ⊢
  generalize reach5 (policyKernel (Function.update (Function.update exampleRates 5 0) 0 (1 / 100)) (fun _ => 9 / 10 * (1 - 1 / 20))) = x12 at h12 ⊢
  generalize reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 1)) = x13 at h13 ⊢
  generalize reach5 (policyKernel (Function.update (Function.update exampleRates 5 0) 0 (1 / 100)) (fun _ => 9 / 10)) = x14 at h14 ⊢
  obtain ⟨a0, b0⟩ := h0
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  obtain ⟨a3, b3⟩ := h3
  obtain ⟨a4, b4⟩ := h4
  obtain ⟨a5, b5⟩ := h5
  obtain ⟨a6, b6⟩ := h6
  obtain ⟨a7, b7⟩ := h7
  obtain ⟨a8, b8⟩ := h8
  obtain ⟨a9, b9⟩ := h9
  obtain ⟨a10, b10⟩ := h10
  obtain ⟨a11, b11⟩ := h11
  obtain ⟨a12, b12⟩ := h12
  obtain ⟨a13, b13⟩ := h13
  obtain ⟨a14, b14⟩ := h14
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- **Corollary 6.1(b), the 50 roles:** "A fallback with η below q, used for more roles, does not raise the certified
floor, which is the larger of (7) with Bin(N − k, q) for k roles on the fallback and (7) with q = η. In the example it
falls from 9.99% with no role on the fallback and stops falling at 0.68%, from 50 roles on." With q = 0.020196 and
η = 0.01, s = 0.05, h = 5 and T = 40: the certified floor falls strictly from k = 0 to k = 50, and from k = 50 to 100 it
is (7) with q = η (0.68%, milestone 4's `example_floor`). (`floor_k.py`.) And the computational record: "In exact
arithmetic, (7) is 0.727% with Bin(51, q) and 0.667% with Bin(50, q), against 0.684% with q = η." Exact values:
0.0072708, 0.0066695, 0.0068417. -/
theorem fifty_roles :
    let F : ℕ → ℝ := fun k => max (floor7 (100 - k) 5 40 (5 / 100) (5049 / 250000)) (floor7 100 5 40 (5 / 100) (1 / 100))
    (∀ k < 50, F (k + 1) < F k) ∧ (∀ k, 50 ≤ k → k ≤ 100 → F k = floor7 100 5 40 (5 / 100) (1 / 100)) ∧
    (7265 / 1000000 ≤ floor7 51 5 40 (5 / 100) (5049 / 250000) ∧
      floor7 51 5 40 (5 / 100) (5049 / 250000) < 7275 / 1000000) ∧
    (6665 / 1000000 ≤ floor7 50 5 40 (5 / 100) (5049 / 250000) ∧
      floor7 50 5 40 (5 / 100) (5049 / 250000) < 6675 / 1000000) ∧
    (6835 / 1000000 ≤ floor7 100 5 40 (5 / 100) (1 / 100) ∧ floor7 100 5 40 (5 / 100) (1 / 100) < 6845 / 1000000) := by
  dsimp only
  have hq0 : (0 : ℝ) < 5049 / 250000 := by norm_num
  have hq1 : (5049 / 250000 : ℝ) < 1 := by norm_num
  have F51 := m7a_floor_bracket 51 (5 / 100) (5049 / 250000) (36483278 / 10 ^ 10) (36483279 / 10 ^ 10)
    (7265 / 1000000) (7275 / 1000000) (by norm_num) m7a_pi_n51.1 m7a_pi_n51.2 (by norm_num) (by norm_num) (by norm_num)
  have F50 := m7a_floor_bracket 50 (5 / 100) (5049 / 250000) (33456195 / 10 ^ 10) (33456196 / 10 ^ 10)
    (6665 / 1000000) (6675 / 1000000) (by norm_num) m7a_pi_n50.1 m7a_pi_n50.2 (by norm_num) (by norm_num) (by norm_num)
  have Fe := m7a_floor_bracket 100 (5 / 100) (1 / 100) (34323215 / 10 ^ 10) (34323216 / 10 ^ 10)
    (6835 / 1000000) (6845 / 1000000) (by norm_num) m7a_pi_eta.1 m7a_pi_eta.2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun k hk => ?_, fun k hk1 hk2 => ?_, F51, F50, Fe⟩
  · have hlt := m7a_floor7_lt (100 - (k + 1)) (by omega) _ hq0 hq1
    rw [show 100 - (k + 1) + 1 = 100 - k by omega] at hlt
    have hge := m7a_floor7_mono 51 (100 - k) (by omega) _ hq0.le hq1.le
    have h51 := F51.1
    have he := Fe.2
    generalize floor7 100 5 40 (5 / 100) (1 / 100) = E at he ⊢
    generalize floor7 51 5 40 (5 / 100) (5049 / 250000) = A at h51 hge
    generalize floor7 (100 - (k + 1)) 5 40 (5 / 100) (5049 / 250000) = a1 at hlt ⊢
    generalize floor7 (100 - k) 5 40 (5 / 100) (5049 / 250000) = a0 at hlt hge ⊢
    exact max_lt (lt_of_lt_of_le hlt (le_max_left _ _)) (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  · have hle := m7a_floor7_mono (100 - k) 50 (by omega) _ hq0.le hq1.le
    have h50 := F50.2
    have he := Fe.1
    generalize floor7 100 5 40 (5 / 100) (1 / 100) = E at he ⊢
    generalize floor7 50 5 40 (5 / 100) (5049 / 250000) = B at h50 hle
    generalize floor7 (100 - k) 5 40 (5 / 100) (5049 / 250000) = a at hle ⊢
    exact max_eq_right (by linarith)

/-- **The kernel with exactly `m` of `N` roles drawn at random for the fallback** (§5, after Corollary 5.1): "the
number J of bad parents among them has the hypergeometric law P(J = j) = C(b, j)C(N − b, m − j)/C(N, m). Given J, the
m fallbacks, the N − b − m + J screened roles with a good parent and the b − J with a bad one are three independent
groups, and the kernel is the mixture over J." Fallbacks are bad with chance `η`, screened roles with `p₀` or `p₁` by
the parent. The value is the chance that the next count is `b'`. (Milestone 4's `corollary5_1_random` checks that a
kernel exists, not this formula.) -/
def randomFallbackKernel (N m : ℕ) (η p₀ p₁ : ℝ) (b b' : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ((b.choose j * (N - b).choose (m - j) : ℕ) : ℝ) / (N.choose m : ℝ) *
    ∑ i ∈ Finset.range (b' + 1), binPmf m η i * binConv (N - b - (m - j)) p₀ (b - j) p₁ (b' - i)

/-- The p-quantile of the standard normal law: the least x with Φ(x) ≥ p. -/
def normalQuantile (p : ℝ) : ℝ := sInf {x : ℝ | p ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x}

/-! ### §6. The work requirement of the rivals to care -/

/-- **Expected useful work a role in one round** of the worked example (Corollary 5.1's units: a good candidate 1, a
good fallback `w`, a bad configuration 0). The round starts with `b` bad roles of `N`, and `m` roles, drawn at random,
take the fallback (`m = 0` when none is drawn). A role on the fallback does `w` with chance 1 − η; any other role does
milestone 2's `workNext` for its parent, in a round that is blind (`blind = true`: detection 0) or not. Drawing at
random gives each role the fallback with chance m/N. -/
def roundWork (v : Rates ℝ) (w : ℝ) (N b m : ℕ) (blind : Bool) : ℝ :=
  (m / N : ℝ) * ((1 - v 4) * w) + (1 - (m / N : ℝ)) *
    (((N - b) / N : ℝ) * workNext w false (Function.update v 5 (if blind = true then 1 else 0)) +
      (b / N : ℝ) * workNext w true (Function.update v 5 (if blind = true then 1 else 0)))

end

end AfS

#print axioms AfS.label_cutoffs
#print axioms AfS.label_tails
#print axioms AfS.label_at_quarter
#print axioms AfS.label_retest
#print axioms AfS.iii_label_bounds
#print axioms AfS.iii_label_chances
#print axioms AfS.table2_reach
#print axioms AfS.table3_reach
#print axioms AfS.table4
#print axioms AfS.planted_items
#print axioms AfS.blind_gate_at_f
#print axioms AfS.independent_failures
#print axioms AfS.product_form
#print axioms AfS.wipe_risk
#print axioms AfS.one_draw
#print axioms AfS.nu_changed
#print axioms AfS.care_6_1c
#print axioms AfS.concealment
#print axioms AfS.care_value_over_s
#print axioms AfS.table2_means
#print axioms AfS.table3_means
#print axioms AfS.table3_floors
#print axioms AfS.shared_fate
#print axioms AfS.fifty_roles
