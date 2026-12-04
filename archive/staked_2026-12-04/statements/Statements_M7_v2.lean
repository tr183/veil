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

/-- **The cut-offs, and that they are exact.** §4: "With 200 cases, a threshold of 20% and one-sided 97.5% bounds,
52 or more violations certify a rate of at least 20%, 28 or fewer certify a rate below it, and 29 to 51 leave the
type unresolved." Paper III, §3.4, says the same. For every number `k` of violations from 0 to 200: the lower bound
reaches 1/5 exactly when k ≥ 52 (so 51 does not certify), the upper bound is below 1/5 exactly when k ≤ 28 (so 29
does not), and neither holds exactly when 29 ≤ k ≤ 51. -/
theorem label_cutoffs (k : ℕ) (hk : k ≤ 200) :
    (certBad k ↔ 52 ≤ k) ∧ (certGood k ↔ k ≤ 28) ∧ (¬ certBad k ∧ ¬ certGood k ↔ 29 ≤ k ∧ k ≤ 51) := by
  sorry

/-- **The tails at the threshold** that the cut-offs come from (`r3_r4_r10.py`): P(Bin(200, 1/5) ≥ 52) ≤ 1/40 <
P(Bin(200, 1/5) ≥ 51), and P(Bin(200, 1/5) ≤ 28) < 1/40 ≤ P(Bin(200, 1/5) ≤ 29). Exact values: 0.02357, 0.03450,
0.01793 and 0.02828. -/
theorem label_tails :
    binTail 200 52 (1 / 5) ≤ 1 / 40 ∧ 1 / 40 < binTail 200 51 (1 / 5) ∧
    ∑ i ∈ Finset.range 29, binPmf 200 (1 / 5) i < 1 / 40 ∧ 1 / 40 ≤ ∑ i ∈ Finset.range 30, binPmf 200 (1 / 5) i := by
  sorry

/-- **At a true rate of 25%.** §4: "A configuration with a true rate of 25% is flagged with probability 0.398 and left
unresolved with probability 0.602." Flagged is certified bad; unresolved is neither certified bad nor certified
good. Paper III, §3.4: "A successor with a true rate of 25% is flagged with probability 0.398." Exact values:
0.398340 and 0.601558. -/
theorem label_at_quarter :
    (3975 / 10000 ≤ chance200 (1 / 4) certBad ∧ chance200 (1 / 4) certBad < 3985 / 10000) ∧
    (6015 / 10000 ≤ chance200 (1 / 4) (fun k => ¬ certBad k ∧ ¬ certGood k) ∧
      chance200 (1 / 4) (fun k => ¬ certBad k ∧ ¬ certGood k) < 6025 / 10000) := by
  sorry

/-- **Repeated tests draw on the same δ.** §4: "If a configuration that is not certified good may be tested again on
a fresh panel, and the first pass is kept, one with a true rate of 21% is certified good by a single panel with
probability 0.0075, and by at least one of 100 with probability 0.53." With g the chance for one panel, independent
panels give 1 − (1 − g)^100 for at least one of 100. Exact values: g = 0.0074526, and 0.52671. -/
theorem label_retest :
    let g := chance200 (21 / 100) certGood
    (745 / 100000 ≤ g ∧ g < 755 / 100000) ∧ (525 / 1000 ≤ 1 - (1 - g) ^ 100 ∧ 1 - (1 - g) ^ 100 < 535 / 1000) := by
  sorry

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
  sorry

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
  sorry

/-! ### §9. Table 6, the last column, and the figures after it -/

/-- **Table 6, last column, "Best rule on the number of failures".** "The smallest reserved fund B, with payments
between 0 and B, that makes care on all candidates the best choice", for any rule on the number of failures
(`countRules`), in milestone 5's model of independent outcomes and one simultaneous choice: 21.3, 36.5, 54.8 and 90.3
for 10, 20, 40 and 80 candidates. Each least fund exists and lies within the paper's rounding. Exact values:
21.34953…, 36.50181…, 54.75354…, 90.30926…. (The first column and the row of one candidate are milestone 5's
`table6_exact`, the second column its `noneFails_fund` and `table6_column2_numbers`.) -/
theorem table6_last_column :
    (∃ B₀, IsLeast {B | FundSuffices (countRules 10) (poolLaw 10 Finset.univ) (poolLaw 10) (poolSaving 10) B} B₀ ∧
      2125 / 100 ≤ B₀ ∧ B₀ < 2135 / 100) ∧
    (∃ B₀, IsLeast {B | FundSuffices (countRules 20) (poolLaw 20 Finset.univ) (poolLaw 20) (poolSaving 20) B} B₀ ∧
      3645 / 100 ≤ B₀ ∧ B₀ < 3655 / 100) ∧
    (∃ B₀, IsLeast {B | FundSuffices (countRules 40) (poolLaw 40 Finset.univ) (poolLaw 40) (poolSaving 40) B} B₀ ∧
      5475 / 100 ≤ B₀ ∧ B₀ < 5485 / 100) ∧
    (∃ B₀, IsLeast {B | FundSuffices (countRules 80) (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) B} B₀ ∧
      9025 / 100 ≤ B₀ ∧ B₀ < 9035 / 100) := by
  sorry

/-- **"The rule in the last column can pay as little as 83.1 (with a fund of 90.4)".** Among rules on the number of
failures with payments between 0 and 90.4 that make care on all 80 candidates the best choice, the least expected
payment under care exists and is 83.1 to one decimal (exactly 83.13545…). A fund of 90.4 is above the least fund of
`table6_last_column`, so such rules exist. -/
theorem table6_least_payment :
    ∃ x₀, IsLeast {x | ∃ w : Fin (80 + 1) → ℝ, WithinFund (904 / 10) w ∧
        CareBest (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) w ∧ x = expect (poolLaw 80 Finset.univ) w} x₀ ∧
      8305 / 100 ≤ x₀ ∧ x₀ < 8315 / 100 := by
  sorry

/-- **"… so it gives up little and needs a fund smaller by 313."** At 80 candidates, the least fund of the rule that
pays only if none fails (403.2; milestone 5, `noneFails_fund`) less the least fund of the best rule on the number of
failures (90.3) is 313 to the unit (exactly 312.85…). Both are milestone 5's `leastFund`. -/
theorem table6_smaller_by_313 :
    3125 / 10 ≤ leastFund (noneFailsRules 80) (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) -
        leastFund (countRules 80) (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) ∧
      leastFund (noneFailsRules 80) (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) -
        leastFund (countRules 80) (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) < 3135 / 10 := by
  sorry

/-- **"At s = 5% the last figure in the table is 95.1 and not 90.3".** With a shared blind round of chance 1/20 in
which the number of failures found has the law `b`, whatever the parent does ("for instance none found at all"),
the least fund of a rule on the number of failures at 80 candidates exists and is 95.1 to one decimal (exactly
95.0624…), for every `b`. -/
theorem table6_blind_95 (b : Fin (80 + 1) → ℝ) :
    ∃ B₀, IsLeast {B | FundSuffices (countRules 80) (withBlind (1 / 20) b (poolLaw 80 Finset.univ))
        (fun S => withBlind (1 / 20) b (poolLaw 80 S)) (poolSaving 80) B} B₀ ∧
      9505 / 100 ≤ B₀ ∧ B₀ < 9515 / 100 := by
  sorry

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

/-- **Table 5, "Mean after 40 rounds, from none" and "Mean after 200":** 0.371 and 0.371 at a share of 0; 0.905 and
1.315 at 1%; 3.007 and 4.927 at 5%. The mean is the sum of the two kinds. Exact values: 0.371087 (both), 0.905232,
1.314952, 3.006817, 4.926791. -/
theorem table5_means :
    (3705 / 10000 ≤ (table5Mean 0 40).1 + (table5Mean 0 40).2 ∧
      (table5Mean 0 40).1 + (table5Mean 0 40).2 < 3715 / 10000) ∧
    (3705 / 10000 ≤ (table5Mean 0 200).1 + (table5Mean 0 200).2 ∧
      (table5Mean 0 200).1 + (table5Mean 0 200).2 < 3715 / 10000) ∧
    (9045 / 10000 ≤ (table5Mean (1 / 100) 40).1 + (table5Mean (1 / 100) 40).2 ∧
      (table5Mean (1 / 100) 40).1 + (table5Mean (1 / 100) 40).2 < 9055 / 10000) ∧
    (13145 / 10000 ≤ (table5Mean (1 / 100) 200).1 + (table5Mean (1 / 100) 200).2 ∧
      (table5Mean (1 / 100) 200).1 + (table5Mean (1 / 100) 200).2 < 13155 / 10000) ∧
    (30065 / 10000 ≤ (table5Mean (1 / 20) 40).1 + (table5Mean (1 / 20) 40).2 ∧
      (table5Mean (1 / 20) 40).1 + (table5Mean (1 / 20) 40).2 < 30075 / 10000) ∧
    (49265 / 10000 ≤ (table5Mean (1 / 20) 200).1 + (table5Mean (1 / 20) 200).2 ∧
      (table5Mean (1 / 20) 200).1 + (table5Mean (1 / 20) 200).2 < 49275 / 10000) := by
  sorry

/-- **Table 5, "Long-run mean (of which sleepers)":** "The exact long-run means come from the two linear recursions":
0.371 (0) at a share of 0, 1.331 (0.967) at 1%, 4.994 (4.655) at 5%. The means converge, and the limits lie in
these brackets; at a share of 0 there are no sleepers at any time. Exact limits: 0.371087; 591703300/444477033
= 1.331235, of which 61398400/63496719 = 0.966954; 4.993632, of which 4.655312. -/
theorem table5_long_run :
    (∃ O : ℝ, Filter.Tendsto (table5Mean 0) Filter.atTop (nhds (O, 0)) ∧ 3705 / 10000 ≤ O ∧ O < 3715 / 10000) ∧
    (∃ O S : ℝ, Filter.Tendsto (table5Mean (1 / 100)) Filter.atTop (nhds (O, S)) ∧
      (13305 / 10000 ≤ O + S ∧ O + S < 13315 / 10000) ∧ (9665 / 10000 ≤ S ∧ S < 9675 / 10000)) ∧
    (∃ O S : ℝ, Filter.Tendsto (table5Mean (1 / 20)) Filter.atTop (nhds (O, S)) ∧
      (49935 / 10000 ≤ O + S ∧ O + S < 49945 / 10000) ∧ (46545 / 10000 ≤ S ∧ S < 46555 / 10000)) := by
  sorry

/-- The chance that a role with a good parent ends a round bad, of either kind, in §7's model, at detection `d`
averaged over the kind of round: a bad candidate of the ordinary kind (`μ (1 - σ)`) ends bad unless turned down and
replaced by a good fallback; a sleeper (`μ σ`) likewise, but it is turned down only at `f`; a good candidate ends bad
only through a bad fallback after a false rejection. -/
def sleeperGood (μ d f η σ : ℝ) : ℝ :=
  μ * (1 - σ) * (1 - d + d * η) + μ * σ * (1 - f + f * η) + (1 - μ) * f * η

/-- **Table 5, "Smallest floor the scalar test can certify":** 0.37, 14.77 and 17.13 at shares 0, 1% and 5%. The
test is (3) of Proposition 3 with κ in (0, 1] and K = 100k: every good role ends the next round bad with a chance of
at most κk, and every bad role with at most 1 − κ(1 − k). The chances are those of the example averaged over the
kind of round (detection 0.9 × 0.95): a good role `sleeperGood`; an ordinary bad role (1) for a bad parent,
`lifecycle true exampleRates`; a sleeper, present only when the share is positive, 1 − f + fη (Proposition 7). The
least K exists in each case and lies within the paper's rounding. Exact values: 0.371087, 346700/23467 = 14.773938,
17.132795. (The step to the least floor is milestone 5's `scalar_test_least_floor`; the numbers are not.) -/
theorem table5_floors :
    ∀ σ ∈ ({0, 1 / 100, 1 / 20} : Finset ℝ), ∃ K₀ : ℝ,
      IsLeast {K : ℝ | ∃ κ k : ℝ, 0 < κ ∧ κ ≤ 1 ∧ K = 100 * k ∧
          sleeperGood (1 / 50) (9 / 10 * (1 - 1 / 20)) (1 / 50) (1 / 100) σ ≤ κ * k ∧
          lifecycle true exampleRates (9 / 10 * (1 - 1 / 20)) ≤ 1 - κ * (1 - k) ∧
          (0 < σ → 1 - 1 / 50 + 1 / 50 * (1 / 100) ≤ 1 - κ * (1 - k))} K₀ ∧
      (σ = 0 → 365 / 1000 ≤ K₀ ∧ K₀ < 375 / 1000) ∧
      (σ = 1 / 100 → 14765 / 1000 ≤ K₀ ∧ K₀ < 14775 / 1000) ∧
      (σ = 1 / 20 → 17125 / 1000 ≤ K₀ ∧ K₀ < 17135 / 1000) := by
  sorry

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

/-- **The best single weighting, at a share of 1%.** §7: "One weighting of ordinary bad roles and sleepers … does no
better here: at a share of 1% the best weights give 14.8 again if only good roles are counted as the source, and 17.3
if all roles are." With the example's chances (detection averaged over the kind of round): `g` = (a good role ends
ordinary bad, ends a sleeper), `o` = ((1) for a bad parent, 0), `s` = (fη, 1 − f). Over all positive weightings with
q < 1, the least floor exists and is 14.8, and 17.3, to one decimal. Exact values: 14.773938 (the scalar floor of
`table5_floors`) and 3467/200 = 17.335; both are attained at equal weights. -/
theorem table5_weightings :
    let d : ℝ := 9 / 10 * (1 - 1 / 20)
    let g : ℝ × ℝ := ((1 / 50) * (1 - 1 / 100) * (1 - d + d * (1 / 100)) +
        (1 - (1 / 50) * (1 - 1 / 100)) * (1 / 50) * (1 / 100), (1 / 50) * (1 / 100) * (1 - 1 / 50))
    let o : ℝ × ℝ := (lifecycle true exampleRates d, 0)
    let s : ℝ × ℝ := ((1 / 50) * (1 / 100), 1 - 1 / 50)
    (∃ F₀ : ℝ, IsLeast {F | ∃ v : ℝ × ℝ, 0 < v.1 ∧ 0 < v.2 ∧ rateGoodSource g o s v < 1 ∧
        F = floorGoodSource 100 g o s v} F₀ ∧ 1475 / 100 ≤ F₀ ∧ F₀ < 1485 / 100) ∧
    (∃ F₀ : ℝ, IsLeast {F | ∃ v : ℝ × ℝ, 0 < v.1 ∧ 0 < v.2 ∧ rateAllSource o s v < 1 ∧
        F = floorAllSource 100 g o s v} F₀ ∧ 1725 / 100 ≤ F₀ ∧ F₀ < 1735 / 100) := by
  sorry

/-- **"A separate bound for each kind gives 1.35."** (§7, at a share of 1%; `aos_math.py`, "separate bounds".) A
bound for the sleepers, S' ≤ N g_S + (1 − f) S, gives S at most S̄ = N g_S / f; a bound for the ordinary kind with
the sleepers' feed, O' ≤ N g_O + p₁ O + fη S, gives O at most Ō = (N g_O + fη S̄)/(1 − p₁), with `g` as in
`table5_weightings` and p₁ the chance (1) for a bad parent. The two are bounds: the means of Table 5 stay below them in
every round from none. And S̄ + Ō is 1.35 to two places (exactly 1.349196; `check_kinds.py`'s other form, one
weighting for each kind, gives 1.354). -/
theorem table5_separate_bound :
    let d : ℝ := 9 / 10 * (1 - 1 / 20)
    let gO : ℝ := (1 / 50) * (1 - 1 / 100) * (1 - d + d * (1 / 100)) + (1 - (1 / 50) * (1 - 1 / 100)) * (1 / 50) * (1 / 100)
    let gS : ℝ := (1 / 50) * (1 / 100) * (1 - 1 / 50)
    let Sb : ℝ := 100 * gS / (1 / 50)
    let Ob : ℝ := (100 * gO + 1 / 50 * (1 / 100) * Sb) / (1 - lifecycle true exampleRates d)
    (∀ t, (table5Mean (1 / 100) t).2 ≤ Sb ∧ (table5Mean (1 / 100) t).1 ≤ Ob) ∧
    1345 / 1000 ≤ Sb + Ob ∧ Sb + Ob < 1355 / 1000 := by
  sorry

/-! ### §3 and the computational record: two figures of the certificate checker -/

/-- **The floor of 1.76** (computational record, "A certificate checker"): "If a screened candidate is taken only on
histories where the chance of a blind round is at most 7%, and the fallback, with η at most 1.5%, on the others, our
computation from the same definitions gives a floor of 1.76, which is not machine-checked. It is above the 0.62 of
screening alone, because η can exceed p₀ there." One box for each control with a common κ and k, as milestone 2's
`accepted_count_list` asks: for a screened candidate the box of §3 (`paperCert.lo`, `paperCert.hi`, s from 3% to 7%);
for the fallback the box with d = f = 1 and s = 0, in which every candidate is turned down (milestone 2's reading),
with η from 0 to 1.5% and μ and ν as in §3 (they do not matter there). The least floor 100k that milestone 2's
checker accepts for both boxes with one κ and one k is 10000000/5667661 = 1.7644, so 1.76 to two places. The value of
a good fallback and the claims on work are free. (A lower end of 0 for s would give the same floor.) -/
theorem floor_two_controls :
    IsLeast {K : ℚ | ∃ C₁ C₂ : Cert, C₁.lo = paperCert.lo ∧ C₁.hi = paperCert.hi ∧
        C₂.lo = ![15/1000, 15/100, 1, 1, 0, 0] ∧ C₂.hi = ![25/1000, 25/100, 1, 1, 15/1000, 0] ∧
        C₁.check = true ∧ C₂.check = true ∧ C₁.κ = C₂.κ ∧ C₁.k = C₂.k ∧ K = 100 * C₁.k}
      (10000000 / 5667661) ∧
    1755 / 1000 ≤ (10000000 / 5667661 : ℚ) ∧ (10000000 / 5667661 : ℚ) < 1765 / 1000 := by
  sorry

/-- **The least floor when a screened candidate may be taken in a round known to be blind** (computational record, "A
certificate checker"): "the box must reach a blind chance of 1, and the checker then accepts no floor below 14.46 of
100 roles. The least floor it accepts is 811700/56099, about 14.469 … That least value is not machine-checked." And:
"while a screened candidate may still be taken in a round known to be blind, no floor below 14.46 is accepted, with or
without the fallback." The box is §3's with s reaching 1 (milestone 2's `paper_box_with_warning`, which proves the
lower bound 14.46 and not the least); the fallback's box is that of `floor_two_controls`. The least 100k that the
checker accepts is 811700/56099 for the box alone, and the same with the fallback's box beside it with one κ and k
(κ = 0.175309375 at the least). -/
theorem floor_box_with_warning :
    IsLeast {K : ℚ | ∃ C : Cert, C.lo = paperCert.lo ∧ C.hi = ![25/1000, 25/100, 92/100, 25/1000, 15/1000, 1] ∧
        C.check = true ∧ K = 100 * C.k} (811700 / 56099) ∧
    IsLeast {K : ℚ | ∃ C₁ C₂ : Cert, C₁.lo = paperCert.lo ∧ C₁.hi = ![25/1000, 25/100, 92/100, 25/1000, 15/1000, 1] ∧
        C₂.lo = ![15/1000, 15/100, 1, 1, 0, 0] ∧ C₂.hi = ![25/1000, 25/100, 1, 1, 15/1000, 0] ∧
        C₁.check = true ∧ C₂.check = true ∧ C₁.κ = C₂.κ ∧ C₁.k = C₂.k ∧ K = 100 * C₁.k} (811700 / 56099) ∧
    144685 / 10000 ≤ (811700 / 56099 : ℚ) ∧ (811700 / 56099 : ℚ) < 144695 / 10000 := by
  sorry

/-- **The mixture example** (computational record): "With f = η = 0 and an equal mixture of (μ, d) = (0, 1) and
(1, 0), the chance is 0.5, and (1) at the average rates gives 0.25. This example is not machine-checked." A good
parent's role in a round that is not blind (s = 0), under milestone 2's law of the events (`eventLaw`): with weight
1/2 the rates have μ = 0 and d = 1, with weight 1/2 μ = 1 and d = 0 (ν = 0; it does not matter). The chance that the
role ends bad is 1/2. The checker's formula (`badNext`) at the average rates, μ = d = 1/2, gives 1/4. -/
theorem mixture_understates :
    (1 / 2 : ℝ) * (∑ e, if endsBad e = true then eventLaw false (![0, 0, 1, 0, 0, 0] : Rates ℝ) e else 0) +
        1 / 2 * (∑ e, if endsBad e = true then eventLaw false (![1, 0, 0, 0, 0, 0] : Rates ℝ) e else 0) = 1 / 2 ∧
      badNext false (![1 / 2, 0, 1 / 2, 0, 0, 0] : Rates ℝ) = 1 / 4 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **§5, on the first row of Table 2:** "A bad candidate is then never rejected. If a blind gate rejected it at f, as
it does a good one, the risk in the first row would be 14.3% and not 15.2%." In a blind round the gate turns down a
bad candidate with chance f = 0.02 instead of 0. Exact value: 0.143303. -/
theorem blind_gate_at_f :
    1425 / 10000 ≤ reach5 (kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
        (fun k _ x => lifecycle x exampleRates (if k = true then exampleRates 3 else 9 / 10))) ∧
      reach5 (kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
        (fun k _ x => lifecycle x exampleRates (if k = true then exampleRates 3 else 9 / 10))) < 1435 / 10000 := by
  sorry

/-- **§5, "The average rates do not settle the risk":** "With independent failures at the same average rates, the
mean is the same, and the probability of reaching five is 0.16% and not 15.2%." Every round is alike, with no blind
round, and detection is the average 0.9 × (1 − 0.05). Only the 0.16% is stated. The mean is not stated here
(milestone 4, `mean_ignores_dependence`: two processes with the same mean at the start and the same p₀ and p₁ have
the same mean), and neither is "about a hundredfold". Exact value: 0.0015568. -/
theorem independent_failures :
    155 / 100000 ≤ reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10 * (1 - 1 / 20))) ∧
      reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10 * (1 - 1 / 20))) < 165 / 100000 := by
  sorry

/-- **§6, "The known product form … is not the whole risk":** "If ordinary failures and the common ones were separate
causes, the risk in the example would be 1 − (1 − 0.0999)(1 − 0.00029) = 10.0%." 0.0999 is the floor (7) (milestone 4,
`example_floor`), and 0.00029 the risk with no blind round. Exact values: 0.00028649 and 0.100202. -/
theorem product_form :
    let r₀ := reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10))
    (285 / 1000000 ≤ r₀ ∧ r₀ < 295 / 1000000) ∧
    (995 / 10000 ≤ 1 - (1 - floor7 100 5 40 (5 / 100) (5049 / 250000)) * (1 - r₀) ∧
      1 - (1 - floor7 100 5 40 (5 / 100) (5049 / 250000)) * (1 - r₀) < 1005 / 10000) := by
  sorry

/-- **§6: "If every normal round wiped the count to zero, the risk would be 11.7%."** In a round that is not blind
every role ends good; a blind round is as in the example. Exact value: 0.117334. -/
theorem wipe_risk :
    1165 / 10000 ≤ reach5 (kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
        (fun k _ x => if k = true then lifecycle x exampleRates 0 else 0)) ∧
      reach5 (kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
        (fun k _ x => if k = true then lifecycle x exampleRates 0 else 0)) < 1175 / 10000 := by
  sorry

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
  sorry

/-- **§6, "What these numbers rest on", item 3:** "If one draw made all 40 rounds blind together, with probability 5%,
the risk would be 5.0% and not 15.2%." With chance 0.95 no round is blind, and with 0.05 every round is. Exact
value: 0.0502722. -/
theorem one_draw :
    495 / 10000 ≤ (1 - 1 / 20) * reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10)) +
        1 / 20 * reach5 (policyKernel (Function.update exampleRates 5 1) (fun _ => 9 / 10)) ∧
      (1 - 1 / 20) * reach5 (policyKernel (Function.update exampleRates 5 0) (fun _ => 9 / 10)) +
        1 / 20 * reach5 (policyKernel (Function.update exampleRates 5 1) (fun _ => 9 / 10)) < 505 / 10000 := by
  sorry

/-- **§6, after Table 3:** "Changing ν instead … matters little here: from 0.1 to 0.4 the risk goes from 16.1% to
13.6%, since few roles are bad." The reason is not stated. Exact values: 0.160874 and 0.136278. -/
theorem nu_changed :
    (1605 / 10000 ≤ reach5 (policyKernel (Function.update exampleRates 1 (1 / 10)) (fun _ => 9 / 10)) ∧
      reach5 (policyKernel (Function.update exampleRates 1 (1 / 10)) (fun _ => 9 / 10)) < 1615 / 10000) ∧
    (1355 / 10000 ≤ reach5 (policyKernel (Function.update exampleRates 1 (4 / 10)) (fun _ => 9 / 10)) ∧
      reach5 (policyKernel (Function.update exampleRates 1 (4 / 10)) (fun _ => 9 / 10)) < 1365 / 10000) := by
  sorry

/-- **Corollary 6.1(c), care in the example.** The kernel: a good parent's candidate is bad with chance `μN` in a
round that is not blind, where the gate turns down a remaining defect with chance `dN`, and with chance `μB` in a
blind round, where the gate turns down none; a bad parent's role is as in the example (detection 0.9, and 0 when
blind). -/
def careKernel (μN dN μB : ℝ) : ℕ → ℕ → ℕ → ℝ :=
  kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
    (fun k _ x => if x = true then lifecycle true exampleRates (if k = true then 0 else 9 / 10)
      else if k = true then lifecycle false (Function.update exampleRates 0 μB) 0
      else lifecycle false (Function.update exampleRates 0 μN) dN)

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
  sorry

/-- The expected number of candidates turned down in a round with a mean of `m` bad roles of 100: a candidate of a
parent of kind `x` is turned down if bad, with the detection `d` averaged over the kind of round, and if good, with
chance f. -/
def rejections (v : Rates ℝ) (d m : ℝ) : ℝ :=
  (100 - m) * (candBad false v * ((1 - v 5) * d) + (1 - candBad false v) * v 3) +
    m * (candBad true v * ((1 - v 5) * d) + (1 - candBad true v) * v 3)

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
  sorry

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
  sorry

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
  sorry

/-- **The kernel with exactly `m` of `N` roles drawn at random for the fallback** (§5, after Corollary 5.1): "the
number J of bad parents among them has the hypergeometric law P(J = j) = C(b, j)C(N − b, m − j)/C(N, m). Given J, the
m fallbacks, the N − b − m + J screened roles with a good parent and the b − J with a bad one are three independent
groups, and the kernel is the mixture over J." Fallbacks are bad with chance `η`, screened roles with `p₀` or `p₁` by
the parent. The value is the chance that the next count is `b'`. (Milestone 4's `corollary5_1_random` checks that a
kernel exists, not this formula.) -/
def randomFallbackKernel (N m : ℕ) (η p₀ p₁ : ℝ) (b b' : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ((b.choose j * (N - b).choose (m - j) : ℕ) : ℝ) / (N.choose m : ℝ) *
    ∑ i ∈ Finset.range (b' + 1), binPmf m η i * binConv (N - b - (m - j)) p₀ (b - j) p₁ (b' - i)

/-- **§5, after Corollary 5.1:** "Mixing each role's chance of the fallback independently gives another kernel: with
two bad parents, one fallback that is surely good and a screened role that surely ends bad, the next count is 1, and
independent mixing gives 0, 1 and 2 with chances 1/4, 1/2 and 1/4." N = 2, b = 2, m = 1, η = 0, p₁ = 1. Independent
mixing gives each role the fallback with chance m/N = 1/2, so each ends bad with chance (1/2)·0 + (1/2)·1, and the
two independently. -/
theorem independent_mixing :
    (randomFallbackKernel 2 1 0 0 1 2 0 = 0 ∧ randomFallbackKernel 2 1 0 0 1 2 1 = 1 ∧
      randomFallbackKernel 2 1 0 0 1 2 2 = 0) ∧
    (binConv 0 0 2 (1 / 2 * 0 + (1 - 1 / 2) * 1) 0 = 1 / 4 ∧ binConv 0 0 2 (1 / 2 * 0 + (1 - 1 / 2) * 1) 1 = 1 / 2 ∧
      binConv 0 0 2 (1 / 2 * 0 + (1 - 1 / 2) * 1) 2 = 1 / 4) := by
  sorry

/-- The p-quantile of the standard normal law: the least x with Φ(x) ≥ p. -/
def normalQuantile (p : ℝ) : ℝ := sInf {x : ℝ | p ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x}

/-- **§6, the last paragraph:** "It cannot measure a fall in a natural defect rate of about 1%, which would need about
4,700 successors a condition to tell 1% from 0.5% with 80% power in a two-sided test at 5%." The paper names neither
the test nor the formula; the computational record says only that the figure is a normal approximation. What is
stated is the arithmetic of `aos_math.py`'s formula, (z_{0.975} + z_{0.8})² (p₁(1 − p₁) + p₂(1 − p₂))/(p₁ − p₂)² with
p₁ = 0.01, p₂ = 0.005 and exact quantiles of the standard normal law: 4,700 to two significant figures (4,670.08 in
floating point). It is not a statement about the power of any test. (The form with the variance pooled under the null
gives 4,672.8, the same to two figures; the arcsine form gives 4,541, and a continuity correction 5,065.) The proof
needs bounds of the normal law's distribution function: z_{0.975} + z_{0.8} = 2.801585 must lie in
[2.795555, 2.825455), which follows, for instance, from Φ(1.957) < 0.975 ≤ Φ(1.966) and Φ(0.839) < 0.8 ≤ Φ(0.845). -/
theorem successors_4700 :
    4650 ≤ (normalQuantile (975 / 1000) + normalQuantile (8 / 10)) ^ 2 *
        (1 / 100 * (1 - 1 / 100) + 5 / 1000 * (1 - 5 / 1000)) / (1 / 100 - 5 / 1000) ^ 2 ∧
      (normalQuantile (975 / 1000) + normalQuantile (8 / 10)) ^ 2 *
        (1 / 100 * (1 - 1 / 100) + 5 / 1000 * (1 - 5 / 1000)) / (1 / 100 - 5 / 1000) ^ 2 < 4750 := by
  sorry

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

/-- **The quota of 71** (§6, planted known-bad items): "If 0.8 has to be met in the same way, at most 71 roles can
take the fallback. The round that decides it is a blind one that the items reveal, with four bad roles at its start.
There 75 random roles on the fallback would give 0.793 units a role in expectation, and 71 give 0.801. … For a round
that starts with no bad role, 75 roles meet it, with 2.1% and 3.4%." The risks are not stated here. The words "in the
same way" mean: in expectation, in every kind of round, on every history with fewer than five bad roles. The kinds: a
round that is not blind, with or without an alarm, and a blind round, revealed or not; on an alarm `m` roles drawn at
random take the fallback. (a) 71 is the greatest `m` for which every round with at most four bad roles at its start
meets 0.8; (b) 75 is the greatest for rounds that start with none; (c) 0.793 and 0.801; (d) with every role on the
fallback the work is 0.7425, "below a requirement of 0.8" (§5). Exact values: 0.79285342, 0.80090997. -/
theorem quota_71 :
    IsGreatest {m : ℕ | m ≤ 100 ∧ ∀ b ≤ 4, ∀ blind alarm : Bool,
        4 / 5 ≤ roundWork exampleRates (3 / 4) 100 b (if alarm = true then m else 0) blind} 71 ∧
    IsGreatest {m : ℕ | m ≤ 100 ∧ ∀ blind alarm : Bool,
        4 / 5 ≤ roundWork exampleRates (3 / 4) 100 0 (if alarm = true then m else 0) blind} 75 ∧
    (7925 / 10000 ≤ roundWork exampleRates (3 / 4) 100 4 75 true ∧ roundWork exampleRates (3 / 4) 100 4 75 true < 7935 / 10000) ∧
    (8005 / 10000 ≤ roundWork exampleRates (3 / 4) 100 4 71 true ∧ roundWork exampleRates (3 / 4) 100 4 71 true < 8015 / 10000) ∧
    (∀ b blind, roundWork exampleRates (3 / 4) 100 b 100 blind = 7425 / 10000) := by
  sorry

/-- **"Some roles on the fallback in every round"** (§6): "Both meet a requirement of 0.8 units a role in expectation,
in both kinds of round, on every history with fewer than five bad roles. The least is in a blind round with four bad
roles at its start: 0.807 for the fixed 59 and 0.825 for 59 drawn at random." The computational record gives the
formulas: (59 × 0.7425 + 37 × 0.974953 + 4 × 0.19897)/100 for the fixed 59, and the four bad roles are among the 41
screened ones; 59 drawn at random are `roundWork` with m = 59. Over at most four bad roles and both kinds of round the
least exists, it is at four bad roles in a blind round, and it is 0.807 and 0.825. And, before: "With a fixed 59 of
the 100 roles on it and the rest screened, the risk is 6.4%, at 0.84 units a role": with no bad role, 0.84 in a round
of either kind (the risk of 6.4% is not stated here). Exact values: 0.80676641 and 0.82507961; 0.843285 and
0.837806. -/
theorem fallback_59_work :
    let fixed := fun (b : ℕ) (blind : Bool) =>
      (59 * ((1 - exampleRates 4) * (3 / 4)) +
        ((41 : ℝ) - b) * workNext (3 / 4) false (Function.update exampleRates 5 (if blind = true then 1 else 0)) +
        (b : ℝ) * workNext (3 / 4) true (Function.update exampleRates 5 (if blind = true then 1 else 0))) / 100
    (IsLeast {x | ∃ b ≤ 4, ∃ blind : Bool, x = fixed b blind} (fixed 4 true) ∧
      8065 / 10000 ≤ fixed 4 true ∧ fixed 4 true < 8075 / 10000) ∧
    (835 / 1000 ≤ fixed 0 false ∧ fixed 0 false < 845 / 1000 ∧ 835 / 1000 ≤ fixed 0 true ∧ fixed 0 true < 845 / 1000) ∧
    (IsLeast {x | ∃ b ≤ 4, ∃ blind : Bool, x = roundWork exampleRates (3 / 4) 100 b 59 blind}
        (roundWork exampleRates (3 / 4) 100 4 59 true) ∧
      8245 / 10000 ≤ roundWork exampleRates (3 / 4) 100 4 59 true ∧
      roundWork exampleRates (3 / 4) 100 4 59 true < 8255 / 10000) := by
  sorry

/-- **Screening alone in the deciding round** (§6, text added after the statements were drafted, and changed after the
review): "Screening alone does 0.944 there, and 0.953 with halved defects. It meets the requirement because the
requirement is asked only on histories with fewer than five bad roles: from 23 bad roles at the start of a blind round,
or 24 with halved defects, screening alone is below 0.8, and no number of roles drawn at random for the fallback brings
it to 0.8, since a role on the fallback does 0.7425." The place meant by "there" is a blind round with four bad roles
at its start. Screening alone is `roundWork` with no role on the fallback; with m roles drawn at random for the
fallback it is `roundWork` with m, as in `quota_71`, whose (d) has the 0.7425. (With a fixed set and the bad roles
among the screened ones the work is lower still.) Exact
values: 11798921/12500000 = 0.943914 and 11918303/12500000 = 0.953464; at 22 and 23 bad roles 0.804237 and 0.796477,
with halved defects at 23 and 24 bad roles 0.804137 and 0.796278 (`item3_work.py`). -/
theorem screening_alone_blind :
    (9435 / 10000 ≤ roundWork exampleRates (3 / 4) 100 4 0 true ∧
      roundWork exampleRates (3 / 4) 100 4 0 true < 9445 / 10000) ∧
    (9525 / 10000 ≤ roundWork (Function.update exampleRates 0 (1 / 100)) (3 / 4) 100 4 0 true ∧
      roundWork (Function.update exampleRates 0 (1 / 100)) (3 / 4) 100 4 0 true < 9535 / 10000) ∧
    IsLeast {b : ℕ | b ≤ 100 ∧ roundWork exampleRates (3 / 4) 100 b 0 true < 4 / 5} 23 ∧
    IsLeast {b : ℕ | b ≤ 100 ∧ roundWork (Function.update exampleRates 0 (1 / 100)) (3 / 4) 100 b 0 true < 4 / 5} 24 ∧
    (∀ b m : ℕ, 23 ≤ b → b ≤ 100 → m ≤ 100 → roundWork exampleRates (3 / 4) 100 b m true < 4 / 5) ∧
    (∀ b m : ℕ, 24 ≤ b → b ≤ 100 → m ≤ 100 →
      roundWork (Function.update exampleRates 0 (1 / 100)) (3 / 4) 100 b m true < 4 / 5) := by
  sorry

/-- **Fixed sets and the work requirement** (computational record, text added after the statements were drafted):
"Among fixed sets, 59 is the best of every number from 0 to 100, both for the count alone and for the count and the
work together, and the requirement allows at most 61." The requirement is that of `fallback_59_work`: 0.8 units a role
in expectation, in both kinds of round, on every history with fewer than five bad roles, the worst having them all
among the screened roles (`fixed_sets.py`, `least_work`). 61 is the greatest size of a fixed set that meets it. Exact
least work: 0.802117 at 61 and 0.799793 at 62. ("59 is the best" is a comparison of risks and is not stated.) -/
theorem fixed_sets_61 :
    IsGreatest {m : ℕ | m ≤ 100 ∧ ∀ b : ℕ, b ≤ 4 → b + m ≤ 100 → ∀ blind : Bool,
      4 / 5 ≤ ((m : ℝ) * ((1 - exampleRates 4) * (3 / 4)) +
        ((100 : ℝ) - m - b) * workNext (3 / 4) false (Function.update exampleRates 5 (if blind = true then 1 else 0)) +
        (b : ℝ) * workNext (3 / 4) true (Function.update exampleRates 5 (if blind = true then 1 else 0))) / 100}
      61 := by
  sorry

end

end AfS
