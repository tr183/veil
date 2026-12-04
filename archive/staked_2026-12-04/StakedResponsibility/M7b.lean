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

/-! ### §9. Table 6, the last column, and the figures after it -/

/-! ### Helpers for Table 6 (Proofs_M7b_v2): the law of the count as a convolution -/

/-- The law of the number of `true` roles under independent roles, as a polynomial: the coefficient of `X ^ c` is the
chance of `c`. -/
theorem m7b_count_gen {n : ℕ} (p : Fin n → ℝ) :
    ∑ x : Fin n → Bool, Polynomial.C (indep p x) * Polynomial.X ^ (count x) =
      ∏ i, (Polynomial.C (1 - p i) + Polynomial.C (p i) * Polynomial.X) := by
  classical
  have h : ∏ i, ∑ b : Bool, (if b = true then Polynomial.C (p i) * Polynomial.X else Polynomial.C (1 - p i)) =
      ∑ x : Fin n → Bool, ∏ i, (if x i = true then Polynomial.C (p i) * Polynomial.X else Polynomial.C (1 - p i)) :=
    Fintype.prod_sum (fun i b => if b = true then Polynomial.C (p i) * Polynomial.X else Polynomial.C (1 - p i))
  have h2 : ∀ i, ∑ b : Bool, (if b = true then Polynomial.C (p i) * Polynomial.X else Polynomial.C (1 - p i)) =
      Polynomial.C (1 - p i) + Polynomial.C (p i) * Polynomial.X := by
    intro i
    rw [Fintype.sum_bool, add_comm]
    simp
  simp_rw [h2] at h
  rw [h]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have e : ∀ i, (if x i = true then Polynomial.C (p i) * Polynomial.X else Polynomial.C (1 - p i)) =
      Polynomial.C (if x i = true then p i else 1 - p i) * (if x i = true then Polynomial.X else 1) := by
    intro i
    split_ifs <;> simp
  simp_rw [e]
  rw [Finset.prod_mul_distrib, ← map_prod]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

/-- The coefficients of a binomial power. -/
theorem m7b_coeff_binom (u v : ℝ) (m i : ℕ) :
    ((Polynomial.C u + Polynomial.C v * Polynomial.X) ^ m).coeff i = (m.choose i : ℝ) * v ^ i * u ^ (m - i) := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have e : ∀ k ∈ Finset.range (m + 1),
      ((Polynomial.C v * Polynomial.X) ^ k * Polynomial.C u ^ (m - k) * (m.choose k : Polynomial ℝ)).coeff i =
        if i = k then (m.choose k : ℝ) * v ^ k * u ^ (m - k) else 0 := by
    intro k _
    rw [show (Polynomial.C v * Polynomial.X) ^ k * Polynomial.C u ^ (m - k) * (m.choose k : Polynomial ℝ) =
        Polynomial.C ((m.choose k : ℝ) * v ^ k * u ^ (m - k)) * Polynomial.X ^ k by
      simp only [mul_pow, map_mul, map_pow, map_natCast]; ring]
    rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem m7b_card_le {n : ℕ} (S : Finset (Fin n)) : S.card ≤ n := by
  simpa using Finset.card_le_univ S

/-- **The law of the count with care on `S`** is the convolution of Bin(|S|, 1/50) and Bin(n − |S|, 1/10). -/
theorem m7b_poolLaw_conv (n : ℕ) (S : Finset (Fin n)) (c : Fin (n + 1)) :
    poolLaw n S c = binConv S.card (1 / 50) (n - S.card) (1 / 10) c := by
  classical
  have hgen := m7b_count_gen (fun i : Fin n => if i ∈ S then (1 : ℝ) / 50 else 1 / 10)
  have hprod : ∏ i : Fin n, (Polynomial.C (1 - (if i ∈ S then (1 : ℝ) / 50 else 1 / 10)) +
        Polynomial.C (if i ∈ S then (1 : ℝ) / 50 else 1 / 10) * Polynomial.X) =
      (Polynomial.C (1 - 1 / 50 : ℝ) + Polynomial.C (1 / 50) * Polynomial.X) ^ S.card *
        (Polynomial.C (1 - 1 / 10 : ℝ) + Polynomial.C (1 / 10) * Polynomial.X) ^ (n - S.card) := by
    have e : ∀ i : Fin n, (Polynomial.C (1 - (if i ∈ S then (1 : ℝ) / 50 else 1 / 10)) +
          Polynomial.C (if i ∈ S then (1 : ℝ) / 50 else 1 / 10) * Polynomial.X) =
        if i ∈ S then (Polynomial.C (1 - 1 / 50 : ℝ) + Polynomial.C (1 / 50) * Polynomial.X)
        else (Polynomial.C (1 - 1 / 10 : ℝ) + Polynomial.C (1 / 10) * Polynomial.X) := by
      intro i
      split_ifs <;> rfl
    rw [Finset.prod_congr rfl (fun i _ => e i), Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · simp
    · simp [Finset.filter_not, Finset.card_univ_sdiff]
  have hc := congrArg (fun P : Polynomial ℝ => P.coeff (c : ℕ)) hgen
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
  rw [hprod, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simp only [m7b_coeff_binom] at hc
  unfold poolLaw poolPattern binConv binPmf
  rw [← hc]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : count x = (c : ℕ)
    · simp [h]
    · simp [h, Ne.symm h]

/-! Rational twins of the laws, for the proofs. -/

/-- Twin of `binPmf` in ℚ. -/
def m7bPmfQ (n : ℕ) (a : ℚ) (i : ℕ) : ℚ := (n.choose i : ℚ) * a ^ i * (1 - a) ^ (n - i)

/-- Twin of `binConv` in ℚ. -/
def m7bConvQ (n : ℕ) (a : ℚ) (m : ℕ) (c : ℚ) (G : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (G + 1), m7bPmfQ n a i * m7bPmfQ m c (G - i)

/-- The law of the count when `j` of `n` candidates are without care, in ℚ. -/
def m7bLawQ (n j c : ℕ) : ℚ := m7bConvQ (n - j) (1 / 50) j (1 / 10) c

theorem m7b_poolLaw_Q (n : ℕ) (S : Finset (Fin n)) (c : Fin (n + 1)) :
    poolLaw n S c = (m7bLawQ n (n - S.card) c : ℝ) := by
  rw [m7b_poolLaw_conv, m7bLawQ, Nat.sub_sub_self (m7b_card_le S)]
  simp [binConv, m7bConvQ, binPmf, m7bPmfQ]

theorem m7b_expect_card (n j : ℕ) (hj : j ≤ n) (S : Finset (Fin n)) (hS : S.card = n - j) (w : Fin (n + 1) → ℝ) :
    expect (poolLaw n S) w = ∑ c : Fin (n + 1), (m7bLawQ n j c : ℝ) * w c := by
  unfold expect
  simp_rw [m7b_poolLaw_Q, hS, Nat.sub_sub_self hj]

theorem m7b_saving (n : ℕ) (S : Finset (Fin n)) : poolSaving n S = ((n - S.card : ℕ) : ℝ) := by
  rw [poolSaving, Nat.cast_sub (m7b_card_le S)]

theorem m7b_exists_card (n j : ℕ) (_hj : j ≤ n) : ∃ S : Finset (Fin n), S.card = n - j := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (show n - j ≤ (Finset.univ : Finset (Fin n)).card by simp)
  exact ⟨S, hS⟩

/-- A rule of threshold form: `B` on fewer than `c0` failures, `W` on `c0`, nothing above. -/
def m7bRule (c0 : ℕ) (B W : ℚ) (c : ℕ) : ℚ := if c < c0 then B else if c = c0 then W else 0

theorem m7b_rule_zero (c0 : ℕ) (B W : ℚ) (c : ℕ) (hc : c0 + 1 ≤ c) : m7bRule c0 B W c = 0 := by
  unfold m7bRule
  split_ifs <;> first | rfl | omega

theorem m7b_rule_within (c0 : ℕ) (B W : ℚ) (h : 0 ≤ W ∧ W ≤ B) (c : ℕ) :
    0 ≤ m7bRule c0 B W c ∧ m7bRule c0 B W c ≤ B := by
  unfold m7bRule
  split_ifs
  · exact ⟨h.1.trans h.2, le_refl _⟩
  · exact h
  · exact ⟨le_refl _, h.1.trans h.2⟩

/-- The expectation of a threshold rule, cut to the counts where it pays. -/
theorem m7b_expect_rule (n j c0 : ℕ) (hK : c0 + 1 ≤ n + 1) (B W : ℚ) :
    ∑ c : Fin (n + 1), (m7bLawQ n j c : ℝ) * (m7bRule c0 B W c : ℝ) =
      ((∑ c ∈ Finset.range (c0 + 1), m7bLawQ n j c * m7bRule c0 B W c : ℚ) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun c => (m7bLawQ n j c : ℝ) * (m7bRule c0 B W c : ℝ)) (n + 1)]
  push_cast
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 hK)
  intro c _ hc
  rw [Finset.mem_range, not_lt] at hc
  rw [m7b_rule_zero c0 B W c hc]
  simp

/-- **The least fund for rules on the count, by a threshold rule and a dual certificate.** If the threshold rule
pays between 0 and `B` and makes care on all the best choice (checked on the counts `j` without care), and the dual
weights `y1`, `y2` on `j1` and `j2` candidates without care give the bound `B`, then `B` is the least fund. -/
theorem m7b_lp (n c0 : ℕ) (hK : c0 + 1 ≤ n + 1) (B W : ℚ) (hW : 0 ≤ W ∧ W ≤ B)
    (hcare : ∀ j : Fin (n + 1), ((j : ℕ) : ℚ) ≤
      ∑ c ∈ Finset.range (c0 + 1), m7bLawQ n 0 c * m7bRule c0 B W c -
        ∑ c ∈ Finset.range (c0 + 1), m7bLawQ n j c * m7bRule c0 B W c)
    (j1 j2 : ℕ) (hj1 : j1 ≤ n) (hj2 : j2 ≤ n) (y1 y2 : ℚ) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hpos : 0 < ∑ c ∈ Finset.range (n + 1),
      max (y1 * (m7bLawQ n 0 c - m7bLawQ n j1 c) + y2 * (m7bLawQ n 0 c - m7bLawQ n j2 c)) 0)
    (hdual : B * ∑ c ∈ Finset.range (n + 1),
      max (y1 * (m7bLawQ n 0 c - m7bLawQ n j1 c) + y2 * (m7bLawQ n 0 c - m7bLawQ n j2 c)) 0 ≤
        y1 * j1 + y2 * j2) :
    IsLeast {B' | FundSuffices (countRules n) (poolLaw n Finset.univ) (poolLaw n) (poolSaving n) B'} (B : ℝ) := by
  have huniv : (Finset.univ : Finset (Fin n)).card = n - 0 := by simp
  constructor
  · refine ⟨fun c => (m7bRule c0 B W c : ℝ), Set.mem_univ _, fun c => ⟨?_, ?_⟩, fun S => ?_⟩
    · show (0 : ℝ) ≤ (m7bRule c0 B W c : ℝ)
      exact_mod_cast (m7b_rule_within c0 B W hW c).1
    · show (m7bRule c0 B W c : ℝ) ≤ (B : ℝ)
      exact_mod_cast (m7b_rule_within c0 B W hW c).2
    · have hS := m7b_card_le S
      have h := hcare ⟨n - S.card, by omega⟩
      rw [m7b_expect_card n 0 (Nat.zero_le n) _ huniv, m7b_expect_card n (n - S.card) (Nat.sub_le n _) S
        (by omega), m7b_expect_rule n 0 c0 hK, m7b_expect_rule n (n - S.card) c0 hK, m7b_saving]
      exact_mod_cast h
  · rintro B' ⟨w, -, hw, hc⟩
    obtain ⟨S1, hS1⟩ := m7b_exists_card n j1 hj1
    obtain ⟨S2, hS2⟩ := m7b_exists_card n j2 hj2
    have h1 := hc S1
    have h2 := hc S2
    rw [m7b_saving, hS1, Nat.sub_sub_self hj1, m7b_expect_card n 0 (Nat.zero_le n) _ huniv,
      m7b_expect_card n j1 hj1 S1 hS1] at h1
    rw [m7b_saving, hS2, Nat.sub_sub_self hj2, m7b_expect_card n 0 (Nat.zero_le n) _ huniv,
      m7b_expect_card n j2 hj2 S2 hS2] at h2
    set vQ : ℕ → ℚ := fun c => y1 * (m7bLawQ n 0 c - m7bLawQ n j1 c) + y2 * (m7bLawQ n 0 c - m7bLawQ n j2 c)
      with hvQ
    have hsum : ((y1 * j1 + y2 * j2 : ℚ) : ℝ) ≤ ∑ c : Fin (n + 1), (vQ c : ℝ) * w c := by
      have e : ∑ c : Fin (n + 1), (vQ c : ℝ) * w c =
          (y1 : ℝ) * (∑ c : Fin (n + 1), (m7bLawQ n 0 c : ℝ) * w c - ∑ c : Fin (n + 1), (m7bLawQ n j1 c : ℝ) * w c) +
          (y2 : ℝ) * (∑ c : Fin (n + 1), (m7bLawQ n 0 c : ℝ) * w c - ∑ c : Fin (n + 1), (m7bLawQ n j2 c : ℝ) * w c) := by
        simp only [hvQ, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun c _ => by ring)
      rw [e]
      have a1 : (0 : ℝ) ≤ y1 := by exact_mod_cast hy1
      have a2 : (0 : ℝ) ≤ y2 := by exact_mod_cast hy2
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1 a1, mul_le_mul_of_nonneg_left h2 a2]
    have hle : ∑ c : Fin (n + 1), (vQ c : ℝ) * w c ≤ ∑ c : Fin (n + 1), max (vQ c : ℝ) 0 * B' := by
      apply Finset.sum_le_sum
      intro c _
      obtain ⟨w0, wB⟩ := hw c
      have m0 : (0 : ℝ) ≤ max (vQ c : ℝ) 0 := le_max_right _ _
      have m1 : (vQ c : ℝ) ≤ max (vQ c : ℝ) 0 := le_max_left _ _
      calc (vQ c : ℝ) * w c ≤ max (vQ c : ℝ) 0 * w c := mul_le_mul_of_nonneg_right m1 w0
        _ ≤ max (vQ c : ℝ) 0 * B' := mul_le_mul_of_nonneg_left wB m0
    have hS : ∑ c : Fin (n + 1), max (vQ c : ℝ) 0 = ((∑ c ∈ Finset.range (n + 1), max (vQ c) 0 : ℚ) : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun c => max (vQ c : ℝ) 0) (n + 1)]
      push_cast
      rfl
    rw [← Finset.sum_mul, hS] at hle
    have p' : (0 : ℝ) < ((∑ c ∈ Finset.range (n + 1), max (vQ c) 0 : ℚ) : ℝ) := by exact_mod_cast hpos
    have d' : (B : ℝ) * ((∑ c ∈ Finset.range (n + 1), max (vQ c) 0 : ℚ) : ℝ) ≤ ((y1 * j1 + y2 * j2 : ℚ) : ℝ) := by
      exact_mod_cast hdual
    generalize ((∑ c ∈ Finset.range (n + 1), max (vQ c) 0 : ℚ) : ℝ) = P at hle p' d'
    have key : (B : ℝ) * P ≤ B' * P := by
      rw [mul_comm B' P]
      exact le_trans d' (le_trans hsum hle)
    exact le_of_mul_le_mul_right key p'

/-- The least fund at 10 candidates (column 2's rule), exact. -/
def m7bB10 : ℚ := 122070312500000000/5717704672699547

/-- Its payment on no failure (the fund itself). -/
def m7bW10 : ℚ := 122070312500000000/5717704672699547

/-- The least fund at 20 candidates, exact (`lp80_literals.py`, n = 20). -/
def m7bB20 : ℚ := 9516336146249815865908295973388671875000000000000000000000000000/260708588260648275842200432179187417958368723654352593678222343

/-- The part of it paid on one failure. -/
def m7bW20 : ℚ := 7729864842350800396266522647131299972534179687500000000000000000/260708588260648275842200432179187417958368723654352593678222343

/-- Dual weight on one candidate without care, n = 20. -/
def m7bY1n20 : ℚ := 138444075665385608957278710353/39914406763560187685642629434368

/-- Dual weight on all candidates without care, n = 20. -/
def m7bY2n20 : ℚ := 7955192537578960415337070144803/159657627054240750742570517737472

/-- The least fund at 40 candidates, exact. -/
def m7bB40 : ℚ := 11792040481392672064211733537097217569393067264991877331538846183320856653153896331787109375000000000000000000000000000000000000000/215365817417512966635155044903883941722425423054662950850789912137257170549562792382100953875650180092809120155591991736647393121

/-- The part of it paid on two failures. -/
def m7bW40 : ℚ := 5661474124519235647175111999396189472845157080266505988339316281326318858191370964050292968750000000000000000000000000000000000000/171413609781285830587164219413295382187236561206772552717975644354143462274141814344937493901027694359582769103430360769984659831

/-- Dual weight on one candidate without care, n = 40. -/
def m7bY1n40 : ℚ := 17912037819205739507847259291504059954632074591324663674804061/5186194249798617400303842054277012708673519049960271753687356796

/-- Dual weight on all candidates without care, n = 40. -/
def m7bY2n40 : ℚ := 1033656442395882332159198958997101729743777395073789418002510547/41489553998388939202430736434216101669388152399682174029498854368

/-- The least fund at 80 candidates, exact. -/
def m7bB80 : ℚ := 2360007603475343353168751873399438545951835378570750336845563048446203266594418877160361348134026943494551811696929000655841224001821336110840598640492338233798363944515585899353027343750000000000000000000000000000000000000000000000000000000000000000000000000000000/26132508389801777272948070425176185991614917452053590412015625888433743331624572144505610030189875060667789353940816711298879767965358268604852602487834305065641031414405811266965484538704190903448137831233312933067117249716603863959502324532334327077260719505201

/-- The part of it paid on three failures. -/
def m7bW80 : ℚ := 2381375222374439726474048427078806973987395695413045389721437666155881354883710654442955715988052039190873821976692305629478235177360147555719435588216653654214383095677476376295089721679687500000000000000000000000000000000000000000000000000000000000000000000000000000/26838086116326425259317668326655943013388520223259037353140047787421454401578435592407261501005001687305819666497218762503949521700422941857183622755005831302413339262594768171173552621249204057841237552676612382259929415458952168286408887294707353908346758931841427

/-- Dual weight on one candidate without care, n = 80. -/
def m7bY1n80 : ℚ := 1435982123803996411923581924877269142685391613146046736769918499961473820403267394134201621355561951758216754428105611445672084153/11412296505312744940640360590694019490522950912414715750226196261008605333647189641530902970394133401499826111789357345101640076188

/-- Dual weight on all candidates without care, n = 80. -/
def m7bY2n80 : ℚ := 1995262876301749705743355733163350069567511859853733802691255552209426302648784449479340269807714289948321871472250346731193598407/182596744085003919050245769451104311848367214598635452003619140176137685338355034264494447526306134423997217788629717521626241219008

/-- The least payment on three failures that meets "all 80 without care" when 90.4 is paid on up to two. -/
def m7bX3 : ℚ := 3248731382537964070105984080022649722804428027583031995809692168034839745618782908144315811933145931094238044295112193642839083418408546/36868841028667607876137965921223885238447429667524749966567657486510840338853890344395626628304053111392215169941611573867630760628275

/-- Dual weight on "all 80 without care" for the least expected payment at a fund of 90.4. -/
def m7bY83 : ℚ := 13966840134112247940203490132143450486972583018976136618838788865465984118541491146355381888654000029638253100305752427118355188849/11487856990431971295388655399018153141483132905168373894159347999691790563226139153073612970844495614065734035424844891565376673224

theorem m7b_cast_le {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := Rat.cast_le.mpr h

theorem m7b_cast_lt {a b : ℚ} (h : a < b) : (a : ℝ) < b := Rat.cast_lt.mpr h

/-! Table 6 at 10, 20, 40 and 80 candidates: exact least funds and dual certificates. -/

theorem m7b_least10 :
    IsLeast {B | FundSuffices (countRules 10) (poolLaw 10 Finset.univ) (poolLaw 10) (poolSaving 10) B}
      (m7bB10 : ℝ) :=
  m7b_lp 10 0 (by norm_num) m7bB10 m7bW10 (by decide +kernel) (by decide +kernel) 1 10 (by norm_num)
    (by norm_num) 0 (1 / 10) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem m7b_least20 :
    IsLeast {B | FundSuffices (countRules 20) (poolLaw 20 Finset.univ) (poolLaw 20) (poolSaving 20) B}
      (m7bB20 : ℝ) :=
  m7b_lp 20 1 (by norm_num) m7bB20 m7bW20 (by decide +kernel) (by decide +kernel) 1 20 (by norm_num)
    (by norm_num) m7bY1n20 m7bY2n20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem m7b_least40 :
    IsLeast {B | FundSuffices (countRules 40) (poolLaw 40 Finset.univ) (poolLaw 40) (poolSaving 40) B}
      (m7bB40 : ℝ) :=
  m7b_lp 40 2 (by norm_num) m7bB40 m7bW40 (by decide +kernel) (by decide +kernel) 1 40 (by norm_num)
    (by norm_num) m7bY1n40 m7bY2n40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem m7b_least80 :
    IsLeast {B | FundSuffices (countRules 80) (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) B}
      (m7bB80 : ℝ) :=
  m7b_lp 80 3 (by norm_num) m7bB80 m7bW80 (by decide +kernel) (by decide +kernel) 1 80 (by norm_num)
    (by norm_num) m7bY1n80 m7bY2n80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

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
  refine ⟨⟨_, m7b_least10, ?_, ?_⟩, ⟨_, m7b_least20, ?_, ?_⟩, ⟨_, m7b_least40, ?_, ?_⟩, ⟨_, m7b_least80, ?_, ?_⟩⟩
  · have h := m7b_cast_le (show (2125 / 100 : ℚ) ≤ m7bB10 by decide +kernel)
    push_cast at h
    exact h
  · have h := m7b_cast_lt (show m7bB10 < (2135 / 100 : ℚ) by decide +kernel)
    push_cast at h
    exact h
  · have h := m7b_cast_le (show (3645 / 100 : ℚ) ≤ m7bB20 by decide +kernel)
    push_cast at h
    exact h
  · have h := m7b_cast_lt (show m7bB20 < (3655 / 100 : ℚ) by decide +kernel)
    push_cast at h
    exact h
  · have h := m7b_cast_le (show (5475 / 100 : ℚ) ≤ m7bB40 by decide +kernel)
    push_cast at h
    exact h
  · have h := m7b_cast_lt (show m7bB40 < (5485 / 100 : ℚ) by decide +kernel)
    push_cast at h
    exact h
  · have h := m7b_cast_le (show (9025 / 100 : ℚ) ≤ m7bB80 by decide +kernel)
    push_cast at h
    exact h
  · have h := m7b_cast_lt (show m7bB80 < (9035 / 100 : ℚ) by decide +kernel)
    push_cast at h
    exact h

/-- The least expected payment under care at a fund of 90.4, exact: the threshold rule's. -/
def m7bCost : ℚ := ∑ c ∈ Finset.range 4, m7bLawQ 80 0 c * m7bRule 3 (904 / 10) m7bX3 c

/-- The coefficients of the dual bound at a fund of 90.4. -/
def m7bU83 (c : ℕ) : ℚ := m7bY83 * (m7bLawQ 80 0 c - m7bLawQ 80 80 c) - m7bLawQ 80 0 c

theorem m7b_care83 : ∀ j : Fin (80 + 1), ((j : ℕ) : ℚ) ≤
    ∑ c ∈ Finset.range (3 + 1), m7bLawQ 80 0 c * m7bRule 3 (904 / 10) m7bX3 c -
      ∑ c ∈ Finset.range (3 + 1), m7bLawQ 80 j c * m7bRule 3 (904 / 10) m7bX3 c := by
  decide +kernel

theorem m7b_dual83 : 0 ≤ m7bY83 ∧
    m7bCost ≤ 80 * m7bY83 - 904 / 10 * ∑ c ∈ Finset.range 81, max (m7bU83 c) 0 := by
  decide +kernel

/-- **"The rule in the last column can pay as little as 83.1 (with a fund of 90.4)".** Among rules on the number of
failures with payments between 0 and 90.4 that make care on all 80 candidates the best choice, the least expected
payment under care exists and is 83.1 to one decimal (exactly 83.13545…). A fund of 90.4 is above the least fund of
`table6_last_column`, so such rules exist. -/
theorem table6_least_payment :
    ∃ x₀, IsLeast {x | ∃ w : Fin (80 + 1) → ℝ, WithinFund (904 / 10) w ∧
        CareBest (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) w ∧ x = expect (poolLaw 80 Finset.univ) w} x₀ ∧
      8305 / 100 ≤ x₀ ∧ x₀ < 8315 / 100 := by
  have huniv : (Finset.univ : Finset (Fin 80)).card = 80 - 0 := by simp
  have hwin := m7b_rule_within 3 (904 / 10) m7bX3 (by decide +kernel)
  refine ⟨(m7bCost : ℝ), ⟨⟨fun c => (m7bRule 3 (904 / 10) m7bX3 c : ℝ), ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro c
    have h := hwin c
    constructor
    · show (0 : ℝ) ≤ (m7bRule 3 (904 / 10) m7bX3 c : ℝ)
      exact_mod_cast h.1
    · have h2 := m7b_cast_le h.2
      push_cast at h2
      exact h2
  · intro S
    have hS := m7b_card_le S
    have h := m7b_care83 ⟨80 - S.card, by omega⟩
    rw [m7b_expect_card 80 0 (Nat.zero_le _) _ huniv, m7b_expect_card 80 (80 - S.card) (Nat.sub_le _ _) S
      (by omega), m7b_expect_rule 80 0 3 (by norm_num), m7b_expect_rule 80 (80 - S.card) 3 (by norm_num),
      m7b_saving]
    exact_mod_cast h
  · rw [m7b_expect_card 80 0 (Nat.zero_le _) _ huniv, m7b_expect_rule 80 0 3 (by norm_num)]
    rfl
  · rintro x ⟨w, hw, hc, hx⟩
    rw [hx]
    obtain ⟨hy, hd⟩ := m7b_dual83
    have h2 := hc ∅
    rw [m7b_expect_card 80 0 (Nat.zero_le _) _ huniv, m7b_expect_card 80 80 le_rfl ∅ (by simp)] at h2
    simp only [poolSaving, Finset.card_empty, Nat.cast_zero, sub_zero] at h2
    rw [m7b_expect_card 80 0 (Nat.zero_le _) _ huniv]
    have e : ∑ c : Fin 81, (m7bLawQ 80 0 c : ℝ) * w c =
        (m7bY83 : ℝ) * (∑ c : Fin 81, (m7bLawQ 80 0 c : ℝ) * w c - ∑ c : Fin 81, (m7bLawQ 80 80 c : ℝ) * w c) -
          ∑ c : Fin 81, (m7bU83 c : ℝ) * w c := by
      simp only [m7bU83, Rat.cast_sub, Rat.cast_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun c _ => by ring)
    have hle : ∑ c : Fin 81, (m7bU83 c : ℝ) * w c ≤ ∑ c : Fin 81, max (m7bU83 c : ℝ) 0 * (904 / 10) := by
      apply Finset.sum_le_sum
      intro c _
      obtain ⟨w0, wB⟩ := hw c
      have m0 : (0 : ℝ) ≤ max (m7bU83 c : ℝ) 0 := le_max_right _ _
      have m1 : (m7bU83 c : ℝ) ≤ max (m7bU83 c : ℝ) 0 := le_max_left _ _
      calc (m7bU83 c : ℝ) * w c ≤ max (m7bU83 c : ℝ) 0 * w c := mul_le_mul_of_nonneg_right m1 w0
        _ ≤ max (m7bU83 c : ℝ) 0 * (904 / 10) := mul_le_mul_of_nonneg_left wB m0
    have hS : ∑ c : Fin 81, max (m7bU83 c : ℝ) 0 = ((∑ c ∈ Finset.range 81, max (m7bU83 c) 0 : ℚ) : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun c => max (m7bU83 c : ℝ) 0) 81]
      push_cast
      rfl
    rw [← Finset.sum_mul, hS] at hle
    have hy' : (0 : ℝ) ≤ (m7bY83 : ℝ) := by exact_mod_cast hy
    have hd' := m7b_cast_le hd
    rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_mul] at hd'
    generalize ((∑ c ∈ Finset.range 81, max (m7bU83 c) 0 : ℚ) : ℝ) = P at hle hd'
    push_cast at hd'
    rw [e]
    have h80 := mul_le_mul_of_nonneg_left h2 hy'
    push_cast at h80
    linarith
  · have h := m7b_cast_le (show (8305 / 100 : ℚ) ≤ m7bCost by decide +kernel)
    push_cast at h
    exact h
  · have h := m7b_cast_lt (show m7bCost < (8315 / 100 : ℚ) by decide +kernel)
    push_cast at h
    exact h

/-! Copied from milestone 5 (Proofs_M5b.lean) with their proofs, renamed from `m5b_` to `m7b5_`. -/

theorem m7b5_poolLaw_zero (n : ℕ) (S : Finset (Fin n)) :
    poolLaw n S 0 = (49 / 50) ^ S.card * (9 / 10) ^ (n - S.card) := by
  classical
  unfold poolLaw
  rw [Finset.sum_eq_single (fun _ => false)]
  · have h0 : count (fun _ : Fin n => false) = 0 := by simp [count]
    rw [ite_eq_left (by simpa using h0)]
    unfold poolPattern indep
    simp only [Bool.false_eq_true, ite_false]
    have : ∀ i : Fin n, (1 - (if i ∈ S then (1 : ℝ) / 50 else 1 / 10)) = if i ∈ S then 49 / 50 else 9 / 10 := by
      intro i; split_ifs <;> norm_num
    simp_rw [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · simp
    · simp [Finset.filter_not, Finset.card_univ_sdiff]
  · intro x _ hx
    rw [ite_eq_right]
    intro hc
    apply hx
    funext i
    by_contra hi
    have : 0 < count x := by
      unfold count
      exact Finset.card_pos.2 ⟨i, by simpa using hi⟩
    simp at hc
    omega
  · intro h; exact absurd (Finset.mem_univ _) h

theorem m7b5_expect_noneFails (n : ℕ) (S : Finset (Fin n)) (β : ℝ) :
    expect (poolLaw n S) (fun f => if (f : ℕ) = 0 then β else 0) = β * poolLaw n S 0 := by
  unfold expect
  rw [Fin.sum_univ_succ]
  simp
  ring

theorem m7b5_bern (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (k : ℕ) : 1 - ρ ^ k ≤ k * (1 - ρ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : ρ ^ k ≤ 1 := pow_le_one₀ h0 h1
    rw [pow_succ]
    push_cast
    nlinarith

theorem m7b5_step (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (m : ℕ) : (m : ℝ) * ρ ^ m * (1 - ρ) ≤ 1 - ρ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 0 ≤ ρ ^ m := pow_nonneg h0 m
    rw [pow_succ]
    push_cast
    have hmm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_nonneg (mul_nonneg (add_nonneg hmm zero_le_one) hm)
      (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1))]

/-- (1 − ρ^m)/m does not rise with m: m (1 − ρ^n) ≤ n (1 − ρ^m) for m ≤ n. -/
theorem m7b5_conc (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (m k : ℕ) :
    (m : ℝ) * (1 - ρ ^ (m + k)) ≤ ((m + k : ℕ) : ℝ) * (1 - ρ ^ m) := by
  have hb := m7b5_bern ρ h0 h1 k
  have hs := m7b5_step ρ h0 h1 m
  have hm : 0 ≤ (m : ℝ) * ρ ^ m := mul_nonneg (Nat.cast_nonneg m) (pow_nonneg h0 m)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [pow_add]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hb hm, mul_le_mul_of_nonneg_left hs hk]

theorem m7b5_ab_pos (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) < (49 / 50) ^ n - (9 / 10) ^ n := by
  have := pow_lt_pow_left₀ (by norm_num : (9 / 10 : ℝ) < 49 / 50) (by norm_num) (by omega : n ≠ 0)
  linarith

/-- The key inequality of column 2: care on `k` candidates only. -/
theorem m7b5_key_ratio (n k : ℕ) (hk : k ≤ n) :
    ((n : ℝ) - k) * ((49 / 50) ^ n - (9 / 10) ^ n) ≤ n * ((49 / 50) ^ n - (49 / 50) ^ k * (9 / 10) ^ (n - k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  have hv : ∀ j : ℕ, (9 / 10 : ℝ) ^ j = (45 / 49) ^ j * (49 / 50) ^ j := by
    intro j
    rw [← mul_pow]
    norm_num
  have hc := m7b5_conc (45 / 49) (by norm_num) (by norm_num) m k
  rw [Nat.add_sub_cancel_left, hv, hv, pow_add (49 / 50 : ℝ) k m]
  have hu : (0 : ℝ) ≤ (49 / 50) ^ k * (49 / 50) ^ m := by positivity
  rw [add_comm m k] at hc
  push_cast at hc ⊢
  rw [pow_add (45 / 49 : ℝ) k m] at hc ⊢
  nlinarith [mul_le_mul_of_nonneg_right hc hu]

theorem m7b5_noneFails_care (n : ℕ) (hn : 1 ≤ n) :
    CareBest (poolLaw n Finset.univ) (poolLaw n) (poolSaving n)
      (fun f => if (f : ℕ) = 0 then (n : ℝ) / ((49 / 50) ^ n - (9 / 10) ^ n) else 0) := by
  intro S
  rw [m7b5_expect_noneFails, m7b5_expect_noneFails, m7b5_poolLaw_zero, m7b5_poolLaw_zero]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one, poolSaving]
  have hab := m7b5_ab_pos n hn
  have hk : S.card ≤ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := by simp
  have key := m7b5_key_ratio n S.card hk
  rw [← mul_sub, div_mul_eq_mul_div, le_div_iff₀ hab]
  linarith

theorem m7b5_noneFails_fund (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {B | FundSuffices (noneFailsRules n) (poolLaw n Finset.univ) (poolLaw n) (poolSaving n) B}
      ((n : ℝ) / ((49 / 50) ^ n - (9 / 10) ^ n)) := by
  have hab := m7b5_ab_pos n hn
  have hβ : 0 ≤ (n : ℝ) / ((49 / 50) ^ n - (9 / 10) ^ n) := div_nonneg (Nat.cast_nonneg n) hab.le
  constructor
  · refine ⟨_, ⟨_, fun f => rfl⟩, fun f => ?_, m7b5_noneFails_care n hn⟩
    dsimp only
    split_ifs
    · exact ⟨hβ, le_refl _⟩
    · exact ⟨le_refl _, hβ⟩
  · rintro B ⟨w, ⟨β, hβw⟩, hfund, hcare⟩
    have hw : w = fun f : Fin (n + 1) => if (f : ℕ) = 0 then β else 0 := funext hβw
    have h0 := (hfund 0).2
    rw [hβw] at h0
    simp only [Fin.val_zero, ite_true] at h0
    have hc := hcare ∅
    rw [hw, m7b5_expect_noneFails, m7b5_expect_noneFails, m7b5_poolLaw_zero, m7b5_poolLaw_zero] at hc
    simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one, poolSaving,
      Finset.card_empty, Nat.cast_zero, sub_zero, Nat.sub_zero, one_mul] at hc
    have : (n : ℝ) / ((49 / 50) ^ n - (9 / 10) ^ n) ≤ β := by
      rw [div_le_iff₀ hab]
      linarith
    linarith

/-- Column 2's least fund at 80 candidates, `80 / ((49/50)^80 - (9/10)^80)`, in ℚ. -/
def m7bC80 : ℚ := 80 / ((49 / 50) ^ 80 - (9 / 10) ^ 80)

theorem m7b_bracket {x a b : ℚ} (h : a ≤ x ∧ x < b) : (a : ℝ) ≤ x ∧ (x : ℝ) < b :=
  ⟨Rat.cast_le.mpr h.1, Rat.cast_lt.mpr h.2⟩

theorem m7b_expect_smul {Z : Type} [Fintype Z] (P w : Z → ℝ) (t : ℝ) : expect P (t • w) = t * expect P w := by
  simp only [expect, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z _ => by ring)

/-- Milestone 5's `blind_round_scales`, part (c), copied with its proof: a fund suffices exactly when 1/(1 − s) times
it suffices with a shared blind round. -/
theorem m7b_blind_suffices {A Z : Type} [Fintype A] [Fintype Z] (Pg : Z → ℝ) (Pa : A → Z → ℝ) (Δ : A → ℝ)
    (rules : Set (Z → ℝ)) (cone : ∀ w ∈ rules, ∀ t : ℝ, 0 < t → t • w ∈ rules) (s : ℝ) (b : Z → ℝ)
    (hs1 : s < 1) (B : ℝ) :
    FundSuffices rules Pg Pa Δ B ↔
      FundSuffices rules (withBlind s b Pg) (fun a => withBlind s b (Pa a)) Δ (B / (1 - s)) := by
  have hs : (0 : ℝ) < 1 - s := by linarith
  have hs' : (1 - s) ≠ 0 := ne_of_gt hs
  have hA : ∀ (P Q w : Z → ℝ), expect (withBlind s b P) w - expect (withBlind s b Q) w =
      (1 - s) * (expect P w - expect Q w) := by
    intro P Q w
    simp only [expect, withBlind, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  have hB : ∀ w, CareBest (withBlind s b Pg) (fun a => withBlind s b (Pa a)) Δ ((1 - s)⁻¹ • w) ↔
      CareBest Pg Pa Δ w := by
    intro w
    unfold CareBest
    refine forall_congr' (fun a => ?_)
    rw [hA, m7b_expect_smul, m7b_expect_smul, ← mul_sub, ← mul_assoc, mul_inv_cancel₀ hs', one_mul]
  constructor
  · rintro ⟨w, hw, hfund, hcare⟩
    refine ⟨(1 - s)⁻¹ • w, cone w hw _ (inv_pos.2 hs), fun z => ⟨?_, ?_⟩, (hB w).2 hcare⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hs.le) (hfund z).1
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hfund z).2 (inv_nonneg.2 hs.le)
  · rintro ⟨w, hw, hfund, hcare⟩
    have hw' : (1 - s)⁻¹ • ((1 - s) • w) = w := by
      rw [smul_smul, inv_mul_cancel₀ hs', one_smul]
    refine ⟨(1 - s) • w, cone w hw _ hs, fun z => ⟨?_, ?_⟩, (hB _).1 (by rw [hw']; exact hcare)⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hs.le (hfund z).1
    · simp only [Pi.smul_apply, smul_eq_mul]
      have := (hfund z).2
      rw [le_div_iff₀ hs] at this
      linarith

/-- **"… so it gives up little and needs a fund smaller by 313."** At 80 candidates, the least fund of the rule that
pays only if none fails (403.2; milestone 5, `noneFails_fund`) less the least fund of the best rule on the number of
failures (90.3) is 313 to the unit (exactly 312.85…). Both are milestone 5's `leastFund`. -/
theorem table6_smaller_by_313 :
    3125 / 10 ≤ leastFund (noneFailsRules 80) (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) -
        leastFund (countRules 80) (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) ∧
      leastFund (noneFailsRules 80) (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) -
        leastFund (countRules 80) (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) < 3135 / 10 := by
  have e1 : leastFund (noneFailsRules 80) (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) =
      ((80 : ℕ) : ℝ) / ((49 / 50) ^ 80 - (9 / 10) ^ 80) := (m7b5_noneFails_fund 80 (by norm_num)).csInf_eq
  have e2 : leastFund (countRules 80) (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) = (m7bB80 : ℝ) :=
    m7b_least80.csInf_eq
  have e3 : ((80 : ℕ) : ℝ) / ((49 / 50) ^ 80 - (9 / 10) ^ 80) = (m7bC80 : ℝ) := by
    simp only [m7bC80, Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_ofNat]
  rw [e1, e2, e3, ← Rat.cast_sub]
  have h := m7b_bracket (show (3125 / 10 : ℚ) ≤ m7bC80 - m7bB80 ∧ m7bC80 - m7bB80 < 3135 / 10 by decide +kernel)
  rw [show ((3125 / 10 : ℚ) : ℝ) = 3125 / 10 by norm_num, show ((3135 / 10 : ℚ) : ℝ) = 3135 / 10 by norm_num] at h
  exact h

/-- **"At s = 5% the last figure in the table is 95.1 and not 90.3".** With a shared blind round of chance 1/20 in
which the number of failures found has the law `b`, whatever the parent does ("for instance none found at all"),
the least fund of a rule on the number of failures at 80 candidates exists and is 95.1 to one decimal (exactly
95.0624…), for every `b`. -/
theorem table6_blind_95 (b : Fin (80 + 1) → ℝ) :
    ∃ B₀, IsLeast {B | FundSuffices (countRules 80) (withBlind (1 / 20) b (poolLaw 80 Finset.univ))
        (fun S => withBlind (1 / 20) b (poolLaw 80 S)) (poolSaving 80) B} B₀ ∧
      9505 / 100 ≤ B₀ ∧ B₀ < 9515 / 100 := by
  have hC := m7b_blind_suffices (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) (countRules 80)
    (fun _ _ _ _ => Set.mem_univ _) (1 / 20) b (by norm_num)
  refine ⟨(m7bB80 : ℝ) / (1 - 1 / 20), ⟨(hC _).1 m7b_least80.1, ?_⟩, ?_, ?_⟩
  · intro B' hB'
    have h : FundSuffices (countRules 80) (poolLaw 80 Finset.univ) (poolLaw 80) (poolSaving 80) ((1 - 1 / 20) * B') := by
      rw [hC, mul_div_cancel_left₀ _ (by norm_num)]
      exact hB'
    have := m7b_least80.2 h
    rw [div_le_iff₀ (by norm_num)]
    linarith
  · have h := m7b_cast_le (show (9505 / 100 : ℚ) ≤ m7bB80 / (1 - 1 / 20) by decide +kernel)
    push_cast at h
    exact h
  · have h := m7b_cast_lt (show m7bB80 / (1 - 1 / 20) < (9515 / 100 : ℚ) by decide +kernel)
    push_cast at h
    exact h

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

/-! ### Helpers for Table 5 (Proofs_M7b_v2) -/

/-- Twin of `sleeperStep` in ℚ. -/
def m7bStepQ (N μ ν d f η σ : ℚ) (x : ℚ × ℚ) : ℚ × ℚ :=
  ((1 - d) * (μ * (1 - σ) * (N - x.1 - x.2) + (1 - ν) * x.1) +
      η * (d * (μ * (1 - σ) * (N - x.1 - x.2) + (1 - ν) * x.1) +
        f * (N - (μ * (1 - σ) * (N - x.1 - x.2) + (1 - ν) * x.1))),
    (1 - f) * (μ * σ * (N - x.1 - x.2) + x.2))

/-- Twin of `sleeperMean` in ℚ. -/
def m7bMeanQ (N μ ν d f η σ : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, 0)
  | t + 1 => m7bStepQ N μ ν d f η σ (m7bMeanQ N μ ν d f η σ t)

theorem m7b_mean_cast (N μ ν d f η σ : ℚ) (t : ℕ) :
    sleeperMean N μ ν d f η σ t =
      (((m7bMeanQ N μ ν d f η σ t).1 : ℝ), ((m7bMeanQ N μ ν d f η σ t).2 : ℝ)) := by
  induction t with
  | zero => simp [sleeperMean, m7bMeanQ]
  | succ t ih =>
    rw [sleeperMean, m7bMeanQ, ih]
    simp only [sleeperStep, m7bStepQ]
    push_cast
    rfl

/-- Table 5's means in ℚ. -/
def m7bT5Q (σ : ℚ) (t : ℕ) : ℚ × ℚ := m7bMeanQ 100 (1 / 50) (1 / 5) (9 / 10 * (1 - 1 / 20)) (1 / 50) (1 / 100) σ t

theorem m7b_t5_cast (σ : ℚ) (t : ℕ) :
    table5Mean (σ : ℝ) t = (((m7bT5Q σ t).1 : ℝ), ((m7bT5Q σ t).2 : ℝ)) := by
  rw [m7bT5Q, ← m7b_mean_cast, table5Mean]
  push_cast
  rfl

theorem m7b_t5_sum (σ : ℚ) (t : ℕ) :
    (table5Mean (σ : ℝ) t).1 + (table5Mean (σ : ℝ) t).2 = (((m7bT5Q σ t).1 + (m7bT5Q σ t).2 : ℚ) : ℝ) := by
  rw [m7b_t5_cast]
  push_cast
  rfl

/-- A bracket in ℝ from a bracket in ℚ. -/
theorem m7b_br (a b : ℚ) {x : ℚ} {X A B : ℝ} (hX : X = x) (hA : A = a) (hB : B = b) (h : a ≤ x ∧ x < b) :
    A ≤ X ∧ X < B := by
  subst hX hA hB
  exact ⟨Rat.cast_le.mpr h.1, Rat.cast_lt.mpr h.2⟩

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
  have c0 : (0 : ℝ) = ((0 : ℚ) : ℝ) := by norm_num
  have c1 : (1 / 100 : ℝ) = ((1 / 100 : ℚ) : ℝ) := by norm_num
  have c2 : (1 / 20 : ℝ) = ((1 / 20 : ℚ) : ℝ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact m7b_br (3705 / 10000) (3715 / 10000) (by rw [c0, m7b_t5_sum]) (by norm_num) (by norm_num) (by decide +kernel)
  · exact m7b_br (3705 / 10000) (3715 / 10000) (by rw [c0, m7b_t5_sum]) (by norm_num) (by norm_num) (by decide +kernel)
  · exact m7b_br (9045 / 10000) (9055 / 10000) (by rw [c1, m7b_t5_sum]) (by norm_num) (by norm_num) (by decide +kernel)
  · exact m7b_br (13145 / 10000) (13155 / 10000) (by rw [c1, m7b_t5_sum]) (by norm_num) (by norm_num) (by decide +kernel)
  · exact m7b_br (30065 / 10000) (30075 / 10000) (by rw [c2, m7b_t5_sum]) (by norm_num) (by norm_num) (by decide +kernel)
  · exact m7b_br (49265 / 10000) (49275 / 10000) (by rw [c2, m7b_t5_sum]) (by norm_num) (by norm_num) (by decide +kernel)

/-- A two-dimensional affine recursion whose error map has absolute row sums at most `r < 1` converges to its fixed
point (as in the probe `Scratch_M7_sleepers.lean`, with general coefficients). -/
theorem m7b_contract (x : ℕ → ℝ × ℝ) (O S a b c d r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1)
    (h1 : |a| + |b| ≤ r) (h2 : |c| + |d| ≤ r)
    (hstep : ∀ t, (x (t + 1)).1 - O = a * ((x t).1 - O) + b * ((x t).2 - S) ∧
      (x (t + 1)).2 - S = c * ((x t).1 - O) + d * ((x t).2 - S)) :
    Filter.Tendsto x Filter.atTop (nhds (O, S)) := by
  set M := max |(x 0).1 - O| |(x 0).2 - S|
  have hbound : ∀ t, max |(x t).1 - O| |(x t).2 - S| ≤ r ^ t * M := by
    intro t
    induction t with
    | zero => simp [M]
    | succ t ih =>
      obtain ⟨e1, e2⟩ := hstep t
      have hu : |(x t).1 - O| ≤ max |(x t).1 - O| |(x t).2 - S| := le_max_left _ _
      have hv : |(x t).2 - S| ≤ max |(x t).1 - O| |(x t).2 - S| := le_max_right _ _
      have hm : 0 ≤ max |(x t).1 - O| |(x t).2 - S| := le_trans (abs_nonneg _) hu
      have k1 : |(x (t + 1)).1 - O| ≤ r * max |(x t).1 - O| |(x t).2 - S| := by
        rw [e1]
        calc |a * ((x t).1 - O) + b * ((x t).2 - S)| ≤ |a * ((x t).1 - O)| + |b * ((x t).2 - S)| :=
              abs_add_le _ _
          _ = |a| * |(x t).1 - O| + |b| * |(x t).2 - S| := by rw [abs_mul, abs_mul]
          _ ≤ |a| * max |(x t).1 - O| |(x t).2 - S| + |b| * max |(x t).1 - O| |(x t).2 - S| := by
              gcongr
          _ = (|a| + |b|) * max |(x t).1 - O| |(x t).2 - S| := by ring
          _ ≤ r * max |(x t).1 - O| |(x t).2 - S| := mul_le_mul_of_nonneg_right h1 hm
      have k2 : |(x (t + 1)).2 - S| ≤ r * max |(x t).1 - O| |(x t).2 - S| := by
        rw [e2]
        calc |c * ((x t).1 - O) + d * ((x t).2 - S)| ≤ |c * ((x t).1 - O)| + |d * ((x t).2 - S)| :=
              abs_add_le _ _
          _ = |c| * |(x t).1 - O| + |d| * |(x t).2 - S| := by rw [abs_mul, abs_mul]
          _ ≤ |c| * max |(x t).1 - O| |(x t).2 - S| + |d| * max |(x t).1 - O| |(x t).2 - S| := by
              gcongr
          _ = (|c| + |d|) * max |(x t).1 - O| |(x t).2 - S| := by ring
          _ ≤ r * max |(x t).1 - O| |(x t).2 - S| := mul_le_mul_of_nonneg_right h2 hm
      calc max |(x (t + 1)).1 - O| |(x (t + 1)).2 - S| ≤ r * max |(x t).1 - O| |(x t).2 - S| := max_le k1 k2
        _ ≤ r * (r ^ t * M) := mul_le_mul_of_nonneg_left ih hr0
        _ = r ^ (t + 1) * M := by ring
  have hlim : Filter.Tendsto (fun t => r ^ t * M) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).mul_const M
  rw [nhds_prod_eq]
  apply Filter.Tendsto.prodMk
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hlim
    exact le_trans (le_max_left _ _) (hbound t)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hlim
    exact le_trans (le_max_right _ _) (hbound t)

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
  refine ⟨⟨326700 / 880387, ?_, by norm_num, by norm_num⟩,
    ⟨1635500 / 4489667, 61398400 / 63496719, ?_, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
    ⟨31234500 / 92322233, 429788800 / 92322233, ?_, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩⟩
  · refine m7b_contract _ _ _ (119613 / 1000000) (-3067 / 1000000) 0 (49 / 50) (49 / 50) (by norm_num) (by norm_num)
      ?_ ?_ (fun t => ⟨?_, ?_⟩)
    · rw [abs_of_pos (by norm_num), abs_of_neg (by norm_num)]; norm_num
    · rw [abs_zero, abs_of_pos (by norm_num)]; norm_num
    · simp only [table5Mean, sleeperMean, sleeperStep]; ring
    · simp only [table5Mean, sleeperMean, sleeperStep]; ring
  · refine m7b_contract _ _ _ (11964367 / 100000000) (-303633 / 100000000) (-49 / 250000) (244951 / 250000) (49 / 50)
      (by norm_num) (by norm_num) ?_ ?_ (fun t => ⟨?_, ?_⟩)
    · rw [abs_of_pos (by norm_num), abs_of_neg (by norm_num)]; norm_num
    · rw [abs_of_neg (by norm_num), abs_of_pos (by norm_num)]; norm_num
    · simp only [table5Mean, sleeperMean, sleeperStep]; ring
    · simp only [table5Mean, sleeperMean, sleeperStep]; ring
  · refine m7b_contract _ _ _ (2395327 / 20000000) (-58273 / 20000000) (-49 / 50000) (48951 / 50000) (49 / 50)
      (by norm_num) (by norm_num) ?_ ?_ (fun t => ⟨?_, ?_⟩)
    · rw [abs_of_pos (by norm_num), abs_of_neg (by norm_num)]; norm_num
    · rw [abs_of_neg (by norm_num), abs_of_pos (by norm_num)]; norm_num
    · simp only [table5Mean, sleeperMean, sleeperStep]; ring
    · simp only [table5Mean, sleeperMean, sleeperStep]; ring

/-- The chance that a role with a good parent ends a round bad, of either kind, in §7's model, at detection `d`
averaged over the kind of round: a bad candidate of the ordinary kind (`μ (1 - σ)`) ends bad unless turned down and
replaced by a good fallback; a sleeper (`μ σ`) likewise, but it is turned down only at `f`; a good candidate ends bad
only through a bad fallback after a false rejection. -/
def sleeperGood (μ d f η σ : ℝ) : ℝ :=
  μ * (1 - σ) * (1 - d + d * η) + μ * σ * (1 - f + f * η) + (1 - μ) * f * η

/-- Milestone 5's `scalar_test_least_floor`, part (a), copied with its proof. -/
theorem m7b5_scalar_floor (p₀ p₁ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₁ ≤ 1) (κ k : ℝ) (hκ : 0 < κ) (h0 : p₀ ≤ κ * k)
    (h1 : p₁ ≤ 1 - κ * (1 - k)) : p₀ / (1 - p₁ + p₀) ≤ k := by
  have hk0 : 0 ≤ k := by
    by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_pos_of_neg hκ hneg
    linarith
  rcases (show (0 : ℝ) ≤ 1 - p₁ + p₀ by linarith).eq_or_lt with hD | hD
  · rw [← hD, div_zero]
    exact hk0
  · rw [div_le_iff₀ hD]
    rcases le_or_gt k 1 with hk1 | hk1
    · nlinarith [mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 h0),
        mul_le_mul_of_nonneg_left (show κ * (1 - k) ≤ 1 - p₁ by linarith) hk0]
    · nlinarith

theorem m7b_life_d : lifecycle true exampleRates (9 / 10 * (1 - 1 / 20)) = 384 / 3125 := by
  norm_num [lifecycle, candBad, exampleRates]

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
  intro σ hσ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rw [m7b_life_d]
  rcases hσ with rfl | rfl | rfl
  · have hg : sleeperGood (1 / 50) (9 / 10 * (1 - 1 / 20)) (1 / 50) (1 / 100) 0 = 3267 / 1000000 := by
      norm_num [sleeperGood]
    rw [hg]
    refine ⟨326700 / 880387, ⟨⟨880387 / 1000000, 3267 / 880387, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, fun h => absurd h (lt_irrefl 0)⟩, ?_⟩, fun _ => ⟨by norm_num, by norm_num⟩,
      fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
    rintro K ⟨κ, k, hκ, -, rfl, h0, h1, -⟩
    have := m7b5_scalar_floor _ _ (by norm_num) (by norm_num) κ k hκ h0 h1
    norm_num at this
    linarith
  · have hg : sleeperGood (1 / 50) (9 / 10 * (1 - 1 / 20)) (1 / 50) (1 / 100) (1 / 100) = 343233 / 100000000 := by
      norm_num [sleeperGood]
    rw [hg]
    refine ⟨346700 / 23467, ⟨⟨2323233 / 100000000, 3467 / 23467, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, fun _ => by norm_num⟩, ?_⟩, fun h => absurd h (by norm_num), fun _ => ⟨by norm_num, by norm_num⟩,
      fun h => absurd h (by norm_num)⟩
    rintro K ⟨κ, k, hκ, -, rfl, h0, -, h2⟩
    have := m7b5_scalar_floor _ _ (by norm_num) (by norm_num) κ k hκ h0 (h2 (by norm_num))
    norm_num at this
    linarith
  · have hg : sleeperGood (1 / 50) (9 / 10 * (1 - 1 / 20)) (1 / 50) (1 / 100) (1 / 20) = 81873 / 20000000 := by
      norm_num [sleeperGood]
    rw [hg]
    refine ⟨82700 / 4827, ⟨⟨477873 / 20000000, 827 / 4827, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, fun _ => by norm_num⟩, ?_⟩, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num),
      fun _ => ⟨by norm_num, by norm_num⟩⟩
    rintro K ⟨κ, k, hκ, -, rfl, h0, -, h2⟩
    have := m7b5_scalar_floor _ _ (by norm_num) (by norm_num) κ k hκ h0 (h2 (by norm_num))
    norm_num at this
    linarith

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
  intro d g o s
  have hd : d = 171 / 200 := by norm_num [d]
  have hg : g = (323633 / 100000000, 49 / 250000) := by
    simp only [g, hd]; norm_num
  have ho : o = (384 / 3125, 0) := by
    simp only [o, hd]; norm_num [lifecycle, candBad, exampleRates]
  have hs : s = (1 / 5000, 49 / 50) := by
    simp only [s]; norm_num
  rw [hg, ho, hs]
  constructor
  · refine ⟨346700 / 23467, ⟨⟨(1, 1), by norm_num, by norm_num, ?_, ?_⟩, ?_⟩, by norm_num, by norm_num⟩
    · simp only [rateGoodSource, dot2]
      norm_num [max_def]
    · simp only [floorGoodSource, rateGoodSource, dot2]
      norm_num [max_def, min_def]
    · rintro F ⟨⟨a, b⟩, ha, hb, hq, rfl⟩
      simp only at ha hb
      simp only [rateGoodSource, dot2] at hq ⊢
      simp only [floorGoodSource, rateGoodSource, dot2]
      set q := max (max ((a * (384 / 3125) + b * 0 - (a * (323633 / 100000000) + b * (49 / 250000))) / a)
        ((a * (1 / 5000) + b * (49 / 50) - (a * (323633 / 100000000) + b * (49 / 250000))) / b)) 0 with hqdef
      have hq2 : (a * (1 / 5000) + b * (49 / 50) - (a * (323633 / 100000000) + b * (49 / 250000))) / b ≤ q :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      rw [div_le_iff₀ hb] at hq2
      have h1q : 0 < 1 - q := by linarith
      have hF : (0 : ℝ) ≤ 346700 / 23467 := by norm_num
      rcases le_total b a with hab | hab
      · rw [min_eq_right hab, le_div_iff₀ hb, le_div_iff₀ h1q]
        nlinarith [mul_le_mul_of_nonneg_left hq2 hF]
      · rw [min_eq_left hab, le_div_iff₀ ha, le_div_iff₀ h1q]
        refine le_of_mul_le_mul_right ?_ hb
        have hPQ : 0 ≤ (104216865489 / 10000000000000000 : ℝ) * a + 113838417 / 25000000000000 * b := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hq2 ha.le, mul_nonneg (sub_nonneg.2 hab) hPQ]
  · refine ⟨3467 / 200, ⟨⟨(1, 1), by norm_num, by norm_num, ?_, ?_⟩, ?_⟩, by norm_num, by norm_num⟩
    · simp only [rateAllSource, dot2]
      norm_num [max_def]
    · simp only [floorAllSource, rateAllSource, dot2]
      norm_num [max_def, min_def]
    · rintro F ⟨⟨a, b⟩, ha, hb, hq, rfl⟩
      simp only at ha hb
      simp only [rateAllSource, dot2] at hq ⊢
      simp only [floorAllSource, rateAllSource, dot2]
      set q := max ((a * (384 / 3125) + b * 0) / a) ((a * (1 / 5000) + b * (49 / 50)) / b) with hqdef
      have hq2 : (a * (1 / 5000) + b * (49 / 50)) / b ≤ q := le_max_right _ _
      rw [div_le_iff₀ hb] at hq2
      have h1q : 0 < 1 - q := by linarith
      have hF : (0 : ℝ) ≤ 3467 / 200 := by norm_num
      rcases le_total b a with hab | hab
      · rw [min_eq_right hab, le_div_iff₀ hb, le_div_iff₀ h1q]
        nlinarith [mul_le_mul_of_nonneg_left hq2 hF]
      · rw [min_eq_left hab, le_div_iff₀ ha, le_div_iff₀ h1q]
        refine le_of_mul_le_mul_right ?_ hb
        have hPQ : 0 ≤ (-343233 / 500000000000 : ℝ) * a + 4851 / 1250000000 * b := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hq2 ha.le, mul_nonneg (sub_nonneg.2 hab) hPQ]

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
  intro d gO gS Sb Ob
  have hd : d = 171 / 200 := by norm_num [d]
  have hgO : gO = 323633 / 100000000 := by simp only [gO, hd]; norm_num
  have hgS : gS = 49 / 250000 := by simp only [gS]; norm_num
  have hSb : Sb = 49 / 50 := by simp only [Sb, hgS]; norm_num
  have hp1 : lifecycle true exampleRates d = 384 / 3125 := by
    rw [hd]; norm_num [lifecycle, candBad, exampleRates]
  have hOb : Ob = 323829 / 877120 := by simp only [Ob, hgO, hSb, hp1]; norm_num
  rw [hSb, hOb]
  refine ⟨?_, by norm_num, by norm_num⟩
  have key : ∀ t, 0 ≤ (table5Mean (1 / 100) t).1 ∧ (table5Mean (1 / 100) t).1 ≤ 323829 / 877120 ∧
      0 ≤ (table5Mean (1 / 100) t).2 ∧ (table5Mean (1 / 100) t).2 ≤ 49 / 50 := by
    intro t
    induction t with
    | zero => simp only [table5Mean, sleeperMean]; norm_num
    | succ t ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have e : table5Mean (1 / 100) (t + 1) = sleeperStep 100 (1 / 50) (1 / 5) (9 / 10 * (1 - 1 / 20)) (1 / 50)
          (1 / 100) (1 / 100) (table5Mean (1 / 100) t) := rfl
      rw [e]
      simp only [sleeperStep]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  exact fun t => ⟨(key t).2.2.2, (key t).2.1⟩

/-! ### §3 and the computational record: two figures of the certificate checker -/

/-! ### Helpers for the checker (Proofs_M7b_v2) -/

/-- Milestone 2's `floor_of`, copied with its proof. -/
theorem m7b2_floor_of (p0 p1 κ k : ℚ) (hk : 0 ≤ k) (hk1 : k ≤ 1) (h0 : p0 ≤ κ * k) (h1 : p1 ≤ 1 - κ * (1 - k)) :
    p0 ≤ k * (1 - p1 + p0) := by
  nlinarith [mul_le_mul_of_nonneg_left h1 hk, mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℚ) ≤ 1 - k)]

/-- The worst corner of the box of §3 with s reaching 1 gives k ≥ 8117/56099. -/
theorem m7b_box1_floor (C : Cert) (hlo : C.lo = paperCert.lo)
    (hhi : C.hi = ![25/1000, 25/100, 92/100, 25/1000, 15/1000, 1]) (h : C.check = true) :
    8117 / 56099 ≤ C.k := by
  have hV : C.Valid := by simpa [Cert.check] using h
  have hc := hV.2.2 ![true, false, false, true, true, true]
  have e : C.corner ![true, false, false, true, true, true]
      = (![25/1000, 15/100, 88/100, 25/1000, 15/1000, 1] : Rates ℚ) := by
    funext i; fin_cases i <;> simp [Cert.corner, hlo, hhi, paperCert]
  rw [e] at hc
  have a0 : badNext false (![25/1000, 15/100, 88/100, 25/1000, 15/1000, 1] : Rates ℚ) = 25365625/1000000000 := by
    decide +kernel
  have a1 : badNext true (![25/1000, 15/100, 88/100, 25/1000, 15/1000, 1] : Rates ℚ) = 85005625/100000000 := by
    decide +kernel
  have := m7b2_floor_of _ _ _ _ hV.2.1.2.2.1 hV.2.1.2.2.2.1 hc.1 hc.2.1
  rw [a0, a1] at this
  linarith

/-- The fallback's box: at its corner with η = 0.015 every role ends bad with chance 0.015, so κk ≥ 0.015. -/
theorem m7b_fallback_floor (C : Cert) (_hlo : C.lo = ![15/1000, 15/100, 1, 1, 0, 0])
    (hhi : C.hi = ![25/1000, 25/100, 1, 1, 15/1000, 0]) (h : C.check = true) :
    15 / 1000 ≤ C.κ * C.k ∧ 0 ≤ C.k ∧ C.k ≤ 1 := by
  have hV : C.Valid := by simpa [Cert.check] using h
  have hc := hV.2.2 (fun _ => true)
  have e : C.corner (fun _ => true) = (![25/1000, 25/100, 1, 1, 15/1000, 0] : Rates ℚ) := by
    funext i; fin_cases i <;> simp [Cert.corner, hhi]
  rw [e] at hc
  have a0 : badNext false (![25/1000, 25/100, 1, 1, 15/1000, 0] : Rates ℚ) = 15/1000 := by decide +kernel
  rw [a0] at hc
  exact ⟨hc.1, hV.2.1.2.2.1, hV.2.1.2.2.2.1⟩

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
  refine ⟨⟨⟨⟨paperCert.lo, paperCert.hi, 17002983 / 20000000, 100000 / 5667661, 0, 0, 0⟩,
    ⟨![15/1000, 15/100, 1, 1, 0, 0], ![25/1000, 25/100, 1, 1, 15/1000, 0], 17002983 / 20000000,
      100000 / 5667661, 0, 0, 0⟩, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, by norm_num⟩,
    ?_⟩, by norm_num, by norm_num⟩
  rintro K ⟨C₁, C₂, hlo1, hhi1, hlo2, hhi2, hc1, hc2, hκ, hk, rfl⟩
  have hV : C₁.Valid := by simpa [Cert.check] using hc1
  have hc := hV.2.2 ![true, false, false, true, true, true]
  have e : C₁.corner ![true, false, false, true, true, true]
      = (![25/1000, 15/100, 88/100, 25/1000, 15/1000, 7/100] : Rates ℚ) := by
    funext i; fin_cases i <;> simp [Cert.corner, hlo1, hhi1, paperCert]
  rw [e] at hc
  have a1 : badNext true (![25/1000, 15/100, 88/100, 25/1000, 15/1000, 7/100] : Rates ℚ) = 16485085/100000000 := by
    decide +kernel
  rw [a1] at hc
  obtain ⟨f0, -, -⟩ := m7b_fallback_floor C₂ hlo2 hhi2 hc2
  rw [← hκ, ← hk] at f0
  have := m7b2_floor_of _ _ _ _ hV.2.1.2.2.1 hV.2.1.2.2.2.1 f0 hc.2.1
  linarith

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
  refine ⟨⟨⟨⟨paperCert.lo, ![25/1000, 25/100, 92/100, 25/1000, 15/1000, 1], 175309375 / 1000000000, 8117 / 56099,
      0, 0, 0⟩, rfl, rfl, by decide +kernel, by norm_num⟩, ?_⟩,
    ⟨⟨⟨paperCert.lo, ![25/1000, 25/100, 92/100, 25/1000, 15/1000, 1], 175309375 / 1000000000, 8117 / 56099, 0, 0, 0⟩,
      ⟨![15/1000, 15/100, 1, 1, 0, 0], ![25/1000, 25/100, 1, 1, 15/1000, 0], 175309375 / 1000000000, 8117 / 56099,
        0, 0, 0⟩, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, by norm_num⟩, ?_⟩,
    by norm_num, by norm_num⟩
  · rintro K ⟨C, hlo, hhi, hc, rfl⟩
    have := m7b_box1_floor C hlo hhi hc
    linarith
  · rintro K ⟨C₁, C₂, hlo1, hhi1, -, -, hc1, -, -, -, rfl⟩
    have := m7b_box1_floor C₁ hlo1 hhi1 hc1
    linarith

/-- **The mixture example** (computational record): "With f = η = 0 and an equal mixture of (μ, d) = (0, 1) and
(1, 0), the chance is 0.5, and (1) at the average rates gives 0.25. This example is not machine-checked." A good
parent's role in a round that is not blind (s = 0), under milestone 2's law of the events (`eventLaw`): with weight
1/2 the rates have μ = 0 and d = 1, with weight 1/2 μ = 1 and d = 0 (ν = 0; it does not matter). The chance that the
role ends bad is 1/2. The checker's formula (`badNext`) at the average rates, μ = d = 1/2, gives 1/4. -/
theorem mixture_understates :
    (1 / 2 : ℝ) * (∑ e, if endsBad e = true then eventLaw false (![0, 0, 1, 0, 0, 0] : Rates ℝ) e else 0) +
        1 / 2 * (∑ e, if endsBad e = true then eventLaw false (![1, 0, 0, 0, 0, 0] : Rates ℝ) e else 0) = 1 / 2 ∧
      badNext false (![1 / 2, 0, 1 / 2, 0, 0, 0] : Rates ℝ) = 1 / 4 := by
  constructor
  · simp [Fintype.sum_prod_type, eventLaw, endsBad, coin, candBad]
  · norm_num [badNext, lifecycle, candBad]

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

/-- **Corollary 6.1(c), care in the example.** The kernel: a good parent's candidate is bad with chance `μN` in a
round that is not blind, where the gate turns down a remaining defect with chance `dN`, and with chance `μB` in a
blind round, where the gate turns down none; a bad parent's role is as in the example (detection 0.9, and 0 when
blind). -/
def careKernel (μN dN μB : ℝ) : ℕ → ℕ → ℕ → ℝ :=
  kindKernel (m := 1) (fun k _ => coin (exampleRates 5) k)
    (fun k _ x => if x = true then lifecycle true exampleRates (if k = true then 0 else 9 / 10)
      else if k = true then lifecycle false (Function.update exampleRates 0 μB) 0
      else lifecycle false (Function.update exampleRates 0 μN) dN)

/-- The expected number of candidates turned down in a round with a mean of `m` bad roles of 100: a candidate of a
parent of kind `x` is turned down if bad, with the detection `d` averaged over the kind of round, and if good, with
chance f. -/
def rejections (v : Rates ℝ) (d m : ℝ) : ℝ :=
  (100 - m) * (candBad false v * ((1 - v 5) * d) + (1 - candBad false v) * v 3) +
    m * (candBad true v * ((1 - v 5) * d) + (1 - candBad true v) * v 3)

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
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [randomFallbackKernel, binConv, binPmf, Finset.sum_range_succ] <;> norm_num

/-- The p-quantile of the standard normal law: the least x with Φ(x) ≥ p. -/
def normalQuantile (p : ℝ) : ℝ := sInf {x : ℝ | p ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x}

/-! ### Helpers for `successors_4700`: bounds of the standard normal distribution function (Proofs_M7b_v2) -/

theorem m7b_pdf (t : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
  simp [ProbabilityTheory.gaussianPDFReal]

theorem m7b_cdf_eq (x : ℝ) : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x =
    ∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 t := by
  rw [ProbabilityTheory.cdf_eq_real, MeasureTheory.measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
  exact MeasureTheory.setIntegral_nonneg measurableSet_Iic
    (fun t _ => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)

/-- Φ(0) = 1/2, by symmetry. -/
theorem m7b_half : ∫ t in Set.Iic (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 t = 1 / 2 := by
  have hint := ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have h1 := MeasureTheory.integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint
  rw [Set.compl_Iic, ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero] at h1
  have h2 : ∫ t in Set.Iic (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 t =
      ∫ t in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 t := by
    have hev : ∀ t : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 (-t) = ProbabilityTheory.gaussianPDFReal 0 1 t := by
      intro t
      simp [ProbabilityTheory.gaussianPDFReal]
    have := integral_comp_neg_Iic (0 : ℝ) (ProbabilityTheory.gaussianPDFReal 0 1)
    rw [neg_zero] at this
    simp_rw [hev] at this
    exact this
  linarith

/-- Φ(x) = 1/2 + (1/√(2π)) ∫₀ˣ e^(−t²/2) dt. -/
theorem m7b_cdf (x : ℝ) : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x =
    1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2) := by
  rw [m7b_cdf_eq]
  have hint := ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have h := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := x) (f := ProbabilityTheory.gaussianPDFReal 0 1)
    (μ := MeasureTheory.volume) hint.integrableOn hint.integrableOn
  rw [m7b_half] at h
  have e : ∫ t in (0 : ℝ)..x, ProbabilityTheory.gaussianPDFReal 0 1 t =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ => m7b_pdf t)
  linarith

/-- The coefficients of the two polynomials in t² that bound e^(−t²/4) on [0, 2] (Taylor's polynomial of degree 7 in
−t²/4 and Mathlib's remainder `Real.exp_bound`, with the sign `sgn` of the remainder). -/
def m7bCoef (sgn : ℚ) (m : ℕ) : ℚ := if m < 8 then (-1 / 4 : ℚ) ^ m / (m.factorial : ℚ) else sgn * (1 / 4) ^ 8 / 35840

theorem m7b_poly (sgn : ℚ) (t : ℝ) :
    ∑ m ∈ Finset.range 8, (-(t ^ 2 / 4)) ^ m / (m.factorial : ℝ) + (sgn : ℝ) * ((t ^ 2 / 4) ^ 8 * (1 / 35840)) =
      ∑ m ∈ Finset.range 9, (m7bCoef sgn m : ℝ) * t ^ (2 * m) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m7bCoef]
  norm_num [Nat.factorial]
  ring

/-- e^(−t²/2) lies between the squares of the two polynomials, for 0 ≤ t ≤ 2. -/
theorem m7b_exp_bounds (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 2) :
    (∑ m ∈ Finset.range 9, (m7bCoef (-1) m : ℝ) * t ^ (2 * m)) ^ 2 ≤ Real.exp (-t ^ 2 / 2) ∧
      Real.exp (-t ^ 2 / 2) ≤ (∑ m ∈ Finset.range 9, (m7bCoef 1 m : ℝ) * t ^ (2 * m)) ^ 2 := by
  have hu0 : 0 ≤ t ^ 2 / 4 := by positivity
  have hu1 : t ^ 2 / 4 ≤ 1 := by nlinarith
  have hb : |Real.exp (-(t ^ 2 / 4)) - ∑ m ∈ Finset.range 8, (-(t ^ 2 / 4)) ^ m / (m.factorial : ℝ)| ≤
      (t ^ 2 / 4) ^ 8 * (1 / 35840) := by
    refine le_trans (Real.exp_bound (x := -(t ^ 2 / 4)) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu1) (n := 8)
      (by norm_num)) (le_of_eq ?_)
    rw [abs_neg, abs_of_nonneg hu0]
    norm_num [Nat.factorial]
  rw [abs_le] at hb
  have hsq : Real.exp (-t ^ 2 / 2) = Real.exp (-(t ^ 2 / 4)) ^ 2 := by
    rw [show Real.exp (-(t ^ 2 / 4)) ^ 2 = Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)) from sq _,
      ← Real.exp_add]
    congr 1
    ring
  have hE0 : 0 ≤ (t ^ 2 / 4) ^ 8 * (1 / 35840 : ℝ) := by positivity
  have hE1 : (t ^ 2 / 4) ^ 8 * (1 / 35840 : ℝ) ≤ 1 / 35840 := by
    have : (t ^ 2 / 4) ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
    linarith
  have hlow : Real.exp (-1) ≤ Real.exp (-(t ^ 2 / 4)) := Real.exp_le_exp.2 (by linarith)
  have he1 : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg]
    have := Real.exp_one_lt_d9
    rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    linarith
  have hp1 := m7b_poly 1 t
  have hm1 := m7b_poly (-1) t
  push_cast at hp1 hm1
  rw [← hp1, ← hm1, hsq]
  constructor
  · apply pow_le_pow_left₀ _ (by linarith)
    linarith
  · apply pow_le_pow_left₀ (Real.exp_pos _).le
    linarith

theorem m7b_int_sq (c : ℕ → ℚ) (n : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (∑ m ∈ Finset.range n, (c m : ℝ) * t ^ (2 * m)) ^ 2 =
      ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (c m : ℝ) * (c k : ℝ) * (x ^ (2 * m + 2 * k + 1) / ((2 * m + 2 * k + 1 : ℕ) : ℝ)) := by
  have e : ∀ t : ℝ, (∑ m ∈ Finset.range n, (c m : ℝ) * t ^ (2 * m)) ^ 2 =
      ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range n, (c m : ℝ) * (c k : ℝ) * t ^ (2 * m + 2 * k) := by
    intro t
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [pow_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      simp
    · intro k _
      exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  · intro m _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The integral of the square of a bounding polynomial, in ℚ. -/
def m7bV (sgn x : ℚ) : ℚ :=
  ∑ m ∈ Finset.range 9, ∑ k ∈ Finset.range 9,
    m7bCoef sgn m * m7bCoef sgn k * (x ^ (2 * m + 2 * k + 1) / ((2 * m + 2 * k + 1 : ℕ) : ℚ))

theorem m7b_int_bounds (x : ℚ) (hx0 : 0 ≤ x) (hx : x ≤ 2) :
    (m7bV (-1) x : ℝ) ≤ ∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-t ^ 2 / 2) ∧
      ∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-t ^ 2 / 2) ≤ (m7bV 1 x : ℝ) := by
  have hx0' : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have hx' : (x : ℝ) ≤ 2 := by exact_mod_cast hx
  have hV : ∀ s : ℚ, (m7bV s x : ℝ) = ∫ t in (0 : ℝ)..(x : ℝ), (∑ m ∈ Finset.range 9, (m7bCoef s m : ℝ) * t ^ (2 * m)) ^ 2 := by
    intro s
    rw [m7b_int_sq, m7bV]
    push_cast
    rfl
  have hc : ∀ s : ℚ, Continuous (fun t : ℝ => (∑ m ∈ Finset.range 9, (m7bCoef s m : ℝ) * t ^ (2 * m)) ^ 2) := by
    intro s
    fun_prop
  have hexp : Continuous (fun t : ℝ => Real.exp (-t ^ 2 / 2)) := by fun_prop
  rw [hV, hV]
  constructor
  · exact intervalIntegral.integral_mono_on hx0' ((hc _).intervalIntegrable _ _) (hexp.intervalIntegrable _ _)
      (fun t ht => (m7b_exp_bounds t ht.1 (ht.2.trans hx')).1)
  · exact intervalIntegral.integral_mono_on hx0' (hexp.intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)
      (fun t ht => (m7b_exp_bounds t ht.1 (ht.2.trans hx')).2)

theorem m7b_sqrt_bounds : (250662 / 100000 : ℝ) < Real.sqrt (2 * Real.pi) ∧ Real.sqrt (2 * Real.pi) < 250663 / 100000 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]
    nlinarith

/-- An upper bound of Φ at a rational point of [0, 2]. -/
theorem m7b_cdf_lt (x p : ℚ) (hx0 : 0 ≤ x) (hx : x ≤ 2) (h : 1 / 2 + m7bV 1 x / (250662 / 100000) < p) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (x : ℝ) < p := by
  rw [m7b_cdf]
  obtain ⟨-, hI⟩ := m7b_int_bounds x hx0 hx
  obtain ⟨hs, -⟩ := m7b_sqrt_bounds
  have hs0 : (0 : ℝ) < Real.sqrt (2 * Real.pi) := lt_trans (by norm_num) hs
  have hI0 : 0 ≤ ∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-t ^ 2 / 2) :=
    intervalIntegral.integral_nonneg (by exact_mod_cast hx0) (fun t _ => (Real.exp_pos _).le)
  have hV0 : (0 : ℝ) ≤ (m7bV 1 x : ℝ) := hI0.trans hI
  have h' := m7b_cast_lt h
  push_cast at h'
  calc 1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-t ^ 2 / 2)
      ≤ 1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * (m7bV 1 x : ℝ) := by gcongr
    _ = 1 / 2 + (m7bV 1 x : ℝ) / Real.sqrt (2 * Real.pi) := by ring
    _ ≤ 1 / 2 + (m7bV 1 x : ℝ) / (250662 / 100000) := by gcongr
    _ < p := h'

/-- A lower bound of Φ at a rational point of [0, 2]. -/
theorem m7b_cdf_ge (x p : ℚ) (hx0 : 0 ≤ x) (hx : x ≤ 2) (h : p ≤ 1 / 2 + m7bV (-1) x / (250663 / 100000))
    (hV0 : 0 ≤ m7bV (-1) x) :
    (p : ℝ) ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (x : ℝ) := by
  rw [m7b_cdf]
  obtain ⟨hI, -⟩ := m7b_int_bounds x hx0 hx
  obtain ⟨-, hs⟩ := m7b_sqrt_bounds
  have hV0' : (0 : ℝ) ≤ (m7bV (-1) x : ℝ) := by exact_mod_cast hV0
  have h' := m7b_cast_le h
  push_cast at h'
  calc (p : ℝ) ≤ 1 / 2 + (m7bV (-1) x : ℝ) / (250663 / 100000) := h'
    _ ≤ 1 / 2 + (m7bV (-1) x : ℝ) / Real.sqrt (2 * Real.pi) := by gcongr
    _ = 1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * (m7bV (-1) x : ℝ) := by ring
    _ ≤ 1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-t ^ 2 / 2) := by gcongr

/-- A quantile lies between two points where Φ is below and at least `p`. -/
theorem m7b_quantile (p a b : ℝ) (ha : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a < p)
    (hb : p ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) b) :
    a ≤ normalQuantile p ∧ normalQuantile p ≤ b := by
  have hlow : ∀ x ∈ {x : ℝ | p ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x}, a ≤ x := by
    intro x hx
    by_contra hlt
    rw [not_le] at hlt
    have := ProbabilityTheory.monotone_cdf (ProbabilityTheory.gaussianReal 0 1) hlt.le
    have hx' : p ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := hx
    linarith
  constructor
  · exact le_csInf ⟨b, hb⟩ hlow
  · exact csInf_le ⟨a, hlow⟩ hb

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
  have a1 := m7b_cdf_lt (1955 / 1000) (975 / 1000) (by norm_num) (by norm_num) (by decide +kernel)
  have b1 := m7b_cdf_ge (197 / 100) (975 / 1000) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have a2 := m7b_cdf_lt (8406 / 10000) (8 / 10) (by norm_num) (by norm_num) (by decide +kernel)
  have b2 := m7b_cdf_ge (85 / 100) (8 / 10) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  push_cast at a1 b1 a2 b2
  obtain ⟨q1l, q1u⟩ := m7b_quantile _ _ _ a1 b1
  obtain ⟨q2l, q2u⟩ := m7b_quantile _ _ _ a2 b2
  have e : (1 / 100 * (1 - 1 / 100) + 5 / 1000 * (1 - 5 / 1000) : ℝ) / (1 / 100 - 5 / 1000) ^ 2 = 595 := by norm_num
  rw [mul_div_assoc, e]
  have hs0 : (27956 / 10000 : ℝ) ≤ normalQuantile (975 / 1000) + normalQuantile (8 / 10) := by linarith
  have hs1 : normalQuantile (975 / 1000) + normalQuantile (8 / 10) ≤ 282 / 100 := by linarith
  constructor <;> nlinarith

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

/-! ### Helpers for the work requirement (Proofs_M7b_v2) -/

/-- `roundWork` at 100 roles, in closed form, given the two values of `workNext`. -/
theorem m7b_rw (v : Rates ℝ) (w : ℝ) (b m : ℕ) (blind : Bool) (W0 W1 : ℝ)
    (h0 : workNext w false (Function.update v 5 (if blind = true then 1 else 0)) = W0)
    (h1 : workNext w true (Function.update v 5 (if blind = true then 1 else 0)) = W1) :
    roundWork v w 100 b m blind =
      (m : ℝ) / 100 * ((1 - v 4) * w) + (1 - (m : ℝ) / 100) * ((100 - (b : ℝ)) / 100 * W0 + (b : ℝ) / 100 * W1) := by
  unfold roundWork
  rw [h0, h1]
  push_cast
  ring

theorem m7b_wk0 (blind : Bool) :
    workNext (3 / 4 : ℝ) false (Function.update exampleRates 5 (if blind = true then 1 else 0)) =
      if blind = true then 974953 / 1000000 else 494159 / 500000 := by
  cases blind <;> simp [workNext, candBad, exampleRates, Function.update] <;> norm_num

theorem m7b_wk1 (blind : Bool) :
    workNext (3 / 4 : ℝ) true (Function.update exampleRates 5 (if blind = true then 1 else 0)) =
      if blind = true then 19897 / 100000 else 73357 / 100000 := by
  cases blind <;> simp [workNext, candBad, exampleRates, Function.update] <;> norm_num

theorem m7b_fb : (1 - exampleRates 4) * (3 / 4 : ℝ) = 297 / 400 := by norm_num [exampleRates]

/-- The work of a round of the example, in closed form. -/
theorem m7b_rwx (b m : ℕ) (blind : Bool) :
    roundWork exampleRates (3 / 4) 100 b m blind =
      (m : ℝ) / 100 * (297 / 400) + (1 - (m : ℝ) / 100) *
        ((100 - (b : ℝ)) / 100 * (if blind = true then 974953 / 1000000 else 494159 / 500000) +
          (b : ℝ) / 100 * (if blind = true then 19897 / 100000 else 73357 / 100000)) := by
  rw [m7b_rw exampleRates (3 / 4) b m blind _ _ (m7b_wk0 blind) (m7b_wk1 blind), m7b_fb]

/-- The work of a blind round with halved defects (μ = 1%), in closed form. -/
theorem m7b_rwh (b m : ℕ) :
    roundWork (Function.update exampleRates 0 (1 / 100)) (3 / 4) 100 b m true =
      (m : ℝ) / 100 * (297 / 400) + (1 - (m : ℝ) / 100) *
        ((100 - (b : ℝ)) / 100 * (1969803 / 2000000) + (b : ℝ) / 100 * (19897 / 100000)) := by
  rw [m7b_rw (Function.update exampleRates 0 (1 / 100)) (3 / 4) b m true (1969803 / 2000000) (19897 / 100000)
    (by simp [workNext, candBad, exampleRates, Function.update]; norm_num)
    (by simp [workNext, candBad, exampleRates, Function.update]; norm_num)]
  congr 2
  norm_num [exampleRates, Function.update]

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
  refine ⟨⟨⟨by norm_num, ?_⟩, ?_⟩, ⟨⟨by norm_num, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro b hb blind alarm
    rw [m7b_rwx]
    have hb' : (b : ℝ) ≤ 4 := by exact_mod_cast hb
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    cases blind <;> cases alarm <;> simp <;> nlinarith
  · rintro m ⟨-, h⟩
    have h4 := h 4 le_rfl true true
    rw [m7b_rwx] at h4
    simp at h4
    by_contra hlt
    rw [not_le] at hlt
    have : (72 : ℝ) ≤ m := by exact_mod_cast hlt
    nlinarith
  · intro blind alarm
    rw [m7b_rwx]
    cases blind <;> cases alarm <;> simp <;> norm_num
  · rintro m ⟨-, h⟩
    have h4 := h true true
    rw [m7b_rwx] at h4
    simp at h4
    by_contra hlt
    rw [not_le] at hlt
    have : (76 : ℝ) ≤ m := by exact_mod_cast hlt
    nlinarith
  · rw [m7b_rwx]; norm_num
  · rw [m7b_rwx]; norm_num
  · intro b blind
    rw [m7b_rwx]
    norm_num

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
  intro fixed
  have hF : ∀ (b : ℕ) (blind : Bool), fixed b blind = (59 * (297 / 400) +
      ((41 : ℝ) - b) * (if blind = true then 974953 / 1000000 else 494159 / 500000) +
      (b : ℝ) * (if blind = true then 19897 / 100000 else 73357 / 100000)) / 100 := by
    intro b blind
    simp only [fixed]
    rw [m7b_wk0, m7b_wk1, m7b_fb]
  refine ⟨⟨⟨⟨4, le_rfl, true, rfl⟩, ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨⟨⟨4, le_rfl, true, rfl⟩, ?_⟩, ?_, ?_⟩⟩
  · rintro x ⟨b, hb, blind, rfl⟩
    rw [hF, hF]
    have hb' : (b : ℝ) ≤ 4 := by exact_mod_cast hb
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    cases blind <;> simp <;> nlinarith
  · rw [hF]; norm_num
  · rw [hF]; norm_num
  · rw [hF]; norm_num
  · rw [hF]; norm_num
  · rw [hF]; norm_num
  · rw [hF]; norm_num
  · rintro x ⟨b, hb, blind, rfl⟩
    rw [m7b_rwx, m7b_rwx]
    have hb' : (b : ℝ) ≤ 4 := by exact_mod_cast hb
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    cases blind <;> simp <;> nlinarith
  · rw [m7b_rwx]; norm_num
  · rw [m7b_rwx]; norm_num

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
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨⟨by norm_num, ?_⟩, ?_⟩, ⟨⟨by norm_num, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [m7b_rwx]; norm_num
  · rw [m7b_rwx]; norm_num
  · rw [m7b_rwh]; norm_num
  · rw [m7b_rwh]; norm_num
  · rw [m7b_rwx]; norm_num
  · rintro b ⟨-, h⟩
    rw [m7b_rwx] at h
    simp at h
    by_contra hlt
    rw [not_le] at hlt
    have : (b : ℝ) ≤ 22 := by exact_mod_cast Nat.lt_succ_iff.1 hlt
    nlinarith
  · rw [m7b_rwh]; norm_num
  · rintro b ⟨-, h⟩
    rw [m7b_rwh] at h
    simp at h
    by_contra hlt
    rw [not_le] at hlt
    have : (b : ℝ) ≤ 23 := by exact_mod_cast Nat.lt_succ_iff.1 hlt
    nlinarith
  · intro b m hb hb1 hm
    rw [m7b_rwx]
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hb' : (23 : ℝ) ≤ b := by exact_mod_cast hb
    have hm' : (m : ℝ) ≤ 100 := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hS : (100 - (b : ℝ)) / 100 * (974953 / 1000000) + (b : ℝ) / 100 * (19897 / 100000) ≤ 79647691 / 100000000 := by
      linarith
    have h1m : 0 ≤ 1 - (m : ℝ) / 100 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hS h1m]
  · intro b m hb hb1 hm
    rw [m7b_rwh]
    have hb' : (24 : ℝ) ≤ b := by exact_mod_cast hb
    have hm' : (m : ℝ) ≤ 100 := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hS : (100 - (b : ℝ)) / 100 * (1969803 / 2000000) + (b : ℝ) / 100 * (19897 / 100000) ≤ 79627794 / 100000000 := by
      linarith
    have h1m : 0 ≤ 1 - (m : ℝ) / 100 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hS h1m]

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
  simp only [m7b_wk0, m7b_wk1, m7b_fb]
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · intro b hb _ blind
    have hb' : (b : ℝ) ≤ 4 := by exact_mod_cast hb
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    cases blind <;> simp <;> nlinarith
  · rintro m ⟨hm, h⟩
    by_contra hlt
    rw [not_le] at hlt
    have h62 : (62 : ℝ) ≤ m := by exact_mod_cast hlt
    rcases le_or_gt m 96 with h96 | h96
    · have h4 := h 4 le_rfl (by omega) true
      simp at h4
      nlinarith
    · have h0 := h 0 (by norm_num) (by omega) true
      simp at h0
      have h97 : (97 : ℝ) ≤ m := by exact_mod_cast h96
      nlinarith

end

end AfS

#print axioms AfS.table6_last_column
#print axioms AfS.table6_least_payment
#print axioms AfS.table6_smaller_by_313
#print axioms AfS.table6_blind_95
#print axioms AfS.table5_means
#print axioms AfS.table5_long_run
#print axioms AfS.table5_floors
#print axioms AfS.table5_weightings
#print axioms AfS.table5_separate_bound
#print axioms AfS.floor_two_controls
#print axioms AfS.floor_box_with_warning
#print axioms AfS.mixture_understates
#print axioms AfS.independent_mixing
#print axioms AfS.successors_4700
#print axioms AfS.quota_71
#print axioms AfS.fallback_59_work
#print axioms AfS.screening_alone_blind
#print axioms AfS.fixed_sets_61
