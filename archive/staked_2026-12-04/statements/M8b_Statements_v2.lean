/-
Upside study, milestone M8b: the statements, before any proof (3 December 2026). Every theorem ends in `:= by sorry`.
M8b_Proofs.lean repeats every definition and statement of this file word for word, with proofs.

Version 2 (M8b_Statements_v2.lean). Version 1 is M8b_Statements.lean (sha256 e49d346b3bc0e5b9…). A fresh reader read
version 1 blind (lean/BLIND_READ_M8.md, Part 2): all 29 statements true, none vacuous, no statement to change. Version
2 changes no statement. It re-quotes Paper I in `example_five_parties` from the current draft, updates Paper I's
sha256 below, and adds the reader's two optional statements for Paper I, §2.3's "twelfth round" (`outsider_rounds`,
`outsider_twelfth`), whose code is that of the reader's proposed file (scratchpad/blind_m8/M8b_Statements_proposed.lean,
sha256 a7582a540c03f015…), word for word.

The brief. The author asked on 3 December for every claim in Lean that can be checked. M8 (M8_Statements.lean) states
the general claims of round 3's rule. M8b states the figures:
  1. every cell of the tables of G_ROUND3.md §2.5 (the largest cap at N = 100, and as a share) and §3.1 (θ from the
     quorum at N = 100);
  2. the binomial and closed-form figures that G_ROUND3.md §§3.5 and 4.6 and Paper II, §9 print, each as an exact
     statement: a printed figure x is the bracket x − u/2 ≤ value < x + u/2, u being one unit of its last printed
     digit (7.8 × 10⁻⁴: 7.75 × 10⁻⁴ ≤ value < 7.85 × 10⁻⁴), as in milestones 4, 5 and 7;
  3. the "smallest k" claims: the chance at k meets the tolerance and at k − 2 does not; the chance of a captured
     majority does not rise with odd k when f ≤ 1/2 (the exact step is stated), so every larger size also meets it;
     and the claims as `IsLeast`;
  4. the arithmetic of the worked example as the papers now give it: five parties and the pool's unit (six caps of 5
     and the room make 32, below 34), and six parties and the pool's unit (a cap of 4; seven caps of 5 make 37);
  5. Paper I, §2.3's outsider, which equals all the rest in the twelfth round at φ = 5% and η = 30%.

Sources, each quoted in the docstring of the theorem that states it:
* upside_study/G_ROUND3.md (sha256 4d4d07c373a59aac…), §§2.5, 3.1, 3.5, 3.6 and 4.6;
* upside_study/out/G_formulas.txt (5d242c16dac6f786…), §§1, 2 and 4, where G_ROUND3.md cites it for a formula;
* the papers as they now stand: drafts/Answering_for_Successors_I_Question_and_Design.md (1ecb290536e52a05…), §§2.2
  and 2.3, and drafts/Answering_for_Successors_II_Mathematics.md (b15d1440740179cf…), §9 after Proposition 15;
* drafts/CHECK_G_TEXT_2026-12-03.md (aae408eb453b90dc…), finding 1, for the six-parties case.

Three printed figures are not true as printed, and the statements below say what is (each docstring says so):
* G_ROUND3.md §3.5, the smallest k "f = 0.1: ε = 10⁻²: 3" for two panels: at k = 1 the square is exactly 1/100, so the
  smallest odd k at which it is at most 10⁻² is 1; 3 is the smallest at which it is below 10⁻² (`smallest_k_f10`).
  G_formulas.py searched from k = 1 in floating point, where 0.1² = 0.010000000000000002.
* G_ROUND3.md §3.5, "the rival's sound candidate is rejected with 0.036": the value is 0.035468 (G_formulas.txt prints
  3.55e-02, and 0.036 rounds that again) (`flag_figures`).
* Paper II, §9: "15 judges keep a wrongful finding below 10⁻⁴ if that chance is 1%, and 21 do if it is 5%": both are
  true, but the smallest odd sizes are 13 and 17; G_formulas.txt printed only k = 3, 5, 7, 9, 11, 15 and 21
  (`paper_honest_error`).

The file stands alone: it imports Mathlib only. `binTail` is milestone 1's, copied word for word (as in
tools/lean_pilot/Statements_M7_v2.lean, sha256 c2b657578a9a66d5…). Notation: `⌊x⌋₊`, `⌈x⌉₊` are the natural-number
floor and ceiling; in ℕ, `a / b` is floor division.
-/
import Mathlib

namespace M8b

/-! ## Definitions -/

/-- The upper tail of a binomial law. -/
noncomputable def binTail (N h : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc h N, (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k)

/-- The chance of a captured majority on one panel of `k` judges, each captured independently with chance `f`:
P(Bin(k, f) ≥ ⌊k/2⌋ + 1) (G_ROUND3.md §3.5: "A captured majority in one panel: P(Bin(k, f) ≥ ⌊k/2⌋ + 1)"; Paper II,
§9: "a fresh panel has a captured majority with chance P(Bin(k_J, χ) ≥ ⌊k_J/2⌋ + 1)"). Two fresh panels: its square. -/
noncomputable def capMaj (k : ℕ) (f : ℝ) : ℝ := binTail k (k / 2 + 1) f

/-- The chance of a captured majority on a panel of `k` judges drawn without replacement from a pool of `J` judges of
whom `F` are captured: the hypergeometric law, P(at least ⌊k/2⌋ + 1 captured) = Σ_j C(F, j)·C(J − F, k − j)/C(J, k)
(G_ROUND3.md §3.5: "A finite pool lowers it (hypergeometric ...)"). -/
noncomputable def capMajPool (J F k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (k / 2 + 1) k, ((F.choose j : ℝ) * ((J - F).choose (k - j) : ℝ)) / (J.choose k : ℝ)

/-- One cell of the table of G_ROUND3.md §2.5 at `N` roles, for the harmful share θ, the room share e and the count m:
the share bound (θ − e)/m is `share`; the largest cap, the most roles C per unit with m·C + ⌊eN⌋ < θN, is `cap`; and
the balance floor ⌈(N − ⌊eN⌋)/cap⌉ is `floor`. (The table prints the cap at N = 100 as a percent, which is the same
number, and the floor in brackets.) -/
def CapCell (N : ℕ) (θ e : ℝ) (m : ℕ) (share : ℝ) (cap floor : ℕ) : Prop :=
  (θ - e) / m = share ∧
  IsGreatest {C : ℕ | ((m * C + ⌊e * N⌋₊ : ℕ) : ℝ) < θ * N} cap ∧
  ⌈((N : ℝ) - ⌊e * N⌋₊) / cap⌉₊ = floor

/-- A coalition holding `x` of `N` roles can make two conflicting decisions both pass, when a decision passes with at
least `Q` approving roles: there are `x` roles X and two approving sets A and B of at least Q roles each whose common
roles all lie in X (a role outside X, an honest one, approves at most one of the two). -/
def CanEquivocate (N Q x : ℕ) : Prop :=
  ∃ X A B : Finset (Fin N), X.card = x ∧ Q ≤ A.card ∧ Q ≤ B.card ∧ A ∩ B ⊆ X

/-- A coalition holding `x` of `N` roles can block every decision: there are `x` roles that meet every set of at least
`Q` roles. -/
def CanBlock (N Q x : ℕ) : Prop :=
  ∃ X : Finset (Fin N), X.card = x ∧ ∀ A : Finset (Fin N), Q ≤ A.card → (A ∩ X).Nonempty

/-- A coalition holding `x` of `N` roles can pass a decision alone: there are `x` roles that include a set of at
least `Q` roles. -/
def CanPassAlone (N Q x : ℕ) : Prop :=
  ∃ X A : Finset (Fin N), X.card = x ∧ Q ≤ A.card ∧ A ⊆ X

/-- One row of the table of G_ROUND3.md §3.1 at `N` roles and quorum `Q`: the fewest roles that can equivocate, the
fewest that can block, the fewest that can pass a decision alone, and h*, the fewest that can equivocate or block. -/
def QuorumRow (N Q eqv blk pass hstar : ℕ) : Prop :=
  IsLeast {x : ℕ | CanEquivocate N Q x} eqv ∧ IsLeast {x : ℕ | CanBlock N Q x} blk ∧
  IsLeast {x : ℕ | CanPassAlone N Q x} pass ∧ IsLeast {x : ℕ | CanEquivocate N Q x ∨ CanBlock N Q x} hstar

/-! ## 1. The table of §2.5: the largest cap at N = 100, and as a share -/

/-- **The harmful levels of the table** (G_ROUND3.md §2.5: "At N = 100, θ = 1/3 makes 34 roles harmful (h* = 34) and
θ = 1/2 makes 50 harmful"): the fewest roles x with x ≥ θN; and the rooms ⌊eN⌋ of the three columns. -/
theorem cap_table_levels :
    IsLeast {x : ℕ | (1 / 3 : ℝ) * 100 ≤ x} 34 ∧ IsLeast {x : ℕ | (1 / 2 : ℝ) * 100 ≤ x} 50 ∧
    ⌊(0 : ℝ) * 100⌋₊ = 0 ∧ ⌊(2 / 100 : ℝ) * 100⌋₊ = 2 ∧ ⌊(5 / 100 : ℝ) * 100⌋₊ = 5 := by
  sorry

/-- **§2.5, column θ = 1/3, e = 0** (G_ROUND3.md §2.5, the table; out/G_formulas.txt §1), m = 1 to 10:
"1/3: 33% [4] | 1/6: 16% [7] | 1/9: 11% [10] | 1/12: 8% [13] | 1/15: 6% [17] | 1/18: 5% [20] | 1/21: 4% [25] |
1/24: 4% [25] | 1/27: 3% [34] | 1/30: 3% [34]". -/
theorem cap_table_third_e0 :
    CapCell 100 (1 / 3) 0 1 (1 / 3) 33 4 ∧ CapCell 100 (1 / 3) 0 2 (1 / 6) 16 7 ∧
    CapCell 100 (1 / 3) 0 3 (1 / 9) 11 10 ∧ CapCell 100 (1 / 3) 0 4 (1 / 12) 8 13 ∧
    CapCell 100 (1 / 3) 0 5 (1 / 15) 6 17 ∧ CapCell 100 (1 / 3) 0 6 (1 / 18) 5 20 ∧
    CapCell 100 (1 / 3) 0 7 (1 / 21) 4 25 ∧ CapCell 100 (1 / 3) 0 8 (1 / 24) 4 25 ∧
    CapCell 100 (1 / 3) 0 9 (1 / 27) 3 34 ∧ CapCell 100 (1 / 3) 0 10 (1 / 30) 3 34 := by
  sorry

/-- **§2.5, column θ = 1/3, e = 2%**, m = 1 to 10: "47/150: 31% [4] | 47/300: 15% [7] | 47/450: 10% [10] |
47/600: 7% [14] | 47/750: 6% [17] | 47/900: 5% [20] | 47/1050: 4% [25] | 47/1200: 3% [33] | 47/1350: 3% [33] |
47/1500: 3% [33]". -/
theorem cap_table_third_e2 :
    CapCell 100 (1 / 3) (2 / 100) 1 (47 / 150) 31 4 ∧ CapCell 100 (1 / 3) (2 / 100) 2 (47 / 300) 15 7 ∧
    CapCell 100 (1 / 3) (2 / 100) 3 (47 / 450) 10 10 ∧ CapCell 100 (1 / 3) (2 / 100) 4 (47 / 600) 7 14 ∧
    CapCell 100 (1 / 3) (2 / 100) 5 (47 / 750) 6 17 ∧ CapCell 100 (1 / 3) (2 / 100) 6 (47 / 900) 5 20 ∧
    CapCell 100 (1 / 3) (2 / 100) 7 (47 / 1050) 4 25 ∧ CapCell 100 (1 / 3) (2 / 100) 8 (47 / 1200) 3 33 ∧
    CapCell 100 (1 / 3) (2 / 100) 9 (47 / 1350) 3 33 ∧ CapCell 100 (1 / 3) (2 / 100) 10 (47 / 1500) 3 33 := by
  sorry

/-- **§2.5, column θ = 1/3, e = 5%**, m = 1 to 10: "17/60: 28% [4] | 17/120: 14% [7] | 17/180: 9% [11] |
17/240: 7% [14] | 17/300: 5% [19] | 17/360: 4% [24] | 17/420: 4% [24] | 17/480: 3% [32] | 17/540: 3% [32] |
17/600: 2% [48]". -/
theorem cap_table_third_e5 :
    CapCell 100 (1 / 3) (5 / 100) 1 (17 / 60) 28 4 ∧ CapCell 100 (1 / 3) (5 / 100) 2 (17 / 120) 14 7 ∧
    CapCell 100 (1 / 3) (5 / 100) 3 (17 / 180) 9 11 ∧ CapCell 100 (1 / 3) (5 / 100) 4 (17 / 240) 7 14 ∧
    CapCell 100 (1 / 3) (5 / 100) 5 (17 / 300) 5 19 ∧ CapCell 100 (1 / 3) (5 / 100) 6 (17 / 360) 4 24 ∧
    CapCell 100 (1 / 3) (5 / 100) 7 (17 / 420) 4 24 ∧ CapCell 100 (1 / 3) (5 / 100) 8 (17 / 480) 3 32 ∧
    CapCell 100 (1 / 3) (5 / 100) 9 (17 / 540) 3 32 ∧ CapCell 100 (1 / 3) (5 / 100) 10 (17 / 600) 2 48 := by
  sorry

/-- **§2.5, column θ = 1/2, e = 0**, m = 1 to 10: "1/2: 49% [3] | 1/4: 24% [5] | 1/6: 16% [7] | 1/8: 12% [9] |
1/10: 9% [12] | 1/12: 8% [13] | 1/14: 7% [15] | 1/16: 6% [17] | 1/18: 5% [20] | 1/20: 4% [25]". -/
theorem cap_table_half_e0 :
    CapCell 100 (1 / 2) 0 1 (1 / 2) 49 3 ∧ CapCell 100 (1 / 2) 0 2 (1 / 4) 24 5 ∧
    CapCell 100 (1 / 2) 0 3 (1 / 6) 16 7 ∧ CapCell 100 (1 / 2) 0 4 (1 / 8) 12 9 ∧
    CapCell 100 (1 / 2) 0 5 (1 / 10) 9 12 ∧ CapCell 100 (1 / 2) 0 6 (1 / 12) 8 13 ∧
    CapCell 100 (1 / 2) 0 7 (1 / 14) 7 15 ∧ CapCell 100 (1 / 2) 0 8 (1 / 16) 6 17 ∧
    CapCell 100 (1 / 2) 0 9 (1 / 18) 5 20 ∧ CapCell 100 (1 / 2) 0 10 (1 / 20) 4 25 := by
  sorry

/-- **§2.5, column θ = 1/2, e = 2%**, m = 1 to 10: "12/25: 47% [3] | 6/25: 23% [5] | 4/25: 15% [7] | 3/25: 11% [9] |
12/125: 9% [11] | 2/25: 7% [14] | 12/175: 6% [17] | 3/50: 5% [20] | 4/75: 5% [20] | 6/125: 4% [25]". -/
theorem cap_table_half_e2 :
    CapCell 100 (1 / 2) (2 / 100) 1 (12 / 25) 47 3 ∧ CapCell 100 (1 / 2) (2 / 100) 2 (6 / 25) 23 5 ∧
    CapCell 100 (1 / 2) (2 / 100) 3 (4 / 25) 15 7 ∧ CapCell 100 (1 / 2) (2 / 100) 4 (3 / 25) 11 9 ∧
    CapCell 100 (1 / 2) (2 / 100) 5 (12 / 125) 9 11 ∧ CapCell 100 (1 / 2) (2 / 100) 6 (2 / 25) 7 14 ∧
    CapCell 100 (1 / 2) (2 / 100) 7 (12 / 175) 6 17 ∧ CapCell 100 (1 / 2) (2 / 100) 8 (3 / 50) 5 20 ∧
    CapCell 100 (1 / 2) (2 / 100) 9 (4 / 75) 5 20 ∧ CapCell 100 (1 / 2) (2 / 100) 10 (6 / 125) 4 25 := by
  sorry

/-- **§2.5, column θ = 1/2, e = 5%**, m = 1 to 10: "9/20: 44% [3] | 9/40: 22% [5] | 3/20: 14% [7] | 9/80: 11% [9] |
9/100: 8% [12] | 3/40: 7% [14] | 9/140: 6% [16] | 9/160: 5% [19] | 1/20: 4% [24] | 9/200: 4% [24]". -/
theorem cap_table_half_e5 :
    CapCell 100 (1 / 2) (5 / 100) 1 (9 / 20) 44 3 ∧ CapCell 100 (1 / 2) (5 / 100) 2 (9 / 40) 22 5 ∧
    CapCell 100 (1 / 2) (5 / 100) 3 (3 / 20) 14 7 ∧ CapCell 100 (1 / 2) (5 / 100) 4 (9 / 80) 11 9 ∧
    CapCell 100 (1 / 2) (5 / 100) 5 (9 / 100) 8 12 ∧ CapCell 100 (1 / 2) (5 / 100) 6 (3 / 40) 7 14 ∧
    CapCell 100 (1 / 2) (5 / 100) 7 (9 / 140) 6 16 ∧ CapCell 100 (1 / 2) (5 / 100) 8 (9 / 160) 5 19 ∧
    CapCell 100 (1 / 2) (5 / 100) 9 (1 / 20) 4 24 ∧ CapCell 100 (1 / 2) (5 / 100) 10 (9 / 200) 4 24 := by
  sorry

/-- **The level of 51** (G_ROUND3.md §2.5: "Round 2 used 51 for a majority; with h* = 51 every cap in the θ = 1/2
columns is the same or one point higher"). For each room e of the table and m = 1 to 10, the largest cap with
51 roles harmful (θN = 51) is the largest cap of the θ = 1/2 column or one more. -/
theorem cap_table_level51 :
    ∀ e ∈ ([0, 2 / 100, 5 / 100] : List ℝ), ∀ m ∈ List.range' 1 10, ∃ C C' : ℕ,
      IsGreatest {C : ℕ | ((m * C + ⌊e * 100⌋₊ : ℕ) : ℝ) < (1 / 2 : ℝ) * 100} C ∧
      IsGreatest {C : ℕ | ((m * C + ⌊e * 100⌋₊ : ℕ) : ℝ) < (51 / 100 : ℝ) * 100} C' ∧
      C ≤ C' ∧ C' ≤ C + 1 := by
  sorry

/-! ## 2. The table of §3.1: θ from the quorum at N = 100 -/

/-- **§3.1, the quorums of the named rules** (G_ROUND3.md §3.1, column Q: "more than half 51 | three fifths 60 | two
thirds 67 | three quarters 75 | all 100"): the fewest roles above half of 100, and the fewest that are at least
three fifths, two thirds, three quarters and all of 100. -/
theorem quorum_table_Q :
    IsLeast {Q : ℕ | (100 : ℝ) / 2 < Q} 51 ∧ IsLeast {Q : ℕ | (3 / 5 : ℝ) * 100 ≤ Q} 60 ∧
    IsLeast {Q : ℕ | (2 / 3 : ℝ) * 100 ≤ Q} 67 ∧ IsLeast {Q : ℕ | (3 / 4 : ℝ) * 100 ≤ Q} 75 ∧
    IsLeast {Q : ℕ | (1 : ℝ) * 100 ≤ Q} 100 := by
  sorry

/-- **§3.1, the rows** (G_ROUND3.md §3.1, "Rule at N = 100 | Q | Equivocate | Block | Pass alone | h*": "more than half
| 51 | 2 | 50 | 51 | 2"; "three fifths | 60 | 20 | 41 | 60 | 20"; "two thirds | 67 | 34 | 34 | 67 | 34"; "three
quarters | 75 | 50 | 26 | 75 | 26"; "all | 100 | 100 | 1 | 100 | 1"). Each column is the fewest roles that can do it,
among 100 roles. -/
theorem quorum_table_rows :
    QuorumRow 100 51 2 50 51 2 ∧ QuorumRow 100 60 20 41 60 20 ∧ QuorumRow 100 67 34 34 67 34 ∧
    QuorumRow 100 75 50 26 75 26 ∧ QuorumRow 100 100 100 1 100 1 := by
  sorry

/-! ## 3. Panels of judges: the figures of §3.5 and §4.6 and of Paper II, §9 -/

/-- **One panel, one captured judge per five** (G_ROUND3.md §3.5: "A friend's defect cleared by one panel that clears
only if no judge flags: (f + (1 − f)(1 − d))^k. At f = 0.2, d = 0.8, k = 7: 7.8 × 10⁻⁴"; "A captured majority in one
panel: P(Bin(k, f) ≥ ⌊k/2⌋ + 1): 0.033 at f = 0.2, k = 7; 0.012 at k = 11"; "Two fresh panels: the square,
1.1 × 10⁻³ at k = 7"; Paper II, §9: "its square, 1.1 × 10⁻³ at χ = 0.2 and k_J = 7"; §0 item 5(f): "The
coordinator's 7.8 × 10⁻⁴"). -/
theorem panel_figures :
    (775 / 10 ^ 6 : ℝ) ≤ (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5)) ^ 7 ∧
      (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5) : ℝ) ^ 7 < 785 / 10 ^ 6 ∧
    (325 / 10 ^ 4 : ℝ) ≤ capMaj 7 (1 / 5) ∧ capMaj 7 (1 / 5) < 335 / 10 ^ 4 ∧
    (115 / 10 ^ 4 : ℝ) ≤ capMaj 11 (1 / 5) ∧ capMaj 11 (1 / 5) < 125 / 10 ^ 4 ∧
    (105 / 10 ^ 5 : ℝ) ≤ capMaj 7 (1 / 5) ^ 2 ∧ capMaj 7 (1 / 5) ^ 2 < 115 / 10 ^ 5 := by
  sorry

/-- **A finite pool** (G_ROUND3.md §3.5: "A finite pool lowers it (hypergeometric: 0.028 at J = 100, 0.016 at J = 30,
for k = 7)"), with a fifth of the pool captured (20 of 100, 6 of 30): each in its bracket, and each below the large
pool's capMaj 7 (1/5). -/
theorem pool_figures :
    (275 / 10 ^ 4 : ℝ) ≤ capMajPool 100 20 7 ∧ capMajPool 100 20 7 < 285 / 10 ^ 4 ∧
    (155 / 10 ^ 4 : ℝ) ≤ capMajPool 30 6 7 ∧ capMajPool 30 6 7 < 165 / 10 ^ 4 ∧
    capMajPool 100 20 7 < capMaj 7 (1 / 5) ∧ capMajPool 30 6 7 < capMaj 7 (1 / 5) := by
  sorry

/-- **An honest party wrongly condemned by two majorities** (G_ROUND3.md §3.5: "with honest judges confirming a false
accusation with chance ε_h: P(Bin(k, f + (1 − f)ε_h) ≥ ⌊k/2⌋ + 1)²: 1.45 × 10⁻³ at ε_h = 0.01, 3.8 × 10⁻³ at 0.05
(f = 0.2, k = 7)"). -/
theorem honest_error_figures :
    (1445 / 10 ^ 6 : ℝ) ≤ capMaj 7 (1 / 5 + (1 - 1 / 5) * (1 / 100)) ^ 2 ∧
      capMaj 7 (1 / 5 + (1 - 1 / 5) * (1 / 100)) ^ 2 < 1455 / 10 ^ 6 ∧
    (375 / 10 ^ 5 : ℝ) ≤ capMaj 7 (1 / 5 + (1 - 1 / 5) * (5 / 100)) ^ 2 ∧
      capMaj 7 (1 / 5 + (1 - 1 / 5) * (5 / 100)) ^ 2 < 385 / 10 ^ 5 := by
  sorry

/-- **A flag that rejects, and a flag sent to a fresh panel** (G_ROUND3.md §3.5: "captured judges who flag a rival's
sound candidates get it rejected with 1 − (1 − p_1)^k, p_1 = f + (1 − f)·fa: 0.82 at f = 0.2, k = 7"; "If instead a
flag goes to a fresh panel that rejects by majority, the rival's sound candidate is rejected with 0.036, but a
friend's defect is now cleared whenever the fresh majority misses it: 0.22 at d = 0.8 and 0.10 at d = 0.9 (k = k₂ = 7,
f = 0.2)"; "If the flag carries an exhibit that the fresh panel can check (an honest judge confirms a real defect with
d₂ = 0.99), the friend's defect is cleared with 0.039 when both panels have 7 judges and 1.4 × 10⁻³ when both have 21
(f = 0.2)"). The formulas are out/G_formulas.txt §4d's, as its code computes them: the rival's candidate is rejected
with (1 − (1 − p_1)^k)·P(Bin(k₂, p_1) ≥ ⌊k₂/2⌋ + 1); a friend's defect is cleared with
q^k + (1 − q^k)(1 − P(Bin(k₂, (1 − f)d₂) ≥ ⌊k₂/2⌋ + 1)), q = f + (1 − f)(1 − d), d₂ = d without an exhibit. The
false-alarm rate fa is 0.02 (§4.6: "1 − 0.98^k"); the 0.039 is at d = 0.8 (at d = 0.9 it is 0.038). **The 0.036 is
not true as printed**: the value is 0.035468, which prints as 0.035 (G_formulas.txt's 3.55e-02, rounded again). -/
theorem flag_figures :
    (815 / 1000 : ℝ) ≤ 1 - (1 - (1 / 5 + (1 - 1 / 5) * (1 / 50))) ^ 7 ∧
      1 - (1 - (1 / 5 + (1 - 1 / 5) * (1 / 50) : ℝ)) ^ 7 < 825 / 1000 ∧
    (345 / 10 ^ 4 : ℝ) ≤ (1 - (1 - (1 / 5 + (1 - 1 / 5) * (1 / 50))) ^ 7) * capMaj 7 (1 / 5 + (1 - 1 / 5) * (1 / 50)) ∧
      (1 - (1 - (1 / 5 + (1 - 1 / 5) * (1 / 50) : ℝ)) ^ 7) * capMaj 7 (1 / 5 + (1 - 1 / 5) * (1 / 50)) <
        355 / 10 ^ 4 ∧
    (215 / 1000 : ℝ) ≤ (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5)) ^ 7 +
        (1 - (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5)) ^ 7) * (1 - capMaj 7 ((1 - 1 / 5) * (4 / 5))) ∧
      (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5) : ℝ) ^ 7 +
        (1 - (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5)) ^ 7) * (1 - capMaj 7 ((1 - 1 / 5) * (4 / 5))) < 225 / 1000 ∧
    (95 / 1000 : ℝ) ≤ (1 / 5 + (1 - 1 / 5) * (1 - 9 / 10)) ^ 7 +
        (1 - (1 / 5 + (1 - 1 / 5) * (1 - 9 / 10)) ^ 7) * (1 - capMaj 7 ((1 - 1 / 5) * (9 / 10))) ∧
      (1 / 5 + (1 - 1 / 5) * (1 - 9 / 10) : ℝ) ^ 7 +
        (1 - (1 / 5 + (1 - 1 / 5) * (1 - 9 / 10)) ^ 7) * (1 - capMaj 7 ((1 - 1 / 5) * (9 / 10))) < 105 / 1000 ∧
    (385 / 10 ^ 4 : ℝ) ≤ (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5)) ^ 7 +
        (1 - (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5)) ^ 7) * (1 - capMaj 7 ((1 - 1 / 5) * (99 / 100))) ∧
      (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5) : ℝ) ^ 7 +
        (1 - (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5)) ^ 7) * (1 - capMaj 7 ((1 - 1 / 5) * (99 / 100))) < 395 / 10 ^ 4 ∧
    (135 / 10 ^ 5 : ℝ) ≤ (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5)) ^ 21 +
        (1 - (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5)) ^ 21) * (1 - capMaj 21 ((1 - 1 / 5) * (99 / 100))) ∧
      (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5) : ℝ) ^ 21 +
        (1 - (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5)) ^ 21) * (1 - capMaj 21 ((1 - 1 / 5) * (99 / 100))) <
          145 / 10 ^ 5 := by
  sorry

/-- **The cost of panels, and the first panel's size** (G_ROUND3.md §3.5: "A sound candidate is flagged with
1 − (1 − fa)^k: 0.13 at k = 7, so 7.9 judgments per sound candidate with k₂ = 7 and 9.0 with k₂ = 15"; "the first
panel's size sets how often a friend's defect is never flagged at all, (f + (1 − f)(1 − d))^k: 0.047 at k = 3"
(f = 0.2, d = 0.8); §4.6: "1 − 0.98^k of sound candidates rejected, 13% at k = 7"; reading 5: "about 4.2 judgments
per sound candidate against 9.8 [computed; arithmetic: 3 + 0.059 × 21 and 7 + 0.132 × 21]"; "(f + (1 − f)(1 − d))³ =
0.022 at d = 0.9, f = 0.2"). Judgments per sound candidate: k + P(flag)·k₂, with fa = 0.02. -/
theorem cost_figures :
    (125 / 1000 : ℝ) ≤ 1 - (1 - 1 / 50) ^ 7 ∧ 1 - (1 - 1 / 50 : ℝ) ^ 7 < 135 / 1000 ∧
    (785 / 100 : ℝ) ≤ 7 + (1 - (1 - 1 / 50) ^ 7) * 7 ∧ 7 + (1 - (1 - 1 / 50 : ℝ) ^ 7) * 7 < 795 / 100 ∧
    (895 / 100 : ℝ) ≤ 7 + (1 - (1 - 1 / 50) ^ 7) * 15 ∧ 7 + (1 - (1 - 1 / 50 : ℝ) ^ 7) * 15 < 905 / 100 ∧
    (465 / 10 ^ 4 : ℝ) ≤ (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5)) ^ 3 ∧
      (1 / 5 + (1 - 1 / 5) * (1 - 4 / 5) : ℝ) ^ 3 < 475 / 10 ^ 4 ∧
    (585 / 10 ^ 4 : ℝ) ≤ 1 - (1 - 1 / 50) ^ 3 ∧ 1 - (1 - 1 / 50 : ℝ) ^ 3 < 595 / 10 ^ 4 ∧
    (1315 / 10 ^ 4 : ℝ) ≤ 1 - (1 - 1 / 50) ^ 7 ∧ 1 - (1 - 1 / 50 : ℝ) ^ 7 < 1325 / 10 ^ 4 ∧
    (415 / 100 : ℝ) ≤ 3 + (1 - (1 - 1 / 50) ^ 3) * 21 ∧ 3 + (1 - (1 - 1 / 50 : ℝ) ^ 3) * 21 < 425 / 100 ∧
    (975 / 100 : ℝ) ≤ 7 + (1 - (1 - 1 / 50) ^ 7) * 21 ∧ 7 + (1 - (1 - 1 / 50 : ℝ) ^ 7) * 21 < 985 / 100 ∧
    (215 / 10 ^ 4 : ℝ) ≤ (1 / 5 + (1 - 1 / 5) * (1 - 9 / 10)) ^ 3 ∧
      (1 / 5 + (1 - 1 / 5) * (1 - 9 / 10) : ℝ) ^ 3 < 225 / 10 ^ 4 := by
  sorry

/-- **The judge pool's own cap, the example** (G_ROUND3.md §3.5: "f ≤ (m_J⌊c_J J⌋ + ⌊e_J J⌋)/J ... 0.17 at J = 100,
c_J = 5%, e_J = 2%, m_J = 3"; §6.2: "0.17 at J = 100, 5%, 2%, m_J = 3"). Exact. -/
theorem judge_pool_example :
    ((3 * ⌊(5 / 100 : ℝ) * 100⌋₊ + ⌊(2 / 100 : ℝ) * 100⌋₊ : ℕ) : ℝ) / 100 = 17 / 100 := by
  sorry

/-! ## 4. The smallest panel sizes

G_ROUND3.md §3.5: "The smallest k for a tolerance ε, two panels (one panel in brackets): f = 0.1: ε = 10⁻²: 3 [5];
10⁻⁴: 5 [13]; 10⁻⁶: 9 [23]. f = 0.2: 5 [13]; 13 [31]; 21 [51]. f = 0.3: 9 [31]; 31 [79]; 55 [131]. f = 0.4: 41 [133];
133 [339]; 235 [none below 400]. At f ≥ 1/2 no k works." Sizes are odd (out/G_formulas.txt §4c: "Smallest odd k";
Paper II, §9: "odd so that no panel ties"). Two panels: the square of capMaj; one panel: capMaj. First the chance at
each size and at the odd size below it; then the step from one odd size to the next; then the claims as `IsLeast`. -/

/-- **f = 0.1**: two panels, ε = 10⁻²: the square is exactly 10⁻² at k = 1, and below it at k = 3, so **the smallest odd
k at which it is at most 10⁻² is 1, not 3 as printed**; 3 is the smallest at which it is below 10⁻². One panel 5
(3 fails); ε = 10⁻⁴: 5 (3 fails) and 13 (11 fails); ε = 10⁻⁶: 9 (7 fails) and 23 (21 fails). -/
theorem smallest_k_f10 :
    capMaj 1 (1 / 10) ^ 2 = 1 / 100 ∧ capMaj 3 (1 / 10) ^ 2 < 1 / 100 ∧
    capMaj 5 (1 / 10) ≤ 1 / 100 ∧ 1 / 100 < capMaj 3 (1 / 10) ∧
    capMaj 5 (1 / 10) ^ 2 ≤ 1 / 10 ^ 4 ∧ 1 / 10 ^ 4 < capMaj 3 (1 / 10) ^ 2 ∧
    capMaj 13 (1 / 10) ≤ 1 / 10 ^ 4 ∧ 1 / 10 ^ 4 < capMaj 11 (1 / 10) ∧
    capMaj 9 (1 / 10) ^ 2 ≤ 1 / 10 ^ 6 ∧ 1 / 10 ^ 6 < capMaj 7 (1 / 10) ^ 2 ∧
    capMaj 23 (1 / 10) ≤ 1 / 10 ^ 6 ∧ 1 / 10 ^ 6 < capMaj 21 (1 / 10) := by
  sorry

/-- **f = 0.2**: ε = 10⁻²: 5 (3 fails) and 13 (11 fails); ε = 10⁻⁴: 13 (11 fails) and 31 (29 fails); ε = 10⁻⁶: 21
(19 fails) and 51 (49 fails). -/
theorem smallest_k_f20 :
    capMaj 5 (1 / 5) ^ 2 ≤ 1 / 100 ∧ 1 / 100 < capMaj 3 (1 / 5) ^ 2 ∧
    capMaj 13 (1 / 5) ≤ 1 / 100 ∧ 1 / 100 < capMaj 11 (1 / 5) ∧
    capMaj 13 (1 / 5) ^ 2 ≤ 1 / 10 ^ 4 ∧ 1 / 10 ^ 4 < capMaj 11 (1 / 5) ^ 2 ∧
    capMaj 31 (1 / 5) ≤ 1 / 10 ^ 4 ∧ 1 / 10 ^ 4 < capMaj 29 (1 / 5) ∧
    capMaj 21 (1 / 5) ^ 2 ≤ 1 / 10 ^ 6 ∧ 1 / 10 ^ 6 < capMaj 19 (1 / 5) ^ 2 ∧
    capMaj 51 (1 / 5) ≤ 1 / 10 ^ 6 ∧ 1 / 10 ^ 6 < capMaj 49 (1 / 5) := by
  sorry

/-- **f = 0.3**: ε = 10⁻²: 9 (7 fails) and 31 (29 fails); ε = 10⁻⁴: 31 (29 fails) and 79 (77 fails); ε = 10⁻⁶: 55
(53 fails) and 131 (129 fails). -/
theorem smallest_k_f30 :
    capMaj 9 (3 / 10) ^ 2 ≤ 1 / 100 ∧ 1 / 100 < capMaj 7 (3 / 10) ^ 2 ∧
    capMaj 31 (3 / 10) ≤ 1 / 100 ∧ 1 / 100 < capMaj 29 (3 / 10) ∧
    capMaj 31 (3 / 10) ^ 2 ≤ 1 / 10 ^ 4 ∧ 1 / 10 ^ 4 < capMaj 29 (3 / 10) ^ 2 ∧
    capMaj 79 (3 / 10) ≤ 1 / 10 ^ 4 ∧ 1 / 10 ^ 4 < capMaj 77 (3 / 10) ∧
    capMaj 55 (3 / 10) ^ 2 ≤ 1 / 10 ^ 6 ∧ 1 / 10 ^ 6 < capMaj 53 (3 / 10) ^ 2 ∧
    capMaj 131 (3 / 10) ≤ 1 / 10 ^ 6 ∧ 1 / 10 ^ 6 < capMaj 129 (3 / 10) := by
  sorry

/-- **f = 0.4**: ε = 10⁻²: 41 (39 fails) and 133 (131 fails); ε = 10⁻⁴: 133 (131 fails) and 339 (337 fails);
ε = 10⁻⁶: 235 (233 fails), and for one panel "none below 400": at 399 the chance is still above 10⁻⁶. -/
theorem smallest_k_f40 :
    capMaj 41 (2 / 5) ^ 2 ≤ 1 / 100 ∧ 1 / 100 < capMaj 39 (2 / 5) ^ 2 ∧
    capMaj 133 (2 / 5) ≤ 1 / 100 ∧ 1 / 100 < capMaj 131 (2 / 5) ∧
    capMaj 133 (2 / 5) ^ 2 ≤ 1 / 10 ^ 4 ∧ 1 / 10 ^ 4 < capMaj 131 (2 / 5) ^ 2 ∧
    capMaj 339 (2 / 5) ≤ 1 / 10 ^ 4 ∧ 1 / 10 ^ 4 < capMaj 337 (2 / 5) ∧
    capMaj 235 (2 / 5) ^ 2 ≤ 1 / 10 ^ 6 ∧ 1 / 10 ^ 6 < capMaj 233 (2 / 5) ^ 2 ∧
    1 / 10 ^ 6 < capMaj 399 (2 / 5) := by
  sorry

/-- **The step from one odd size to the next** (behind G_formulas.txt §4c's "For f >= 1/2 no k works: a captured
majority becomes likelier as k grows", and Paper II, §9's "every larger size meets it too"). For every real f, from
2j + 1 judges to 2j + 3, the chance of a captured majority changes by −C(2j + 1, j)·(f(1 − f))^(j+1)·(1 − 2f): it does
not rise when 0 ≤ f ≤ 1/2, and does not fall when 1/2 ≤ f ≤ 1. -/
theorem capMaj_odd_step (j : ℕ) (f : ℝ) :
    capMaj (2 * j + 3) f =
      capMaj (2 * j + 1) f - ((2 * j + 1).choose j : ℝ) * (f * (1 - f)) ^ (j + 1) * (1 - 2 * f) := by
  sorry

/-- **Every larger size meets it too** (Paper II, §9: "A finding's panels have the smallest odd k_J at which that square
is at most a tolerated chance ε_J, odd so that no panel ties; every larger size meets it too"). For 0 ≤ f ≤ 1/2, the
chance of a captured majority at any size k' (odd or even) at least an odd size k is at most its chance at k. -/
theorem capMaj_larger_le (f : ℝ) (hf0 : 0 ≤ f) (hf : f ≤ 1 / 2) (k k' : ℕ) (hk : Odd k) (hkk' : k ≤ k') :
    capMaj k' f ≤ capMaj k f := by
  sorry

/-- **At f ≥ 1/2 no k works** (G_ROUND3.md §3.5: "At f ≥ 1/2 no k works"). For 1/2 ≤ f ≤ 1 and every odd size, the
chance of a captured majority is at least 1/2, so one panel never meets a tolerance below 1/2, and two panels (its
square, at least 1/4) never meet one below 1/4. -/
theorem capMaj_half_or_more (f : ℝ) (hf : 1 / 2 ≤ f) (hf1 : f ≤ 1) (j : ℕ) :
    1 / 2 ≤ capMaj (2 * j + 1) f := by
  sorry

/-- **The smallest odd sizes, as claimed** (G_ROUND3.md §3.5, the cells quoted above the section; out/G_formulas.txt
§4c). Each entry is (f, ε, two panels, one panel): the smallest odd k with capMaj k f² ≤ ε, and the smallest odd k
with capMaj k f ≤ ε. Not listed here: f = 0.1 at ε = 10⁻² for two panels, which is 1 (`smallest_k_f10`), and f = 0.4
at ε = 10⁻⁶ for one panel (`smallest_k_apart`). -/
theorem smallest_k_table :
    ∀ c ∈ ([(1 / 10, 1 / 10 ^ 4, 5, 13), (1 / 10, 1 / 10 ^ 6, 9, 23),
            (1 / 5, 1 / 100, 5, 13), (1 / 5, 1 / 10 ^ 4, 13, 31), (1 / 5, 1 / 10 ^ 6, 21, 51),
            (3 / 10, 1 / 100, 9, 31), (3 / 10, 1 / 10 ^ 4, 31, 79), (3 / 10, 1 / 10 ^ 6, 55, 131),
            (2 / 5, 1 / 100, 41, 133), (2 / 5, 1 / 10 ^ 4, 133, 339)] : List (ℝ × ℝ × ℕ × ℕ)),
      IsLeast {k : ℕ | Odd k ∧ capMaj k c.1 ^ 2 ≤ c.2.1} c.2.2.1 ∧
      IsLeast {k : ℕ | Odd k ∧ capMaj k c.1 ≤ c.2.1} c.2.2.2 := by
  sorry

/-- **The two cells listed apart** (G_ROUND3.md §3.5: "f = 0.1: ε = 10⁻²: 3 [5]" and "f = 0.4: ... 235 [none below
400]"). At f = 0.1, ε = 10⁻²: the smallest odd k with the square at most 10⁻² is 1 and with it below 10⁻² is 3; one
panel 5. At f = 0.4, ε = 10⁻⁶: two panels 235; one panel: no odd k below 400. -/
theorem smallest_k_apart :
    IsLeast {k : ℕ | Odd k ∧ capMaj k (1 / 10) ^ 2 ≤ 1 / 100} 1 ∧
    IsLeast {k : ℕ | Odd k ∧ capMaj k (1 / 10) ^ 2 < 1 / 100} 3 ∧
    IsLeast {k : ℕ | Odd k ∧ capMaj k (1 / 10) ≤ 1 / 100} 5 ∧
    IsLeast {k : ℕ | Odd k ∧ capMaj k (2 / 5) ^ 2 ≤ 1 / 10 ^ 6} 235 ∧
    ∀ k : ℕ, Odd k → k < 400 → 1 / 10 ^ 6 < capMaj k (2 / 5) := by
  sorry

/-- **The panel sizes in the papers** (Paper II, §9: "A finding's panels have the smallest odd k_J at which that square
is at most a tolerated chance ε_J, odd so that no panel ties; every larger size meets it too. At χ = 0.2 and ε_J =
10⁻⁴ that is 13"; "A flag's fresh panel decides alone, so its size is the smallest odd k_J whose single tail is at
most its tolerance: 31 at χ = 0.2 and 10⁻⁴"; Paper I, §2.2: "with a fifth of the pool captured and a chance of one in
ten thousand that captured majorities confirm a finding, a finding's panels have 13 judges"; G_ROUND3.md §§3.6 and
6.2: "k = 13 at f = 0.2"). -/
theorem paper_panel_sizes :
    IsLeast {k : ℕ | Odd k ∧ capMaj k (1 / 5) ^ 2 ≤ 1 / 10 ^ 4} 13 ∧
    (∀ k : ℕ, 13 ≤ k → capMaj k (1 / 5) ^ 2 ≤ 1 / 10 ^ 4) ∧
    IsLeast {k : ℕ | Odd k ∧ capMaj k (1 / 5) ≤ 1 / 10 ^ 4} 31 ∧
    (∀ k : ℕ, 31 ≤ k → capMaj k (1 / 5) ≤ 1 / 10 ^ 4) := by
  sorry

/-- **Panels when honest judges err** (Paper II, §9: "If honest judges also confirm a false accusation with some
chance, χ plus that chance times 1 − χ takes the place of χ: at χ = 0.2, 15 judges keep a wrongful finding below 10⁻⁴
if that chance is 1%, and 21 do if it is 5%"). Both are true. **But neither is the smallest odd size**: 13 judges
already do at 1%, and 17 at 5% (out/G_formulas.txt §4b printed only k = 3, 5, 7, 9, 11, 15 and 21). -/
theorem paper_honest_error :
    capMaj 15 (1 / 5 + 1 / 100 * (1 - 1 / 5)) ^ 2 < 1 / 10 ^ 4 ∧
    capMaj 21 (1 / 5 + 5 / 100 * (1 - 1 / 5)) ^ 2 < 1 / 10 ^ 4 ∧
    IsLeast {k : ℕ | Odd k ∧ capMaj k (1 / 5 + 1 / 100 * (1 - 1 / 5)) ^ 2 < 1 / 10 ^ 4} 13 ∧
    IsLeast {k : ℕ | Odd k ∧ capMaj k (1 / 5 + 5 / 100 * (1 - 1 / 5)) ^ 2 < 1 / 10 ^ 4} 17 := by
  sorry

/-! ## 5. The worked example, as the papers now give it -/

/-- **Five parties and the pool's unit: a cap of 5** (Paper I, §2.3: "with a two-thirds quorum among 100 roles, five
parties acting together and a room of 2, the cap is 5 roles, since the five parties' caps, one more for the unlinked
names and the room make 6 × 5 + 2 = 32, below 34. Then at least 20 counted units (parties, with the unlinked names as
one) hold roles when none is left to the fallback, and, if all five are one actor's fronts, the deposit must exceed a
sixth of the largest budget assumed"; Paper II, §9: "At N = 100 with a two-thirds quorum
(σN = 34), a room of 2 and m = 6, the cap is 5 and at least 20 units hold roles; with ξ = 0, one of the six units
being that of unlinked names, the deposit must exceed β/6"). The quorum ⌈2N/3⌉ = 67 and its h* = 34; 6 × 5 + 2 = 32
< 34; 5 is the largest cap C with 6·C + 2 < 34; ⌈98/5⌉ = 20; and, by Paper II's Proposition 14 with m = 6 and ξ = 0
(⌊β/D⌋ ≤ m − ξ − 1 exactly when D > β/(m − ξ)), ⌊β/D⌋ ≤ 5 exactly when D > β/6. -/
theorem example_five_parties :
    IsLeast {Q : ℕ | (2 / 3 : ℝ) * 100 ≤ Q} 67 ∧ min (2 * 67 - 100) (100 - 67 + 1) = 34 ∧
    6 * 5 + 2 = 32 ∧ 32 < 34 ∧
    IsGreatest {C : ℕ | 6 * C + 2 < 34} 5 ∧
    ⌈((100 : ℝ) - 2) / 5⌉₊ = 20 ∧
    (∀ β D : ℝ, 0 < D → (⌊β / D⌋₊ ≤ 6 - 0 - 1 ↔ β / (6 - 0) < D)) := by
  sorry

/-- **Six parties and the pool's unit: a cap of 4** (drafts/CHECK_G_TEXT_2026-12-03.md, finding 1: "Paper I sets
m = 6, a cap of 5 and a deposit above a seventh of the budget, while the unlinked names' shared cap ... is left out:
7 × 5 + 2 = 37 ≥ 34"; the coordinator's "six-parties-at-4% case"; the current papers do not print it). Seven units
(six parties and the pool's): a cap of 5 fails (7 × 5 + 2 = 37 ≥ 34); 4 is the largest cap C with 7·C + 2 < 34
(7 × 4 + 2 = 30); at least ⌈98/4⌉ = 25 units hold roles when every role is filled; and with m = 7 and ξ = 0,
⌊β/D⌋ ≤ 6 exactly when D > β/7. -/
theorem example_six_parties :
    7 * 5 + 2 = 37 ∧ 34 ≤ 7 * 5 + 2 ∧ 7 * 4 + 2 = 30 ∧ 30 < 34 ∧
    IsGreatest {C : ℕ | 7 * C + 2 < 34} 4 ∧
    ⌈((100 : ℝ) - 2) / 4⌉₊ = 25 ∧
    (∀ β D : ℝ, 0 < D → (⌊β / D⌋₊ ≤ 7 - 0 - 1 ↔ β / (7 - 0) < D)) := by
  sorry

/-! ## 6. Paper I, §2.3: the outsider that catches up -/

/-- **When an outsider equals all the rest** (Paper I, §2.3: "An outsider with a share φ below one half of frontier
compute, which gains on the rest by a factor 1 + η a round, equals all of them together after
ln((1 − φ)/φ)/ln(1 + η) rounds, since φ(1 + η)^t ≥ 1 − φ exactly then"). For 0 < φ < 1 and η > 0, and every whole
number of rounds t: φ(1 + η)^t ≥ 1 − φ exactly when t ≥ ln((1 − φ)/φ)/ln(1 + η). (BLIND_READ_M8.md, Part 2, optional
statement.) -/
theorem outsider_rounds (φ η : ℝ) (hφ : 0 < φ) (hφ1 : φ < 1) (hη : 0 < η) (t : ℕ) :
    1 - φ ≤ φ * (1 + η) ^ t ↔ Real.log ((1 - φ) / φ) / Real.log (1 + η) ≤ t := by
  sorry

/-- **The twelfth round** (Paper I, §2.3: "in the twelfth round at φ = 5% and η = 30%"). The least whole t with
(1/20)·(1.3)^t ≥ 1 − 1/20 is 12 (1.3¹¹ ≈ 17.9 < 19 ≤ 1.3¹² ≈ 23.3). (BLIND_READ_M8.md, Part 2, optional statement.) -/
theorem outsider_twelfth :
    IsLeast {t : ℕ | 1 - (1 / 20 : ℝ) ≤ 1 / 20 * (1 + 3 / 10) ^ t} 12 := by
  sorry

end M8b
