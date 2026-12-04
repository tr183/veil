/-
Upside study, milestone M8b: the proofs (3 December 2026). Every definition, statement and docstring of
M8b_Statements_v2.lean is repeated here word for word, with a proof in place of each `sorry`;
code/M8_check_statements.py checks that. Helper lemmas, marked as helpers, sit before the theorems that use them. The
binomial-tail helpers `h_tailSum` to `h_binTail_diff` are milestone 7's (tools/lean_pilot/Proofs_M7a_v2.lean, where
they are `m7a_…`), copied with their proofs and renamed, with milestone 1's `Roles`, `count` and `indep`. A figure is
evaluated by casting `binTail` to its rational twin `binTailQ` and deciding the rational statement in the kernel
(`decide +kernel`), as in milestone 7. Checked with Lean 4.36.0 and Mathlib through tools/lean_pilot/lean41.sh or
lean12.sh; the run is recorded in M8_RUN.txt. Allowed axioms: propext, Classical.choice, Quot.sound. No `sorry`, no
`native_decide`.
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

/-! ### Helpers (not statements of the milestone): milestone 1's roles, milestone 7's binomial tails, evaluation -/

-- As in milestone 7's proof files: this linter fails on the long terms of kernel evaluation.
set_option linter.constructorNameAsVariable false
-- An elaborator limit, not a kernel one: unifying a stated figure with a tail of more than about 200 terms unfolds
-- the tail while elaborating (milestone 7 met the same limit). The kernel's checks are not affected.
set_option maxRecDepth 20000

/-- Helper (milestone 1): the state of N roles, `true` meaning bad. -/
abbrev Roles (N : ℕ) := Fin N → Bool

/-- Helper (milestone 1): the number of bad roles. -/
def count {N : ℕ} (x : Roles N) : ℕ := (Finset.univ.filter (fun i => x i = true)).card

/-- Helper (milestone 1): the chance that independent roles, bad with chances `p i`, are in the state `x`. -/
def indep {N : ℕ} (p : Fin N → ℝ) (x : Roles N) : ℝ := ∏ i, if x i = true then p i else 1 - p i

/-- The chance that independent roles with chances `p` have at least `h` bad ones. -/
noncomputable def h_tailSum {n : ℕ} (p : Fin n → ℝ) (h : ℕ) : ℝ :=
  ∑ x : Roles n, if h ≤ count x then indep p x else 0

theorem h_count_cons {n : ℕ} (b : Bool) (y : Roles n) :
    count (Fin.cons b y : Roles (n + 1)) = (if b = true then 1 else 0) + count y := by
  simp only [count, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp

theorem h_indep_cons {n : ℕ} (p : Fin (n + 1) → ℝ) (b : Bool) (y : Roles n) :
    indep p (Fin.cons b y : Roles (n + 1)) = (if b = true then p 0 else 1 - p 0) * indep (fun i => p i.succ) y := by
  simp only [indep]
  rw [Fin.prod_univ_succ]
  simp

-- milestone 7's proof, as it stands, uses `if_pos` and `if_neg`, deprecated in this Mathlib
set_option linter.deprecated false in
theorem h_tailSum_succ {n : ℕ} (p : Fin (n + 1) → ℝ) (h : ℕ) :
    h_tailSum p h = p 0 * h_tailSum (fun i => p i.succ) (h - 1) + (1 - p 0) * h_tailSum (fun i => p i.succ) h := by
  unfold h_tailSum
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))
    (fun by' => if h ≤ count (Fin.cons by'.1 by'.2 : Roles (n + 1)) then indep p (Fin.cons by'.1 by'.2) else 0)
    _ (fun by' => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [h_count_cons, h_indep_cons, if_true, Bool.false_eq_true, if_false, zero_add]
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

theorem h_indep_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (x : Roles n) : 0 ≤ indep p x := by
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs
  · exact (hp i).1
  · linarith [(hp i).2]

-- milestone 7's proof, as it stands, uses `if_pos` and `if_neg`, deprecated in this Mathlib
set_option linter.deprecated false in
theorem h_tailSum_anti {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {h h' : ℕ} (hh : h' ≤ h) :
    h_tailSum p h ≤ h_tailSum p h' := by
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hc : h ≤ count x
  · rw [if_pos hc, if_pos (hh.trans hc)]
  · rw [if_neg hc]
    split_ifs
    · exact h_indep_nonneg p hp x
    · exact le_rfl

theorem h_tailSum_zero {n : ℕ} (p : Fin n → ℝ) : h_tailSum p 0 = 1 := by
  induction n with
  | zero => simp [h_tailSum, indep]
  | succ n ih => rw [h_tailSum_succ, Nat.zero_sub, ih]; ring

/-- A state of the roles is the set of the bad ones. -/
def h_badSet (n : ℕ) : Roles n ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter (fun i => x i = true)
  invFun s := fun i => decide (i ∈ s)
  left_inv x := by funext i; simp
  right_inv s := by ext i; simp

theorem h_indep_const {n : ℕ} (q : ℝ) (x : Roles n) :
    indep (fun _ : Fin n => q) x = q ^ count x * (1 - q) ^ (n - count x) := by
  unfold indep count
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => x i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

theorem h_tailSum_const (n h : ℕ) (q : ℝ) : h_tailSum (fun _ : Fin n => q) h = binTail n h q := by
  unfold h_tailSum binTail
  have e : ∀ x : Roles n, (if h ≤ count x then indep (fun _ : Fin n => q) x else 0)
      = (fun m : ℕ => if h ≤ m then q ^ m * (1 - q) ^ (n - m) else 0) (h_badSet n x).card := by
    intro x
    rw [h_indep_const]
    rfl
  simp only [e]
  rw [Equiv.sum_comp (h_badSet n) (fun s : Finset (Fin n) =>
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

theorem h_binTail_bounds (n h : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ binTail n h q ∧ binTail n h q ≤ 1 := by
  rw [← h_tailSum_const]
  refine ⟨?_, ?_⟩
  · refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact h_indep_nonneg _ (fun _ => ⟨hq, hq1⟩) x
    · exact le_rfl
  · exact (h_tailSum_anti _ (fun _ => ⟨hq, hq1⟩) (Nat.zero_le h)).trans (h_tailSum_zero _).le

theorem h_binTail_succ (n h : ℕ) (q : ℝ) :
    binTail (n + 1) h q = q * binTail n (h - 1) q + (1 - q) * binTail n h q := by
  have := h_tailSum_succ (fun _ : Fin (n + 1) => q) h
  simp only [h_tailSum_const] at this
  exact this

theorem h_binTail_anti (n : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) {h h' : ℕ} (hh : h' ≤ h) :
    binTail n h q ≤ binTail n h' q := by
  rw [← h_tailSum_const, ← h_tailSum_const]
  exact h_tailSum_anti _ (fun _ => ⟨hq, hq1⟩) hh

/-- One more term of the tail: the binomial chance of exactly `k`. -/
theorem h_binTail_diff (n k : ℕ) (q : ℝ) (hk : k ≤ n) :
    binTail n k q = (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) + binTail n (k + 1) q := by
  unfold binTail
  rw [← Finset.sum_Ioc_add_eq_sum_Icc hk, add_comm]
  congr 1
  congr 1
  ext i
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega


/-- Helper: the rational twin of `binTail`, evaluated by the kernel. -/
def binTailQ (N h : ℕ) (q : ℚ) : ℚ :=
  ∑ k ∈ Finset.Icc h N, (N.choose k : ℚ) * q ^ k * (1 - q) ^ (N - k)

theorem binTail_cast (N h : ℕ) (q : ℚ) : binTail N h (q : ℝ) = (binTailQ N h q : ℝ) := by
  simp [binTail, binTailQ]

theorem capMaj_cast (k : ℕ) (q : ℚ) (x : ℝ) (hx : x = q) : capMaj k x = (binTailQ k (k / 2 + 1) q : ℝ) := by
  rw [hx]
  exact binTail_cast _ _ _

theorem ev_le (k : ℕ) (q ε : ℚ) (x y : ℝ) (hx : x = q) (hy : y = ε) (h : binTailQ k (k / 2 + 1) q ≤ ε) :
    capMaj k x ≤ y := by
  rw [capMaj_cast k q x hx, hy]; exact_mod_cast h

theorem ev_lt (k : ℕ) (q ε : ℚ) (x y : ℝ) (hx : x = q) (hy : y = ε) (h : binTailQ k (k / 2 + 1) q < ε) :
    capMaj k x < y := by
  rw [capMaj_cast k q x hx, hy]; exact_mod_cast h

theorem ev_ge (k : ℕ) (q ε : ℚ) (x y : ℝ) (hx : x = q) (hy : y = ε) (h : ε ≤ binTailQ k (k / 2 + 1) q) :
    y ≤ capMaj k x := by
  rw [capMaj_cast k q x hx, hy]; exact_mod_cast h

theorem ev_gt (k : ℕ) (q ε : ℚ) (x y : ℝ) (hx : x = q) (hy : y = ε) (h : ε < binTailQ k (k / 2 + 1) q) :
    y < capMaj k x := by
  rw [capMaj_cast k q x hx, hy]; exact_mod_cast h

theorem ev_sq_le (k : ℕ) (q ε : ℚ) (x y : ℝ) (hx : x = q) (hy : y = ε)
    (h : binTailQ k (k / 2 + 1) q ^ 2 ≤ ε) : capMaj k x ^ 2 ≤ y := by
  rw [capMaj_cast k q x hx, hy]; exact_mod_cast h

theorem ev_sq_lt (k : ℕ) (q ε : ℚ) (x y : ℝ) (hx : x = q) (hy : y = ε)
    (h : binTailQ k (k / 2 + 1) q ^ 2 < ε) : capMaj k x ^ 2 < y := by
  rw [capMaj_cast k q x hx, hy]; exact_mod_cast h

theorem ev_sq_ge (k : ℕ) (q ε : ℚ) (x y : ℝ) (hx : x = q) (hy : y = ε)
    (h : ε ≤ binTailQ k (k / 2 + 1) q ^ 2) : y ≤ capMaj k x ^ 2 := by
  rw [capMaj_cast k q x hx, hy]; exact_mod_cast h

theorem ev_sq_gt (k : ℕ) (q ε : ℚ) (x y : ℝ) (hx : x = q) (hy : y = ε)
    (h : ε < binTailQ k (k / 2 + 1) q ^ 2) : y < capMaj k x ^ 2 := by
  rw [capMaj_cast k q x hx, hy]; exact_mod_cast h

theorem ev_eq (k : ℕ) (q v : ℚ) (x : ℝ) (hx : x = q) (h : binTailQ k (k / 2 + 1) q = v) :
    capMaj k x = v := by
  rw [capMaj_cast k q x hx, h]

/-- Helper: the rational twin of `capMajPool`. -/
def poolQ (J F k : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc (k / 2 + 1) k, ((F.choose j : ℚ) * ((J - F).choose (k - j) : ℚ)) / (J.choose k : ℚ)

theorem pool_cast (J F k : ℕ) : capMajPool J F k = (poolQ J F k : ℝ) := by
  simp [capMajPool, poolQ]

theorem pool_ge (J F k : ℕ) (ε : ℚ) (y : ℝ) (hy : y = ε) (h : ε ≤ poolQ J F k) : y ≤ capMajPool J F k := by
  rw [pool_cast, hy]; exact_mod_cast h

theorem pool_lt (J F k : ℕ) (ε : ℚ) (y : ℝ) (hy : y = ε) (h : poolQ J F k < ε) : capMajPool J F k < y := by
  rw [pool_cast, hy]; exact_mod_cast h

/-- Helper: ⌊x⌋₊ = n when x = n. -/
theorem floor_eq_of (x : ℝ) (n : ℕ) (hx : x = n) : ⌊x⌋₊ = n := by
  rw [hx, Nat.floor_natCast]

/-- Helper: ⌈x⌉₊ = n from n − 1 < x ≤ n. -/
theorem ceil_eq_of (x : ℝ) (n : ℕ) (h1 : (n : ℝ) - 1 < x) (h2 : x ≤ n) : ⌈x⌉₊ = n := by
  apply le_antisymm (Nat.ceil_le.mpr h2)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn]; exact Nat.zero_le _
  · have hn1 : 1 ≤ n := hn
    have : n - 1 < ⌈x⌉₊ := by
      rw [Nat.lt_ceil, Nat.cast_sub hn1]
      push_cast
      linarith
    omega

/-- Helper: the fewest whole x with a ≤ x. -/
theorem least_nat_ge (a : ℝ) (n : ℕ) (h1 : a ≤ n) (h2 : (n : ℝ) - 1 < a) : IsLeast {x : ℕ | a ≤ x} n := by
  refine ⟨h1, fun x hx => ?_⟩
  have hx' : a ≤ (x : ℝ) := hx
  by_contra hlt
  push Not at hlt
  have h3 : x + 1 ≤ n := hlt
  have h4 : ((x + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
  push_cast at h4
  linarith

/-- Helper: the fewest whole x with a < x. -/
theorem least_nat_gt (a : ℝ) (n : ℕ) (h1 : a < n) (h2 : (n : ℝ) - 1 ≤ a) : IsLeast {x : ℕ | a < x} n := by
  refine ⟨h1, fun x hx => ?_⟩
  have hx' : a < (x : ℝ) := hx
  by_contra hlt
  push Not at hlt
  have h3 : x + 1 ≤ n := hlt
  have h4 : ((x + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
  push_cast at h4
  linarith

/-- Helper: the largest whole C with m·C + R < x, from the bracket of x. -/
theorem greatest_of (m R c : ℕ) (x : ℝ) (_hm : 0 < m) (h1 : ((m * c + R : ℕ) : ℝ) < x)
    (h2 : x ≤ ((m * (c + 1) + R : ℕ) : ℝ)) : IsGreatest {C : ℕ | ((m * C + R : ℕ) : ℝ) < x} c := by
  refine ⟨h1, fun C hC => ?_⟩
  have hC' : ((m * C + R : ℕ) : ℝ) < x := hC
  have h3 : ((m * C + R : ℕ) : ℝ) < ((m * (c + 1) + R : ℕ) : ℝ) := lt_of_lt_of_le hC' h2
  have h4 : m * C + R < m * (c + 1) + R := by exact_mod_cast h3
  have h5 : m * C < m * (c + 1) := by omega
  have h6 := Nat.lt_of_mul_lt_mul_left h5
  omega

/-- Helper: a cell of the table of §2.5 from its three facts. -/
theorem capCell_of (N m R cap fl : ℕ) (θ e share : ℝ) (hm : 0 < m) (hR : ⌊e * N⌋₊ = R)
    (hs : (θ - e) / m = share) (h1 : ((m * cap + R : ℕ) : ℝ) < θ * N)
    (h2 : θ * N ≤ ((m * (cap + 1) + R : ℕ) : ℝ)) (hfl : ⌈((N : ℝ) - R) / cap⌉₊ = fl) :
    CapCell N θ e m share cap fl := by
  unfold CapCell
  rw [hR]
  exact ⟨hs, greatest_of m R cap (θ * N) hm h1 h2, hfl⟩

/-- **The harmful levels of the table** (G_ROUND3.md §2.5: "At N = 100, θ = 1/3 makes 34 roles harmful (h* = 34) and
θ = 1/2 makes 50 harmful"): the fewest roles x with x ≥ θN; and the rooms ⌊eN⌋ of the three columns. -/
theorem cap_table_levels :
    IsLeast {x : ℕ | (1 / 3 : ℝ) * 100 ≤ x} 34 ∧ IsLeast {x : ℕ | (1 / 2 : ℝ) * 100 ≤ x} 50 ∧
    ⌊(0 : ℝ) * 100⌋₊ = 0 ∧ ⌊(2 / 100 : ℝ) * 100⌋₊ = 2 ∧ ⌊(5 / 100 : ℝ) * 100⌋₊ = 5 := by
  exact ⟨least_nat_ge _ 34 (by norm_num) (by norm_num), least_nat_ge _ 50 (by norm_num) (by norm_num),
    floor_eq_of _ 0 (by norm_num), floor_eq_of _ 2 (by norm_num), floor_eq_of _ 5 (by norm_num)⟩

/-- **§2.5, column θ = 1/3, e = 0** (G_ROUND3.md §2.5, the table; out/G_formulas.txt §1), m = 1 to 10:
"1/3: 33% [4] | 1/6: 16% [7] | 1/9: 11% [10] | 1/12: 8% [13] | 1/15: 6% [17] | 1/18: 5% [20] | 1/21: 4% [25] |
1/24: 4% [25] | 1/27: 3% [34] | 1/30: 3% [34]". -/
theorem cap_table_third_e0 :
    CapCell 100 (1 / 3) 0 1 (1 / 3) 33 4 ∧ CapCell 100 (1 / 3) 0 2 (1 / 6) 16 7 ∧
    CapCell 100 (1 / 3) 0 3 (1 / 9) 11 10 ∧ CapCell 100 (1 / 3) 0 4 (1 / 12) 8 13 ∧
    CapCell 100 (1 / 3) 0 5 (1 / 15) 6 17 ∧ CapCell 100 (1 / 3) 0 6 (1 / 18) 5 20 ∧
    CapCell 100 (1 / 3) 0 7 (1 / 21) 4 25 ∧ CapCell 100 (1 / 3) 0 8 (1 / 24) 4 25 ∧
    CapCell 100 (1 / 3) 0 9 (1 / 27) 3 34 ∧ CapCell 100 (1 / 3) 0 10 (1 / 30) 3 34 := by
  have hR : ⌊(0 : ℝ) * ((100 : ℕ) : ℝ)⌋₊ = 0 := floor_eq_of _ 0 (by norm_num)
  exact ⟨capCell_of 100 1 0 33 4 (1 / 3) 0 (1 / 3) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 2 0 16 7 (1 / 3) 0 (1 / 6) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 3 0 11 10 (1 / 3) 0 (1 / 9) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 4 0 8 13 (1 / 3) 0 (1 / 12) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 5 0 6 17 (1 / 3) 0 (1 / 15) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 6 0 5 20 (1 / 3) 0 (1 / 18) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 7 0 4 25 (1 / 3) 0 (1 / 21) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 8 0 4 25 (1 / 3) 0 (1 / 24) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 9 0 3 34 (1 / 3) 0 (1 / 27) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 10 0 3 34 (1 / 3) 0 (1 / 30) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num))⟩

/-- **§2.5, column θ = 1/3, e = 2%**, m = 1 to 10: "47/150: 31% [4] | 47/300: 15% [7] | 47/450: 10% [10] |
47/600: 7% [14] | 47/750: 6% [17] | 47/900: 5% [20] | 47/1050: 4% [25] | 47/1200: 3% [33] | 47/1350: 3% [33] |
47/1500: 3% [33]". -/
theorem cap_table_third_e2 :
    CapCell 100 (1 / 3) (2 / 100) 1 (47 / 150) 31 4 ∧ CapCell 100 (1 / 3) (2 / 100) 2 (47 / 300) 15 7 ∧
    CapCell 100 (1 / 3) (2 / 100) 3 (47 / 450) 10 10 ∧ CapCell 100 (1 / 3) (2 / 100) 4 (47 / 600) 7 14 ∧
    CapCell 100 (1 / 3) (2 / 100) 5 (47 / 750) 6 17 ∧ CapCell 100 (1 / 3) (2 / 100) 6 (47 / 900) 5 20 ∧
    CapCell 100 (1 / 3) (2 / 100) 7 (47 / 1050) 4 25 ∧ CapCell 100 (1 / 3) (2 / 100) 8 (47 / 1200) 3 33 ∧
    CapCell 100 (1 / 3) (2 / 100) 9 (47 / 1350) 3 33 ∧ CapCell 100 (1 / 3) (2 / 100) 10 (47 / 1500) 3 33 := by
  have hR : ⌊((2 / 100) : ℝ) * ((100 : ℕ) : ℝ)⌋₊ = 2 := floor_eq_of _ 2 (by norm_num)
  exact ⟨capCell_of 100 1 2 31 4 (1 / 3) (2 / 100) (47 / 150) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 2 2 15 7 (1 / 3) (2 / 100) (47 / 300) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 3 2 10 10 (1 / 3) (2 / 100) (47 / 450) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 4 2 7 14 (1 / 3) (2 / 100) (47 / 600) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 5 2 6 17 (1 / 3) (2 / 100) (47 / 750) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 6 2 5 20 (1 / 3) (2 / 100) (47 / 900) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 7 2 4 25 (1 / 3) (2 / 100) (47 / 1050) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 8 2 3 33 (1 / 3) (2 / 100) (47 / 1200) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 9 2 3 33 (1 / 3) (2 / 100) (47 / 1350) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 10 2 3 33 (1 / 3) (2 / 100) (47 / 1500) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num))⟩

/-- **§2.5, column θ = 1/3, e = 5%**, m = 1 to 10: "17/60: 28% [4] | 17/120: 14% [7] | 17/180: 9% [11] |
17/240: 7% [14] | 17/300: 5% [19] | 17/360: 4% [24] | 17/420: 4% [24] | 17/480: 3% [32] | 17/540: 3% [32] |
17/600: 2% [48]". -/
theorem cap_table_third_e5 :
    CapCell 100 (1 / 3) (5 / 100) 1 (17 / 60) 28 4 ∧ CapCell 100 (1 / 3) (5 / 100) 2 (17 / 120) 14 7 ∧
    CapCell 100 (1 / 3) (5 / 100) 3 (17 / 180) 9 11 ∧ CapCell 100 (1 / 3) (5 / 100) 4 (17 / 240) 7 14 ∧
    CapCell 100 (1 / 3) (5 / 100) 5 (17 / 300) 5 19 ∧ CapCell 100 (1 / 3) (5 / 100) 6 (17 / 360) 4 24 ∧
    CapCell 100 (1 / 3) (5 / 100) 7 (17 / 420) 4 24 ∧ CapCell 100 (1 / 3) (5 / 100) 8 (17 / 480) 3 32 ∧
    CapCell 100 (1 / 3) (5 / 100) 9 (17 / 540) 3 32 ∧ CapCell 100 (1 / 3) (5 / 100) 10 (17 / 600) 2 48 := by
  have hR : ⌊((5 / 100) : ℝ) * ((100 : ℕ) : ℝ)⌋₊ = 5 := floor_eq_of _ 5 (by norm_num)
  exact ⟨capCell_of 100 1 5 28 4 (1 / 3) (5 / 100) (17 / 60) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 2 5 14 7 (1 / 3) (5 / 100) (17 / 120) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 3 5 9 11 (1 / 3) (5 / 100) (17 / 180) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 4 5 7 14 (1 / 3) (5 / 100) (17 / 240) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 5 5 5 19 (1 / 3) (5 / 100) (17 / 300) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 6 5 4 24 (1 / 3) (5 / 100) (17 / 360) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 7 5 4 24 (1 / 3) (5 / 100) (17 / 420) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 8 5 3 32 (1 / 3) (5 / 100) (17 / 480) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 9 5 3 32 (1 / 3) (5 / 100) (17 / 540) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 10 5 2 48 (1 / 3) (5 / 100) (17 / 600) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num))⟩

/-- **§2.5, column θ = 1/2, e = 0**, m = 1 to 10: "1/2: 49% [3] | 1/4: 24% [5] | 1/6: 16% [7] | 1/8: 12% [9] |
1/10: 9% [12] | 1/12: 8% [13] | 1/14: 7% [15] | 1/16: 6% [17] | 1/18: 5% [20] | 1/20: 4% [25]". -/
theorem cap_table_half_e0 :
    CapCell 100 (1 / 2) 0 1 (1 / 2) 49 3 ∧ CapCell 100 (1 / 2) 0 2 (1 / 4) 24 5 ∧
    CapCell 100 (1 / 2) 0 3 (1 / 6) 16 7 ∧ CapCell 100 (1 / 2) 0 4 (1 / 8) 12 9 ∧
    CapCell 100 (1 / 2) 0 5 (1 / 10) 9 12 ∧ CapCell 100 (1 / 2) 0 6 (1 / 12) 8 13 ∧
    CapCell 100 (1 / 2) 0 7 (1 / 14) 7 15 ∧ CapCell 100 (1 / 2) 0 8 (1 / 16) 6 17 ∧
    CapCell 100 (1 / 2) 0 9 (1 / 18) 5 20 ∧ CapCell 100 (1 / 2) 0 10 (1 / 20) 4 25 := by
  have hR : ⌊(0 : ℝ) * ((100 : ℕ) : ℝ)⌋₊ = 0 := floor_eq_of _ 0 (by norm_num)
  exact ⟨capCell_of 100 1 0 49 3 (1 / 2) 0 (1 / 2) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 2 0 24 5 (1 / 2) 0 (1 / 4) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 3 0 16 7 (1 / 2) 0 (1 / 6) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 4 0 12 9 (1 / 2) 0 (1 / 8) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 5 0 9 12 (1 / 2) 0 (1 / 10) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 6 0 8 13 (1 / 2) 0 (1 / 12) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 7 0 7 15 (1 / 2) 0 (1 / 14) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 8 0 6 17 (1 / 2) 0 (1 / 16) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 9 0 5 20 (1 / 2) 0 (1 / 18) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 10 0 4 25 (1 / 2) 0 (1 / 20) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num))⟩

/-- **§2.5, column θ = 1/2, e = 2%**, m = 1 to 10: "12/25: 47% [3] | 6/25: 23% [5] | 4/25: 15% [7] | 3/25: 11% [9] |
12/125: 9% [11] | 2/25: 7% [14] | 12/175: 6% [17] | 3/50: 5% [20] | 4/75: 5% [20] | 6/125: 4% [25]". -/
theorem cap_table_half_e2 :
    CapCell 100 (1 / 2) (2 / 100) 1 (12 / 25) 47 3 ∧ CapCell 100 (1 / 2) (2 / 100) 2 (6 / 25) 23 5 ∧
    CapCell 100 (1 / 2) (2 / 100) 3 (4 / 25) 15 7 ∧ CapCell 100 (1 / 2) (2 / 100) 4 (3 / 25) 11 9 ∧
    CapCell 100 (1 / 2) (2 / 100) 5 (12 / 125) 9 11 ∧ CapCell 100 (1 / 2) (2 / 100) 6 (2 / 25) 7 14 ∧
    CapCell 100 (1 / 2) (2 / 100) 7 (12 / 175) 6 17 ∧ CapCell 100 (1 / 2) (2 / 100) 8 (3 / 50) 5 20 ∧
    CapCell 100 (1 / 2) (2 / 100) 9 (4 / 75) 5 20 ∧ CapCell 100 (1 / 2) (2 / 100) 10 (6 / 125) 4 25 := by
  have hR : ⌊((2 / 100) : ℝ) * ((100 : ℕ) : ℝ)⌋₊ = 2 := floor_eq_of _ 2 (by norm_num)
  exact ⟨capCell_of 100 1 2 47 3 (1 / 2) (2 / 100) (12 / 25) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 2 2 23 5 (1 / 2) (2 / 100) (6 / 25) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 3 2 15 7 (1 / 2) (2 / 100) (4 / 25) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 4 2 11 9 (1 / 2) (2 / 100) (3 / 25) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 5 2 9 11 (1 / 2) (2 / 100) (12 / 125) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 6 2 7 14 (1 / 2) (2 / 100) (2 / 25) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 7 2 6 17 (1 / 2) (2 / 100) (12 / 175) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 8 2 5 20 (1 / 2) (2 / 100) (3 / 50) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 9 2 5 20 (1 / 2) (2 / 100) (4 / 75) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 10 2 4 25 (1 / 2) (2 / 100) (6 / 125) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num))⟩

/-- **§2.5, column θ = 1/2, e = 5%**, m = 1 to 10: "9/20: 44% [3] | 9/40: 22% [5] | 3/20: 14% [7] | 9/80: 11% [9] |
9/100: 8% [12] | 3/40: 7% [14] | 9/140: 6% [16] | 9/160: 5% [19] | 1/20: 4% [24] | 9/200: 4% [24]". -/
theorem cap_table_half_e5 :
    CapCell 100 (1 / 2) (5 / 100) 1 (9 / 20) 44 3 ∧ CapCell 100 (1 / 2) (5 / 100) 2 (9 / 40) 22 5 ∧
    CapCell 100 (1 / 2) (5 / 100) 3 (3 / 20) 14 7 ∧ CapCell 100 (1 / 2) (5 / 100) 4 (9 / 80) 11 9 ∧
    CapCell 100 (1 / 2) (5 / 100) 5 (9 / 100) 8 12 ∧ CapCell 100 (1 / 2) (5 / 100) 6 (3 / 40) 7 14 ∧
    CapCell 100 (1 / 2) (5 / 100) 7 (9 / 140) 6 16 ∧ CapCell 100 (1 / 2) (5 / 100) 8 (9 / 160) 5 19 ∧
    CapCell 100 (1 / 2) (5 / 100) 9 (1 / 20) 4 24 ∧ CapCell 100 (1 / 2) (5 / 100) 10 (9 / 200) 4 24 := by
  have hR : ⌊((5 / 100) : ℝ) * ((100 : ℕ) : ℝ)⌋₊ = 5 := floor_eq_of _ 5 (by norm_num)
  exact ⟨capCell_of 100 1 5 44 3 (1 / 2) (5 / 100) (9 / 20) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 2 5 22 5 (1 / 2) (5 / 100) (9 / 40) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 3 5 14 7 (1 / 2) (5 / 100) (3 / 20) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 4 5 11 9 (1 / 2) (5 / 100) (9 / 80) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 5 5 8 12 (1 / 2) (5 / 100) (9 / 100) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 6 5 7 14 (1 / 2) (5 / 100) (3 / 40) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 7 5 6 16 (1 / 2) (5 / 100) (9 / 140) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 8 5 5 19 (1 / 2) (5 / 100) (9 / 160) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 9 5 4 24 (1 / 2) (5 / 100) (1 / 20) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num)),
    capCell_of 100 10 5 4 24 (1 / 2) (5 / 100) (9 / 200) (by norm_num) hR (by norm_num) (by norm_num) (by norm_num)
      (ceil_eq_of _ _ (by norm_num) (by norm_num))⟩

/-- Helper: the largest caps below 50 and below 51 roles, for any m ≥ 1 and room R ≤ 49. -/
theorem level_pair (m R : ℕ) (e : ℝ) (hm : 0 < m) (hR : ⌊e * 100⌋₊ = R) (hR49 : R ≤ 49) :
    ∃ C C' : ℕ,
      IsGreatest {C : ℕ | ((m * C + ⌊e * 100⌋₊ : ℕ) : ℝ) < (1 / 2 : ℝ) * 100} C ∧
      IsGreatest {C : ℕ | ((m * C + ⌊e * 100⌋₊ : ℕ) : ℝ) < (51 / 100 : ℝ) * 100} C' ∧
      C ≤ C' ∧ C' ≤ C + 1 := by
  rw [hR]
  have a1 := Nat.mul_div_le (49 - R) m
  have a2 := Nat.lt_mul_div_succ (49 - R) hm
  have b1 := Nat.mul_div_le (50 - R) m
  have b2 := Nat.lt_mul_div_succ (50 - R) hm
  have e50 : (1 / 2 : ℝ) * 100 = 50 := by norm_num
  have e51 : (51 / 100 : ℝ) * 100 = 51 := by norm_num
  refine ⟨(49 - R) / m, (50 - R) / m, greatest_of m R _ _ hm ?_ ?_, greatest_of m R _ _ hm ?_ ?_,
    Nat.div_le_div_right (by omega), ?_⟩
  · have : m * ((49 - R) / m) + R ≤ 49 := by omega
    have h' : ((m * ((49 - R) / m) + R : ℕ) : ℝ) ≤ 49 := by exact_mod_cast this
    rw [e50]
    linarith
  · have : 50 ≤ m * ((49 - R) / m + 1) + R := by omega
    have h' : (50 : ℝ) ≤ ((m * ((49 - R) / m + 1) + R : ℕ) : ℝ) := by exact_mod_cast this
    rw [e50]
    exact h'
  · have : m * ((50 - R) / m) + R ≤ 50 := by omega
    have h' : ((m * ((50 - R) / m) + R : ℕ) : ℝ) ≤ 50 := by exact_mod_cast this
    rw [e51]
    linarith
  · have : 51 ≤ m * ((50 - R) / m + 1) + R := by omega
    have h' : (51 : ℝ) ≤ ((m * ((50 - R) / m + 1) + R : ℕ) : ℝ) := by exact_mod_cast this
    rw [e51]
    exact h'
  · have e1 : ((49 - R) / m + 2) * m = m * ((49 - R) / m + 1) + m := by ring
    have h2 : (50 - R) / m < (49 - R) / m + 2 := by
      rw [Nat.div_lt_iff_lt_mul hm, e1]
      omega
    omega

/-- **The level of 51** (G_ROUND3.md §2.5: "Round 2 used 51 for a majority; with h* = 51 every cap in the θ = 1/2
columns is the same or one point higher"). For each room e of the table and m = 1 to 10, the largest cap with
51 roles harmful (θN = 51) is the largest cap of the θ = 1/2 column or one more. -/
theorem cap_table_level51 :
    ∀ e ∈ ([0, 2 / 100, 5 / 100] : List ℝ), ∀ m ∈ List.range' 1 10, ∃ C C' : ℕ,
      IsGreatest {C : ℕ | ((m * C + ⌊e * 100⌋₊ : ℕ) : ℝ) < (1 / 2 : ℝ) * 100} C ∧
      IsGreatest {C : ℕ | ((m * C + ⌊e * 100⌋₊ : ℕ) : ℝ) < (51 / 100 : ℝ) * 100} C' ∧
      C ≤ C' ∧ C' ≤ C + 1 := by
  intro e he m hm
  have hm' : 0 < m := by
    rw [List.mem_range'_1] at hm
    omega
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact level_pair m 0 0 hm' (floor_eq_of _ 0 (by norm_num)) (by norm_num)
  · exact level_pair m 2 (2 / 100) hm' (floor_eq_of _ 2 (by norm_num)) (by norm_num)
  · exact level_pair m 5 (5 / 100) hm' (floor_eq_of _ 5 (by norm_num)) (by norm_num)

/-! ## 2. The table of §3.1: θ from the quorum at N = 100 -/

/-- **§3.1, the quorums of the named rules** (G_ROUND3.md §3.1, column Q: "more than half 51 | three fifths 60 | two
thirds 67 | three quarters 75 | all 100"): the fewest roles above half of 100, and the fewest that are at least
three fifths, two thirds, three quarters and all of 100. -/
theorem quorum_table_Q :
    IsLeast {Q : ℕ | (100 : ℝ) / 2 < Q} 51 ∧ IsLeast {Q : ℕ | (3 / 5 : ℝ) * 100 ≤ Q} 60 ∧
    IsLeast {Q : ℕ | (2 / 3 : ℝ) * 100 ≤ Q} 67 ∧ IsLeast {Q : ℕ | (3 / 4 : ℝ) * 100 ≤ Q} 75 ∧
    IsLeast {Q : ℕ | (1 : ℝ) * 100 ≤ Q} 100 := by
  exact ⟨least_nat_gt _ 51 (by norm_num) (by norm_num), least_nat_ge _ 60 (by norm_num) (by norm_num),
    least_nat_ge _ 67 (by norm_num) (by norm_num), least_nat_ge _ 75 (by norm_num) (by norm_num),
    least_nat_ge _ 100 (by norm_num) (by norm_num)⟩

/-- Helper: two quorums that overlap only inside X exist exactly when 2·Qn ≤ |X| + N (M8's `quorum_equivocation`,
with its proof). -/
theorem equiv_iff {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (X : Finset ρ) (Qn : ℕ) :
    (∃ A B : Finset ρ, Qn ≤ A.card ∧ Qn ≤ B.card ∧ A ∩ B ⊆ X) ↔ 2 * Qn ≤ X.card + Fintype.card ρ := by
  constructor
  · rintro ⟨A, B, hA, hB, hsub⟩
    have h1 : (A ∩ B).card ≤ X.card := Finset.card_le_card hsub
    have h2 := Finset.card_union_add_card_inter A B
    have h3 : (A ∪ B).card ≤ Fintype.card ρ := Finset.card_le_univ _
    omega
  · intro h2
    by_cases hQX : Qn ≤ X.card
    · exact ⟨X, X, hQX, hQX, by rw [Finset.inter_self]⟩
    · push Not at hQX
      have hHX : (Finset.univ.filter (fun r => r ∉ X)).card + X.card = Fintype.card ρ := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ρ)) (p := fun r => r ∈ X)
        have hX : (Finset.univ : Finset ρ).filter (fun r => r ∈ X) = X := by
          ext r
          simp
        rw [hX, Finset.card_univ] at hpart
        omega
      obtain ⟨H1, hH1, hc1⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter (fun r => r ∉ X))
        (n := Qn - X.card) (by omega)
      have hH1c : ((Finset.univ.filter (fun r => r ∉ X)).filter (fun r => r ∉ H1)).card + H1.card =
          (Finset.univ.filter (fun r => r ∉ X)).card := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter (fun r => r ∉ X)) (p := fun r => r ∈ H1)
        have hH : (Finset.univ.filter (fun r => r ∉ X)).filter (fun r => r ∈ H1) = H1 := by
          ext r
          rw [Finset.mem_filter]
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨hH1 h, h⟩
        rw [hH] at hpart
        omega
      obtain ⟨H2, hH2, hc2⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ.filter (fun r => r ∉ X)).filter (fun r => r ∉ H1)) (n := Qn - X.card) (by omega)
      have hdisj : ∀ (Y : Finset ρ), (∀ r ∈ Y, r ∉ X) → (X ∪ Y).card = X.card + Y.card := by
        intro Y hY
        have h1 := Finset.card_union_add_card_inter X Y
        have h0 : (X ∩ Y).card ≤ (∅ : Finset ρ).card := Finset.card_le_card (fun r hr =>
          absurd (Finset.mem_inter.mp hr).1 (hY r (Finset.mem_inter.mp hr).2))
        rw [Finset.card_empty] at h0
        omega
      have hY1 : ∀ r ∈ H1, r ∉ X := fun r hr => (Finset.mem_filter.mp (hH1 hr)).2
      have hY2 : ∀ r ∈ H2, r ∉ X := fun r hr => (Finset.mem_filter.mp (Finset.mem_filter.mp (hH2 hr)).1).2
      refine ⟨X ∪ H1, X ∪ H2, ?_, ?_, ?_⟩
      · rw [hdisj H1 hY1]
        omega
      · rw [hdisj H2 hY2]
        omega
      · intro r hr
        rw [Finset.mem_inter, Finset.mem_union, Finset.mem_union] at hr
        by_contra hrX
        rcases hr with ⟨h1 | h1, h2 | h2⟩
        · exact hrX h1
        · exact hrX h1
        · exact hrX h2
        · exact (Finset.mem_filter.mp (hH2 h2)).2 h1

/-- Helper: G_Rule.lean's `quorum_block`, with its proof. -/
theorem quorum_block {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (X : Finset ρ) (Qn : ℕ) :
    (∀ A : Finset ρ, Qn ≤ A.card → (A ∩ X).Nonempty) ↔ Fintype.card ρ < X.card + Qn := by
  constructor
  · intro hall
    by_contra hlt
    have hlt' : X.card + Qn ≤ Fintype.card ρ := Nat.le_of_not_lt hlt
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ρ))
      (p := fun r => r ∈ X)
    have hX : (Finset.univ : Finset ρ).filter (fun r => r ∈ X) = X := by
      ext r
      simp
    rw [hX, Finset.card_univ] at hpart
    have hQ : Qn ≤ ((Finset.univ : Finset ρ).filter (fun r => r ∉ X)).card := by omega
    obtain ⟨r, hr⟩ := hall _ hQ
    rw [Finset.mem_inter, Finset.mem_filter] at hr
    exact hr.1.2 hr.2
  · intro hlt A hA
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h2 := Finset.card_union_add_card_inter A X
    rw [hne, Finset.card_empty] at h2
    have h3 : (A ∪ X).card ≤ Fintype.card ρ := Finset.card_le_univ _
    omega

theorem canEquivocate_iff (N Q x : ℕ) : CanEquivocate N Q x ↔ x ≤ N ∧ 2 * Q ≤ x + N := by
  constructor
  · rintro ⟨X, A, B, hX, hA, hB, hsub⟩
    have hXN : X.card ≤ N := by simpa using Finset.card_le_univ X
    have h := (equiv_iff X Q).mp ⟨A, B, hA, hB, hsub⟩
    simp only [Fintype.card_fin] at h
    omega
  · rintro ⟨hxN, h2⟩
    obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) (n := x)
      (by simpa using hxN)
    obtain ⟨A, B, hA, hB, hsub⟩ := (equiv_iff X Q).mpr (by simp only [Fintype.card_fin]; omega)
    exact ⟨X, A, B, hX, hA, hB, hsub⟩

theorem canBlock_iff (N Q x : ℕ) : CanBlock N Q x ↔ x ≤ N ∧ N < x + Q := by
  constructor
  · rintro ⟨X, hX, hall⟩
    have hXN : X.card ≤ N := by simpa using Finset.card_le_univ X
    have h := (quorum_block X Q).mp hall
    simp only [Fintype.card_fin] at h
    omega
  · rintro ⟨hxN, h2⟩
    obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) (n := x)
      (by simpa using hxN)
    exact ⟨X, hX, (quorum_block X Q).mpr (by simp only [Fintype.card_fin]; omega)⟩

theorem canPass_iff (N Q x : ℕ) : CanPassAlone N Q x ↔ Q ≤ x ∧ x ≤ N := by
  constructor
  · rintro ⟨X, A, hX, hA, hAX⟩
    have hXN : X.card ≤ N := by simpa using Finset.card_le_univ X
    have := Finset.card_le_card hAX
    omega
  · rintro ⟨hQ, hxN⟩
    obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) (n := x)
      (by simpa using hxN)
    exact ⟨X, X, hX, by omega, Finset.Subset.refl X⟩

theorem quorumRow_of (N Q e b p hs : ℕ)
    (he1 : e ≤ N ∧ 2 * Q ≤ e + N) (he2 : ∀ x, x ≤ N ∧ 2 * Q ≤ x + N → e ≤ x)
    (hb1 : b ≤ N ∧ N < b + Q) (hb2 : ∀ x, x ≤ N ∧ N < x + Q → b ≤ x)
    (hp1 : Q ≤ p ∧ p ≤ N) (hp2 : ∀ x, Q ≤ x ∧ x ≤ N → p ≤ x)
    (hh1 : (hs ≤ N ∧ 2 * Q ≤ hs + N) ∨ (hs ≤ N ∧ N < hs + Q))
    (hh2 : ∀ x, (x ≤ N ∧ 2 * Q ≤ x + N) ∨ (x ≤ N ∧ N < x + Q) → hs ≤ x) :
    QuorumRow N Q e b p hs := by
  refine ⟨⟨(canEquivocate_iff N Q e).mpr he1, fun x hx => he2 x ((canEquivocate_iff N Q x).mp hx)⟩,
    ⟨(canBlock_iff N Q b).mpr hb1, fun x hx => hb2 x ((canBlock_iff N Q x).mp hx)⟩,
    ⟨(canPass_iff N Q p).mpr hp1, fun x hx => hp2 x ((canPass_iff N Q x).mp hx)⟩, ?_, ?_⟩
  · rcases hh1 with h | h
    · exact Or.inl ((canEquivocate_iff N Q hs).mpr h)
    · exact Or.inr ((canBlock_iff N Q hs).mpr h)
  · intro x hx
    rcases hx with h | h
    · exact hh2 x (Or.inl ((canEquivocate_iff N Q x).mp h))
    · exact hh2 x (Or.inr ((canBlock_iff N Q x).mp h))

/-- **§3.1, the rows** (G_ROUND3.md §3.1, "Rule at N = 100 | Q | Equivocate | Block | Pass alone | h*": "more than half
| 51 | 2 | 50 | 51 | 2"; "three fifths | 60 | 20 | 41 | 60 | 20"; "two thirds | 67 | 34 | 34 | 67 | 34"; "three
quarters | 75 | 50 | 26 | 75 | 26"; "all | 100 | 100 | 1 | 100 | 1"). Each column is the fewest roles that can do it,
among 100 roles. -/
theorem quorum_table_rows :
    QuorumRow 100 51 2 50 51 2 ∧ QuorumRow 100 60 20 41 60 20 ∧ QuorumRow 100 67 34 34 67 34 ∧
    QuorumRow 100 75 50 26 75 26 ∧ QuorumRow 100 100 100 1 100 1 := by
  exact ⟨quorumRow_of 100 51 2 50 51 2 (by omega) (fun x hx => by omega) (by omega) (fun x hx => by omega) (by omega)
      (fun x hx => by omega) (by omega) (fun x hx => by omega),
    quorumRow_of 100 60 20 41 60 20 (by omega) (fun x hx => by omega) (by omega) (fun x hx => by omega) (by omega)
      (fun x hx => by omega) (by omega) (fun x hx => by omega),
    quorumRow_of 100 67 34 34 67 34 (by omega) (fun x hx => by omega) (by omega) (fun x hx => by omega) (by omega)
      (fun x hx => by omega) (by omega) (fun x hx => by omega),
    quorumRow_of 100 75 50 26 75 26 (by omega) (fun x hx => by omega) (by omega) (fun x hx => by omega) (by omega)
      (fun x hx => by omega) (by omega) (fun x hx => by omega),
    quorumRow_of 100 100 100 1 100 1 (by omega) (fun x hx => by omega) (by omega) (fun x hx => by omega) (by omega)
      (fun x hx => by omega) (by omega) (fun x hx => by omega)⟩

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
  have hf : (1 / 5 : ℝ) = ((1 / 5 : ℚ) : ℝ) := by norm_num
  refine ⟨by norm_num, by norm_num,
    ev_ge 7 (1 / 5) (325 / 10000) (1 / 5) (325 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_lt 7 (1 / 5) (335 / 10000) (1 / 5) (335 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_ge 11 (1 / 5) (115 / 10000) (1 / 5) (115 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_lt 11 (1 / 5) (125 / 10000) (1 / 5) (125 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_sq_ge 7 (1 / 5) (105 / 100000) (1 / 5) (105 / 10 ^ 5) hf (by norm_num) (by decide +kernel),
    ev_sq_lt 7 (1 / 5) (115 / 100000) (1 / 5) (115 / 10 ^ 5) hf (by norm_num) (by decide +kernel)⟩

/-- **A finite pool** (G_ROUND3.md §3.5: "A finite pool lowers it (hypergeometric: 0.028 at J = 100, 0.016 at J = 30,
for k = 7)"), with a fifth of the pool captured (20 of 100, 6 of 30): each in its bracket, and each below the large
pool's capMaj 7 (1/5). -/
theorem pool_figures :
    (275 / 10 ^ 4 : ℝ) ≤ capMajPool 100 20 7 ∧ capMajPool 100 20 7 < 285 / 10 ^ 4 ∧
    (155 / 10 ^ 4 : ℝ) ≤ capMajPool 30 6 7 ∧ capMajPool 30 6 7 < 165 / 10 ^ 4 ∧
    capMajPool 100 20 7 < capMaj 7 (1 / 5) ∧ capMajPool 30 6 7 < capMaj 7 (1 / 5) := by
  have e1 := pool_cast 100 20 7
  have e2 := pool_cast 30 6 7
  have e3 := capMaj_cast 7 (1 / 5) (1 / 5) (by norm_num)
  refine ⟨pool_ge 100 20 7 (275 / 10000) (275 / 10 ^ 4) (by norm_num) (by decide +kernel),
    pool_lt 100 20 7 (285 / 10000) (285 / 10 ^ 4) (by norm_num) (by decide +kernel),
    pool_ge 30 6 7 (155 / 10000) (155 / 10 ^ 4) (by norm_num) (by decide +kernel),
    pool_lt 30 6 7 (165 / 10000) (165 / 10 ^ 4) (by norm_num) (by decide +kernel), ?_, ?_⟩
  · rw [e1, e3]
    exact_mod_cast (show poolQ 100 20 7 < binTailQ 7 (7 / 2 + 1) (1 / 5) by decide +kernel)
  · rw [e2, e3]
    exact_mod_cast (show poolQ 30 6 7 < binTailQ 7 (7 / 2 + 1) (1 / 5) by decide +kernel)

/-- **An honest party wrongly condemned by two majorities** (G_ROUND3.md §3.5: "with honest judges confirming a false
accusation with chance ε_h: P(Bin(k, f + (1 − f)ε_h) ≥ ⌊k/2⌋ + 1)²: 1.45 × 10⁻³ at ε_h = 0.01, 3.8 × 10⁻³ at 0.05
(f = 0.2, k = 7)"). -/
theorem honest_error_figures :
    (1445 / 10 ^ 6 : ℝ) ≤ capMaj 7 (1 / 5 + (1 - 1 / 5) * (1 / 100)) ^ 2 ∧
      capMaj 7 (1 / 5 + (1 - 1 / 5) * (1 / 100)) ^ 2 < 1455 / 10 ^ 6 ∧
    (375 / 10 ^ 5 : ℝ) ≤ capMaj 7 (1 / 5 + (1 - 1 / 5) * (5 / 100)) ^ 2 ∧
      capMaj 7 (1 / 5 + (1 - 1 / 5) * (5 / 100)) ^ 2 < 385 / 10 ^ 5 := by
  have h1 : (1 / 5 + (1 - 1 / 5) * (1 / 100) : ℝ) = ((26 / 125 : ℚ) : ℝ) := by norm_num
  have h5 : (1 / 5 + (1 - 1 / 5) * (5 / 100) : ℝ) = ((6 / 25 : ℚ) : ℝ) := by norm_num
  exact ⟨ev_sq_ge 7 (26 / 125) (1445 / 1000000) (1 / 5 + (1 - 1 / 5) * (1 / 100)) (1445 / 10 ^ 6) h1 (by norm_num)
      (by decide +kernel),
    ev_sq_lt 7 (26 / 125) (1455 / 1000000) (1 / 5 + (1 - 1 / 5) * (1 / 100)) (1455 / 10 ^ 6) h1 (by norm_num)
      (by decide +kernel),
    ev_sq_ge 7 (6 / 25) (375 / 100000) (1 / 5 + (1 - 1 / 5) * (5 / 100)) (375 / 10 ^ 5) h5 (by norm_num)
      (by decide +kernel),
    ev_sq_lt 7 (6 / 25) (385 / 100000) (1 / 5 + (1 - 1 / 5) * (5 / 100)) (385 / 10 ^ 5) h5 (by norm_num)
      (by decide +kernel)⟩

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
  have c1 : capMaj 7 (1 / 5 + (1 - 1 / 5) * (1 / 50)) = ((4135351277313 / 95367431640625 : ℚ) : ℝ) :=
    ev_eq 7 (27 / 125) (4135351277313 / 95367431640625) (1 / 5 + (1 - 1 / 5) * (1 / 50)) (by norm_num) (by decide +kernel)
  have c2 : capMaj 7 ((1 - 1 / 5) * (4 / 5)) = ((956235776 / 1220703125 : ℚ) : ℝ) :=
    ev_eq 7 (16 / 25) (956235776 / 1220703125) ((1 - 1 / 5) * (4 / 5)) (by norm_num) (by decide +kernel)
  have c3 : capMaj 7 ((1 - 1 / 5) * (9 / 10)) = ((1096684272 / 1220703125 : ℚ) : ℝ) :=
    ev_eq 7 (18 / 25) (1096684272 / 1220703125) ((1 - 1 / 5) * (9 / 10)) (by norm_num) (by decide +kernel)
  have c4 : capMaj 7 ((1 - 1 / 5) * (99 / 100)) = ((91730098723329 / 95367431640625 : ℚ) : ℝ) :=
    ev_eq 7 (99 / 125) (91730098723329 / 95367431640625) ((1 - 1 / 5) * (99 / 100)) (by norm_num) (by decide +kernel)
  have c5 : capMaj 21 ((1 - 1 / 5) * (99 / 100)) =
      ((108272060452741316729952836615940962006507469 / 108420217248550443400745280086994171142578125 : ℚ) : ℝ) :=
    ev_eq 21 (99 / 125) (108272060452741316729952836615940962006507469 / 108420217248550443400745280086994171142578125) ((1 - 1 / 5) * (99 / 100)) (by norm_num) (by decide +kernel)
  rw [c1, c2, c3, c4, c5]
  norm_num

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
  norm_num

/-- **The judge pool's own cap, the example** (G_ROUND3.md §3.5: "f ≤ (m_J⌊c_J J⌋ + ⌊e_J J⌋)/J ... 0.17 at J = 100,
c_J = 5%, e_J = 2%, m_J = 3"; §6.2: "0.17 at J = 100, 5%, 2%, m_J = 3"). Exact. -/
theorem judge_pool_example :
    ((3 * ⌊(5 / 100 : ℝ) * 100⌋₊ + ⌊(2 / 100 : ℝ) * 100⌋₊ : ℕ) : ℝ) / 100 = 17 / 100 := by
  rw [floor_eq_of ((5 / 100 : ℝ) * 100) 5 (by norm_num), floor_eq_of ((2 / 100 : ℝ) * 100) 2 (by norm_num)]
  norm_num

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
  have hf : (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ) := by norm_num
  have e1 : capMaj 1 (1 / 10) = ((1 / 10 : ℚ) : ℝ) := ev_eq 1 (1 / 10) (1 / 10) (1 / 10) hf (by decide +kernel)
  exact ⟨by rw [e1]; norm_num,
    ev_sq_lt 3 (1 / 10) (1 / 100) (1 / 10) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_le 5 (1 / 10) (1 / 100) (1 / 10) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_gt 3 (1 / 10) (1 / 100) (1 / 10) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_sq_le 5 (1 / 10) (1 / 10000) (1 / 10) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_sq_gt 3 (1 / 10) (1 / 10000) (1 / 10) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_le 13 (1 / 10) (1 / 10000) (1 / 10) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_gt 11 (1 / 10) (1 / 10000) (1 / 10) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_sq_le 9 (1 / 10) (1 / 1000000) (1 / 10) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel),
    ev_sq_gt 7 (1 / 10) (1 / 1000000) (1 / 10) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel),
    ev_le 23 (1 / 10) (1 / 1000000) (1 / 10) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel),
    ev_gt 21 (1 / 10) (1 / 1000000) (1 / 10) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel)⟩

/-- **f = 0.2**: ε = 10⁻²: 5 (3 fails) and 13 (11 fails); ε = 10⁻⁴: 13 (11 fails) and 31 (29 fails); ε = 10⁻⁶: 21
(19 fails) and 51 (49 fails). -/
theorem smallest_k_f20 :
    capMaj 5 (1 / 5) ^ 2 ≤ 1 / 100 ∧ 1 / 100 < capMaj 3 (1 / 5) ^ 2 ∧
    capMaj 13 (1 / 5) ≤ 1 / 100 ∧ 1 / 100 < capMaj 11 (1 / 5) ∧
    capMaj 13 (1 / 5) ^ 2 ≤ 1 / 10 ^ 4 ∧ 1 / 10 ^ 4 < capMaj 11 (1 / 5) ^ 2 ∧
    capMaj 31 (1 / 5) ≤ 1 / 10 ^ 4 ∧ 1 / 10 ^ 4 < capMaj 29 (1 / 5) ∧
    capMaj 21 (1 / 5) ^ 2 ≤ 1 / 10 ^ 6 ∧ 1 / 10 ^ 6 < capMaj 19 (1 / 5) ^ 2 ∧
    capMaj 51 (1 / 5) ≤ 1 / 10 ^ 6 ∧ 1 / 10 ^ 6 < capMaj 49 (1 / 5) := by
  have hf : (1 / 5 : ℝ) = ((1 / 5 : ℚ) : ℝ) := by norm_num
  exact ⟨ev_sq_le 5 (1 / 5) (1 / 100) (1 / 5) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_sq_gt 3 (1 / 5) (1 / 100) (1 / 5) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_le 13 (1 / 5) (1 / 100) (1 / 5) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_gt 11 (1 / 5) (1 / 100) (1 / 5) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_sq_le 13 (1 / 5) (1 / 10000) (1 / 5) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_sq_gt 11 (1 / 5) (1 / 10000) (1 / 5) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_le 31 (1 / 5) (1 / 10000) (1 / 5) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_gt 29 (1 / 5) (1 / 10000) (1 / 5) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_sq_le 21 (1 / 5) (1 / 1000000) (1 / 5) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel),
    ev_sq_gt 19 (1 / 5) (1 / 1000000) (1 / 5) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel),
    ev_le 51 (1 / 5) (1 / 1000000) (1 / 5) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel),
    ev_gt 49 (1 / 5) (1 / 1000000) (1 / 5) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel)⟩

/-- **f = 0.3**: ε = 10⁻²: 9 (7 fails) and 31 (29 fails); ε = 10⁻⁴: 31 (29 fails) and 79 (77 fails); ε = 10⁻⁶: 55
(53 fails) and 131 (129 fails). -/
theorem smallest_k_f30 :
    capMaj 9 (3 / 10) ^ 2 ≤ 1 / 100 ∧ 1 / 100 < capMaj 7 (3 / 10) ^ 2 ∧
    capMaj 31 (3 / 10) ≤ 1 / 100 ∧ 1 / 100 < capMaj 29 (3 / 10) ∧
    capMaj 31 (3 / 10) ^ 2 ≤ 1 / 10 ^ 4 ∧ 1 / 10 ^ 4 < capMaj 29 (3 / 10) ^ 2 ∧
    capMaj 79 (3 / 10) ≤ 1 / 10 ^ 4 ∧ 1 / 10 ^ 4 < capMaj 77 (3 / 10) ∧
    capMaj 55 (3 / 10) ^ 2 ≤ 1 / 10 ^ 6 ∧ 1 / 10 ^ 6 < capMaj 53 (3 / 10) ^ 2 ∧
    capMaj 131 (3 / 10) ≤ 1 / 10 ^ 6 ∧ 1 / 10 ^ 6 < capMaj 129 (3 / 10) := by
  have hf : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  exact ⟨ev_sq_le 9 (3 / 10) (1 / 100) (3 / 10) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_sq_gt 7 (3 / 10) (1 / 100) (3 / 10) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_le 31 (3 / 10) (1 / 100) (3 / 10) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_gt 29 (3 / 10) (1 / 100) (3 / 10) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_sq_le 31 (3 / 10) (1 / 10000) (3 / 10) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_sq_gt 29 (3 / 10) (1 / 10000) (3 / 10) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_le 79 (3 / 10) (1 / 10000) (3 / 10) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_gt 77 (3 / 10) (1 / 10000) (3 / 10) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_sq_le 55 (3 / 10) (1 / 1000000) (3 / 10) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel),
    ev_sq_gt 53 (3 / 10) (1 / 1000000) (3 / 10) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel),
    ev_le 131 (3 / 10) (1 / 1000000) (3 / 10) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel),
    ev_gt 129 (3 / 10) (1 / 1000000) (3 / 10) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel)⟩

/-- **f = 0.4**: ε = 10⁻²: 41 (39 fails) and 133 (131 fails); ε = 10⁻⁴: 133 (131 fails) and 339 (337 fails);
ε = 10⁻⁶: 235 (233 fails), and for one panel "none below 400": at 399 the chance is still above 10⁻⁶. -/
theorem smallest_k_f40 :
    capMaj 41 (2 / 5) ^ 2 ≤ 1 / 100 ∧ 1 / 100 < capMaj 39 (2 / 5) ^ 2 ∧
    capMaj 133 (2 / 5) ≤ 1 / 100 ∧ 1 / 100 < capMaj 131 (2 / 5) ∧
    capMaj 133 (2 / 5) ^ 2 ≤ 1 / 10 ^ 4 ∧ 1 / 10 ^ 4 < capMaj 131 (2 / 5) ^ 2 ∧
    capMaj 339 (2 / 5) ≤ 1 / 10 ^ 4 ∧ 1 / 10 ^ 4 < capMaj 337 (2 / 5) ∧
    capMaj 235 (2 / 5) ^ 2 ≤ 1 / 10 ^ 6 ∧ 1 / 10 ^ 6 < capMaj 233 (2 / 5) ^ 2 ∧
    1 / 10 ^ 6 < capMaj 399 (2 / 5) := by
  have hf : (2 / 5 : ℝ) = ((2 / 5 : ℚ) : ℝ) := by norm_num
  exact ⟨ev_sq_le 41 (2 / 5) (1 / 100) (2 / 5) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_sq_gt 39 (2 / 5) (1 / 100) (2 / 5) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_le 133 (2 / 5) (1 / 100) (2 / 5) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_gt 131 (2 / 5) (1 / 100) (2 / 5) (1 / 100) hf (by norm_num) (by decide +kernel),
    ev_sq_le 133 (2 / 5) (1 / 10000) (2 / 5) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_sq_gt 131 (2 / 5) (1 / 10000) (2 / 5) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_le 339 (2 / 5) (1 / 10000) (2 / 5) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_gt 337 (2 / 5) (1 / 10000) (2 / 5) (1 / 10 ^ 4) hf (by norm_num) (by decide +kernel),
    ev_sq_le 235 (2 / 5) (1 / 1000000) (2 / 5) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel),
    ev_sq_gt 233 (2 / 5) (1 / 1000000) (2 / 5) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel),
    ev_gt 399 (2 / 5) (1 / 1000000) (2 / 5) (1 / 10 ^ 6) hf (by norm_num) (by decide +kernel)⟩

/-- **The step from one odd size to the next** (behind G_formulas.txt §4c's "For f >= 1/2 no k works: a captured
majority becomes likelier as k grows", and Paper II, §9's "every larger size meets it too"). For every real f, from
2j + 1 judges to 2j + 3, the chance of a captured majority changes by −C(2j + 1, j)·(f(1 − f))^(j+1)·(1 − 2f): it does
not rise when 0 ≤ f ≤ 1/2, and does not fall when 1/2 ≤ f ≤ 1. -/
theorem capMaj_odd_step (j : ℕ) (f : ℝ) :
    capMaj (2 * j + 3) f =
      capMaj (2 * j + 1) f - ((2 * j + 1).choose j : ℝ) * (f * (1 - f)) ^ (j + 1) * (1 - 2 * f) := by
  unfold capMaj
  rw [show (2 * j + 3) / 2 + 1 = j + 2 by omega, show (2 * j + 1) / 2 + 1 = j + 1 by omega,
    show 2 * j + 3 = 2 * j + 2 + 1 by omega, h_binTail_succ (2 * j + 2) (j + 2) f,
    show 2 * j + 2 = 2 * j + 1 + 1 by omega, h_binTail_succ (2 * j + 1) (j + 2 - 1) f,
    h_binTail_succ (2 * j + 1) (j + 2) f, show j + 2 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega,
    h_binTail_diff (2 * j + 1) j f (by omega), h_binTail_diff (2 * j + 1) (j + 1) f (by omega),
    show 2 * j + 1 - j = j + 1 by omega, show 2 * j + 1 - (j + 1) = j by omega, Nat.choose_symm_half j, mul_pow]
  ring

/-- Helper: odd panels, f ≤ 1/2: the chance does not rise from 2i + 1 to 2j + 1 judges. -/
theorem capMaj_odd_anti (f : ℝ) (hf0 : 0 ≤ f) (hf : f ≤ 1 / 2) (i j : ℕ) (hij : i ≤ j) :
    capMaj (2 * j + 1) f ≤ capMaj (2 * i + 1) f := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have h := capMaj_odd_step n f
    have hX : (0 : ℝ) ≤ ((2 * n + 1).choose n : ℝ) * (f * (1 - f)) ^ (n + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hf0 (by linarith)) _)
    generalize ((2 * n + 1).choose n : ℝ) * (f * (1 - f)) ^ (n + 1) = X at h hX
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring, h]
    nlinarith

/-- Helper: an even panel does no worse than the odd one below it. -/
theorem capMaj_even_le (j : ℕ) (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    capMaj (2 * j + 2) f ≤ capMaj (2 * j + 1) f := by
  unfold capMaj
  rw [show (2 * j + 2) / 2 + 1 = j + 2 by omega, show (2 * j + 1) / 2 + 1 = j + 1 by omega,
    show 2 * j + 2 = 2 * j + 1 + 1 by omega, h_binTail_succ (2 * j + 1) (j + 2) f, show j + 2 - 1 = j + 1 by omega]
  have := h_binTail_anti (2 * j + 1) f hf0 hf1 (show j + 1 ≤ j + 2 by omega)
  nlinarith

/-- **Every larger size meets it too** (Paper II, §9: "A finding's panels have the smallest odd k_J at which that square
is at most a tolerated chance ε_J, odd so that no panel ties; every larger size meets it too"). For 0 ≤ f ≤ 1/2, the
chance of a captured majority at any size k' (odd or even) at least an odd size k is at most its chance at k. -/
theorem capMaj_larger_le (f : ℝ) (hf0 : 0 ≤ f) (hf : f ≤ 1 / 2) (k k' : ℕ) (hk : Odd k) (hkk' : k ≤ k') :
    capMaj k' f ≤ capMaj k f := by
  obtain ⟨i, rfl⟩ := hk
  rcases Nat.even_or_odd k' with ⟨j, hj⟩ | ⟨j, hj⟩
  · subst hj
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [show n + 1 + (n + 1) = 2 * n + 2 by ring]
    exact le_trans (capMaj_even_le n f hf0 (by linarith)) (capMaj_odd_anti f hf0 hf i n (by omega))
  · subst hj
    exact capMaj_odd_anti f hf0 hf i j (by omega)

/-- **At f ≥ 1/2 no k works** (G_ROUND3.md §3.5: "At f ≥ 1/2 no k works"). For 1/2 ≤ f ≤ 1 and every odd size, the
chance of a captured majority is at least 1/2, so one panel never meets a tolerance below 1/2, and two panels (its
square, at least 1/4) never meet one below 1/4. -/
theorem capMaj_half_or_more (f : ℝ) (hf : 1 / 2 ≤ f) (hf1 : f ≤ 1) (j : ℕ) :
    1 / 2 ≤ capMaj (2 * j + 1) f := by
  induction j with
  | zero =>
    have e : capMaj (2 * 0 + 1) f = f := by
      unfold capMaj binTail
      simp
    rw [e]
    linarith
  | succ n ih =>
    have h := capMaj_odd_step n f
    have hX : (0 : ℝ) ≤ ((2 * n + 1).choose n : ℝ) * (f * (1 - f)) ^ (n + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg (by linarith) (by linarith)) _)
    generalize ((2 * n + 1).choose n : ℝ) * (f * (1 - f)) ^ (n + 1) = X at h hX
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring, h]
    nlinarith

/-- Helper: the least odd k with a property, from the property at k0 and its failure at every smaller odd k. -/
theorem least_odd_of (P : ℕ → Prop) (k0 : ℕ) (hodd : Odd k0) (hP : P k0)
    (hlow : ∀ k, Odd k → k < k0 → ¬ P k) : IsLeast {k : ℕ | Odd k ∧ P k} k0 := by
  refine ⟨⟨hodd, hP⟩, fun k hk => ?_⟩
  obtain ⟨hk1, hk2⟩ := hk
  by_contra hlt
  push Not at hlt
  exact hlow k hk1 hlt hk2

theorem odd_below (k k0 : ℕ) (hk : Odd k) (hk0 : Odd k0) (hlt : k < k0) : k ≤ k0 - 2 := by
  obtain ⟨a, rfl⟩ := hk
  obtain ⟨b, rfl⟩ := hk0
  omega

theorem capMaj_nonneg (k : ℕ) (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) : 0 ≤ capMaj k f :=
  (h_binTail_bounds k (k / 2 + 1) f hf0 hf1).1

theorem cell_one (f ε : ℝ) (hf0 : 0 ≤ f) (hf : f ≤ 1 / 2) (k0 k1 : ℕ) (hk1 : k1 + 2 = k0) (hk0 : Odd k0)
    (hin : capMaj k0 f ≤ ε) (hout : ε < capMaj k1 f) :
    IsLeast {k : ℕ | Odd k ∧ capMaj k f ≤ ε} k0 := by
  apply least_odd_of _ k0 hk0 hin
  intro k hk hlt hle
  have hkk1 : k ≤ k1 := by
    have := odd_below k k0 hk hk0 hlt
    omega
  have h1 := capMaj_larger_le f hf0 hf k k1 hk hkk1
  linarith

theorem cell_two (f ε : ℝ) (hf0 : 0 ≤ f) (hf : f ≤ 1 / 2) (k0 k1 : ℕ) (hk1 : k1 + 2 = k0) (hk0 : Odd k0)
    (hin : capMaj k0 f ^ 2 ≤ ε) (hout : ε < capMaj k1 f ^ 2) :
    IsLeast {k : ℕ | Odd k ∧ capMaj k f ^ 2 ≤ ε} k0 := by
  apply least_odd_of _ k0 hk0 hin
  intro k hk hlt hle
  have hkk1 : k ≤ k1 := by
    have := odd_below k k0 hk hk0 hlt
    omega
  have h1 := capMaj_larger_le f hf0 hf k k1 hk hkk1
  have h0 := capMaj_nonneg k1 f hf0 (by linarith)
  have h2 : capMaj k1 f ^ 2 ≤ capMaj k f ^ 2 := pow_le_pow_left₀ h0 h1 2
  linarith

theorem cell_two_strict (f ε : ℝ) (hf0 : 0 ≤ f) (hf : f ≤ 1 / 2) (k0 k1 : ℕ) (hk1 : k1 + 2 = k0) (hk0 : Odd k0)
    (hin : capMaj k0 f ^ 2 < ε) (hout : ε ≤ capMaj k1 f ^ 2) :
    IsLeast {k : ℕ | Odd k ∧ capMaj k f ^ 2 < ε} k0 := by
  apply least_odd_of _ k0 hk0 hin
  intro k hk hlt hle
  have hkk1 : k ≤ k1 := by
    have := odd_below k k0 hk hk0 hlt
    omega
  have h1 := capMaj_larger_le f hf0 hf k k1 hk hkk1
  have h0 := capMaj_nonneg k1 f hf0 (by linarith)
  have h2 : capMaj k1 f ^ 2 ≤ capMaj k f ^ 2 := pow_le_pow_left₀ h0 h1 2
  linarith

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
  obtain ⟨f10_0, f10_1, f10_2, f10_3, f10_4, f10_5, f10_6, f10_7, f10_8, f10_9, f10_10, f10_11⟩ := smallest_k_f10
  obtain ⟨f20_0, f20_1, f20_2, f20_3, f20_4, f20_5, f20_6, f20_7, f20_8, f20_9, f20_10, f20_11⟩ := smallest_k_f20
  obtain ⟨f30_0, f30_1, f30_2, f30_3, f30_4, f30_5, f30_6, f30_7, f30_8, f30_9, f30_10, f30_11⟩ := smallest_k_f30
  obtain ⟨f40_0, f40_1, f40_2, f40_3, f40_4, f40_5, f40_6, f40_7, f40_8, f40_9, f40_10⟩ := smallest_k_f40
  intro c hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨cell_two (1 / 10) (1 / 10 ^ 4) (by norm_num) (by norm_num) 5 3 (by norm_num) ⟨2, by norm_num⟩ f10_4 f10_5,
      cell_one (1 / 10) (1 / 10 ^ 4) (by norm_num) (by norm_num) 13 11 (by norm_num) ⟨6, by norm_num⟩ f10_6 f10_7⟩
  · exact ⟨cell_two (1 / 10) (1 / 10 ^ 6) (by norm_num) (by norm_num) 9 7 (by norm_num) ⟨4, by norm_num⟩ f10_8 f10_9,
      cell_one (1 / 10) (1 / 10 ^ 6) (by norm_num) (by norm_num) 23 21 (by norm_num) ⟨11, by norm_num⟩ f10_10 f10_11⟩
  · exact ⟨cell_two (1 / 5) (1 / 100) (by norm_num) (by norm_num) 5 3 (by norm_num) ⟨2, by norm_num⟩ f20_0 f20_1,
      cell_one (1 / 5) (1 / 100) (by norm_num) (by norm_num) 13 11 (by norm_num) ⟨6, by norm_num⟩ f20_2 f20_3⟩
  · exact ⟨cell_two (1 / 5) (1 / 10 ^ 4) (by norm_num) (by norm_num) 13 11 (by norm_num) ⟨6, by norm_num⟩ f20_4 f20_5,
      cell_one (1 / 5) (1 / 10 ^ 4) (by norm_num) (by norm_num) 31 29 (by norm_num) ⟨15, by norm_num⟩ f20_6 f20_7⟩
  · exact ⟨cell_two (1 / 5) (1 / 10 ^ 6) (by norm_num) (by norm_num) 21 19 (by norm_num) ⟨10, by norm_num⟩ f20_8 f20_9,
      cell_one (1 / 5) (1 / 10 ^ 6) (by norm_num) (by norm_num) 51 49 (by norm_num) ⟨25, by norm_num⟩ f20_10 f20_11⟩
  · exact ⟨cell_two (3 / 10) (1 / 100) (by norm_num) (by norm_num) 9 7 (by norm_num) ⟨4, by norm_num⟩ f30_0 f30_1,
      cell_one (3 / 10) (1 / 100) (by norm_num) (by norm_num) 31 29 (by norm_num) ⟨15, by norm_num⟩ f30_2 f30_3⟩
  · exact ⟨cell_two (3 / 10) (1 / 10 ^ 4) (by norm_num) (by norm_num) 31 29 (by norm_num) ⟨15, by norm_num⟩ f30_4 f30_5,
      cell_one (3 / 10) (1 / 10 ^ 4) (by norm_num) (by norm_num) 79 77 (by norm_num) ⟨39, by norm_num⟩ f30_6 f30_7⟩
  · exact ⟨cell_two (3 / 10) (1 / 10 ^ 6) (by norm_num) (by norm_num) 55 53 (by norm_num) ⟨27, by norm_num⟩ f30_8 f30_9,
      cell_one (3 / 10) (1 / 10 ^ 6) (by norm_num) (by norm_num) 131 129 (by norm_num) ⟨65, by norm_num⟩ f30_10 f30_11⟩
  · exact ⟨cell_two (2 / 5) (1 / 100) (by norm_num) (by norm_num) 41 39 (by norm_num) ⟨20, by norm_num⟩ f40_0 f40_1,
      cell_one (2 / 5) (1 / 100) (by norm_num) (by norm_num) 133 131 (by norm_num) ⟨66, by norm_num⟩ f40_2 f40_3⟩
  · exact ⟨cell_two (2 / 5) (1 / 10 ^ 4) (by norm_num) (by norm_num) 133 131 (by norm_num) ⟨66, by norm_num⟩ f40_4 f40_5,
      cell_one (2 / 5) (1 / 10 ^ 4) (by norm_num) (by norm_num) 339 337 (by norm_num) ⟨169, by norm_num⟩ f40_6 f40_7⟩

/-- **The two cells listed apart** (G_ROUND3.md §3.5: "f = 0.1: ε = 10⁻²: 3 [5]" and "f = 0.4: ... 235 [none below
400]"). At f = 0.1, ε = 10⁻²: the smallest odd k with the square at most 10⁻² is 1 and with it below 10⁻² is 3; one
panel 5. At f = 0.4, ε = 10⁻⁶: two panels 235; one panel: no odd k below 400. -/
theorem smallest_k_apart :
    IsLeast {k : ℕ | Odd k ∧ capMaj k (1 / 10) ^ 2 ≤ 1 / 100} 1 ∧
    IsLeast {k : ℕ | Odd k ∧ capMaj k (1 / 10) ^ 2 < 1 / 100} 3 ∧
    IsLeast {k : ℕ | Odd k ∧ capMaj k (1 / 10) ≤ 1 / 100} 5 ∧
    IsLeast {k : ℕ | Odd k ∧ capMaj k (2 / 5) ^ 2 ≤ 1 / 10 ^ 6} 235 ∧
    ∀ k : ℕ, Odd k → k < 400 → 1 / 10 ^ 6 < capMaj k (2 / 5) := by
  obtain ⟨b1eq, b3lt, b5le, b3gt, -, -, -, -, -, -, -, -⟩ := smallest_k_f10
  obtain ⟨-, -, -, -, -, -, -, -, d235, d233, d399⟩ := smallest_k_f40
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine least_odd_of (fun k => capMaj k (1 / 10) ^ 2 ≤ 1 / 100) 1 ⟨0, by norm_num⟩ (le_of_eq b1eq) ?_
    intro k hk hlt
    obtain ⟨a, rfl⟩ := hk
    omega
  · exact cell_two_strict (1 / 10) (1 / 100) (by norm_num) (by norm_num) 3 1 (by norm_num) ⟨1, by norm_num⟩ b3lt
      (le_of_eq b1eq.symm)
  · exact cell_one (1 / 10) (1 / 100) (by norm_num) (by norm_num) 5 3 (by norm_num) ⟨2, by norm_num⟩ b5le b3gt
  · exact cell_two (2 / 5) (1 / 10 ^ 6) (by norm_num) (by norm_num) 235 233 (by norm_num) ⟨117, by norm_num⟩ d235 d233
  · intro k hk hlt
    have h1 := capMaj_larger_le (2 / 5) (by norm_num) (by norm_num) k 399 hk (by omega)
    linarith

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
  obtain ⟨-, -, -, -, a5, a6, a7, a8, -, -, -, -⟩ := smallest_k_f20
  have hf0 : (0 : ℝ) ≤ 1 / 5 := by norm_num
  have hf : (1 / 5 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨cell_two (1 / 5) (1 / 10 ^ 4) hf0 hf 13 11 (by norm_num) ⟨6, by norm_num⟩ a5 a6, fun k hk => ?_,
    cell_one (1 / 5) (1 / 10 ^ 4) hf0 hf 31 29 (by norm_num) ⟨15, by norm_num⟩ a7 a8, fun k hk => ?_⟩
  · have h1 := capMaj_larger_le (1 / 5) hf0 hf 13 k ⟨6, by norm_num⟩ hk
    have h0 := capMaj_nonneg k (1 / 5) hf0 (by norm_num)
    have h2 : capMaj k (1 / 5) ^ 2 ≤ capMaj 13 (1 / 5) ^ 2 := pow_le_pow_left₀ h0 h1 2
    linarith
  · have h1 := capMaj_larger_le (1 / 5) hf0 hf 31 k ⟨15, by norm_num⟩ hk
    linarith

/-- **Panels when honest judges err** (Paper II, §9: "If honest judges also confirm a false accusation with some
chance, χ plus that chance times 1 − χ takes the place of χ: at χ = 0.2, 15 judges keep a wrongful finding below 10⁻⁴
if that chance is 1%, and 21 do if it is 5%"). Both are true. **But neither is the smallest odd size**: 13 judges
already do at 1%, and 17 at 5% (out/G_formulas.txt §4b printed only k = 3, 5, 7, 9, 11, 15 and 21). -/
theorem paper_honest_error :
    capMaj 15 (1 / 5 + 1 / 100 * (1 - 1 / 5)) ^ 2 < 1 / 10 ^ 4 ∧
    capMaj 21 (1 / 5 + 5 / 100 * (1 - 1 / 5)) ^ 2 < 1 / 10 ^ 4 ∧
    IsLeast {k : ℕ | Odd k ∧ capMaj k (1 / 5 + 1 / 100 * (1 - 1 / 5)) ^ 2 < 1 / 10 ^ 4} 13 ∧
    IsLeast {k : ℕ | Odd k ∧ capMaj k (1 / 5 + 5 / 100 * (1 - 1 / 5)) ^ 2 < 1 / 10 ^ 4} 17 := by
  have hx1 : (1 / 5 + 1 / 100 * (1 - 1 / 5) : ℝ) = ((26 / 125 : ℚ) : ℝ) := by norm_num
  have hx5 : (1 / 5 + 5 / 100 * (1 - 1 / 5) : ℝ) = ((6 / 25 : ℚ) : ℝ) := by norm_num
  have hy : (1 / 10 ^ 4 : ℝ) = ((1 / 10000 : ℚ) : ℝ) := by norm_num
  have p15 := ev_sq_lt 15 (26 / 125) (1 / 10000) (1 / 5 + 1 / 100 * (1 - 1 / 5)) (1 / 10 ^ 4) hx1 hy (by decide +kernel)
  have p21 := ev_sq_lt 21 (6 / 25) (1 / 10000) (1 / 5 + 5 / 100 * (1 - 1 / 5)) (1 / 10 ^ 4) hx5 hy (by decide +kernel)
  have p13 := ev_sq_lt 13 (26 / 125) (1 / 10000) (1 / 5 + 1 / 100 * (1 - 1 / 5)) (1 / 10 ^ 4) hx1 hy (by decide +kernel)
  have p11 := ev_sq_gt 11 (26 / 125) (1 / 10000) (1 / 5 + 1 / 100 * (1 - 1 / 5)) (1 / 10 ^ 4) hx1 hy (by decide +kernel)
  have p17 := ev_sq_lt 17 (6 / 25) (1 / 10000) (1 / 5 + 5 / 100 * (1 - 1 / 5)) (1 / 10 ^ 4) hx5 hy (by decide +kernel)
  have p15b := ev_sq_gt 15 (6 / 25) (1 / 10000) (1 / 5 + 5 / 100 * (1 - 1 / 5)) (1 / 10 ^ 4) hx5 hy (by decide +kernel)
  exact ⟨p15, p21,
    cell_two_strict (1 / 5 + 1 / 100 * (1 - 1 / 5)) (1 / 10 ^ 4) (by norm_num) (by norm_num) 13 11 (by norm_num)
      ⟨6, by norm_num⟩ p13 p11.le,
    cell_two_strict (1 / 5 + 5 / 100 * (1 - 1 / 5)) (1 / 10 ^ 4) (by norm_num) (by norm_num) 17 15 (by norm_num)
      ⟨8, by norm_num⟩ p17 p15b.le⟩

/-! ## 5. The worked example, as the papers now give it -/

/-- Helper: ⌊β/D⌋ ≤ M exactly when β/(M + 1) < D, for every real β and D > 0. -/
theorem floor_le_iff_aux (β D : ℝ) (M : ℕ) (hD : 0 < D) : ⌊β / D⌋₊ ≤ M ↔ β / ((M : ℝ) + 1) < D := by
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rcases le_or_gt 0 β with hB | hB
  · have hBD : 0 ≤ β / D := div_nonneg hB hD.le
    rw [← Nat.lt_add_one_iff, Nat.floor_lt hBD, div_lt_iff₀ hD, div_lt_iff₀ hM]
    push_cast
    constructor <;> intro hh <;> linarith
  · have h0 : β / D < 0 := div_neg_of_neg_of_pos hB hD
    have h1 : ⌊β / D⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have h2 : β / ((M : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hB hM
    constructor
    · intro _
      linarith
    · intro _
      rw [h1]
      exact Nat.zero_le _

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
  refine ⟨least_nat_ge _ 67 (by norm_num) (by norm_num), by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, fun C hC => ?_⟩, ceil_eq_of _ 20 (by norm_num) (by norm_num), fun β D hD => ?_⟩
  · have hC' : 6 * C + 2 < 34 := hC
    omega
  · rw [floor_le_iff_aux β D (6 - 0 - 1) hD]
    norm_num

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
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, fun C hC => ?_⟩, ceil_eq_of _ 25 (by norm_num) (by norm_num), fun β D hD => ?_⟩
  · have hC' : 7 * C + 2 < 34 := hC
    omega
  · rw [floor_le_iff_aux β D (7 - 0 - 1) hD]
    norm_num

/-! ## 6. Paper I, §2.3: the outsider that catches up -/

/-- **When an outsider equals all the rest** (Paper I, §2.3: "An outsider with a share φ below one half of frontier
compute, which gains on the rest by a factor 1 + η a round, equals all of them together after
ln((1 − φ)/φ)/ln(1 + η) rounds, since φ(1 + η)^t ≥ 1 − φ exactly then"). For 0 < φ < 1 and η > 0, and every whole
number of rounds t: φ(1 + η)^t ≥ 1 − φ exactly when t ≥ ln((1 − φ)/φ)/ln(1 + η). (BLIND_READ_M8.md, Part 2, optional
statement.) -/
theorem outsider_rounds (φ η : ℝ) (hφ : 0 < φ) (hφ1 : φ < 1) (hη : 0 < η) (t : ℕ) :
    1 - φ ≤ φ * (1 + η) ^ t ↔ Real.log ((1 - φ) / φ) / Real.log (1 + η) ≤ t := by
  have hφ' : 0 < 1 - φ := by linarith
  have hlog : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  have hpos : 0 < (1 - φ) / φ := div_pos hφ' hφ
  have hpow : 0 < (1 + η) ^ t := pow_pos (by linarith) t
  rw [div_le_iff₀ hlog, ← Real.log_pow, Real.log_le_log_iff hpos hpow, div_le_iff₀ hφ]
  constructor <;> intro h <;> linarith

/-- **The twelfth round** (Paper I, §2.3: "in the twelfth round at φ = 5% and η = 30%"). The least whole t with
(1/20)·(1.3)^t ≥ 1 − 1/20 is 12 (1.3¹¹ ≈ 17.9 < 19 ≤ 1.3¹² ≈ 23.3). (BLIND_READ_M8.md, Part 2, optional statement.) -/
theorem outsider_twelfth :
    IsLeast {t : ℕ | 1 - (1 / 20 : ℝ) ≤ 1 / 20 * (1 + 3 / 10) ^ t} 12 := by
  refine ⟨by norm_num, fun t ht => ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : (1 + 3 / 10 : ℝ) ^ t ≤ (1 + 3 / 10) ^ 11 := pow_le_pow_right₀ (by norm_num) (by omega)
  have ht' : 1 - (1 / 20 : ℝ) ≤ 1 / 20 * (1 + 3 / 10) ^ t := ht
  norm_num at h1 ht'
  linarith

end M8b

#print axioms M8b.cap_table_levels
#print axioms M8b.cap_table_third_e0
#print axioms M8b.cap_table_third_e2
#print axioms M8b.cap_table_third_e5
#print axioms M8b.cap_table_half_e0
#print axioms M8b.cap_table_half_e2
#print axioms M8b.cap_table_half_e5
#print axioms M8b.cap_table_level51
#print axioms M8b.quorum_table_Q
#print axioms M8b.quorum_table_rows
#print axioms M8b.panel_figures
#print axioms M8b.pool_figures
#print axioms M8b.honest_error_figures
#print axioms M8b.flag_figures
#print axioms M8b.cost_figures
#print axioms M8b.judge_pool_example
#print axioms M8b.smallest_k_f10
#print axioms M8b.smallest_k_f20
#print axioms M8b.smallest_k_f30
#print axioms M8b.smallest_k_f40
#print axioms M8b.capMaj_odd_step
#print axioms M8b.capMaj_larger_le
#print axioms M8b.capMaj_half_or_more
#print axioms M8b.smallest_k_table
#print axioms M8b.smallest_k_apart
#print axioms M8b.paper_panel_sizes
#print axioms M8b.paper_honest_error
#print axioms M8b.example_five_parties
#print axioms M8b.example_six_parties
#print axioms M8b.outsider_rounds
#print axioms M8b.outsider_twelfth
