/-
veil: what the hardness of the advice costs, part 4: a scheme and an approximate Pareto set in polynomial time where
each term appears once, and neither on every circumstance unless P = NP (Proposition 10.33(d)). PROOFS, 24 December 2026.
The statements are those of statements/AdviceCost_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.StepCounts
import Veil.PolyTime
import Veil.HardProblems
import Veil.AdviceCostTools
import Veil.AdviceCostBinary
import Veil.AdviceCostTables

/-!
# Veil.AdviceCost: the scheme of Proposition 10.33(d), where it exists and where it cannot

`IsScheme K A` says what Proposition 10.33(d) asks of a scheme `A` on the circumstances of a class `K`: given the
circumstance, a budget `B ≥ 0`, and `n ≥ 1`, so that `K₀ = 1 + 1 / n`, it returns a configuration that costs at most
`K₀ B` and whose bound is at most that of every configuration within `B`. `IsList K A` says the same of an approximate
Pareto set: a list in which every configuration is matched by one with no larger bound and at most `K₀²` times its cost.
The number `n = 1 / (K₀ - 1)` is written in unary, so a map in `PT` runs in time polynomial in the size of the
circumstance and in `1 / (K₀ - 1)`. Costs and values are in binary.

* `scheme_polynomial`: **where each term appears once there is such a scheme.** It is `scheme`: costs rounded down to a
  multiple of `(K₀ - 1) B / m`, `m` the length of the written bound, and the dynamic program of `Veil.AdviceCostTables`.
* `list_polynomial`: there too is such a list: runs at the budget `0` and at the budgets `K₀ ^ j`.
* `no_scheme`, `no_list`: **if vertex cover is NP-hard and either exists on every circumstance, then P = NP**; the
  circumstances of graphs, with unit costs, values `0` and `1`, and two terms to a route, are enough.

The premise `cover_hard` of the last two is a textbook theorem (Karp 1972; Garey, Johnson, and Stockmeyer 1976), taken
as a hypothesis. The first two have no premise on hardness. The two pairs speak of the same definitions, and differ in
the class only: `fun _ T => T.route.Once` in one, `fun _ _ => True` in the other.
-/

open Veil.PolyTime Veil.PolyTime.Datum Veil.HardProblems Veil.StepCounts Finset

namespace Veil.AdviceCost

/-! ## 1. What is asked -/

/-- (definition) A circumstance `C` whose bound is the tree `T`: written out, with levels that cost nothing when off and
ratios with a denominator, with chances where the bound needs them, and with room `R` for the digits of its values. -/
structure Meets (C : Circ) (T : Form) (R : ℕ) : Prop where
  /-- the bound is written out -/
  post : C.2 = T.post
  /-- off costs nothing, and no denominator is `0` -/
  proper : Proper C
  /-- chances where a `⊕` or a power needs them -/
  chances : T.Chances C
  /-- room for digits -/
  room : T.need C ≤ R

/-- (definition) What a scheme is given: the circumstance, the room for digits in unary, the budget, and
`n = 1 / (K₀ - 1)` in unary. -/
abbrev Ask : Type := (Circ × ℕ) × (Val × ℕ)

/-- (definition) **A scheme on the circumstances of a class** (Proposition 10.33(d)): a configuration that costs at most
`K₀ B = (1 + 1 / n) B`, and whose bound is at most that of every configuration that costs at most `B`. -/
def IsScheme (K : Circ → Form → Prop) (A : Ask → Config) : Prop :=
  ∀ (C : Circ) (T : Form) (R : ℕ) (q : Val) (n : ℕ), Meets C T R → K C T → 0 < q.2.n → 0 < n →
    (∀ i, choice (A ((C, R), (q, n))) i ≤ top C i) ∧
      (T.price C (choice (A ((C, R), (q, n)))) : ℚ) ≤ (1 + 1 / n) * rat q ∧
        ∀ σ, (∀ i, σ i ≤ top C i) → (T.price C σ : ℚ) ≤ rat q → T.eval C (choice (A ((C, R), (q, n)))) ≤ T.eval C σ

/-- (definition) **An approximate Pareto set on the circumstances of a class** (Proposition 10.33(d)): a list in which
every configuration is matched by one with no larger bound and at most `K₀² = (1 + 1 / n)²` times its cost. -/
def IsList (K : Circ → Form → Prop) (A : (Circ × ℕ) × ℕ → List Config) : Prop :=
  ∀ (C : Circ) (T : Form) (R n : ℕ), Meets C T R → K C T → 0 < n →
    (∀ ρ ∈ A ((C, R), n), ∀ i, choice ρ i ≤ top C i) ∧
      ∀ σ, (∀ i, σ i ≤ top C i) → ∃ ρ ∈ A ((C, R), n), T.eval C (choice ρ) ≤ T.eval C σ ∧
        (T.price C (choice ρ) : ℚ) ≤ (1 + 1 / n) ^ 2 * T.price C σ

/-! ## 2. The scheme -/

/-- (definition) **The scheme**: at a budget `B > 0`, costs rounded down to a multiple of `B / (n m)`, `m` the length of
the written bound, and a budget of `n m` steps; at `0`, a step for each cost above `0`, and no steps. -/
def scheme (x : Ask) : Config :=
  if bigLe x.2.1.1 ⟨0⟩ = true then tables x.1.1 (⟨1⟩, ⟨1⟩) 0 x.1.2
  else tables x.1.1 (bigMul (ofNat (x.2.2 * x.1.1.2.length)) x.2.1.2, x.2.1.1) (x.2.2 * x.1.1.2.length) x.1.2

/-- **The scheme runs in polynomial time**: in the size of the circumstance and of the budget, in `1 / (K₀ - 1)`, and in
the room for digits. -/
theorem pt_scheme : PT scheme := by unfold scheme; fun_prop

/-- (helper) The number of terms is at most the length of the written bound. -/
theorem Form.card_terms_le (T : Form) : T.route.terms.card ≤ T.post.length := by
  have h1 : T.route.terms = T.names.toFinset := by ext i; rw [List.mem_toFinset, T.mem_terms]
  rw [h1]; exact (List.toFinset_card_le _).trans T.names_length.1

/-- **What the scheme returns, where each term appears once.** -/
theorem scheme_right : IsScheme (fun _ T => T.route.Once) scheme := by
  intro C T R q n hM hO hq hn
  obtain ⟨hpost, hC, hT, hR⟩ := hM
  have hm : 0 < C.2.length := by rw [hpost]; exact T.names_length.2
  have hq2 : (0 : ℚ) < q.2.n := by exact_mod_cast hq
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  by_cases h0 : q.1.n = 0
  · -- the budget `0`
    have hs : scheme ((C, R), (q, n)) = tables C (⟨1⟩, ⟨1⟩) 0 R := by
      have : bigLe q.1 ⟨0⟩ = true := (bigLe_iff _ _).2 h0.le
      simp [scheme, this]
    have hr : rat q = 0 := by simp [rat, h0]
    obtain ⟨h1, h2, h3⟩ := tables_good hC (s := (⟨1⟩, ⟨1⟩)) one_pos (β := 0) hpost hT hO hR
    have hst : ∀ i j, steps C (⟨1⟩, ⟨1⟩) 0 i j = 0 ↔ cost C i j = 0 := fun i j => by
      rw [steps, capDiv_eq _ _ _ one_pos, bigMul_n, cost]; simp only [mul_one, Nat.div_one]; omega
    have hz : ∀ σ, T.route.cost (steps C (⟨1⟩, ⟨1⟩) 0) σ ≤ 0 ↔ T.price C σ = 0 := fun σ => by
      rw [Nat.le_zero, Form.price, Route.cost, Route.cost, sum_eq_zero_iff, sum_eq_zero_iff]
      simp only [hst]
    rw [hs, hr]
    refine ⟨h1, ?_, fun σ hσ hc => h3 σ hσ ((hz σ).2 (by exact_mod_cast le_antisymm hc (Nat.cast_nonneg _)))⟩
    rw [(hz _).1 h2]; simp
  · have h0' : 0 < q.1.n := Nat.pos_of_ne_zero h0
    have hq1 : (0 : ℚ) < q.1.n := by exact_mod_cast h0'
    set m := C.2.length with hmd
    have hs : scheme ((C, R), (q, n)) = tables C (bigMul (ofNat (n * m)) q.2, q.1) (n * m) R := by
      have : ¬ bigLe q.1 ⟨0⟩ = true := fun h => h0 (Nat.le_zero.1 ((bigLe_iff _ _).1 h))
      simp [scheme, this, hmd]
    set s : Val := (bigMul (ofNat (n * m)) q.2, q.1) with hsd
    obtain ⟨h1, h2, h3⟩ := tables_good hC (s := s) h0' (β := n * m) hpost hT hO hR
    have hst : ∀ i j, steps C s (n * m) i j = min (n * m + 1) (cost C i j * (n * m * q.2.n) / q.1.n) := fun i j => by
      rw [steps, capDiv_eq _ _ _ h0', bigMul_n, cost, hsd]; simp
    rw [hs]
    refine ⟨h1, ?_, fun σ hσ hc => h3 σ hσ ?_⟩
    · -- each level costs less than its steps and one more
      set ρ := choice (tables C s (n * m) R) with hρ
      have h4 : ∀ i ∈ T.route.terms, cost C i (ρ i) * (n * m * q.2.n) ≤ (steps C s (n * m) i (ρ i) + 1) * q.1.n := by
        intro i hi
        have h5 : steps C s (n * m) i (ρ i) ≤ n * m :=
          (single_le_sum (f := fun i => steps C s (n * m) i (ρ i)) (fun _ _ => Nat.zero_le _) hi).trans h2
        have h6 : steps C s (n * m) i (ρ i) = cost C i (ρ i) * (n * m * q.2.n) / q.1.n := by
          have := hst i (ρ i); omega
        rw [h6]; exact (Nat.lt_div_mul_add h0').le.trans (le_of_eq (by ring))
      have h7 : T.price C ρ * (n * m * q.2.n) ≤ (n * m + m) * q.1.n := by
        rw [Form.price, Route.cost, sum_mul]
        refine (sum_le_sum h4).trans ?_
        rw [← sum_mul, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
        refine Nat.mul_le_mul_right _ (add_le_add h2 ?_)
        rw [hmd, hpost]; exact T.card_terms_le
      have h8 : (T.price C ρ : ℚ) * (n * m * q.2.n) ≤ (n * m + m) * q.1.n := by exact_mod_cast h7
      have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
      rw [rat, one_add_div hnQ.ne', div_mul_div_comm, le_div_iff₀ (by positivity)]
      have h9 : (T.price C ρ : ℚ) * (n * q.2.n) * m ≤ ((n + 1) * q.1.n) * m := by linarith
      exact le_of_mul_le_mul_right h9 hmQ
    · have h4 : T.price C σ * q.2.n ≤ q.1.n := by
        rw [rat, le_div_iff₀ hq2] at hc; exact_mod_cast hc
      have h5 : T.route.cost (steps C s (n * m)) σ * q.1.n ≤ (n * m) * q.1.n := by
        rw [Route.cost, sum_mul]
        calc ∑ i ∈ T.route.terms, steps C s (n * m) i (σ i) * q.1.n
            ≤ ∑ i ∈ T.route.terms, cost C i (σ i) * (n * m * q.2.n) := sum_le_sum fun i _ => by
              rw [hst]; exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
          _ = (n * m) * (T.price C σ * q.2.n) := by rw [← sum_mul, Form.price, Route.cost]; ring
          _ ≤ (n * m) * q.1.n := Nat.mul_le_mul_left _ h4
      exact Nat.le_of_mul_le_mul_right h5 h0'

/-- **Proposition 10.33(d), the scheme.** There is a map, computed in time polynomial in the size of the circumstance and
in `1 / (K₀ - 1)`, that is a scheme on every circumstance in whose bound each term appears once. (No premise on
hardness. With powers in the bound the time is polynomial also in the digits that its values need, `Form.need`; without
them see `scheme_no_power`.) -/
theorem scheme_polynomial : ∃ A, PT A ∧ IsScheme (fun _ T => T.route.Once) A := by
  exact ⟨scheme, pt_scheme, scheme_right⟩

/-- **The scheme where no power is used**: polynomial in the size of the circumstance and of the budget and in
`1 / (K₀ - 1)`, and in nothing else. -/
theorem scheme_no_power : ∃ A : Circ × (Val × ℕ) → Config, PT A ∧ ∀ (C : Circ) (T : Form) (q : Val) (n : ℕ), C.2 = T.post →
    Proper C → T.Chances C → T.NoPower → T.route.Once → 0 < q.2.n → 0 < n → (∀ i, choice (A (C, (q, n))) i ≤ top C i) ∧
      (T.price C (choice (A (C, (q, n)))) : ℚ) ≤ (1 + 1 / n) * rat q ∧
        ∀ σ, (∀ i, σ i ≤ top C i) → (T.price C σ : ℚ) ≤ rat q → T.eval C (choice (A (C, (q, n)))) ≤ T.eval C σ := by
  refine ⟨fun x => scheme ((x.1, room x.1), x.2),
    pt_scheme.comp (g := fun x : Circ × (Val × ℕ) => ((x.1, room x.1), x.2)) (by fun_prop), ?_⟩
  intro C T q n hpost hC hT hP hO hq hn
  exact scheme_right C T (room C) q n ⟨hpost, hC, hT, T.need_le_room hpost hP⟩ hO hq hn

/-! ## 3. The list -/

/-- (definition) How many budgets of the grid are enough: `K₀ ^ j` for `j ≤ n D`, `2 ^ D` above every cost. -/
def runs (C : Circ) (n : ℕ) : ℕ := n * (C.2.length + esize C)

/-- (definition) The budget `K₀ ^ j = (n + 1) ^ j / n ^ j`, for `j ≤ J`. -/
def gridBudget (n J j : ℕ) : Val :=
  (bigPow ((n + 1) * J + 1) (ofNat (n + 1)) j, bigPow ((n + 1) * J + 1) (ofNat n) j)

/-- (definition) **The approximate Pareto set**: what a scheme returns at the budget `0`, and at the budgets of the grid. -/
def gridList (A : Ask → Config) (x : (Circ × ℕ) × ℕ) : List Config :=
  A (x.1, ((⟨0⟩, ⟨1⟩), x.2)) :: (List.range (runs x.1.1 x.2 + 1)).map fun j => A (x.1, (gridBudget x.2 (runs x.1.1 x.2) j, x.2))

/-- (helper) -/
theorem pt_gridList {A : Ask → Config} (hA : PT A) : PT (gridList A) := by unfold gridList gridBudget runs; fun_prop

/-- (helper) A configuration costs less than `2 ^ D`. -/
theorem Form.price_lt {C : Circ} {T : Form} (hpost : C.2 = T.post) (σ : Datum → ℕ) :
    T.price C σ < 2 ^ (C.2.length + esize C) := by
  have h1 : ∀ i j, cost C i j ≤ 2 ^ esize C := by
    intro i j
    unfold cost
    rcases lvl_mem C i j with h | h
    · rw [h]; exact Nat.zero_le _
    · rcases lvls_mem C i with h2 | ⟨s, hs, -, h2⟩
      · rw [h2] at h; simp at h
      · rw [h2] at h
        have h3 := esize_mem h
        have h4 := esize_mem hs
        have h5 : esize s = esize s.1 + esize s.2 + 1 := rfl
        have h6 : esize C = esize C.1 + esize C.2 + 1 := rfl
        have h7 : esize (lvl C i j) = esize (lvl C i j).1 + esize (lvl C i j).2 + 1 := rfl
        have h8 := size_lt_esize (lvl C i j).1
        exact (Nat.size_le.1 (by omega)).le
  calc T.price C σ ≤ ∑ _i ∈ T.route.terms, 2 ^ esize C := sum_le_sum fun i _ => h1 _ _
    _ = T.route.terms.card * 2 ^ esize C := by rw [sum_const, smul_eq_mul]
    _ < 2 ^ C.2.length * 2 ^ esize C := by
      refine Nat.mul_lt_mul_of_pos_right ?_ (by positivity)
      rw [hpost]; exact T.card_terms_le.trans_lt Nat.lt_two_pow_self
    _ = _ := by rw [pow_add]

/-- **A scheme on a class gives an approximate Pareto set on it.** -/
theorem gridList_right {K : Circ → Form → Prop} {A : Ask → Config} (hA : IsScheme K A) : IsList K (gridList A) := by
  intro C T R n hM hK hn
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  set J := runs C n with hJ
  set k : ℚ := 1 + 1 / n with hk
  have hk1 : 1 < k := by rw [hk]; have : (0 : ℚ) < 1 / n := by positivity
                         linarith
  have hgrid : ∀ j ≤ J, rat (gridBudget n J j) = k ^ j ∧ 0 < (gridBudget n J j).2.n := by
    intro j hj
    have h1 : ∀ a, a ≤ n + 1 → (bigPow ((n + 1) * J + 1) (ofNat a) j).n = a ^ j := fun a ha => by
      rw [bigPow_n (w := n + 1) (by rw [ofNat_n]; exact ha.trans_lt Nat.lt_two_pow_self)
        (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hj)), ofNat_n]
    refine ⟨?_, by rw [gridBudget, h1 n (Nat.le_succ n)]; positivity⟩
    rw [rat, gridBudget, h1 _ le_rfl, h1 n (Nat.le_succ n), hk, one_add_div hnQ.ne', div_pow]; push_cast; rfl
  have hout : ∀ ρ, ρ ∈ gridList A ((C, R), n) ↔
      ρ = A ((C, R), ((⟨0⟩, ⟨1⟩), n)) ∨ ∃ j ≤ J, ρ = A ((C, R), (gridBudget n J j, n)) := by
    intro ρ
    rw [gridList, List.mem_cons, List.mem_map]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, Nat.lt_succ_iff.1 (List.mem_range.1 hj), rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, List.mem_range.2 (Nat.lt_succ_iff.2 hj), rfl⟩
  constructor
  · intro ρ hρ
    rcases (hout ρ).1 hρ with rfl | ⟨j, hj, rfl⟩
    · exact (hA C T R _ n hM hK one_pos hn).1
    · exact (hA C T R _ n hM hK (hgrid j hj).2 hn).1
  · intro σ hσ
    rcases Nat.eq_zero_or_pos (T.price C σ) with h0 | h0
    · obtain ⟨-, h2, h3⟩ := hA C T R (⟨0⟩, ⟨1⟩) n hM hK one_pos hn
      refine ⟨_, (hout _).2 (Or.inl rfl), h3 σ hσ (by simp [h0, rat]), ?_⟩
      rw [h0]; refine h2.trans (le_of_eq ?_); simp [rat]
    · have h1 : (1 : ℚ) ≤ T.price C σ := by exact_mod_cast h0
      have h2 : ∃ j, (T.price C σ : ℚ) ≤ k ^ j := by
        obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (T.price C σ : ℚ) hk1; exact ⟨j, hj.le⟩
      classical
      set j := Nat.find h2 with hjd
      have h3 : (T.price C σ : ℚ) ≤ k ^ j := Nat.find_spec h2
      have h4 : j ≤ J := by
        refine Nat.find_min' h2 ?_
        have h5 : (2 : ℚ) ≤ k ^ n := by
          have := one_add_mul_le_pow (a := (1 / n : ℚ)) (by have : (0 : ℚ) < 1 / n := by positivity
                                                            linarith) n
          rw [mul_one_div_cancel hnQ.ne'] at this
          linarith
        calc (T.price C σ : ℚ) ≤ 2 ^ (C.2.length + esize C) := by exact_mod_cast (T.price_lt hM.post σ).le
          _ ≤ (k ^ n) ^ (C.2.length + esize C) := pow_le_pow_left₀ (by norm_num) h5 _
          _ = k ^ J := by rw [hJ, runs, ← pow_mul]
      have h5 : k ^ j ≤ k * T.price C σ := by
        rcases Nat.eq_zero_or_pos j with h | h
        · rw [h, pow_zero]; nlinarith
        · have h6 := Nat.find_min h2 (m := j - 1) (by omega)
          rw [not_le] at h6
          obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          rw [hi, Nat.add_sub_cancel] at h6
          rw [hi, pow_succ]; nlinarith
      obtain ⟨h6, h7⟩ := hgrid j h4
      obtain ⟨-, h8, h9⟩ := hA C T R _ n hM hK h7 hn
      refine ⟨_, (hout _).2 (Or.inr ⟨j, h4, rfl⟩), h9 σ hσ (by rw [h6]; exact h3), h8.trans ?_⟩
      rw [h6, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left h5 (by linarith)

/-- **Proposition 10.33(d), the approximate Pareto set.** There is a map, computed in time polynomial in the size of the
circumstance and in `1 / (K₀ - 1)`, that returns an approximate Pareto set on every circumstance in whose bound each
term appears once. (No premise on hardness.) -/
theorem list_polynomial : ∃ A, PT A ∧ IsList (fun _ T => T.route.Once) A := by
  exact ⟨gridList scheme, pt_gridList pt_scheme, gridList_right scheme_right⟩

/-! ## 4. The circumstance of a graph -/

/-- (definition) The term of a vertex. -/
def vert (v : Datum) : Datum := node v Datum.leaf

/-- (definition) **The bound of a graph**: `x_a x_b` for each edge, added up, after one term at `0`. -/
def graphForm : List (Datum × Datum) → Form
  | [] => .term Datum.leaf
  | e :: E => .node .add (graphForm E) (.node .mul (.term (vert e.1)) (.term (vert e.2)))

/-- (definition) **The circumstance of a graph** (Proposition 10.32(a)): each vertex a term at `1`, with a safeguard of its
own that sets it to `0` at a cost of `1`. -/
def graphCirc (G : Graph) : Circ :=
  ((Datum.leaf, [(⟨0⟩, (⟨0⟩, ⟨1⟩))]) :: G.1.map fun v => (vert v, [(⟨0⟩, (⟨1⟩, ⟨1⟩)), (⟨1⟩, (⟨0⟩, ⟨1⟩))]),
    [(0, Datum.leaf)] ++ G.2.reverse.flatMap fun e =>
      [(0, vert e.1), (0, vert e.2), (1, Datum.leaf), (2, Datum.leaf)])

/-- (helper) -/
theorem pt_graphCirc : PT graphCirc := by unfold graphCirc vert; fun_prop

/-- (helper) -/
theorem graphForm_post (E : List (Datum × Datum)) : (graphForm E).post = [(0, Datum.leaf)] ++ E.reverse.flatMap fun e =>
    [(0, vert e.1), (0, vert e.2), (1, Datum.leaf), (2, Datum.leaf)] := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [graphForm, Form.post, ih, List.reverse_cons, List.flatMap_append, List.append_assoc]; rfl

/-- (helper) -/
theorem lvls_eq {C : Circ} {i : Datum} {L : List Level} (h1 : ∃ s ∈ C.1, s.1 = i) (h2 : ∀ s ∈ C.1, s.1 = i → s.2 = L) :
    lvls C i = L := by
  rcases h : C.1.filter fun s => decide (s.1 = i) with _ | ⟨s, l⟩
  · obtain ⟨s, hs, hi⟩ := h1
    rw [List.filter_eq_nil_iff] at h
    exact absurd (by simpa using hi) (h s hs)
  · have h3 : s ∈ C.1.filter fun s => decide (s.1 = i) := by rw [h]; exact List.mem_cons_self
    rw [List.mem_filter, decide_eq_true_iff] at h3
    rw [lvls, h]; exact h2 s h3.1 h3.2

/-- (helper) -/
theorem lvls_vert {G : Graph} {v : Datum} (hv : v ∈ G.1) :
    lvls (graphCirc G) (vert v) = [(⟨0⟩, (⟨1⟩, ⟨1⟩)), (⟨1⟩, (⟨0⟩, ⟨1⟩))] := by
  refine lvls_eq ⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨v, hv, rfl⟩), rfl⟩ fun s hs hi => ?_
  rcases List.mem_cons.1 hs with rfl | hs
  · exact absurd hi (by simp [vert])
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hs; rfl

/-- (helper) -/
theorem lvls_zero (G : Graph) : lvls (graphCirc G) Datum.leaf = [(⟨0⟩, (⟨0⟩, ⟨1⟩))] := by
  refine lvls_eq ⟨_, List.mem_cons_self, rfl⟩ fun s hs hi => ?_
  rcases List.mem_cons.1 hs with rfl | hs
  · rfl
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hs; exact absurd hi (by simp [vert])

/-- (helper) -/
theorem graph_proper (G : Graph) : Proper (graphCirc G) := by
  intro s hs
  rcases List.mem_cons.1 hs with rfl | hs
  · simp
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hs; simp

/-- (helper) -/
theorem graph_noPower (E : List (Datum × Datum)) : (graphForm E).NoPower := by
  induction E with
  | nil => trivial
  | cons e E ih => exact ⟨ih, trivial, trivial⟩

/-- (helper) -/
theorem graph_chances (C : Circ) (E : List (Datum × Datum)) : (graphForm E).Chances C := by
  induction E with
  | nil => trivial
  | cons e E ih => exact ⟨ih, ⟨trivial, trivial, fun h => by simp at h⟩, fun h => by simp at h⟩

/-- (helper) The circumstance of a graph meets every premise. -/
theorem graph_meets (G : Graph) : Meets (graphCirc G) (graphForm G.2) (room (graphCirc G)) := by
  exact have h : (graphCirc G).2 = (graphForm G.2).post := (graphForm_post G.2).symm
    ⟨h, graph_proper G, graph_chances _ _, (graphForm G.2).need_le_room h (graph_noPower _)⟩

/-- (helper) -/
theorem value_vert {G : Graph} {v : Datum} (hv : v ∈ G.1) :
    top (graphCirc G) (vert v) = 1 ∧ cost (graphCirc G) (vert v) 0 = 0 ∧ cost (graphCirc G) (vert v) 1 = 1 ∧
      value (graphCirc G) (vert v) 0 = 1 ∧ value (graphCirc G) (vert v) 1 = 0 := by
  simp [top, cost, value, lvl, lvls_vert hv, rat]

/-- (helper) The bound is the sum over the edges. -/
theorem graph_eval (G : Graph) (E : List (Datum × Datum)) (σ : Datum → ℕ) : (graphForm E).eval (graphCirc G) σ =
    (E.map fun e => value (graphCirc G) (vert e.1) (σ (vert e.1)) * value (graphCirc G) (vert e.2) (σ (vert e.2))).sum := by
  induction E with
  | nil =>
    have : ∀ j, value (graphCirc G) Datum.leaf j = 0 := by
      intro j
      rw [value, lvl, lvls_zero]
      cases j <;> simp [rat]
    simpa [graphForm, Form.eval, Form.route, Route.eval] using this _
  | cons e E ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [graphForm, Form.eval, Form.route, Route.eval, Op.app]; ring

/-- (helper) Its terms: the one at `0`, and the ends of the edges. -/
theorem graph_terms (E : List (Datum × Datum)) (i : Datum) :
    i ∈ (graphForm E).route.terms ↔ i = Datum.leaf ∨ ∃ e ∈ E, i = vert e.1 ∨ i = vert e.2 := by
  rw [Form.mem_terms]
  induction E with
  | nil => simp [graphForm, Form.names]
  | cons e E ih =>
    simp only [graphForm, Form.names, List.mem_append, ih, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp]
    rw [or_assoc]; exact or_congr_right or_comm

/-- (helper) A set of vertices, as a configuration. -/
theorem cover_config {G : Graph} (hG : IsGraph G) {S : Finset Datum} (hS : S ⊆ G.1.toFinset)
    (hc : ∀ e ∈ G.2, e.1 ∈ S ∨ e.2 ∈ S) : ∃ σ : Datum → ℕ, (∀ i, σ i ≤ top (graphCirc G) i) ∧
      (graphForm G.2).price (graphCirc G) σ ≤ S.card ∧ (graphForm G.2).eval (graphCirc G) σ = 0 := by
  classical
  have hinj : Function.Injective vert := fun a b h => by simpa [vert] using h
  have hmem : ∀ v, vert v ∈ S.image vert ↔ v ∈ S := fun v => hinj.mem_finset_image
  refine ⟨fun i => if i ∈ S.image vert then 1 else 0, fun i => ?_, ?_, ?_⟩
  · beta_reduce
    split_ifs with h
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 h
      rw [(value_vert (List.mem_toFinset.1 (hS hv))).1]
    · exact Nat.zero_le _
  · rw [Form.price, Route.cost]
    have h1 : ∀ i ∈ (graphForm G.2).route.terms,
        cost (graphCirc G) i (if i ∈ S.image vert then 1 else 0) ≤ if i ∈ S.image vert then 1 else 0 := by
      intro i _
      split_ifs with h
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 h
        rw [(value_vert (List.mem_toFinset.1 (hS hv))).2.2.1]
      · rw [(graph_proper G).cost_zero]
    refine (sum_le_sum h1).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← card_image_of_injective S hinj]
    exact card_le_card fun i hi => (mem_filter.1 hi).2
  · rw [graph_eval]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨⟨h1, h2, -⟩, -⟩ := hG.2 e he
    rcases hc e he with h | h
    · rw [ite_eq_left ((hmem _).2 h), (value_vert h1).2.2.2.2, zero_mul]
    · rw [ite_eq_left ((hmem e.2).2 h), (value_vert h2).2.2.2.2, mul_zero]

/-- (definition) Whether a configuration of the circumstance of a graph is a cover within `k`: the vertices that it sets
and that some edge has are at most `k`, and every edge has one. -/
def isCover (p : Graph × ℕ) (l : Config) : Bool :=
  isGraph p.1 && (decide ((p.1.1.filter fun v => decide (1 ≤ choice l (vert v)) &&
      p.1.2.any fun e => decide (e.1 = v) || decide (e.2 = v)).length ≤ p.2) &&
    p.1.2.all fun e => decide (1 ≤ choice l (vert e.1)) || decide (1 ≤ choice l (vert e.2)))

/-- (helper) -/
@[fun_prop] theorem pt_isCover {γ : Type} [PolyTime.Rep γ] {p : γ → Graph × ℕ} {l : γ → Config} (hp : PT p) (hl : PT l) :
    PT fun x => isCover (p x) (l x) := by
  have h1 : PT isGraph := fn_isGraph
  unfold isCover vert
  fun_prop

/-- (helper) What passes the check is a cover. -/
theorem isCover_sound {p : Graph × ℕ} {l : Config} (h : isCover p l = true) : HasCover p := by
  classical
  simp only [isCover, Bool.and_eq_true, isGraph_iff, decide_eq_true_iff, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨hG, hk, hc⟩ := h
  refine ⟨hG, (p.1.1.filter fun v => decide (1 ≤ choice l (vert v)) &&
      p.1.2.any fun e => decide (e.1 = v) || decide (e.2 = v)).toFinset, fun v hv => ?_,
    (List.toFinset_card_le _).trans hk, fun e he => ?_⟩
  · exact List.mem_toFinset.2 (List.mem_of_mem_filter (List.mem_toFinset.1 hv))
  · obtain ⟨⟨h1, h2, -⟩, -⟩ := hG.2 e he
    have key : ∀ v ∈ p.1.1, (e.1 = v ∨ e.2 = v) → 1 ≤ choice l (vert v) →
        v ∈ (p.1.1.filter fun v => decide (1 ≤ choice l (vert v)) &&
          p.1.2.any fun e => decide (e.1 = v) || decide (e.2 = v)).toFinset := by
      intro v hv hev h3
      rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, List.any_eq_true]
      exact ⟨hv, by simpa using h3, e, he, by simpa using hev⟩
    rcases hc e he with h | h
    · exact Or.inl (key _ h1 (Or.inl rfl) h)
    · exact Or.inr (key _ h2 (Or.inr rfl) h)

/-- (helper) A configuration of bound `0` that costs at most `k` passes it. -/
theorem isCover_complete {p : Graph × ℕ} {l : Config} (hG : IsGraph p.1)
    (htop : ∀ i, choice l i ≤ top (graphCirc p.1) i) (hprice : (graphForm p.1.2).price (graphCirc p.1) (choice l) ≤ p.2)
    (hzero : (graphForm p.1.2).eval (graphCirc p.1) (choice l) ≤ 0) : isCover p l = true := by
  classical
  have hinj : Function.Injective vert := fun a b h => by simpa [vert] using h
  simp only [isCover, Bool.and_eq_true, isGraph_iff, decide_eq_true_iff, List.all_eq_true, Bool.or_eq_true]
  refine ⟨hG, ?_, fun e he => ?_⟩
  · set F := p.1.1.filter fun v => decide (1 ≤ choice l (vert v)) &&
      p.1.2.any fun e => decide (e.1 = v) || decide (e.2 = v) with hF
    have hnd : F.Nodup := hG.nodup.1.filter _
    have hsub : F.toFinset.image vert ⊆ (graphForm p.1.2).route.terms := by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
      rw [List.mem_toFinset, hF, List.mem_filter, Bool.and_eq_true, List.any_eq_true] at hv
      obtain ⟨-, -, e, he, h⟩ := hv
      simp only [Bool.or_eq_true, decide_eq_true_iff] at h
      exact (graph_terms _ _).2 (Or.inr ⟨e, he, h.imp (fun h => by rw [h]) fun h => by rw [h]⟩)
    refine le_trans ?_ hprice
    rw [← List.toFinset_card_of_nodup hnd, ← card_image_of_injective _ hinj, card_eq_sum_ones, Form.price, Route.cost]
    refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset hsub)
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
    rw [List.mem_toFinset, hF, List.mem_filter, Bool.and_eq_true, decide_eq_true_iff] at hv
    have h1 := value_vert (G := p.1) hv.1
    have h2 : choice l (vert v) = 1 := le_antisymm (h1.1 ▸ htop _) hv.2.1
    rw [h2, h1.2.2.1]
  · obtain ⟨⟨h1, h2, -⟩, -⟩ := hG.2 e he
    by_contra h
    push Not at h
    have h3 : choice l (vert e.1) = 0 := by omega
    have h4 : choice l (vert e.2) = 0 := by omega
    rw [graph_eval] at hzero
    have h5 : ∀ x ∈ p.1.2.map (fun e => value (graphCirc p.1) (vert e.1) (choice l (vert e.1)) *
        value (graphCirc p.1) (vert e.2) (choice l (vert e.2))), 0 ≤ x := fun x hx => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (rat_nonneg _) (rat_nonneg _)
    have h6 := List.single_le_sum h5 _ (List.mem_map.2 ⟨e, he, rfl⟩)
    rw [h3, h4, (value_vert h1).2.2.2.1, (value_vert h2).2.2.2.1] at h6
    linarith

/-! ## 5. No scheme on every circumstance unless P = NP -/

/-- (helper) A property that a check in `PT` decides is in P. -/
theorem inP_of_pt {α : Type} [PolyTime.Rep α] {Q : α → Prop} {c : α → Bool} (hc : PT c) (h : ∀ a, Q a ↔ c a = true) :
    InP InPolyTime (lang Q) := by
  exact inP_of (c := c) hc h

/-- **Proposition 10.33(d), last sentence, the scheme.** Let vertex cover be NP-hard, and let a map computed in time
polynomial in the size of the circumstance and in `1 / (K₀ - 1)` be a scheme on a class that holds the circumstances of
graphs, as the class of all circumstances does. Then P = NP. -/
theorem no_scheme (cover_hard : NPHard InPolyTime (lang HasCover)) {K : Circ → Form → Prop}
    (hK : ∀ G, IsGraph G → K (graphCirc G) (graphForm G.2)) {A : Ask → Config} (hA : PT A) (h : IsScheme K A) :
    PEqNP InPolyTime := by
  have h1 := pt_graphCirc
  have hc : PT fun p : Graph × ℕ => isCover p
    (A ((graphCirc p.1, room (graphCirc p.1)), ((ofNat p.2, ⟨1⟩), p.2 + 1))) := by fun_prop
  refine PEqNP.of_hard cover_hard (inP_of_pt hc fun p => ⟨fun hp => ?_, isCover_sound⟩)
  · obtain ⟨hG, S, hS, hk, hc⟩ := hp
    obtain ⟨h2, h3, h4⟩ := h _ _ _ (ofNat p.2, ⟨1⟩) (p.2 + 1) (graph_meets p.1) (hK p.1 hG) one_pos (Nat.succ_pos _)
    obtain ⟨σ, hσ, h5, h6⟩ := cover_config hG hS hc
    have hq : rat (ofNat p.2, ⟨1⟩) = p.2 := by simp [rat]
    rw [hq] at h3 h4
    have h7 : (0 : ℚ) < ((p.2 + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos _
    have h8 : (1 + 1 / ((p.2 + 1 : ℕ) : ℚ)) * p.2 < ((p.2 + 1 : ℕ) : ℚ) := by
      rw [one_add_div h7.ne', div_mul_eq_mul_div, div_lt_iff₀ h7]; push_cast; nlinarith
    have h9 : (graphForm p.1.2).price (graphCirc p.1) (choice (A ((graphCirc p.1, room (graphCirc p.1)),
        ((ofNat p.2, ⟨1⟩), p.2 + 1)))) < p.2 + 1 := by exact_mod_cast h3.trans_lt h8
    refine isCover_complete hG h2 (Nat.lt_succ_iff.1 h9) ?_
    rw [← h6]; exact h4 σ hσ (by exact_mod_cast h5.trans hk)

/-- **Proposition 10.33(d), last sentence, the approximate Pareto set.** The same for a list in which every configuration
is matched by one with no larger bound and at most `K₀²` times its cost. -/
theorem no_list (cover_hard : NPHard InPolyTime (lang HasCover)) {K : Circ → Form → Prop}
    (hK : ∀ G, IsGraph G → K (graphCirc G) (graphForm G.2)) {A : (Circ × ℕ) × ℕ → List Config} (hA : PT A) (h : IsList K A) :
    PEqNP InPolyTime := by
  have h1 := pt_graphCirc
  have hc : PT fun p : Graph × ℕ =>
    (A ((graphCirc p.1, room (graphCirc p.1)), 3 * p.2 + 1)).any fun l => isCover p l := by fun_prop
  refine PEqNP.of_hard cover_hard (inP_of_pt hc fun p => ⟨fun hp => ?_, fun h => ?_⟩)
  · obtain ⟨hG, S, hS, hk, hc⟩ := hp
    obtain ⟨h2, h3⟩ := h _ _ _ (3 * p.2 + 1) (graph_meets p.1) (hK p.1 hG) (Nat.succ_pos _)
    obtain ⟨σ, hσ, h5, h6⟩ := cover_config hG hS hc
    obtain ⟨ρ, hρ, h7, h8⟩ := h3 σ hσ
    refine List.any_eq_true.2 ⟨ρ, hρ, isCover_complete hG (h2 ρ hρ) ?_ (h6 ▸ h7)⟩
    have h9 : ((graphForm p.1.2).price (graphCirc p.1) σ : ℚ) ≤ p.2 := by exact_mod_cast h5.trans hk
    have hu : (0 : ℚ) < ((3 * p.2 + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos _
    set u : ℚ := 1 / ((3 * p.2 + 1 : ℕ) : ℚ) with hud
    have hu0 : 0 < u := by positivity
    have hk0 : (0 : ℚ) ≤ p.2 := Nat.cast_nonneg _
    have hu1 : u * (3 * p.2 + 1) = 1 := by rw [hud]; push_cast; field_simp
    have hu2 : u ≤ 1 := by nlinarith [mul_nonneg hu0.le hk0]
    have h10 : (1 + u) ^ 2 * (p.2 : ℚ) < p.2 + 1 := by
      have : (1 + u) ^ 2 ≤ 1 + 3 * u := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this hk0]
    have h11 : ((graphForm p.1.2).price (graphCirc p.1) (choice ρ) : ℚ) < ((p.2 + 1 : ℕ) : ℚ) := by
      push_cast
      exact (h8.trans (mul_le_mul_of_nonneg_left h9 (sq_nonneg _))).trans_lt h10
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h11)
  · obtain ⟨l, -, hl⟩ := List.any_eq_true.1 h
    exact isCover_sound hl

/-- **Unless P = NP no algorithm does this in time polynomial in `1 / (K₀ - 1)` on every circumstance** (Proposition
10.33(d)): neither the scheme nor the approximate Pareto set, if vertex cover is NP-hard. -/
theorem nowhere_near (cover_hard : NPHard InPolyTime (lang HasCover)) (hne : ¬ PEqNP InPolyTime) :
    (¬ ∃ A, PT A ∧ IsScheme (fun _ _ => True) A) ∧ ¬ ∃ A, PT A ∧ IsList (fun _ _ => True) A := by
  exact ⟨fun ⟨_, hA, h⟩ => hne (no_scheme cover_hard (fun _ _ => trivial) hA h),
      fun ⟨_, hA, h⟩ => hne (no_list cover_hard (fun _ _ => trivial) hA h)⟩

end Veil.AdviceCost
