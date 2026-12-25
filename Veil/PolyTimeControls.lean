/-
veil: how hard a computation is, negative controls for `Veil.PolyTime` and `Veil.HardProblems`. PROOFS, 24 December 2026.
The statements are those of statements/PolyTimeControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PolyTime
import Veil.HardProblems

/-!
# Veil.PolyTimeControls: the definitions say something

* Polynomial time is a real bound: a program can take exponential time (`bush_time`), and the map it computes is
  computed by no program in polynomial time (`bush_not_polyTime`).
* NP-hardness is a real property: a problem with no yes-instance, or no no-instance, does not have it, over any class
  of maps with a constant map (`empty_not_npHard`, `full_not_npHard`); and the bound on the maps is what gives it
  content, for over the class of all maps every problem with a yes and a no is NP-hard and P = NP
  (`all_maps_hard`, `all_maps_pEqNP`).
* The textbook problems have yes-instances and no-instances (`threeSat_both`, `twoSat_both`, `threeColorable_both`,
  `hasCover_both`, `hasClique_both`), so no premise that one of them is NP-hard fails for want of either; and the bound
  of three literals is part of the question (`fourth_literal`).
* Numbers are in unary (`number_size`), so a bound in the size of the input is a bound in the numbers too.
-/

open Veil.PolyTime Veil.HardProblems

namespace Veil.PolyTimeControls

/-! ## 1. Polynomial time -/

/-- (definition) The full tree of a given depth. -/
def bush : ℕ → Datum
  | 0 => Datum.leaf
  | n + 1 => Datum.node (bush n) (bush n)

/-- (helper) -/
theorem size_bush (n : ℕ) : 2 ^ n ≤ (bush n).size := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simp only [bush, Datum.size, pow_succ]; omega

/-- (definition) The program that pairs its state with itself, once for each leaf and node of its input. -/
def bushProg : Prog := .comp (.loop (.pair .id .id)) (.pair .id .leaf)

/-- **The program returns the full tree whose depth is the size of its input.** -/
theorem bushProg_eval (x : Datum) : bushProg.eval x = bush x.size := by
  have h : ∀ n : ℕ, (Prog.pair .id .id).eval^[n] Datum.leaf = bush n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
  exact h x.size

/-- (helper) No polynomial is above `2 ^ n` at every `n`. -/
theorem no_poly_above (P : Polynomial ℕ) : ∃ n, P.eval n < 2 ^ n := by
  have h1 : ∀ n, 1 ≤ n → P.eval n ≤ P.eval 1 * n ^ P.natDegree := by
    intro n hn
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [one_pow, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have h2 := tendsto_pow_const_div_const_pow_of_one_lt P.natDegree (one_lt_two : (1 : ℝ) < 2)
  have h3 : (0 : ℝ) < 1 / ((P.eval 1 : ℕ) + 1) := by positivity
  obtain ⟨n, h4, h5⟩ := ((h2.eventually (gt_mem_nhds h3)).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨n, (h1 n h5).trans_lt ?_⟩
  have h6 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_lt_div_iff₀ h6 (by positivity), one_mul] at h4
  have h7 : (0 : ℝ) ≤ (n : ℝ) ^ P.natDegree := by positivity
  have h8 : ((P.eval 1 * n ^ P.natDegree : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by push_cast; nlinarith
  exact_mod_cast h8

/-- (helper) A tree of size `2 n + 1`. -/
theorem size_row (n : ℕ) : (Datum.ofItems (List.replicate n Datum.leaf)).size = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; simp only [Datum.ofItems, Datum.size] at *; omega

/-- (helper) -/
theorem bush_not_polyBdd : ¬ PolyBdd fun x => (bush x.size).size := by
  rintro ⟨P, hP⟩
  obtain ⟨n, hn⟩ := no_poly_above (P.comp (2 * Polynomial.X + 1))
  have h1 := hP (Datum.ofItems (List.replicate n Datum.leaf))
  have h2 := size_bush (2 * n + 1)
  have h3 : 2 ^ n ≤ 2 ^ (2 * n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  beta_reduce at h1
  rw [size_row] at h1
  simp at hn
  omega

/-- **A program can take more than polynomial time.** -/
theorem bush_time : ¬ PolyBdd bushProg.time := by
  exact fun h =>
    bush_not_polyBdd (h.of_le fun x => by have := size_eval_le_time bushProg x; rwa [bushProg_eval] at this)

/-- **And a map can be computed and have no program that runs in polynomial time.** -/
theorem bush_not_polyTime : (∃ p : Prog, ∀ x, p.eval x = bush x.size) ∧ ¬ InPolyTime fun x => bush x.size := by
  exact ⟨⟨bushProg, bushProg_eval⟩, fun h => bush_not_polyBdd h.size⟩

/-- **Numbers are in unary**: a tree read as the number `n` has more than `n` leaves and nodes. -/
theorem number_size (x : Datum) : (read x : ℕ) < x.size := by
  exact x.length_items_lt

/-! ## 2. The classes -/

/-- (helper) -/
theorem const_inNP (b : Prop) : InNP InPolyTime {_x | b} := by
  refine inNP_of_inP ?_
  by_cases h : b
  · exact ⟨_, InPolyTime.const Datum.yes, fun x => ⟨fun _ => rfl, fun hx => absurd h hx⟩⟩
  · exact ⟨_, InPolyTime.leaf, fun x => ⟨fun hx => absurd hx h, fun _ => rfl⟩⟩

/-- **A problem with no yes-instance is not NP-hard.** -/
theorem empty_not_npHard : ¬ NPHard InPolyTime ∅ := by
  exact fun h => by
    obtain ⟨f, -, h1⟩ := h _ (const_inNP True)
    exact (h1 Datum.leaf).1 trivial

/-- **Nor is one with no no-instance.** -/
theorem full_not_npHard : ¬ NPHard InPolyTime Set.univ := by
  exact fun h => by
    obtain ⟨f, -, h1⟩ := h _ (const_inNP False)
    exact (h1 Datum.leaf).2 trivial

/-- **The bound on the maps is what hardness is about.** Over the class of all maps every problem with a yes and a no is
NP-hard. -/
theorem all_maps_hard {L : Set Datum} {a b : Datum} (ha : a ∈ L) (hb : b ∉ L) : NPHard (fun _ => True) L := by
  classical
  intro K _
  refine ⟨fun x => if x ∈ K then a else b, trivial, fun x => ?_⟩
  beta_reduce
  by_cases h : x ∈ K <;> simp [h, ha, hb]

/-- **And P = NP.** -/
theorem all_maps_pEqNP : PEqNP (fun _ => True) := by
  classical
  exact fun L _ => ⟨fun x => if x ∈ L then Datum.yes else Datum.leaf, trivial, fun x =>
    ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩⟩

/-! ## 3. The textbook problems have both answers -/

/-- (definition) Three names. -/
def a : Datum := Datum.leaf
/-- (definition) -/
def b : Datum := Datum.yes
/-- (definition) -/
def c : Datum := Datum.node Datum.yes Datum.leaf
/-- (definition) A fourth. -/
def d : Datum := Datum.node Datum.leaf Datum.yes

/-- `(a ∨ b) ∧ ¬ a` holds for some values; `a ∧ ¬ a` for none. -/
theorem threeSat_both : ThreeSat [[(a, true), (b, true)], [(a, false)]] ∧ ¬ ThreeSat [[(a, true)], [(a, false)]] := by
  refine ⟨⟨by simp, fun x => decide (x = b), by simp [a, b, Datum.yes]⟩, ?_⟩
  rintro ⟨-, σ, h⟩
  simp at h

/-- The same for 2-satisfiability. -/
theorem twoSat_both : TwoSat [[(a, true), (b, true)], [(a, false)]] ∧ ¬ TwoSat [[(a, true)], [(a, false)]] := by
  refine ⟨⟨by simp, fun x => decide (x = b), by simp [a, b, Datum.yes]⟩, ?_⟩
  rintro ⟨-, σ, h⟩
  simp at h

/-- **The bound of three literals is part of the question.** A clause of four literals is satisfiable, and is not a
yes-instance. -/
theorem fourth_literal : Satisfiable [[(a, true), (b, true), (c, true), (d, true)]] ∧
    ¬ ThreeSat [[(a, true), (b, true), (c, true), (d, true)]] := by
  exact ⟨⟨fun _ => true, by simp⟩, fun h => absurd (h.1 _ (List.mem_singleton_self _)) (by simp)⟩

/-- (definition) The triangle. -/
def triangle : Graph := ([a, b, c], [(a, b), (b, c), (a, c)])

/-- (definition) The complete graph on four vertices. -/
def four : Graph := ([a, b, c, d], [(a, b), (b, c), (a, c), (a, d), (b, d), (c, d)])

/-- (helper) -/
theorem triangle_graph : IsGraph triangle := by
  exact (isGraph_iff _).1 (by decide)

/-- (helper) -/
theorem four_graph : IsGraph four := by
  exact (isGraph_iff _).1 (by decide)

/-- The triangle is 3-colorable, and the complete graph on four vertices is not. -/
theorem threeColorable_both : ThreeColorable triangle ∧ ¬ ThreeColorable four := by
  refine ⟨⟨triangle_graph, fun x => if x = a then 0 else if x = b then 1 else 2, by decide⟩, ?_⟩
  rintro ⟨-, k, h⟩
  have h1 := h (a, b) (by simp [four]); have h2 := h (b, c) (by simp [four]); have h3 := h (a, c) (by simp [four])
  have h4 := h (a, d) (by simp [four]); have h5 := h (b, d) (by simp [four]); have h6 := h (c, d) (by simp [four])
  dsimp only at *
  generalize k a = p, k b = q, k c = r, k d = s at *
  exact (by decide : ∀ p q r s : Fin 3, ¬ (p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ p ≠ s ∧ q ≠ s ∧ r ≠ s)) p q r s
    ⟨h1, h2, h3, h4, h5, h6⟩

/-- Two vertices cover the triangle, and one does not. -/
theorem hasCover_both : HasCover (triangle, 2) ∧ ¬ HasCover (triangle, 1) := by
  refine ⟨⟨triangle_graph, {a, b}, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨-, S, -, h1, h2⟩
  dsimp only at h1
  have e1 := h2 (a, b) (by simp [triangle]); have e2 := h2 (b, c) (by simp [triangle])
  have e3 := h2 (a, c) (by simp [triangle])
  have key : ∀ {x y : Datum}, x ∈ S → y ∈ S → x = y := fun hx hy => Finset.card_le_one.1 h1 _ hx _ hy
  have n1 : a ≠ b := by decide
  have n2 : b ≠ c := by decide
  have n3 : a ≠ c := by decide
  dsimp only at e1 e2 e3
  rcases e1 with h | h
  · rcases e2 with h' | h'
    · exact n1 (key h h')
    · exact n3 (key h h')
  · rcases e3 with h' | h'
    · exact n1 (key h' h)
    · exact n2 (key h h')

/-- The triangle has a clique of three vertices, and none of four. -/
theorem hasClique_both : HasClique (triangle, 3) ∧ ¬ HasClique (triangle, 4) := by
  refine ⟨⟨triangle_graph, {a, b, c}, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨-, S, h1, h2, -⟩
  have h3 := Finset.card_le_card h1
  dsimp only at h2
  rw [h2] at h3
  exact absurd h3 (by decide)

end Veil.PolyTimeControls
