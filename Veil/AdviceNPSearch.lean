/-
veil: how hard the advice is, part 3: numbers in binary, and finding a configuration rather than deciding whether one
exists (Proposition 10.32(a) to (d)). PROOFS, 24 December 2026.
The statements are those of statements/AdviceNPSearch_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PolyTime
import Veil.HardProblems
import Veil.AdviceNPTools
import Veil.AdviceNP

/-!
# Veil.AdviceNPSearch: the advice is strongly NP-hard, and so is coming within a factor of it

`Veil.AdviceNP` decides questions, on safeguards of cost `1` and budgets in unary. Here a circumstance (`WCirc`) gives each safeguard
a cost of its own; costs, the budget, and the two whole numbers of `ε = p / q` are written in binary; and the advice is to be
*found*.

**Hardness of finding** (`SearchHard`). Every problem in NP is answered by one polynomial-time map that writes a circumstance, one
configuration that is right for it, whichever it is and however it was found, and one polynomial-time check. The definition asks
too that a right answer exist, so it cannot hold for want of answers. `SearchHard.pEqNP`: a polynomial-time map that gives a right
answer on every circumstance then gives P = NP. The map may answer differently for two ways of writing one circumstance.

* **(a).** `wzero_npComplete`: deciding whether the least bound within the budget is `0` is NP-complete, at any costs in binary;
  `wzero_strong`: it stays so where every cost is `1`, the budget is at most the number of safeguards, each safeguard sets one
  term, its own, and each route has two (*strong* NP-completeness: no number is larger than the input is long).
  `advice_searchHard`: to find the advice is NP-hard on the same circumstances.
* **(b).** `ratio_searchHard`: to come within a factor `K ≥ 1` is NP-hard for every fixed `K`, on the same circumstances with
  `ε = 1 / q` for a whole `q` of at most `⌈K⌉` times the number of routes and one; `finite_searchHard`: at `ε = 0`, to come within any
  finite factor. `no_ratio_algorithm`: so unless P = NP no polynomial-time map does it.
* **(c).** `densest_searchHard`: to find the safeguards that remove the most is NP-hard.
* **(d).** `wleastCost_npComplete`, `wleastCost_strong`, `leastCost_searchHard`: the same for a least-cost configuration of least bound,
  also with one term to a route, each set by exactly two safeguards, at cost `1`.

The premises are `NPHard InPolyTime (lang HasCover)` (Karp 1972; Garey, Johnson, and Stockmeyer 1976) and, for (c),
`NPHard InPolyTime (lang HasClique)` (Karp 1972).
-/

open Veil.PolyTime Veil.HardProblems Veil.AdviceNPTools Veil.AdviceNP Finset

namespace Veil.AdviceNPSearch

/-! ## 1. Hardness of finding -/

/-- (definition) **To find an answer is NP-hard.** `D` holds the inputs on which an answer is asked for, and `R x y` says that `y`
is a right answer on `x`. For every problem in NP, some polynomial-time map `g` writes inputs of `D` that have a right answer, and
some polynomial-time map `h` tells, from the problem's input and *any* right answer, whether the problem's answer is yes. -/
def SearchHard (D : Set Datum) (R : Datum → Datum → Prop) : Prop :=
  ∀ L, InNP InPolyTime L → ∃ g h, InPolyTime g ∧ InPolyTime h ∧ ∀ x, g x ∈ D ∧ (∃ y, R (g x) y) ∧
    ∀ y, R (g x) y → (x ∈ L ↔ h (Datum.node x y) ≠ Datum.leaf)

/-- **A polynomial-time map that finds answers to an NP-hard search gives P = NP.** -/
theorem SearchHard.pEqNP {D : Set Datum} {R : Datum → Datum → Prop} (hard : SearchHard D R) {F : Datum → Datum} (hF : InPolyTime F)
    (hR : ∀ x ∈ D, R x (F x)) : PEqNP InPolyTime := by
  intro L hL
  obtain ⟨g, h, hg, hh, h1⟩ := hard L hL
  refine ⟨_, (hh.comp (InPolyTime.id.pair (hF.comp hg))).ite (InPolyTime.const Datum.yes) InPolyTime.leaf, fun x => ?_⟩
  obtain ⟨h2, -, h3⟩ := h1 x
  have h4 := h3 _ (hR _ h2)
  constructor
  · intro hx; simp [h4.1 hx]
  · intro hx; simp [not_not.1 (mt h4.2 hx)]

section Typed
variable {α β γ : Type} [Rep α] [Rep β] [Rep γ]

/-- (helper) Hardness of finding, from an NP-hard property of values. -/
theorem searchHard_of {Q : α → Prop} (hard : NPHard InPolyTime (lang Q)) {D : β → Prop} {R : β → γ → Prop} {m : α → β} (hm : Fn m)
    {k : α × γ → Bool} (hk : Fn k) (h : ∀ a, D (m a) ∧ (∃ S, R (m a) S) ∧ ∀ S, R (m a) S → (Q a ↔ k (a, S) = true)) :
    SearchHard (lang D) fun x y => R (read x) (read y) := by
  intro L hL
  obtain ⟨f, hf, h1⟩ := hard L hL
  obtain ⟨M, hM, h2⟩ := hm
  obtain ⟨C, hC, h3⟩ := hk
  refine ⟨fun x => M (f x), fun z => C (Datum.node (f z.fst) z.snd), hM.comp hf,
    hC.comp ((hf.comp InPolyTime.fst).pair InPolyTime.snd), fun x => ?_⟩
  obtain ⟨h4, ⟨S, h5⟩, h6⟩ := h (read (f x))
  refine ⟨by change D (read (M (f x))); rwa [h2], ?_, fun y hy => ?_⟩
  · obtain ⟨y, rfl⟩ := Rep.onto S
    exact ⟨y, by beta_reduce; rwa [h2]⟩
  · beta_reduce at hy
    rw [h2] at hy
    have h7 := h3 (Datum.node (f x) y)
    rw [read_bool] at h7
    have h8 := h6 _ hy
    rw [← show (read (Datum.node (f x) y) : α × γ) = (read (f x), read y) from rfl, ← h7, decide_eq_true_iff] at h8
    exact (h1 x).trans h8

end Typed

/-! ## 2. Circumstances with costs, in binary -/

/-- (definition) The safeguards, each a name, the terms it sets, and its cost; the routes, each the terms it multiplies; the
budget; and the two whole numbers of `ε = p / q`. Numbers are in binary. -/
abbrev WCirc : Type := (List (Datum × (List Datum × Bin)) × List (List Datum)) × (Bin × (Bin × Bin))

/-- (definition) The circumstance without its numbers. -/
def plain (c : WCirc) : Circ := ((c.1.1.map fun s => (s.1, s.2.1), c.1.2), 0)

/-- (definition) What a term is at when a safeguard sets it. -/
noncomputable def eps (c : WCirc) : ℝ := (c.2.2.1.val : ℝ) / c.2.2.2.val

/-- (definition) The cost of a configuration: the costs of its safeguards, added. -/
def cost (c : WCirc) (S : Finset Datum) : ℕ :=
  (((c.1.1.filter fun s => decide (s.1 ∈ S)).map fun s => s.2.2).map Bin.val).sum

/-- (definition) A configuration within the budget. -/
def Within (c : WCirc) (S : Finset Datum) : Prop := S ⊆ (names (plain c)).toFinset ∧ cost c S ≤ c.2.1.val

/-- (definition) **No number is larger than the input is long**: every cost is `1`, and the budget is at most the number of
safeguards. -/
def Small (c : WCirc) : Prop := (∀ s ∈ c.1.1, s.2.2.val = 1) ∧ c.2.1.val ≤ c.1.1.length

/-- (helper) -/
theorem bound_congr (ε : ℝ) {c c' : Circ} (h : c.1 = c'.1) (S : Finset Datum) : bound ε c S = bound ε c' S := by
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := c'
  obtain rfl : a = a' := h
  rfl

/-- (definition) A circumstance of `Veil.AdviceNP` with its costs of `1`, its budget cut to the number of safeguards, and `ε = p / q`. -/
def lift (c : Circ) (p q : ℕ) : WCirc :=
  ((c.1.1.map fun s => (s.1, (s.2, ⟨1⟩)), c.1.2), (⟨min c.2 c.1.1.length⟩, (⟨p⟩, ⟨q⟩)))

/-- (helper) -/
theorem plain_lift (c : Circ) (p q : ℕ) : (plain (lift c p q)).1 = c.1 := by simp [plain, lift, Function.comp_def]

/-- (helper) -/
theorem names_lift (c : Circ) (p q : ℕ) : names (plain (lift c p q)) = names c := by unfold names; rw [plain_lift]

/-- (helper) -/
theorem small_lift (c : Circ) (p q : ℕ) : Small (lift c p q) := by
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs; rfl
  · simp [lift]

/-- (helper) At cost `1` each, the cost of a configuration is its number of safeguards. -/
theorem cost_lift {c : Circ} (hn : (names c).Nodup) (p q : ℕ) {S : Finset Datum} (hS : S ⊆ (names c).toFinset) :
    cost (lift c p q) S = S.card := by
  have h1 : cost (lift c p q) S = ((names c).filter fun v => decide (v ∈ S)).length := by
    simp only [cost, lift, names]
    induction c.1.1 with
    | nil => rfl
    | cons s l ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h : s.1 ∈ S <;> simp [h] at ih ⊢ <;> omega
  rw [h1, ← List.toFinset_card_of_nodup (hn.filter _), part_of hS]

/-- (helper) -/
theorem within_lift {c : Circ} (hn : (names c).Nodup) (p q : ℕ) (S : Finset Datum) : Within (lift c p q) S ↔ Feasible c S := by
  unfold Within Feasible
  rw [names_lift]
  refine and_congr_right fun hS => ?_
  rw [cost_lift hn p q hS]
  have h := (Finset.card_le_card hS).trans (List.toFinset_card_le _)
  rw [names, List.length_map] at h
  change S.card ≤ min c.2 c.1.1.length ↔ _
  exact ⟨fun h1 => h1.trans (min_le_left _ _), fun h1 => le_min h1 h⟩

section Checks
variable {α : Type} [Rep α]

/-- (helper) -/
theorem fn_plain {f : α → WCirc} (hf : Fn f) : Fn fun x => plain (f x) := by
  exact ((Fn.map (g := fun (s : Datum × (List Datum × Bin)) (_ : α) => (s.1, s.2.1)) hf.fst.fst (Fn.id.fst.fst.pair Fn.id.fst.snd.fst)).pair
      hf.fst.snd).pair (Fn.const 0)

/-- (helper) -/
theorem fn_lift {f : α → Circ} {p q : α → ℕ} (hf : Fn f) (hp : Fn p) (hq : Fn q) : Fn fun x => lift (f x) (p x) (q x) := by
  refine ((Fn.map (g := fun (s : Datum × List Datum) (_ : α) => (s.1, (s.2, (⟨1⟩ : Bin)))) hf.fst.fst
    (Fn.id.fst.fst.pair (Fn.id.fst.snd.pair (Fn.const _)))).pair hf.fst.snd).pair (Fn.pair ?_ (hp.toBin.pair hq.toBin))
  exact (hf.snd.sub (hf.snd.sub hf.fst.fst.length)).toBin.congr fun x => by congr 1; omega

/-- (definition) The check that a list of names is a configuration within the budget. -/
def within (c : WCirc) (S : List Datum) : Bool :=
  (S.all fun v => decide (v ∈ names (plain c))) && decide (cost c S.toFinset ≤ c.2.1.val)

/-- (helper) -/
theorem within_iff (c : WCirc) (S : List Datum) : within c S = true ↔ Within c S.toFinset := by
  simp [within, Within, List.all_eq_true, Finset.subset_iff]

/-- (helper) -/
theorem fn_within {f : α → WCirc} {S : α → List Datum} (hf : Fn f) (hS : Fn S) : Fn fun x => within (f x) (S x) := by
  refine (Fn.all (p := fun (v : Datum) x => decide (v ∈ names (plain (f x)))) hS
    (Fn.mem Fn.id.fst (fn_names (fn_plain (hf.comp Fn.id.snd))))).and ?_
  have h1 : Fn fun x => ((f x).1.1.filter fun s => decide (s.1 ∈ S x)).map fun s => s.2.2 :=
    Fn.map (g := fun (s : Datum × (List Datum × Bin)) (_ : α) => s.2.2)
      (Fn.filter (p := fun (s : Datum × (List Datum × Bin)) x => decide (s.1 ∈ S x)) hf.fst.fst (Fn.mem Fn.id.fst.fst (hS.comp Fn.id.snd)))
      Fn.id.fst.snd.snd
  exact (h1.sumBin.leBin hf.snd.fst).congr fun x => by simp [cost]

/-- (definition) The check of `Small`. -/
def small (c : WCirc) : Bool :=
  (c.1.1.all fun s => decide (s.2.2.val ≤ (⟨1⟩ : Bin).val) && decide ((⟨1⟩ : Bin).val ≤ s.2.2.val)) &&
    decide (c.2.1.val ≤ (⟨c.1.1.length⟩ : Bin).val)

/-- (helper) -/
theorem small_iff (c : WCirc) : Small c ↔ small c = true := by
  simp only [Small, small, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff]
  exact and_congr_left fun _ => forall₂_congr fun s _ => ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

/-- (helper) -/
theorem fn_small : Fn small := by
  exact (Fn.all (p := fun (s : Datum × (List Datum × Bin)) (_ : WCirc) => decide (s.2.2.val ≤ (⟨1⟩ : Bin).val) && decide ((⟨1⟩ : Bin).val ≤ s.2.2.val))
      Fn.id.fst.fst ((Fn.id.fst.snd.snd.leBin (Fn.const _)).and ((Fn.const _).leBin Fn.id.fst.snd.snd))).and
    (Fn.id.snd.fst.leBin Fn.id.fst.fst.length.toBin)

end Checks

/-! ## 3. Whether the least bound is zero (Proposition 10.32(a)) -/

/-- (definition) **Some configuration within the budget has bound `0`**, a safeguard that is on setting its terms to `0`. -/
def WLeastZero (c : WCirc) : Prop := ∃ S, Within c S ∧ bound 0 (plain c) S = 0

/-- (helper) -/
theorem wzero_inNP_of {R : WCirc → Prop} {k : WCirc → Bool} (hk : Fn k) (hR : ∀ c, R c ↔ k c = true) :
    InNP InPolyTime (lang fun c => R c ∧ WLeastZero c) := by
  refine inNP_of (cand := fun c => names (plain c)) (ver := fun q : WCirc × List Datum => k q.1 && (within q.1 q.2 && covered (plain q.1) q.2))
    (fn_names (fn_plain Fn.id)) ((hk.comp Fn.id.fst).and ((fn_within Fn.id.fst Fn.id.snd).and (fn_covered (fn_plain Fn.id.fst) Fn.id.snd))) ?_ ?_
  · intro c S h
    simp only [Bool.and_eq_true, within_iff, covered_iff] at h
    exact ⟨(hR c).2 h.1, _, h.2.1, (bound_zero_iff _ _).2 h.2.2⟩
  · rintro c ⟨h0, S, hS, h⟩
    refine ⟨_, List.filter_sublist (p := fun v => decide (v ∈ S)), ?_⟩
    simp only [Bool.and_eq_true, within_iff, covered_iff, part_of hS.1]
    exact ⟨(hR c).1 h0, hS, (bound_zero_iff _ _).1 h⟩

/-- **Whether the least bound is `0` is in NP, with numbers in binary.** No premise. -/
theorem wzero_inNP : InNP InPolyTime (lang WLeastZero) := by
  have h := wzero_inNP_of (R := fun _ => True) (Fn.const true) (fun _ => by simp)
  simpa only [true_and] using h

/-- (helper) -/
theorem nodup_of_oneTwo {c : Circ} (h : OneTwo c) : (names c).Nodup := by
  exact 
    Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 h.1)

/-- (helper) -/
theorem oneTwo_lift {c : Circ} (p q : ℕ) (h : OneTwo c) : OneTwo (plain (lift c p q)) := by
  unfold OneTwo; rw [names_lift, plain_lift]; exact h

/-- (helper) -/
theorem hasCover_iff_lift (p : Graph × ℕ) (a b : ℕ) :
    HasCover p ↔ ∃ S, Within (lift (ofCover p) a b) S ∧ Covered (plain (lift (ofCover p) a b)) S := by
  have h : ∀ S, Covered (plain (lift (ofCover p) a b)) S ↔ Covered (ofCover p) S := fun S => by
    rw [← bound_zero_iff, ← bound_zero_iff, bound_congr 0 (plain_lift _ a b)]
  rw [ofCover_iff, and_iff_right (ofCover_oneTwo p)]
  exact exists_congr fun S => and_congr (within_lift (nodup_of_oneTwo (ofCover_oneTwo p)) a b S).symm ((bound_zero_iff _ _).trans (h S).symm)

/-- (helper) -/
theorem fn_liftCover {m n : Graph × ℕ → ℕ} (hm : Fn m) (hn : Fn n) : Fn fun p => lift (ofCover p) (m p) (n p) := by
  exact fn_lift fn_ofCover hm hn

/-- **Proposition 10.32(a), numbers in binary.** If vertex cover is NP-hard, then deciding whether some configuration within the
budget has bound `0` is NP-complete, at any costs and any budget, written in binary. -/
theorem wzero_npComplete (cover_hard : NPHard InPolyTime (lang HasCover)) : NPComplete InPolyTime (lang WLeastZero) := by
  constructor
  · exact wzero_inNP
  · exact cover_hard.of_reduces (reduces_of (fn_liftCover (Fn.const 0) (Fn.const 1)) fun p =>
      (hasCover_iff_lift p 0 1).trans (exists_congr fun S => and_congr_right fun _ => (bound_zero_iff _ _).symm))

/-- **Proposition 10.32(a): strong NP-completeness.** The same question stays NP-complete where every cost is `1`, the budget is at
most the number of safeguards, each safeguard sets one term, its own, and each route has two terms. -/
theorem wzero_strong (cover_hard : NPHard InPolyTime (lang HasCover)) :
    NPComplete InPolyTime (lang fun c => (OneTwo (plain c) ∧ Small c) ∧ WLeastZero c) := by
  constructor
  · exact wzero_inNP_of ((fn_oneTwo.comp (fn_plain Fn.id)).and fn_small) fun c => by rw [Bool.and_eq_true, ← oneTwo_iff, ← small_iff]
  · refine cover_hard.of_reduces (reduces_of (fn_liftCover (Fn.const 0) (Fn.const 1)) fun p => ?_)
    rw [and_iff_right ⟨oneTwo_lift 0 1 (ofCover_oneTwo p), small_lift _ 0 1⟩]
    exact (hasCover_iff_lift p 0 1).trans (exists_congr fun S => and_congr_right fun _ => (bound_zero_iff _ _).symm)

/-! ## 4. To find the advice, or to come within a factor of it (Proposition 10.32(a) and (b)) -/

/-- (helper) Among the sets of names with a property one is least in a value. -/
theorem exists_best {δ : Type} [LinearOrder δ] (N : Finset Datum) {P : Finset Datum → Prop} (hP : ∀ S, P S → S ⊆ N) (f : Finset Datum → δ)
    (h : ∃ S, P S) : ∃ S, P S ∧ ∀ S', P S' → f S ≤ f S' := by
  classical
  obtain ⟨S₀, h0⟩ := h
  obtain ⟨S, h1, h2⟩ := Finset.exists_min_image (N.powerset.filter P) f ⟨S₀, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hP _ h0), h0⟩⟩
  exact ⟨S, (Finset.mem_filter.1 h1).2, fun S' h3 => h2 S' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hP _ h3), h3⟩)⟩

/-- (helper) A configuration that is off everywhere is within every budget. -/
theorem within_empty (c : WCirc) : Within c ∅ := by
  exact ⟨Finset.empty_subset _, by simp [cost]⟩

/-- (definition) **The advice**: within the budget, of least bound, and of least cost among those. -/
def IsAdvice (c : WCirc) (S : Finset Datum) : Prop :=
  (Within c S ∧ ∀ S', Within c S' → bound (eps c) (plain c) S ≤ bound (eps c) (plain c) S') ∧
    ∀ S', Within c S' → bound (eps c) (plain c) S' ≤ bound (eps c) (plain c) S → cost c S ≤ cost c S'

/-- (definition) Within the budget, and within the factor `K` of the least bound there. -/
def WithinFactor (K : ℝ) (c : WCirc) (S : Finset Datum) : Prop :=
  Within c S ∧ ∀ S', Within c S' → bound (eps c) (plain c) S ≤ K * bound (eps c) (plain c) S'

/-- **There always is advice.** -/
theorem exists_advice (c : WCirc) : ∃ S, IsAdvice c S := by
  obtain ⟨S, h1, h2⟩ := exists_best _ (P := Within c) (fun _ h => h.1) (bound (eps c) (plain c)) ⟨∅, within_empty c⟩
  obtain ⟨T, ⟨h3, h4⟩, h5⟩ := exists_best _ (P := fun T => Within c T ∧ bound (eps c) (plain c) T ≤ bound (eps c) (plain c) S)
    (fun _ h => h.1.1) (cost c) ⟨S, h1, le_rfl⟩
  exact ⟨T, ⟨h3, fun S' h => h4.trans (h2 S' h)⟩, fun S' h h' => h5 S' ⟨h, h'.trans h4⟩⟩

/-- (helper) -/
theorem eps_mem {c : WCirc} (h : c.2.2.1.val ≤ c.2.2.2.val) : 0 ≤ eps c ∧ eps c ≤ 1 := by
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)⟩

/-- (helper) A configuration within a factor of the least covers every route if any does, once `K |R| ε < 1`. -/
theorem covered_of_factor {K : ℝ} (hK : 0 ≤ K) {c : WCirc} (hc : c.2.2.1.val ≤ c.2.2.2.val) (hs : K * (c.1.2.length * eps c) < 1)
    {S : Finset Datum} (hS : WithinFactor K c S) : (∃ S', Within c S' ∧ Covered (plain c) S') ↔ Covered (plain c) S := by
  refine ⟨?_, fun h => ⟨S, hS.1, h⟩⟩
  rintro ⟨S', h1, h2⟩
  by_contra hne
  obtain ⟨he0, he1⟩ := eps_mem hc
  have h3 := one_le_bound he0 he1 hne
  have h4 := hS.2 S' h1
  have h5 : K * bound (eps c) (plain c) S' ≤ K * (c.1.2.length * eps c) := mul_le_mul_of_nonneg_left (bound_le he0 he1 h2) hK
  linarith

/-- **Proposition 10.32(b): to come within a fixed factor is NP-hard.** Let `K ≥ 1` be any factor. If vertex cover is NP-hard, then so
is finding a configuration within the budget whose bound is within the factor `K` of the least there, on circumstances with one
term to a safeguard, its own, two terms to a route, every cost `1`, a budget of at most the number of safeguards, and `ε = 1 / q`
above `0`, for a whole number `q` of at most `⌈K⌉` times the number of routes and one. -/
theorem ratio_searchHard (cover_hard : NPHard InPolyTime (lang HasCover)) {K : ℝ} (hK : 1 ≤ K) :
    SearchHard (lang fun c : WCirc => (OneTwo (plain c) ∧ Small c) ∧ c.2.2.1.val = 1 ∧ 1 ≤ c.2.2.2.val ∧
        c.2.2.2.val ≤ ⌈K⌉₊ * c.1.2.length + 1)
      fun x y => WithinFactor K (read x) (read y : List Datum).toFinset := by
  refine searchHard_of cover_hard (γ := List Datum) (R := fun c S => WithinFactor K c S.toFinset)
    (fn_liftCover (Fn.const 1) (((Fn.const ⌈K⌉₊).mul fn_ofCover.fst.snd.length).add (Fn.const 1)))
    (k := fun q => covered (ofCover q.1) q.2) (fn_covered (fn_ofCover.comp Fn.id.fst) Fn.id.snd) fun p => ?_
  set c := lift (ofCover p) 1 (⌈K⌉₊ * (ofCover p).1.2.length + 1) with hcd
  have hp : c.2.2.1.val = 1 := rfl
  have hq : c.2.2.2.val = ⌈K⌉₊ * (ofCover p).1.2.length + 1 := rfl
  have hr : c.1.2 = (ofCover p).1.2 := rfl
  have h1 : c.2.2.1.val ≤ c.2.2.2.val := by rw [hp, hq]; omega
  refine ⟨⟨⟨oneTwo_lift _ _ (ofCover_oneTwo p), small_lift _ _ _⟩, hp, by rw [hq]; omega, by rw [hq, hr]⟩, ?_, fun S hS => ?_⟩
  · obtain ⟨S, h2, -⟩ := exists_advice c
    refine ⟨S.toList, ?_⟩
    rw [Finset.toList_toFinset]
    refine ⟨h2.1, fun S' h => (h2.2 S' h).trans ?_⟩
    exact le_mul_of_one_le_left (bound_nonneg (eps_mem h1).1 (eps_mem h1).2 _ _) hK
  · have h2 : K * (c.1.2.length * eps c) < 1 := by
      have hq0 : (0 : ℝ) < c.2.2.2.val := by rw [hq]; exact_mod_cast Nat.succ_pos _
      rw [eps, hp, Nat.cast_one, mul_one_div, mul_div_assoc', div_lt_one hq0, hq, hr]
      push_cast
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Nat.cast_nonneg (α := ℝ) (ofCover p).1.2.length)
      linarith
    rw [hasCover_iff_lift p 1 (⌈K⌉₊ * (ofCover p).1.2.length + 1), covered_of_factor (zero_le_one.trans hK) h1 h2 hS, covered_iff,
      ← bound_zero_iff, ← bound_zero_iff, bound_congr 0 (plain_lift _ _ _)]

/-- **Proposition 10.32(b): unless P = NP, no polynomial-time algorithm comes within a fixed factor.** `F` is any map on inputs as they
are written; it need not answer alike for two ways of writing one circumstance. -/
theorem no_ratio_algorithm (cover_hard : NPHard InPolyTime (lang HasCover)) (hne : ¬ PEqNP InPolyTime) {K : ℝ} (hK : 1 ≤ K) :
    ¬ ∃ F, InPolyTime F ∧ ∀ x, (read x : WCirc).2.2.1.val ≤ (read x : WCirc).2.2.2.val →
      WithinFactor K (read x) (read (F x) : List Datum).toFinset := by
  rintro ⟨F, hF, h⟩
  exact hne ((ratio_searchHard cover_hard hK).pEqNP hF fun x hx => h x (by
    have h1 : (read x : WCirc).2.2.1.val = 1 := hx.2.1
    rw [h1]; exact hx.2.2.1))

/-- **Proposition 10.32(b) at `ε = 0`: to come within any finite factor is NP-hard.** The factor may be any real number, and another
for each circumstance and each configuration. -/
theorem finite_searchHard (cover_hard : NPHard InPolyTime (lang HasCover)) :
    SearchHard (lang fun c : WCirc => (OneTwo (plain c) ∧ Small c) ∧ c.2.2.1.val = 0)
      fun x y => ∃ K, WithinFactor K (read x) (read y : List Datum).toFinset := by
  refine searchHard_of cover_hard (γ := List Datum) (R := fun c S => ∃ K, WithinFactor K c S.toFinset)
    (fn_liftCover (Fn.const 0) (Fn.const 1)) (k := fun q => covered (ofCover q.1) q.2) (fn_covered (fn_ofCover.comp Fn.id.fst) Fn.id.snd) fun p => ?_
  set c := lift (ofCover p) 0 1 with hcd
  refine ⟨⟨⟨oneTwo_lift _ _ (ofCover_oneTwo p), small_lift _ _ _⟩, rfl⟩, ?_, ?_⟩
  · obtain ⟨S, h2, -⟩ := exists_advice c
    exact ⟨S.toList, 1, by rw [Finset.toList_toFinset]; exact ⟨h2.1, fun S' h => by rw [one_mul]; exact h2.2 S' h⟩⟩
  · rintro S ⟨K, hS⟩
    have h1 : c.2.2.1.val ≤ c.2.2.2.val := Nat.zero_le _
    have h2 : |K| * (c.1.2.length * eps c) < 1 := by
      have : eps c = 0 := by rw [eps, show c.2.2.1.val = 0 from rfl]; simp
      rw [this]; simp
    have h3 : WithinFactor |K| c S.toFinset := ⟨hS.1, fun S' h => (hS.2 S' h).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (bound_nonneg (eps_mem h1).1 (eps_mem h1).2 _ _))⟩
    rw [hasCover_iff_lift p 0 1, covered_of_factor (abs_nonneg K) h1 h2 h3, covered_iff, ← bound_zero_iff, ← bound_zero_iff,
      bound_congr 0 (plain_lift _ _ _)]

/-- **Proposition 10.32(a): the advice is strongly NP-hard.** To find it is NP-hard with one term to a safeguard, its own, two terms to
a route, every cost `1`, a budget of at most the number of safeguards, and terms set to `0`. -/
theorem advice_searchHard (cover_hard : NPHard InPolyTime (lang HasCover)) :
    SearchHard (lang fun c : WCirc => (OneTwo (plain c) ∧ Small c) ∧ c.2.2.1.val = 0)
      fun x y => IsAdvice (read x) (read y : List Datum).toFinset := by
  intro L hL
  obtain ⟨g, h, hg, hh, h1⟩ := finite_searchHard cover_hard L hL
  refine ⟨g, h, hg, hh, fun x => ⟨(h1 x).1, ?_, fun y hy => (h1 x).2.2 y ⟨1, hy.1.1, fun S' h => by rw [one_mul]; exact hy.1.2 S' h⟩⟩⟩
  obtain ⟨S, hS⟩ := exists_advice (read (g x))
  obtain ⟨y, hy⟩ := Rep.onto S.toList
  exact ⟨y, by beta_reduce; rw [hy, Finset.toList_toFinset]; exact hS⟩

/-- **Unless P = NP, no polynomial-time algorithm gives the advice (Proposition 10.32(a)).** -/
theorem no_advice_algorithm (cover_hard : NPHard InPolyTime (lang HasCover)) (hne : ¬ PEqNP InPolyTime) :
    ¬ ∃ F, InPolyTime F ∧ ∀ x, (read x : WCirc).2.2.1.val ≤ (read x : WCirc).2.2.2.val →
      IsAdvice (read x) (read (F x) : List Datum).toFinset := by
  rintro ⟨F, hF, h⟩
  exact hne ((advice_searchHard cover_hard).pEqNP hF fun x hx => h x (by
    have h1 : (read x : WCirc).2.2.1.val = 0 := hx.2
    rw [h1]; exact Nat.zero_le _))

/-! ## 5. The densest subgraph (Proposition 10.32(c)) -/

/-- **Proposition 10.32(c): to find the safeguards that remove the most is NP-hard**, if clique is, with a route `x_a ⊕ x_b` for each
edge of a graph, and `B` safeguards at cost `1` each. -/
theorem densest_searchHard (clique_hard : NPHard InPolyTime (lang HasClique)) :
    SearchHard (lang fun p : Graph × ℕ => IsGraph p.1) fun x y =>
      ((read y : List Datum).toFinset ⊆ (read x : Graph × ℕ).1.1.toFinset ∧ (read y : List Datum).toFinset.card ≤ (read x : Graph × ℕ).2) ∧
        ∀ S ⊆ (read x : Graph × ℕ).1.1.toFinset, S.card ≤ (read x : Graph × ℕ).2 →
          removed (read x : Graph × ℕ).1 S ≤ removed (read x : Graph × ℕ).1 (read y : List Datum).toFinset := by
  refine searchHard_of (dense_npComplete clique_hard).2 (γ := List Datum)
    (R := fun p S => (S.toFinset ⊆ p.1.1.toFinset ∧ S.toFinset.card ≤ p.2) ∧ ∀ S' ⊆ p.1.1.toFinset, S'.card ≤ p.2 →
      removed p.1 S' ≤ removed p.1 S.toFinset)
    (m := fun p : Graph × ℕ => if isGraph p.1 = true then p else (([], []), 0)) (Fn.ite (fn_isGraph.comp Fn.id.fst) Fn.id (Fn.const _))
    (k := fun q => removesAll q.1 q.2) (fn_removesAll Fn.id.fst Fn.id.snd) fun p => ?_
  have hex : ∀ p : Graph × ℕ, ∃ S : List Datum, (S.toFinset ⊆ p.1.1.toFinset ∧ S.toFinset.card ≤ p.2) ∧
      ∀ S' ⊆ p.1.1.toFinset, S'.card ≤ p.2 → removed p.1 S' ≤ removed p.1 S.toFinset := by
    intro p
    obtain ⟨S, h1, h2⟩ := exists_best p.1.1.toFinset (P := fun S => S ⊆ p.1.1.toFinset ∧ S.card ≤ p.2) (fun _ h => h.1)
      (fun S => -removed p.1 S) ⟨∅, Finset.empty_subset _, Nat.zero_le _⟩
    exact ⟨S.toList, by rw [Finset.toList_toFinset]; exact ⟨h1, fun S' h3 h4 => neg_le_neg_iff.1 (h2 S' ⟨h3, h4⟩)⟩⟩
  refine ⟨?_, hex _, fun S hS => ?_⟩
  · split_ifs with h
    · exact (isGraph_iff _).1 h
    · exact ⟨by simp, by simp⟩
  · rw [removesAll_check]
    by_cases hG : isGraph p.1 = true
    · simp only [hG, ite_true] at hS
      constructor
      · rintro ⟨h0, S', h1, h2, h3⟩; exact ⟨h0, hS.1.1, hS.1.2, h3.trans (hS.2 S' h1 h2)⟩
      · rintro ⟨h0, h1, h2, h3⟩; exact ⟨h0, _, h1, h2, h3⟩
    · exact ⟨fun h => absurd ((isGraph_iff _).2 h.1) hG, fun h => absurd ((isGraph_iff _).2 h.1) hG⟩

/-! ## 6. Set cover (Proposition 10.32(d)) -/

/-- (helper) -/
theorem least_congr {c c' : Circ} (h : c.1 = c'.1) (S : Finset Datum) : Least c S ↔ Least c' S := by
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := c'
  obtain rfl : a = a' := h
  exact Iff.rfl

/-- (definition) **Some configuration of least bound costs at most the budget named**: the question of a least-cost one. -/
def WLeastCost (c : WCirc) : Prop := ∃ S, Least (plain c) S ∧ cost c S ≤ c.2.1.val

/-- **With one term to a route, and every term within reach of some safeguard, a configuration of least bound is a set cover**: the
sets that its safeguards set hold every term that a route reads. -/
theorem least_iff_setCover {c : Circ} (h1 : ∀ r ∈ c.1.2, r.length = 1) (h2 : ∀ r ∈ c.1.2, ∀ t ∈ r, ∃ s ∈ c.1.1, t ∈ s.2) (S : Finset Datum) :
    Least c S ↔ S ⊆ (names c).toFinset ∧ ∀ r ∈ c.1.2, ∀ t ∈ r, ∃ s ∈ c.1.1, s.1 ∈ S ∧ t ∈ s.2 := by
  rw [least_iff]
  refine and_congr_right fun _ => forall₂_congr fun r hr => ?_
  obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 (h1 r hr)
  obtain ⟨s, hs, hst⟩ := h2 _ hr t (List.mem_singleton_self t)
  have h3 : Sets c (names c).toFinset t := ⟨s, hs, List.mem_toFinset.2 (List.mem_map.2 ⟨s, hs, rfl⟩), hst⟩
  simp only [List.mem_singleton, exists_eq_left, forall_eq]
  exact ⟨fun h => h h3, fun h _ => h⟩

/-- (definition) The check that a list of names is a configuration of least bound within the cost named. -/
def wleastCost (c : WCirc) (S : List Datum) : Bool := within c S && leastCost ((plain c).1, S.length) S

/-- (helper) -/
theorem wleastCost_iff (c : WCirc) (S : List Datum) :
    wleastCost c S = true ↔ Least (plain c) S.toFinset ∧ cost c S.toFinset ≤ c.2.1.val := by
  rw [wleastCost, Bool.and_eq_true, within_iff, leastCost_iff, least_congr (c := ((plain c).1, S.length)) (c' := plain c) rfl]
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1.2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1.1, h2⟩, h1, List.toFinset_card_le S⟩

/-- (helper) -/
theorem fn_wleastCost {α : Type} [Rep α] {f : α → WCirc} {S : α → List Datum} (hf : Fn f) (hS : Fn S) :
    Fn fun x => wleastCost (f x) (S x) := by
  exact (fn_within hf hS).and (fn_leastCost ((fn_plain hf).fst.pair hS.length) hS)

/-- (helper) -/
theorem wleastCost_inNP_of {R : WCirc → Prop} {k : WCirc → Bool} (hk : Fn k) (hR : ∀ c, R c ↔ k c = true) :
    InNP InPolyTime (lang fun c => R c ∧ WLeastCost c) := by
  refine inNP_of (cand := fun c => names (plain c)) (ver := fun q : WCirc × List Datum => k q.1 && wleastCost q.1 q.2)
    (fn_names (fn_plain Fn.id)) ((hk.comp Fn.id.fst).and (fn_wleastCost Fn.id.fst Fn.id.snd)) ?_ ?_
  · intro c S h
    rw [Bool.and_eq_true, wleastCost_iff] at h
    exact ⟨(hR c).2 h.1, _, h.2⟩
  · rintro c ⟨h0, S, h1, h2⟩
    refine ⟨_, List.filter_sublist (p := fun v => decide (v ∈ S)), ?_⟩
    rw [Bool.and_eq_true, wleastCost_iff, part_of h1.1]
    exact ⟨(hR c).1 h0, h1, h2⟩

/-- (helper) -/
theorem ofCoverEdges_nodup (p : Graph × ℕ) : (names (ofCoverEdges p)).Nodup := by
  obtain ⟨G, k⟩ := p
  unfold ofCoverEdges
  split_ifs with h
  · have h1 := ((isGraph_iff G).1 h).nodup.1
    simpa [names, Function.comp_def] using h1
  · decide

/-- (helper) -/
theorem hasCover_iff_edges (p : Graph × ℕ) : HasCover p ↔ WLeastCost (lift (ofCoverEdges p) 0 1) := by
  rw [(ofCoverEdges_iff p).2]
  refine exists_congr fun S => ?_
  rw [least_congr (plain_lift _ 0 1)]
  refine and_congr_right fun h1 => ?_
  have h2 := within_lift (ofCoverEdges_nodup p) 0 1 S
  rw [Within, Feasible, names_lift, and_iff_right h1.1, and_iff_right h1.1] at h2
  exact h2.symm

/-- (helper) -/
theorem oneByTwo_lift (p : Graph × ℕ) : OneByTwo (plain (lift (ofCoverEdges p) 0 1)) := by
  unfold OneByTwo; rw [plain_lift]; exact (ofCoverEdges_iff p).1

/-- **Proposition 10.32(d), numbers in binary.** If vertex cover is NP-hard, then deciding whether some configuration of least bound costs at
most a number named is NP-complete, at any costs. -/
theorem wleastCost_npComplete (cover_hard : NPHard InPolyTime (lang HasCover)) : NPComplete InPolyTime (lang WLeastCost) := by
  constructor
  · have h := wleastCost_inNP_of (R := fun _ => True) (Fn.const true) (fun _ => by simp)
    simpa only [true_and] using h
  · exact cover_hard.of_reduces (reduces_of (fn_lift fn_ofCoverEdges (Fn.const 0) (Fn.const 1)) hasCover_iff_edges)

/-- (definition) The check of `OneByTwo`. -/
def oneByTwo (c : Circ) : Bool := (c.1.2.all fun r => decide (r.length = 1)) && c.1.2.all fun r => r.all fun t =>
  decide (((c.1.1.filter fun s => decide (t ∈ s.2)).map fun s => s.1).toFinset.card = 2)

/-- **Proposition 10.32(d): strong NP-completeness.** The same with one term to a route, each such term set by exactly two safeguards,
every cost `1`, and a number named of at most the number of safeguards. -/
theorem wleastCost_strong (cover_hard : NPHard InPolyTime (lang HasCover)) :
    NPComplete InPolyTime (lang fun c => (OneByTwo (plain c) ∧ Small c) ∧ WLeastCost c) := by
  constructor
  · refine wleastCost_inNP_of (k := fun c => oneByTwo (plain c) && small c) ((fn_oneByTwo.comp (fn_plain Fn.id)).and fn_small) fun c => ?_
    rw [Bool.and_eq_true, ← small_iff]
    simp only [OneByTwo, oneByTwo, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff]
  · refine cover_hard.of_reduces (reduces_of (fn_lift fn_ofCoverEdges (Fn.const 0) (Fn.const 1)) fun p => ?_)
    rw [and_iff_right ⟨oneByTwo_lift p, small_lift _ 0 1⟩]; exact hasCover_iff_edges p

/-- **Proposition 10.32(d): to find a least-cost configuration of least bound is NP-hard**, on the same circumstances. -/
theorem leastCost_searchHard (cover_hard : NPHard InPolyTime (lang HasCover)) :
    SearchHard (lang fun c : WCirc => OneByTwo (plain c) ∧ Small c) fun x y => Least (plain (read x)) (read y : List Datum).toFinset ∧
      ∀ S, Least (plain (read x)) S → cost (read x) (read y : List Datum).toFinset ≤ cost (read x) S := by
  refine searchHard_of cover_hard (γ := List Datum) (R := fun c S => Least (plain c) S.toFinset ∧ ∀ S', Least (plain c) S' → cost c S.toFinset ≤ cost c S')
    (fn_lift fn_ofCoverEdges (Fn.const 0) (Fn.const 1)) (k := fun q => wleastCost (lift (ofCoverEdges q.1) 0 1) q.2)
    (fn_wleastCost (fn_lift (fn_ofCoverEdges.comp Fn.id.fst) (Fn.const 0) (Fn.const 1)) Fn.id.snd) fun p => ?_
  set c := lift (ofCoverEdges p) 0 1 with hcd
  refine ⟨⟨oneByTwo_lift p, small_lift _ 0 1⟩, ?_, fun S hS => ?_⟩
  · obtain ⟨S, h1, h2⟩ := exists_best (names (plain c)).toFinset (P := fun S => S ⊆ (names (plain c)).toFinset) (fun _ h => h)
      (bound 0 (plain c)) ⟨∅, Finset.empty_subset _⟩
    obtain ⟨T, h3, h4⟩ := exists_best (names (plain c)).toFinset (P := Least (plain c)) (fun _ h => h.1) (cost c) ⟨S, h1, h2⟩
    exact ⟨T.toList, by rw [Finset.toList_toFinset]; exact ⟨h3, h4⟩⟩
  · rw [hasCover_iff_edges p, wleastCost_iff]
    constructor
    · rintro ⟨S', h1, h2⟩; exact ⟨hS.1, (hS.2 S' h1).trans h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨_, h1, h2⟩

end Veil.AdviceNPSearch
