/-
veil: what the hardness of the advice costs, part 6: sets of levels, each moving one term, with the best certificate on
each term, searched in polynomial time for a fixed number of moved terms (Proposition 10.33(d)). PROOFS, 24 December
2026.
The statements are those of statements/AdviceCostTerms_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.StepCounts
import Veil.PolyTime
import Veil.AdviceCostTools
import Veil.AdviceCostBinary
import Veil.AdviceCostTables
import Veil.AdviceCostSearch

/-!
# Veil.AdviceCostTerms: the search of Proposition 10.33(d), on sets of levels

The case of the text. Each level moves one term; a configuration is any set of the levels on offer, several on one term
if one likes; and a term takes the least of its value with none and of the values of the levels installed on it
(`moved`). `one_term_search`: for each `m` there is a map in polynomial time that returns, for at most `m` moved terms,
a set of least bound among all the sets within the budget and the thresholds, with at most one level on each term, or
that there is none. `one_term_choices`: with `𝓛` the levels, it tries at most `(|𝓛| + 1) ^ m` choices.

The step from sets to one level for each term is that of `Veil.AdviceRest.one_per_term`, proved again here for written
values: the best of the levels installed on a term gives the term the same value at no more cost.
-/

open Veil.PolyTime Veil.PolyTime.Datum Veil.StepCounts Finset

namespace Veil.AdviceCost

/-! ## 1. Levels on offer, and sets of them -/

/-- (definition) What is on offer: the terms, each with its value when nothing is installed on it; and the levels, each
with the term that it moves, its cost, and the certified value that it gives. -/
abbrev Offer : Type := List (Datum × Val) × List (Datum × Level)

/-- (definition) The level at a place on the list. -/
def level (S : Offer) (j : ℕ) : Datum × Level := S.2.getD j (Datum.leaf, (⟨0⟩, (⟨0⟩, ⟨1⟩)))

/-- (definition) The value of a term with nothing installed on it; `0` for a term not on the list. -/
def base (S : Offer) (i : Datum) : Val := ((S.1.filter fun t => decide (t.1 = i)).map fun t => t.2).headD (⟨0⟩, ⟨1⟩)

/-- (definition) **The value of a term when the set `σ` of levels is installed**: the best of the certificates on it, and
of its value with none. -/
def moved (S : Offer) (σ : Finset ℕ) (i : Datum) : ℚ :=
  (σ.filter fun j => (level S j).1 = i).fold min (rat (base S i)) fun j => rat (level S j).2.2

/-- (definition) What a set of levels costs. -/
def spent (S : Offer) (σ : Finset ℕ) : ℕ := ∑ j ∈ σ, (level S j).2.1.n

/-- (definition) The bound of a set of levels. -/
def setBound (S : Offer) (T : Form) (σ : Finset ℕ) : ℚ := T.route.eval (fun i _ => moved S σ i) fun _ => 0

/-- (definition) The places of the levels that move a term. -/
def places (S : Offer) (i : Datum) : List ℕ := (List.range S.2.length).filter fun j => decide ((level S j).1 = i)

/-- (definition) A level as it acts on a term whose value with nothing installed is `b`. -/
def effect (b : Val) (v : Level) : Level := (v.1, if leV v.2 b = true then v.2 else b)

/-- (definition) The circumstance in which each term has one safeguard of its own: off, or one of the levels that move
the term. -/
def asCirc (S : Offer) (U : List (ℕ × Datum)) : Circ :=
  (S.1.map fun t => (t.1, (⟨0⟩, t.2) :: (places S t.1).map fun j => effect t.2 (level S j).2), U)

/-- (definition) The set of levels that a choice for each term installs. -/
def installed (S : Offer) (l : Config) : List ℕ :=
  l.flatMap fun p => if decide (p.2 = 0) = true then [] else [(places S p.1).getD (p.2 - 1) 0]

section PTs
variable {γ : Type} [PolyTime.Rep γ] {S : γ → Offer} {i : γ → Datum} {j : γ → ℕ}

/-- (helper) -/
@[fun_prop] theorem pt_level (hS : PT S) (hj : PT j) : PT fun x => level (S x) (j x) := by unfold level; fun_prop
/-- (helper) -/
@[fun_prop] theorem pt_places (hS : PT S) (hi : PT i) : PT fun x => places (S x) (i x) := by unfold places; fun_prop
/-- (helper) -/
@[fun_prop] theorem pt_asCirc {U : γ → List (ℕ × Datum)} (hS : PT S) (hU : PT U) : PT fun x => asCirc (S x) (U x) := by
  unfold asCirc effect; fun_prop
/-- (helper) -/
@[fun_prop] theorem pt_installed {l : γ → Config} (hS : PT S) (hl : PT l) : PT fun x => installed (S x) (l x) := by
  unfold installed; fun_prop

end PTs

/-- (definition) The premises on what is on offer: each term listed once, and no denominator `0`. -/
def Sound (S : Offer) : Prop :=
  (S.1.map Prod.fst).Nodup ∧ (∀ t ∈ S.1, 0 < t.2.2.n) ∧ ∀ v ∈ S.2, 0 < v.2.2.2.n

/-- (helper) -/
theorem mem_places {S : Offer} {i : Datum} {j : ℕ} : j ∈ places S i ↔ j < S.2.length ∧ (level S j).1 = i := by
  rw [places, List.mem_filter, List.mem_range, decide_eq_true_iff]

/-- (helper) -/
theorem level_den {S : Offer} (h : Sound S) (j : ℕ) : 0 < (level S j).2.2.2.n := by
  unfold level
  rcases Nat.lt_or_ge j S.2.length with h1 | h1
  · rw [List.getD_eq_getElem _ _ h1]; exact h.2.2 _ (List.getElem_mem h1)
  · rw [List.getD_eq_default _ _ h1]; exact one_pos

/-- (helper) -/
theorem base_eq {S : Offer} (h : Sound S) {t : Datum × Val} (ht : t ∈ S.1) : base S t.1 = t.2 := by
  have h1 : t ∈ S.1.filter fun u => decide (u.1 = t.1) := List.mem_filter.2 ⟨ht, by simp⟩
  unfold base
  cases h2 : S.1.filter fun u => decide (u.1 = t.1) with
  | nil => rw [h2] at h1; simp at h1
  | cons u l =>
    have h3 : u ∈ S.1.filter fun u => decide (u.1 = t.1) := by rw [h2]; exact List.mem_cons_self
    rw [List.mem_filter, decide_eq_true_iff] at h3
    rw [List.inj_on_of_nodup_map h.1 h3.1 ht h3.2]; rfl

/-- (helper) -/
theorem base_none {S : Offer} {i : Datum} (h : i ∉ S.1.map Prod.fst) : base S i = (⟨0⟩, ⟨1⟩) := by
  have : (S.1.filter fun u => decide (u.1 = i)) = [] := List.filter_eq_nil_iff.2 fun t ht h2 =>
    h (List.mem_map.2 ⟨t, ht, by simpa using h2⟩)
  rw [base, this]; rfl

/-- (helper) -/
theorem effect_val {b : Val} {v : Level} (hb : 0 < b.2.n) (hv : 0 < v.2.2.n) :
    rat (effect b v).2 = min (rat v.2) (rat b) ∧ 0 < (effect b v).2.2.n := by
  have := leV_iff hv hb
  by_cases h : rat v.2 ≤ rat b
  · simp [effect, this.2 h, min_eq_left h, hv]
  · simp [effect, mt this.1 h, min_eq_right (not_le.1 h).le, hb]

/-- (helper) -/
theorem asCirc_listed {S : Offer} (h : Sound S) (U : List (ℕ × Datum)) : Listed (asCirc S U) := by
  constructor
  · have : (asCirc S U).1.map Prod.fst = S.1.map Prod.fst := by simp [asCirc, Function.comp_def]
    rw [this]; exact h.1
  · intro s hs
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
    simp

/-- (helper) -/
theorem asCirc_proper {S : Offer} (h : Sound S) (U : List (ℕ × Datum)) : Proper (asCirc S U) := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  refine ⟨rfl, fun v hv => ?_⟩
  rcases List.mem_cons.1 hv with rfl | hv
  · exact h.2.1 t ht
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
    exact (effect_val (h.2.1 t ht) (level_den h j)).2

/-- (helper) -/
theorem asCirc_lvls {S : Offer} (h : Sound S) (U : List (ℕ × Datum)) {i : Datum} (hi : i ∈ S.1.map Prod.fst) :
    lvls (asCirc S U) i = (⟨0⟩, base S i) :: (places S i).map fun j => effect (base S i) (level S j).2 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
  rw [base_eq h ht]
  exact (asCirc_listed h U).lvls (s := (t.1, _)) (List.mem_map.2 ⟨t, ht, rfl⟩)

/-- (helper) -/
theorem asCirc_none {S : Offer} (U : List (ℕ × Datum)) {i : Datum} (hi : i ∉ S.1.map Prod.fst) :
    lvls (asCirc S U) i = [] := by
  rcases lvls_mem (asCirc S U) i with h | ⟨s, hs, h, -⟩
  · exact h
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact absurd (List.mem_map.2 ⟨t, ht, h⟩) hi

/-! ## 2. A choice for each term is a set of levels -/

/-- (definition) The levels that the choice `k` for the term `i` installs: none, or one. -/
def place (S : Offer) (i : Datum) (k : ℕ) : Finset ℕ := if k = 0 then ∅ else {(places S i).getD (k - 1) 0}

/-- (helper) What a choice for one term does: its levels move that term, and have its cost and its value. -/
theorem place_spec {S : Offer} (h : Sound S) (U : List (ℕ × Datum)) {i : Datum} (hi : i ∈ S.1.map Prod.fst) {k : ℕ}
    (hk : k ≤ top (asCirc S U) i) : (∀ j ∈ place S i k, j < S.2.length ∧ (level S j).1 = i) ∧
      ∑ j ∈ place S i k, (level S j).2.1.n = cost (asCirc S U) i k ∧
      (place S i k).fold min (rat (base S i)) (fun j => rat (level S j).2.2) = value (asCirc S U) i k := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
  have hb : 0 < (base S t.1).2.n := by rw [base_eq h ht]; exact h.2.1 t ht
  have h1 := asCirc_lvls h U hi
  rw [top, h1, List.length_cons, List.length_map, Nat.add_sub_cancel] at hk
  cases k with
  | zero => simp [place, cost, value, lvl, h1]
  | succ k =>
    have hk' : k < (places S t.1).length := hk
    have h2 : (places S t.1).getD k 0 ∈ places S t.1 := by
      rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
    have h3 : lvl (asCirc S U) t.1 (k + 1) = effect (base S t.1) (level S ((places S t.1).getD k 0)).2 := by
      rw [lvl, h1, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk']; rfl
    have h4 : place S t.1 (k + 1) = {(places S t.1).getD k 0} := by simp [place]
    rw [h4]
    refine ⟨fun j hj => by rw [mem_singleton.1 hj]; exact mem_places.1 h2, ?_, ?_⟩
    · rw [sum_singleton, cost, h3]; rfl
    · rw [fold_singleton, value, h3, (effect_val hb (level_den h _)).1]

/-- (helper) A choice for each term, as a set of levels. -/
theorem set_of_choice {S : Offer} (h : Sound S) (U : List (ℕ × Datum)) {σ : Datum → ℕ}
    (hσ : ∀ i, σ i ≤ top (asCirc S U) i) :
    let P := (S.1.map Prod.fst).toFinset.biUnion fun i => place S i (σ i)
    (∀ j ∈ P, j < S.2.length) ∧ spent S P = menuPrice (asCirc S U) σ ∧
      (∀ i, moved S P i = value (asCirc S U) i (σ i)) ∧ ∀ j ∈ P, ∀ k ∈ P, (level S j).1 = (level S k).1 → j = k := by
  intro P
  have h1 : ∀ i ∈ (S.1.map Prod.fst).toFinset, _ := fun i hi => place_spec h U (List.mem_toFinset.1 hi) (hσ i)
  have hdis : ∀ i ∈ (S.1.map Prod.fst).toFinset, ∀ k ∈ (S.1.map Prod.fst).toFinset, i ≠ k →
      Disjoint (place S i (σ i)) (place S k (σ k)) := by
    intro i hi k hk hne
    rw [disjoint_left]
    intro j hj hj'
    exact hne (((h1 i hi).1 j hj).2.symm.trans ((h1 k hk).1 j hj').2)
  refine ⟨fun j hj => ?_, ?_, fun i => ?_, fun j hj k hk hjk => ?_⟩
  · obtain ⟨i, hi, hj⟩ := mem_biUnion.1 hj; exact ((h1 i hi).1 j hj).1
  · rw [spent, sum_biUnion hdis, sum_congr rfl fun i hi => (h1 i hi).2.1, List.sum_toFinset _ h.1, menuPrice, asCirc,
      List.map_map, List.map_map]; rfl
  · by_cases hi : i ∈ S.1.map Prod.fst
    · have h2 : (P.filter fun j => (level S j).1 = i) = place S i (σ i) := by
        ext j
        rw [mem_filter, mem_biUnion]
        constructor
        · rintro ⟨⟨k, hk, hj⟩, h3⟩
          have := ((h1 k hk).1 j hj).2
          rw [← h3, this]; exact hj
        · intro hj
          exact ⟨⟨i, List.mem_toFinset.2 hi, hj⟩, ((h1 i (List.mem_toFinset.2 hi)).1 j hj).2⟩
      rw [moved, h2]; exact (h1 i (List.mem_toFinset.2 hi)).2.2
    · have h2 : (P.filter fun j => (level S j).1 = i) = ∅ := by
        rw [filter_eq_empty_iff]
        intro j hj h3
        obtain ⟨k, hk, hj⟩ := mem_biUnion.1 hj
        rw [((h1 k hk).1 j hj).2] at h3
        exact hi (h3 ▸ List.mem_toFinset.1 hk)
      rw [moved, h2, fold_empty, base_none hi]
      simp [value, lvl, asCirc_none U hi]
  · obtain ⟨a, ha, hj⟩ := mem_biUnion.1 hj
    obtain ⟨b, hb, hk⟩ := mem_biUnion.1 hk
    rw [((h1 a ha).1 j hj).2, ((h1 b hb).1 k hk).2] at hjk
    subst hjk
    unfold place at hj hk
    split_ifs at hj hk with h0
    · simp at hj
    · rw [mem_singleton.1 hj, mem_singleton.1 hk]

/-- (helper) **A set of levels is no better than one level or none for each term**: the best on each term gives the term
the same value, at no more cost. -/
theorem choice_of_set {S : Offer} (h : Sound S) (U : List (ℕ × Datum)) {P : Finset ℕ} (hP : ∀ j ∈ P, j < S.2.length) :
    ∃ σ : Datum → ℕ, (∀ i, σ i ≤ top (asCirc S U) i) ∧ menuPrice (asCirc S U) σ ≤ spent S P ∧
      ∀ i, value (asCirc S U) i (σ i) = moved S P i := by
  classical
  have key : ∀ i, ∃ k ≤ top (asCirc S U) i, cost (asCirc S U) i k ≤ ∑ j ∈ P.filter fun j => (level S j).1 = i, (level S j).2.1.n ∧
      value (asCirc S U) i k = moved S P i := by
    intro i
    by_cases hi : i ∈ S.1.map Prod.fst
    · by_cases hbest : ∃ j ∈ P.filter (fun j => (level S j).1 = i), rat (level S j).2.2 ≤ rat (base S i)
      · obtain ⟨j₀, hj₀, hle₀⟩ := hbest
        obtain ⟨j, hj, hmin⟩ := exists_min_image _ (fun j => rat (level S j).2.2) ⟨j₀, hj₀⟩
        obtain ⟨hjP, hji⟩ := mem_filter.1 hj
        have hjm : j ∈ places S i := mem_places.2 ⟨hP j hjP, hji⟩
        obtain ⟨k, hk, hkj⟩ := List.mem_iff_getElem.1 hjm
        have h1 : k + 1 ≤ top (asCirc S U) i := by
          rw [top, asCirc_lvls h U hi, List.length_cons, List.length_map]; omega
        obtain ⟨-, h2, h3⟩ := place_spec h U hi h1
        have h4 : place S i (k + 1) = {j} := by simp [place, List.getElem?_eq_getElem hk, hkj]
        rw [h4, sum_singleton] at h2
        rw [h4, fold_singleton] at h3
        refine ⟨k + 1, h1, ?_, ?_⟩
        · rw [← h2]; exact single_le_sum (f := fun j => (level S j).2.1.n) (fun _ _ => Nat.zero_le _) hj
        · rw [← h3, moved]
          have h5 := (hmin j₀ hj₀).trans hle₀
          rw [min_eq_left h5]
          exact le_antisymm ((le_fold_min _).2 ⟨h5, hmin⟩) ((fold_min_le _).2 (Or.inr ⟨j, hj, le_rfl⟩))
      · push Not at hbest
        obtain ⟨-, h2, h3⟩ := place_spec h U hi (Nat.zero_le _)
        refine ⟨0, Nat.zero_le _, by rw [← h2]; simp [place], ?_⟩
        rw [← h3, moved]
        simp only [place, ite_true, fold_empty]
        exact le_antisymm ((le_fold_min _).2 ⟨le_rfl, fun j hj => (hbest j hj).le⟩) ((fold_min_le _).2 (Or.inl le_rfl))
    · refine ⟨0, Nat.zero_le _, by rw [(asCirc_proper h U).cost_zero]; exact Nat.zero_le _, ?_⟩
      have h1 : value (asCirc S U) i 0 = 0 := by simp [value, lvl, asCirc_none U hi, rat]
      have h2 : rat (base S i) = 0 := by rw [base_none hi]; simp [rat]
      rw [h1, moved, h2]
      exact le_antisymm ((le_fold_min _).2 ⟨le_rfl, fun j _ => rat_nonneg _⟩) ((fold_min_le _).2 (Or.inl le_rfl))
  choose σ h1 h2 h3 using key
  refine ⟨σ, h1, ?_, h3⟩
  have h4 : menuPrice (asCirc S U) σ = ∑ i ∈ (S.1.map Prod.fst).toFinset, cost (asCirc S U) i (σ i) := by
    rw [List.sum_toFinset _ h.1, menuPrice]
    have : (asCirc S U).1.map (fun s => cost (asCirc S U) s.1 (σ s.1)) =
        ((asCirc S U).1.map Prod.fst).map fun i => cost (asCirc S U) i (σ i) := by rw [List.map_map]; rfl
    rw [this]; congr 2; simp [asCirc, Function.comp_def]
  rw [h4]
  refine (sum_le_sum fun i _ => h2 i).trans ?_
  rw [spent]
  have h5 : ∀ (I : Finset Datum), ∑ i ∈ I, ∑ j ∈ P.filter (fun j => (level S j).1 = i), (level S j).2.1.n =
      ∑ j ∈ P.filter fun j => (level S j).1 ∈ I, (level S j).2.1.n := by
    intro I
    rw [← sum_biUnion fun i _ k _ hne => disjoint_left.2 fun j hj hk =>
      hne ((mem_filter.1 hj).2.symm.trans (mem_filter.1 hk).2)]
    congr 1
    ext j; simp only [mem_biUnion, mem_filter]
    exact ⟨fun ⟨_, hi, hj, h⟩ => ⟨hj, h ▸ hi⟩, fun ⟨hj, h⟩ => ⟨_, h, hj, rfl⟩⟩
  rw [h5]
  exact sum_le_sum_of_subset (filter_subset _ _)

/-- (helper) A bound reads the values of terms only. -/
theorem eval_of_values {S : Offer} {U : List (ℕ × Datum)} {σ : Datum → ℕ} {P : Finset ℕ}
    (h : ∀ i, value (asCirc S U) i (σ i) = moved S P i) (T : Form) : T.eval (asCirc S U) σ = setBound S T P := by
  have key : ∀ V : Route Datum ℚ, V.eval (value (asCirc S U)) σ = V.eval (fun i _ => moved S P i) fun _ => 0 := by
    intro V
    induction V with
    | leaf i => exact h i
    | node op l r hl hr => simp only [Route.eval, hl, hr]
  exact key _

/-! ## 3. The search -/

/-- (definition) What the search is given: what is on offer, the bound written out, the thresholds, each a bound written
out and its limit, the budget, and the room for digits in unary. -/
abbrev OfferQuest : Type := ((Offer × List (ℕ × Datum)) × List (List (ℕ × Datum) × Val)) × (Val × ℕ)

/-- (definition) The same with one safeguard for each term. -/
def asQuest (x : OfferQuest) : Quest := ((asCirc x.1.1.1 x.1.1.2, x.1.2), x.2)

/-- (definition) **A set of levels on offer within the budget and within each threshold.** -/
def SetFeasible (x : OfferQuest) (Us : List Form) (P : Finset ℕ) : Prop :=
  (∀ j ∈ P, j < x.1.1.1.2.length) ∧ (spent x.1.1.1 P : ℚ) ≤ rat x.2.1 ∧
    ∀ p ∈ List.zip Us (x.1.2.map fun h => h.2), setBound x.1.1.1 p.1 P ≤ rat p.2

/-- (definition) The premises: the bound is the tree `T` and the thresholds are the trees `Us`, written out; each term is
listed once and no denominator is `0`; and, with one safeguard for each term, chances where a `⊕` or a power needs them
and room for digits. -/
structure OfferAsks (x : OfferQuest) (T : Form) (Us : List Form) : Prop where
  /-- the bound is written out -/
  post : x.1.1.2 = T.post
  /-- the thresholds are written out -/
  posts : x.1.2.map (fun h => h.1) = Us.map Form.post
  /-- each term is listed once, and no denominator is `0` -/
  sound : Sound x.1.1.1
  /-- the budget has a denominator -/
  budget : 0 < x.2.1.2.n
  /-- so has each limit -/
  limits : ∀ h ∈ x.1.2, 0 < h.2.2.n
  /-- chances where a `⊕` or a power needs them, and room for digits -/
  fine : ∀ U ∈ T :: Us, U.Chances (asCirc x.1.1.1 x.1.1.2) ∧ U.need (asCirc x.1.1.1 x.1.1.2) ≤ x.2.2

/-- (helper) The levels that a choice installs, as a list and as a set. -/
theorem installed_eq {S : Offer} (h : Sound S) (U : List (ℕ × Datum)) {m : ℕ} (hm : S.1.length ≤ m) {l : Config}
    (hl : l ∈ choices m (asCirc S U).1) :
    (installed S l).toFinset = (S.1.map Prod.fst).toFinset.biUnion fun i => place S i (choice l i) := by
  have hm' : (asCirc S U).1.length ≤ m := by simpa [asCirc] using hm
  have h1 := (mem_choices hm').1 hl
  have h2 : l.map Prod.fst = S.1.map Prod.fst := by
    have h3 : l.map Prod.fst = (asCirc S U).1.map Prod.fst := by
      clear hl
      generalize (asCirc S U).1 = M at h1
      induction h1 with
      | nil => rfl
      | cons h _ ih => rw [List.map_cons, List.map_cons, h.1, ih]
    rw [h3]; simp [asCirc, Function.comp_def]
  have hnd : (l.map Prod.fst).Nodup := h2 ▸ h.1
  have h4 : ∀ p ∈ l, choice l p.1 = p.2 := by
    intro p hp
    have h5 : p ∈ l.filter fun q => decide (q.1 = p.1) := List.mem_filter.2 ⟨hp, by simp⟩
    unfold choice
    cases h6 : l.filter fun q => decide (q.1 = p.1) with
    | nil => rw [h6] at h5; simp at h5
    | cons q k =>
      have h7 : q ∈ l.filter fun q => decide (q.1 = p.1) := by rw [h6]; exact List.mem_cons_self
      rw [List.mem_filter, decide_eq_true_iff] at h7
      rw [List.inj_on_of_nodup_map hnd h7.1 hp h7.2]; rfl
  ext j
  rw [List.mem_toFinset, installed, List.mem_flatMap, mem_biUnion, ← h2]
  have h5 : ∀ p : Datum × ℕ, (j ∈ if decide (p.2 = 0) = true then [] else [(places S p.1).getD (p.2 - 1) 0]) ↔
      j ∈ place S p.1 p.2 := fun p => by
    unfold place; by_cases h0 : p.2 = 0 <;> simp [h0]
  constructor
  · rintro ⟨p, hp, hj⟩
    exact ⟨p.1, List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, rfl⟩), by rw [h4 p hp]; exact (h5 p).1 hj⟩
  · rintro ⟨i, hi, hj⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
    exact ⟨p, hp, (h5 p).2 (by rw [h4 p hp] at hj; exact hj)⟩

/-- **How many choices are tried**: at most `(|𝓛| + 1) ^ m`, for `𝓛` the levels on offer and `m` moved terms. -/
theorem one_term_choices (S : Offer) (U : List (ℕ × Datum)) (m : ℕ) :
    (choices m (asCirc S U).1).length ≤ (S.2.length + 1) ^ m := by
  refine choices_length _ (Nat.succ_pos _) m _ fun s hs => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
  rw [List.length_cons, List.length_map]
  exact Nat.succ_le_succ ((List.length_filter_le _ _).trans (List.length_range).le)

/-- **Proposition 10.33(d), the search over one level or none for each moved term.** For each `m` there is a map in
polynomial time such that, for at most `m` moved terms, where each level moves one term and the certificates on a term
combine by the best of them: it returns nothing exactly when no set of levels is within the budget and the thresholds;
and otherwise such a set, with at most one level on each term, whose bound is at most that of every such set. -/
theorem one_term_search (m : ℕ) : ∃ A : OfferQuest → List (List ℕ), PT A ∧ ∀ x T Us, OfferAsks x T Us →
    x.1.1.1.1.length ≤ m → (A x = [] ↔ ¬ ∃ P, SetFeasible x Us P) ∧ ∀ l ∈ A x, SetFeasible x Us l.toFinset ∧
      (∀ j ∈ l, ∀ k ∈ l, (level x.1.1.1 j).1 = (level x.1.1.1 k).1 → j = k) ∧
        ∀ P, SetFeasible x Us P → setBound x.1.1.1 T l.toFinset ≤ setBound x.1.1.1 T P := by
  have hq : PT asQuest := by unfold asQuest; fun_prop
  have hs := (pt_search m).comp hq
  refine ⟨fun x => (search m (asQuest x)).map fun l => installed x.1.1.1 l, by fun_prop, fun x T Us h hm => ?_⟩
  set S := x.1.1.1 with hS
  have hasks : Asks (asQuest x) T Us := ⟨h.post, h.posts, asCirc_proper h.sound _, asCirc_listed h.sound _, h.budget,
    h.limits, h.fine⟩
  have hm' : (asQuest x).1.1.1.length ≤ m := by simpa [asQuest, asCirc] using hm
  obtain ⟨h1, h2⟩ := search_right hasks hm'
  -- from a set to a choice, and back
  have hto : ∀ P, SetFeasible x Us P → ∃ σ, Feasible (asQuest x) Us σ ∧ T.eval (asQuest x).1.1 σ = setBound S T P := by
    intro P hP
    obtain ⟨σ, a1, a2, a3⟩ := choice_of_set h.sound x.1.1.2 hP.1
    have a2' : (menuPrice (asCirc S x.1.1.2) σ : ℚ) ≤ spent S P := by exact_mod_cast a2
    exact ⟨σ, ⟨a1, a2'.trans hP.2.1, fun p hp => (eval_of_values a3 p.1).le.trans (hP.2.2 p hp)⟩, eval_of_values a3 T⟩
  have hback : ∀ l ∈ search m (asQuest x), SetFeasible x Us (installed S l).toFinset ∧
      T.eval (asQuest x).1.1 (choice l) = setBound S T (installed S l).toFinset ∧
      ∀ j ∈ installed S l, ∀ k ∈ installed S l, (level S j).1 = (level S k).1 → j = k := by
    intro l hl
    obtain ⟨b1, b2, -⟩ := h2 l hl
    obtain ⟨c1, c2, c3, c4⟩ := set_of_choice h.sound x.1.1.2 b1.1
    have he := installed_eq h.sound x.1.1.2 hm b2
    rw [he]
    refine ⟨⟨c1, ?_, fun p hp => ?_⟩, eval_of_values (fun i => (c3 i).symm) T, fun j hj k hk => c4 j ?_ k ?_⟩
    · rw [c2]; exact b1.2.1
    · rw [← eval_of_values (fun i => (c3 i).symm) p.1]; exact b1.2.2 p hp
    · rw [← he]; exact List.mem_toFinset.2 hj
    · rw [← he]; exact List.mem_toFinset.2 hk
  constructor
  · rw [List.map_eq_nil_iff, h1]
    refine not_congr ⟨fun ⟨σ, hσ⟩ => ?_, fun ⟨P, hP⟩ => ?_⟩
    · cases h3 : search m (asQuest x) with
      | nil => exact absurd ⟨σ, hσ⟩ (h1.1 h3)
      | cons l k => exact ⟨_, (hback l (by rw [h3]; exact List.mem_cons_self)).1⟩
    · obtain ⟨σ, hσ, -⟩ := hto P hP; exact ⟨σ, hσ⟩
  · intro l' hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨d1, d2, d3⟩ := hback l hl
    refine ⟨d1, d3, fun P hP => ?_⟩
    obtain ⟨σ, hσ, e⟩ := hto P hP
    rw [← d2, ← e]; exact (h2 l hl).2.2 σ hσ

end Veil.AdviceCost
