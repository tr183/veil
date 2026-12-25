/-
veil: what the hardness of the advice costs, part 7: a checker for certificates of optimality, in exact arithmetic
(Proposition 10.33(c)). PROOFS, 24 December 2026.
The statements are those of statements/AdviceCostChecker_Statements.lean, word for word. Helper lemmas carry docstrings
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
# Veil.AdviceCostChecker: the checker of Proposition 10.33(c)

A certificate is what a branch and bound leaves behind: a list of steps, each of which either splits the open cell on
top by the level of a term, one new cell for each level, or closes it. A cell is a set of terms with their levels; the
other terms are open. The checker opens with the cell of all configurations, splits as it is told, and closes a cell
only if, recomputed in exact arithmetic with every open term at its level of least value, the cell's bound is at least
the claimed `Φ̲`, or a threshold is passed, or if the levels already set cost more than the budget.

* `checker_sound`: **if it accepts, every feasible configuration has a bound of at least `Φ̲`.** Nothing is assumed of the
  certificate, of who wrote it, or of how. `checker_gap`: so the advice's bound less `Φ̲` bounds its gap.
* `pt_accepts`: it runs in time polynomial in the circumstance and the certificate, whose last entry is the room, in
  unary, that the checker may use for its open cells.
* `checker_complete`: for every true lower bound there is a certificate that it accepts. It may be long: it can list every
  choice.

The cells come from splits, so that they cover the feasible set by construction. For a bare list of cells, with no
account of how they arose, the question whether they cover is not treated here.
-/

open Veil.PolyTime Veil.PolyTime.Datum Veil.StepCounts Finset

namespace Veil.AdviceCost

/-! ## 1. The least level of a term, and a cell filled in -/

/-- (definition) Values with a level, compared by value. -/
def leN (a b : Val × ℕ) : Bool := leV a.1 b.1

/-- (definition) The level of least value on a term. -/
def leastLevel (C : Circ) (i : Datum) : ℕ :=
  (best leN ((lvl C i 0).2, 0) ((List.range (top C i + 1)).map fun j => ((lvl C i j).2, j))).2

/-- (definition) A cell with each open term at its level of least value. -/
def fillIn (C : Circ) (c : Config) : Config := c ++ C.1.map fun s => (s.1, leastLevel C s.1)

/-- (helper) -/
@[fun_prop] theorem pt_leastLevel {γ : Type} [PolyTime.Rep γ] {C : γ → Circ} {i : γ → Datum} (hC : PT C) (hi : PT i) :
    PT fun x => leastLevel (C x) (i x) := by unfold leastLevel leN; fun_prop

/-- (helper) -/
@[fun_prop] theorem pt_fillIn {γ : Type} [PolyTime.Rep γ] {C : γ → Circ} {c : γ → Config} (hC : PT C) (hc : PT c) :
    PT fun x => fillIn (C x) (c x) := by unfold fillIn; fun_prop

/-- (helper) -/
theorem leastLevel_spec {C : Circ} (hC : Proper C) (i : Datum) :
    leastLevel C i ≤ top C i ∧ ∀ j ≤ top C i, value C i (leastLevel C i) ≤ value C i j := by
  set l := (List.range (top C i + 1)).map fun j => ((lvl C i j).2, j) with hl
  have h1 : ∀ e ∈ ((lvl C i 0).2, 0) :: l, ∃ j ≤ top C i, e = ((lvl C i j).2, j) := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
      exact ⟨j, Nat.lt_succ_iff.1 (List.mem_range.1 hj), rfl⟩
  have hden : ∀ j, 0 < (lvl C i j).2.2.n := fun j => (lvl_fits hC i j).2.2
  have h2 := best_le leN (fun e => rat e.1) ((lvl C i 0).2, 0) l fun a ha b hb => by
    obtain ⟨j, -, rfl⟩ := h1 a ha
    obtain ⟨k, -, rfl⟩ := h1 b hb
    exact leV_iff (hden j) (hden k)
  obtain ⟨j, hj, h3⟩ := h1 _ (best_mem leN ((lvl C i 0).2, 0) l)
  have h4 : leastLevel C i = j := by unfold leastLevel; rw [← hl, h3]
  refine ⟨h4 ▸ hj, fun k hk => ?_⟩
  have h5 := h2 _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩))
  rw [h3] at h5
  rw [h4]; exact h5

/-- (helper) -/
theorem choice_const {l : Config} {i : Datum} {k : ℕ} (h : ∀ p ∈ l, p.1 = i → p.2 = k) (hi : i ∈ l.map Prod.fst) :
    choice l i = k := by
  obtain ⟨p, hp, hpi⟩ := List.mem_map.1 hi
  have h1 : p ∈ l.filter fun p => decide (p.1 = i) := List.mem_filter.2 ⟨hp, by simpa using hpi⟩
  unfold choice
  cases h2 : l.filter fun p => decide (p.1 = i) with
  | nil => rw [h2] at h1; simp at h1
  | cons q m =>
    have h3 : q ∈ l.filter fun p => decide (p.1 = i) := by rw [h2]; exact List.mem_cons_self
    rw [List.mem_filter, decide_eq_true_iff] at h3
    exact h q h3.1 h3.2

/-- (definition) **A configuration lies in a cell**: it has the levels that the cell sets. -/
def InCell (σ : Datum → ℕ) (c : Config) : Prop := ∀ e ∈ c, σ e.1 = e.2

/-- (helper) What the filled-in cell chooses, against a configuration in the cell. -/
theorem fillIn_spec {C : Circ} (hC : Proper C) {c : Config} {σ : Datum → ℕ} (hσ : ∀ i, σ i ≤ top C i) (hc : InCell σ c) :
    ∀ i, choice (fillIn C c) i ≤ top C i ∧ value C i (choice (fillIn C c) i) ≤ value C i (σ i) := by
  intro i
  by_cases h1 : i ∈ c.map Prod.fst
  · rw [fillIn, choice_append_left h1, choice_const (k := σ i) (fun p hp h => by rw [← hc p hp, h]) h1]
    exact ⟨hσ i, le_rfl⟩
  · rw [fillIn, choice_append_right h1]
    by_cases h2 : i ∈ C.1.map Prod.fst
    · have h3 : choice (C.1.map fun s => (s.1, leastLevel C s.1)) i = leastLevel C i := by
        refine choice_const (fun p hp h => ?_) (by rw [List.map_map]; exact h2)
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp
        exact congrArg (leastLevel C) h
      rw [h3]; exact ⟨(leastLevel_spec hC i).1, (leastLevel_spec hC i).2 _ (hσ i)⟩
    · have h3 : choice (C.1.map fun s => (s.1, leastLevel C s.1)) i = 0 := by
        rcases choice_mem (C.1.map fun s => (s.1, leastLevel C s.1)) i with h3 | h3
        · exact h3
        · obtain ⟨s, hs, h4⟩ := List.mem_map.1 h3
          exact absurd (List.mem_map.2 ⟨s, hs, (congrArg Prod.fst h4 : s.1 = i)⟩) h2
      have h4 : lvls C i = [] := by
        rcases lvls_mem C i with h4 | ⟨s, hs, h5, -⟩
        · exact h4
        · exact absurd (List.mem_map.2 ⟨s, hs, h5⟩) h2
      have h5 : σ i = 0 := by have := hσ i; rw [top, h4] at this; simpa using this
      rw [h3, h5]; exact ⟨Nat.zero_le _, le_rfl⟩

/-- (helper) A bound is no greater where every term has a value no greater. -/
theorem Form.eval_mono {C : Circ} (T : Form) (hT : T.Chances C) {σ τ : Datum → ℕ} (hσ : ∀ i, σ i ≤ top C i)
    (hτ : ∀ i, τ i ≤ top C i) (h : ∀ i, value C i (σ i) ≤ value C i (τ i)) : T.eval C σ ≤ T.eval C τ := by
  induction T with
  | term i => exact h i
  | node o l r hl hr =>
    exact (o.app_mono (l.eval_nonneg hT.1 hσ) (r.eval_nonneg hT.2.1 hσ) (hl hT.1) (hr hT.2.1)
      fun e => ⟨(hT.2.2 e τ hτ).1, (hT.2.2 e τ hτ).2⟩).2
  | seats l i hl =>
    exact powV_mono (l.eval_nonneg hT.1 hσ) (hl hT.1) (hT.2.1 τ hτ) (hT.2.2 _ (hσ i)) (h i)

/-! ## 2. The checker -/

/-- (definition) What a certificate says to do with the open cell on top: close it (`true`), or split it by the levels of a
term. -/
abbrev Move : Type := Bool × Datum

/-- (definition) What the checker is given: the circumstance with its thresholds and budget; the claimed lower bound; the
certificate, its moves and its room. -/
abbrev Claim : Type := (Quest × Val) × (List Move × ℕ)

/-- (definition) **Whether a cell may be closed**: its set levels cost more than the budget; or, with every open term at its
level of least value, some threshold is passed, or the bound is at least the one claimed. -/
def closes (q : Quest × Val) (c : Config) : Bool :=
  !leV (priceOf q.1.1.1 c, ⟨1⟩) q.1.2.1 ||
    ((q.1.1.2.any fun h => !leV (valueOf q.1.1.1 h.1 q.1.2.2 (fillIn q.1.1.1 c)) h.2) ||
      leV q.2 (valueOf q.1.1.1 q.1.1.1.2 q.1.2.2 (fillIn q.1.1.1 c)))

/-- (definition) One move, on the open cells and whether all is right so far. -/
def move (q : Quest × Val) (s : Bool × List Config) (t : Move) : Bool × List Config :=
  if s.2.isEmpty = true then (false, []) else
  if t.1 = true then (s.1 && closes q (s.2.headD []), s.2.tail) else
    (s.1 && !((s.2.headD []).any fun e => decide (e.1 = t.2)),
      ((List.range (top q.1.1.1 t.2 + 1)).map fun j => (t.2, j) :: s.2.headD []) ++ s.2.tail)

/-- (definition) What is left after the certificate. Past its room the checker fails. -/
def left (p : Claim) : Bool × List Config := foldG (false, []) p.2.2 (move p.1) (true, [[]]) p.2.1

/-- (definition) **The checker accepts**: every move was right, and no cell is open. -/
def accepts (p : Claim) : Bool := (left p).1 && (left p).2.isEmpty

/-- **The checker runs in polynomial time**, in the size of the circumstance and of the certificate. -/
theorem pt_accepts : PT accepts := by
  have h0 : PT fun p : Claim × (Bool × List Config) × Move => move p.1.1 p.2.1 p.2.2 := by
    unfold move closes; fun_prop
  have h1 : PT left := pt_foldG (g := fun p : Claim => move p.1) (false, []) (by fun_prop) h0 (by fun_prop) (by fun_prop)
  unfold accepts
  fun_prop

/-- (helper) What a list of level choices with different names costs, over a set of terms. -/
theorem cell_cost {C : Circ} {c : Config} (hnd : (c.map Prod.fst).Nodup) {σ : Datum → ℕ} (hc : InCell σ c) :
    (c.map fun p => cost C p.1 p.2).sum = ∑ i ∈ (c.map Prod.fst).toFinset, cost C i (σ i) := by
  rw [List.sum_toFinset _ hnd, List.map_map]
  congr 1
  exact List.map_congr_left fun p hp => by simp only [Function.comp, hc p hp]

/-- (helper) -/
theorem menuPrice_sum {C : Circ} (hL : Listed C) (σ : Datum → ℕ) :
    menuPrice C σ = ∑ i ∈ (C.1.map Prod.fst).toFinset, cost C i (σ i) := by
  rw [List.sum_toFinset _ hL.1, List.map_map]; rfl

/-- (helper) The levels that a cell sets cost no more than a configuration in it. -/
theorem cell_price {C : Circ} (hL : Listed C) {c : Config} (hnd : (c.map Prod.fst).Nodup) {σ : Datum → ℕ}
    (hc : InCell σ c) : (c.map fun p => cost C p.1 p.2).sum ≤ menuPrice C σ := by
  rw [cell_cost hnd hc, menuPrice_sum hL]
  refine sum_le_sum_of_ne_zero fun i _ h => List.mem_toFinset.2 ?_
  by_contra h2
  refine h ?_
  rcases lvls_mem C i with h4 | ⟨s, hs, h5, -⟩
  · simp [cost, lvl, h4]
  · exact absurd (List.mem_map.2 ⟨s, hs, h5⟩) h2

/-- (helper) What `within` says of the thresholds, read on the trees. -/
theorem thresholds_iff {x : Quest} {T : Form} {Us : List Form} (h : Asks x T Us) {l : Config}
    (hl : ∀ i, choice l i ≤ top x.1.1 i) : (x.1.2.any fun h => !leV (valueOf x.1.1 h.1 x.2.2 l) h.2) = true ↔
      ¬ ∀ p ∈ List.zip Us (x.1.2.map fun h => h.2), p.1.eval x.1.1 (choice l) ≤ rat p.2 := by
  have h3 := h.posts
  have h4 := h.limits
  have h5 : ∀ U ∈ Us, U.Chances x.1.1 ∧ U.need x.1.1 ≤ x.2.2 := fun U hU => h.fine U (List.mem_cons_of_mem _ hU)
  have h9 := h.proper
  clear h
  generalize x.1.2 = H at h3 h4 ⊢
  induction H generalizing Us with
  | nil => simp
  | cons a H ih =>
    cases Us with
    | nil => simp at h3
    | cons U Us =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h3
      have h6 := h5 U List.mem_cons_self
      have h7 := valueOf_right h9 hl h6.1 h6.2
      have h8 := ih (Us := Us) (fun V hV => h5 V (List.mem_cons_of_mem _ hV)) h3.2 (fun b hb => h4 b (List.mem_cons_of_mem _ hb))
      have h10 := leV_iff h7.2 (h4 a List.mem_cons_self)
      rw [h7.1] at h10
      rw [List.any_cons, Bool.or_eq_true, h3.1, Bool.not_eq_true', ← Bool.not_eq_true, h10]
      refine (or_congr_right h8).trans ?_
      rw [List.map_cons, List.zip_cons_cons, List.forall_mem_cons, not_and_or]

/-- (helper) A cell that may be closed holds no feasible configuration below the claimed bound. -/
theorem closes_sound {q : Quest × Val} {T : Form} {Us : List Form} (h : Asks q.1 T Us) (hq : 0 < q.2.2.n) {c : Config}
    (hnd : (c.map Prod.fst).Nodup) (hcl : closes q c = true) {σ : Datum → ℕ} (hσ : Feasible q.1 Us σ) (hc : InCell σ c) :
    rat q.2 ≤ T.eval q.1.1.1 σ := by
  have h1 := fillIn_spec h.proper hσ.1 hc
  have hmono : ∀ U ∈ T :: Us, U.eval q.1.1.1 (choice (fillIn q.1.1.1 c)) ≤ U.eval q.1.1.1 σ := fun U hU =>
    U.eval_mono (h.fine U hU).1 (fun i => (h1 i).1) hσ.1 fun i => (h1 i).2
  rw [closes, Bool.or_eq_true, Bool.or_eq_true, thresholds_iff h fun i => (h1 i).1] at hcl
  rcases hcl with hcl | hcl | hcl
  · exfalso
    rw [Bool.not_eq_true', ← Bool.not_eq_true, leV_iff one_pos h.budget] at hcl
    refine hcl (le_trans ?_ hσ.2.1)
    have := cell_price h.listed hnd hc
    rw [rat, priceOf_n, Nat.cast_one, div_one]; exact Nat.cast_le.2 this
  · exact absurd (fun p hp => (hmono p.1 (List.mem_cons_of_mem _ (List.of_mem_zip hp).1)).trans (hσ.2.2 p hp)) hcl
  · have hT := h.fine T List.mem_cons_self
    have h2 := valueOf_right h.proper (fun i => (h1 i).1) hT.1 hT.2
    rw [← h.post] at h2
    rw [leV_iff hq h2.2, h2.1] at hcl
    exact hcl.trans (hmono T List.mem_cons_self)

/-- **The checker is sound (Proposition 10.33(c)).** If it accepts, the claimed number is at most the bound of every feasible
configuration. The certificate is arbitrary: nothing is assumed of the search, nor of its arithmetic. -/
theorem checker_sound {p : Claim} {T : Form} {Us : List Form} (h : Asks p.1.1 T Us) (hΦ : 0 < p.1.2.2.n)
    (hacc : accepts p = true) : ∀ σ, Feasible p.1.1 Us σ → rat p.1.2 ≤ T.eval p.1.1.1.1 σ := by
  intro σ hσ
  by_contra hlt
  let Good : Bool × List Config → Prop := fun s => s.1 = true →
    (∀ c ∈ s.2, (c.map Prod.fst).Nodup) ∧ ∃ c ∈ s.2, InCell σ c
  have hcap : ∀ s, Good s → Good (cap (false, []) p.2.2 s) := by
    intro s hs; unfold cap; split_ifs
    · exact hs
    · intro h; simp at h
  have hmove : ∀ s t, Good s → Good (move p.1 s t) := by
    rintro ⟨b, st⟩ ⟨k, i⟩ hs
    cases st with
    | nil => intro h; simp [move] at h
    | cons c st =>
      cases k with
      | true =>
        intro h1
        simp only [move, List.isEmpty_cons, Bool.false_eq_true, ite_false, ite_true, List.headD_cons, List.tail_cons,
          Bool.and_eq_true] at h1 ⊢
        obtain ⟨h2, d, hd, h3⟩ := hs h1.1
        refine ⟨fun c hc => h2 c (List.mem_cons_of_mem _ hc), ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact absurd (closes_sound h hΦ (h2 _ List.mem_cons_self) h1.2 hσ h3) hlt
        · exact ⟨d, hd, h3⟩
      | false =>
        intro h1
        simp only [move, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.headD_cons, List.tail_cons,
          Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_iff] at h1 ⊢
        obtain ⟨h2, d, hd, h3⟩ := hs h1.1
        constructor
        · intro e he
          rcases List.mem_append.1 he with he | he
          · obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
            rw [List.map_cons, List.nodup_cons]
            refine ⟨fun h4 => ?_, h2 c List.mem_cons_self⟩
            obtain ⟨f, hf, h5⟩ := List.mem_map.1 h4
            exact h1.2 f hf h5
          · exact h2 e (List.mem_cons_of_mem _ he)
        · rcases List.mem_cons.1 hd with rfl | hd
          · refine ⟨(i, σ i) :: d, List.mem_append_left _ (List.mem_map.2 ⟨σ i, List.mem_range.2
              (Nat.lt_succ_of_le (hσ.1 i)), rfl⟩), fun e he => ?_⟩
            rcases List.mem_cons.1 he with rfl | he
            · rfl
            · exact h3 e he
          · exact ⟨d, List.mem_append_right _ hd, h3⟩
  have hrun : ∀ (l : List Move) (s : Bool × List Config), Good s →
      Good (l.foldl (fun s a => cap (false, []) p.2.2 (move p.1 s a)) s) := by
    intro l
    induction l with
    | nil => exact fun s hs => hs
    | cons t l ih => exact fun s hs => ih _ (hcap _ (hmove s t hs))
  have hend : Good (left p) := hrun _ _ (hcap _ fun _ => ⟨by simp, [], by simp, fun e he => by simp at he⟩)
  rw [accepts, Bool.and_eq_true, List.isEmpty_iff] at hacc
  obtain ⟨-, c, hc, -⟩ := hend hacc.1
  rw [hacc.2] at hc; simp at hc

/-- **So the advice's bound less the claimed number bounds its gap.** -/
theorem checker_gap {p : Claim} {T : Form} {Us : List Form} (h : Asks p.1.1 T Us) (hΦ : 0 < p.1.2.2.n)
    (hacc : accepts p = true) (adv : Datum → ℕ) : ∀ σ, Feasible p.1.1 Us σ →
      T.eval p.1.1.1.1 adv - T.eval p.1.1.1.1 σ ≤ T.eval p.1.1.1.1 adv - rat p.1.2 := by
  exact fun σ hσ => sub_le_sub_left (checker_sound h hΦ hacc σ hσ) _

/-! ## 3. Every true bound has a certificate -/

/-- (definition) The certificate that splits by each of a list of terms, then closes every cell. -/
def fullCert (C : Circ) : List Datum → List Move
  | [] => [(true, Datum.leaf)]
  | i :: is => (false, i) :: (List.replicate (top C i + 1) (fullCert C is)).flatten

/-- (helper) With room enough, the limited loop is the plain one. -/
theorem room_enough {α σ : Type} [PolyTime.Rep σ] [Can σ] (d : σ) (g : σ → α → σ) (s : σ) (l : List α) :
    ∃ M, foldG d M g s l = l.foldl g s := by
  refine ⟨∑ k ∈ range (l.length + 1), esize ((l.take k).foldl g s), foldG_eq fun k => ?_⟩
  have h1 : l.take k = l.take (min k l.length) := by
    rcases le_total k l.length with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.take_length, List.take_of_length_le h]
  rw [h1]
  exact single_le_sum (f := fun k => esize ((l.take k).foldl g s)) (fun _ _ => Nat.zero_le _)
    (mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _)))

/-- (helper) A cell that sets every term may be closed, if the claim is true. -/
theorem closes_full {q : Quest × Val} {T : Form} {Us : List Form} (h : Asks q.1 T Us) (hq : 0 < q.2.2.n)
    (htrue : ∀ σ, Feasible q.1 Us σ → rat q.2 ≤ T.eval q.1.1.1 σ) {c : Config} (hnd : (c.map Prod.fst).Nodup)
    (hall : ∀ i ∈ q.1.1.1.1.map Prod.fst, i ∈ c.map Prod.fst) (htop : ∀ p ∈ c, p.2 ≤ top q.1.1.1 p.1) :
    closes q c = true := by
  set C := q.1.1.1 with hC
  have hin : InCell (choice c) c := fun e he =>
    choice_const (fun p hp h1 => congrArg Prod.snd (List.inj_on_of_nodup_map hnd hp he h1)) (List.mem_map.2 ⟨e, he, rfl⟩)
  have hle : ∀ i, choice c i ≤ top C i := choice_le_top htop
  have hfill : ∀ i, choice (fillIn C c) i = choice c i := by
    intro i
    by_cases h1 : i ∈ c.map Prod.fst
    · rw [fillIn, choice_append_left h1]
    · have h0 : ∀ l : Config, i ∉ l.map Prod.fst → choice l i = 0 := fun l hl => by
        rcases choice_mem l i with h3 | h3
        · exact h3
        · exact absurd (List.mem_map.2 ⟨_, h3, rfl⟩) hl
      rw [fillIn, choice_append_right h1, h0 c h1]
      refine h0 _ fun h3 => h1 (hall i ?_)
      rwa [List.map_map] at h3
  have hf : choice (fillIn C c) = choice c := funext hfill
  have hfle : ∀ i, choice (fillIn C c) i ≤ top C i := fun i => by rw [hf]; exact hle i
  rw [closes, Bool.or_eq_true, Bool.or_eq_true, thresholds_iff h hfle]
  by_cases h1 : (menuPrice C (choice c) : ℚ) ≤ rat q.1.2.1
  · by_cases h2 : ∀ p ∈ List.zip Us (q.1.1.2.map fun h => h.2), p.1.eval C (choice c) ≤ rat p.2
    · refine Or.inr (Or.inr ?_)
      have hT := h.fine T List.mem_cons_self
      have h3 := valueOf_right h.proper hfle hT.1 hT.2
      rw [← h.post] at h3
      rw [leV_iff hq h3.2, h3.1, hf]
      exact htrue _ ⟨hle, h1, h2⟩
    · exact Or.inr (Or.inl (by rw [hf]; exact h2))
  · refine Or.inl ?_
    rw [Bool.not_eq_true', ← Bool.not_eq_true, leV_iff one_pos h.budget]
    refine fun h2 => h1 (le_trans ?_ h2)
    have h3 : menuPrice C (choice c) ≤ (c.map fun p => cost C p.1 p.2).sum := by
      rw [cell_cost hnd hin, menuPrice_sum h.listed]
      exact sum_le_sum_of_subset fun i hi => List.mem_toFinset.2 (hall i (List.mem_toFinset.1 hi))
    rw [rat, priceOf_n, Nat.cast_one, div_one]; exact Nat.cast_le.2 h3

/-- **Every true lower bound has a certificate that the checker accepts**, so it refuses none for want of one. -/
theorem checker_complete {x : Quest} {T : Form} {Us : List Form} (h : Asks x T Us) {Φ : Val} (hΦ : 0 < Φ.2.n)
    (htrue : ∀ σ, Feasible x Us σ → rat Φ ≤ T.eval x.1.1 σ) : ∃ cert : List Move × ℕ, accepts ((x, Φ), cert) = true := by
  have key : ∀ (is : List Datum) (c : Config) (st : List Config), (is.reverse ++ c.map Prod.fst).Nodup →
      (∀ i ∈ x.1.1.1.map Prod.fst, i ∈ is ∨ i ∈ c.map Prod.fst) → (∀ p ∈ c, p.2 ≤ top x.1.1 p.1) →
      (fullCert x.1.1 is).foldl (move (x, Φ)) (true, c :: st) = (true, st) := by
    intro is
    induction is with
    | nil =>
      intro c st h1 h2 h3
      have h4 : closes (x, Φ) c = true := closes_full (q := (x, Φ)) h hΦ htrue (by simpa using h1)
        (fun i hi => by simpa using h2 i hi) h3
      simp [fullCert, move, h4]
    | cons i is ih =>
      intro c st h1 h2 h3
      have h4 : i ∉ c.map Prod.fst := by
        intro h5
        rw [List.nodup_append] at h1
        exact h1.2.2 i (by simp) i h5 rfl
      have h5 : move (x, Φ) (true, c :: st) (false, i) =
          (true, ((List.range (top x.1.1 i + 1)).map fun j => (i, j) :: c) ++ st) := by
        have h6 : (c.any fun e => decide (e.1 = i)) = false := by
          rw [List.any_eq_false]
          intro e he h7
          exact h4 (List.mem_map.2 ⟨e, he, by simpa using h7⟩)
        simp [move, h6]
      rw [fullCert, List.foldl_cons, h5]
      have h6 : ∀ (js : List ℕ), (∀ j ∈ js, j ≤ top x.1.1 i) →
          (List.replicate js.length (fullCert x.1.1 is)).flatten.foldl (move (x, Φ))
            (true, (js.map fun j => (i, j) :: c) ++ st) = (true, st) := by
        intro js
        induction js with
        | nil => intro _; rfl
        | cons j js ih2 =>
          intro h7
          rw [List.length_cons, List.replicate_succ, List.flatten_cons, List.foldl_append, List.map_cons, List.cons_append,
            ih ((i, j) :: c) _ (by simpa [List.append_assoc] using h1) (fun k hk => ?_) (fun p hp => ?_)]
          · exact ih2 fun k hk => h7 k (List.mem_cons_of_mem _ hk)
          · rcases h2 k hk with h8 | h8
            · rcases List.mem_cons.1 h8 with rfl | h8
              · exact Or.inr (by simp)
              · exact Or.inl h8
            · exact Or.inr (List.mem_cons_of_mem _ h8)
          · rcases List.mem_cons.1 hp with rfl | hp
            · exact h7 j List.mem_cons_self
            · exact h3 p hp
      have h7 := h6 (List.range (top x.1.1 i + 1)) fun j hj => Nat.lt_succ_iff.1 (List.mem_range.1 hj)
      rwa [List.length_range] at h7
  obtain ⟨M, hM⟩ := room_enough (false, ([] : List Config)) (move (x, Φ)) (true, [[]])
    (fullCert x.1.1 (x.1.1.1.map Prod.fst))
  refine ⟨(fullCert x.1.1 (x.1.1.1.map Prod.fst), M), ?_⟩
  have h1 : left ((x, Φ), (fullCert x.1.1 (x.1.1.1.map Prod.fst), M)) = (true, []) := by
    unfold left
    refine hM.trans (key _ [] [] ?_ (fun i hi => Or.inl hi) (by simp))
    simpa using h.listed.1
  rw [accepts, h1]; rfl

end Veil.AdviceCost
