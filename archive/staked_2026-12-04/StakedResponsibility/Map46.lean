/-
Staked Responsibility II, §10: Proposition 46 (order for a fixed public-history policy) and Proposition 50 (a bound
through the simpler class) in a model of the process, and MapB's Propositions 47, 48 and 49, Corollary 47.1 and
Corollaries 49.1 and 49.2 restated for that model without MapB's hypothesis `Facts`. Statements first,
3 December 2026; this file holds the proofs, after each statement.
Paper: drafts/Answering_for_Successors_II_Mathematics.md, §10; model and proofs on paper in
decision_map_2026-12-03/MAP.md, §§1 and 3.

The model of the process (MAP §§1.1–1.6).
* N roles. A state is `x : Fin N → Bool`, `x i = true` when role i's occupant is bad. States are ordered pointwise,
  with false < true.
* H rounds, numbered 0, …, H − 1 here (round t here is round t + 1 of the paper). An exogenous draw
  `ξ : Fin H → Bool × Sig` gives each round's kind (true = blind) and its signal, from a finite alphabet `Sig`. In
  scenario s the draw has the law `exo s` (nonnegative weights summing to 1). This is premise (I): the joint law of
  the kinds and signals is fixed by the scenario and does not depend on the roles, the actions, the policy or the
  rates. Any such law is allowed; kinds drawn independently by round, as in the paper, are a special case.
* A deterministic public-history policy (`DPol`) chooses the action of round t from the signals of rounds 0, …, t
  (`Hist`). The controller's own past actions and the budget left are functions of these signals, so this is every
  deterministic public-history policy. It never sees the states, the kinds or the rejections.
* Given the draw, the roles move independently: in round t, with action a_t and kind z_t, a role whose occupant is
  of kind b has a bad next occupant with chance p_b(a_t, z_t) (`kern`). `run qs F x` is the expectation of a
  functional F of the path [x, x₁, …, x_k] of states when round t uses the chances qs[t]; it is a finite sum.
* The outcome (`evalM`) is MapB's `Outcome`. The objective J and the outbreak chance O are the expectations of
  functionals `obj` and `outb` of the path [x₀, …, x_H] that are nondecreasing in it (`PathMono`). A_H, the final
  share and the outbreak indicator are instances (`AHpath_mono`, `finalShare_mono`, `outbreak_mono`), and so is every
  nondecreasing function of the count path (`pathMono_of_counts`). The work W t is the expected mean work per role in
  round t, (1/N) Σ_i w_{x_t i}(a_t, z_t), averaged over the signals.
* The cost of a policy on a path of signals is the sum over rounds of the reserved units (`units`) of its actions'
  base actions, and its staked rounds are counted (`polData`); with MapB's `okR` this is MAP §1.5's cap, c_s more per
  staked round. `uses π a` says that π takes a at some history.

What is proved.
* Proposition 46 for fixed kinds and actions (`run_le_run`), and for the model in the form of MapB's
  `Facts.coupling` (`proposition46`); the other five fields of `Facts` for the model (`facts_model`). So MapB's
  Propositions 47, 48 and 49, Corollary 47.1 and Corollaries 49.1 and 49.2 hold for this model with no hypothesis
  beyond their own; they are restated below.
* Proposition 50 for A_H with no cap on the outbreak chance, and its form for the final share (MAP §3: (H + 1)/2
  replaced by H).
Not covered: rates that change by round (contexts), scenarios with different rates (one `Env` serves all, as in
MapB), Proposition 50 with an outbreak cap, and Proposition 52.
-/
import StakedResponsibility.MapB

open scoped BigOperators

namespace AfS.Map

noncomputable section

instance : Fintype Assess where
  elems := {.none, .light, .strong}
  complete j := by cases j <;> simp

instance : Fintype Action where
  elems := {.retain, .fallback} ∪ Finset.univ.image Action.develop ∪ Finset.univ.image Action.staked
  complete a := by cases a <;> simp

/-! ## The roles, given the kinds and the actions -/

/-- The chance that a variable that is true with chance r takes the value b. -/
def bern (r : ℝ) (b : Bool) : ℝ := if b then r else 1 - r

/-- One round's kernel from state x to state y: each role independently, a role whose occupant is of kind b having a
bad next occupant with chance q b. -/
def kern {N : ℕ} (q : Bool → ℝ) (x y : Fin N → Bool) : ℝ := ∏ i, bern (q (x i)) (y i)

/-- The expectation of a functional F of the path of states [x, x₁, …, x_k] from x, round t using the chances
qs[t]. -/
def run {N : ℕ} : List (Bool → ℝ) → (List (Fin N → Bool) → ℝ) → (Fin N → Bool) → ℝ
  | [], F, x => F [x]
  | q :: qs, F, x => ∑ y, kern q x y * run qs (fun l => F (x :: l)) y

/-- A functional of the path is nondecreasing: it does not fall when every state of the path rises. -/
def PathMono {N : ℕ} (F : List (Fin N → Bool) → ℝ) : Prop :=
  ∀ l l' : List (Fin N → Bool), List.Forall₂ (· ≤ ·) l l' → F l ≤ F l'

/-- q b is a chance for both kinds of occupant. -/
def ChanceFn (q : Bool → ℝ) : Prop := ∀ b, 0 ≤ q b ∧ q b ≤ 1

/-- The parent order for the chances: p₀ ≤ p₁. -/
def OrderedFn (q : Bool → ℝ) : Prop := q false ≤ q true

theorem bern_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (b : Bool) : 0 ≤ bern r b := by
  cases b <;> simp [bern] <;> linarith

theorem sum_bern (r : ℝ) : ∑ b, bern r b = 1 := by
  simp [bern]

theorem prod_bern_nonneg {N : ℕ} (r : Fin N → ℝ) (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i ≤ 1) (y : Fin N → Bool) :
    0 ≤ ∏ i, bern (r i) (y i) :=
  Finset.prod_nonneg fun i _ => bern_nonneg (h0 i) (h1 i) (y i)

theorem kern_nonneg {N : ℕ} (q : Bool → ℝ) (hq : ChanceFn q) (x y : Fin N → Bool) : 0 ≤ kern q x y :=
  prod_bern_nonneg _ (fun i => (hq _).1) (fun i => (hq _).2) y

theorem sum_prod_bern {N : ℕ} (r : Fin N → ℝ) : ∑ y : Fin N → Bool, ∏ i, bern (r i) (y i) = 1 := by
  rw [← Fintype.prod_sum (fun i b => bern (r i) b)]
  simp [bern]

theorem sum_kern {N : ℕ} (q : Bool → ℝ) (x : Fin N → Bool) : ∑ y, kern q x y = 1 :=
  sum_prod_bern _

/-- the marginal of one role -/
theorem sum_prod_bern_marg {N : ℕ} (r : Fin N → ℝ) (i : Fin N) (g : Bool → ℝ) :
    ∑ y : Fin N → Bool, (∏ j, bern (r j) (y j)) * g (y i) = ∑ b, bern (r i) b * g b := by
  have h1 : ∀ y : Fin N → Bool, (∏ j, bern (r j) (y j)) * g (y i) =
      ∏ j, (bern (r j) (y j) * if j = i then g (y j) else 1) := by
    intro y
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j b => bern (r j) b * if j = i then g b else 1)]
  have h2 : ∀ j, (∑ b, bern (r j) b * if j = i then g b else 1) = if j = i then ∑ b, bern (r i) b * g b else 1 := by
    intro j
    split_ifs with h
    · subst h; rfl
    · simp [h, bern]
  simp_rw [h2]
  rw [Finset.prod_ite_eq']
  simp

theorem cons_le_cons {n : ℕ} {b b' : Bool} {y y' : Fin n → Bool} (hb : b ≤ b') (hy : y ≤ y') :
    (Fin.cons b y : Fin (n + 1) → Bool) ≤ Fin.cons b' y' := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hb
  · simpa using hy j

/-- The one-step comparison. -/
theorem sum_bern_mono : ∀ {N : ℕ} (r r' : Fin N → ℝ), (∀ i, 0 ≤ r i) → (∀ i, r i ≤ r' i) → (∀ i, r' i ≤ 1) →
    ∀ (G : (Fin N → Bool) → ℝ), Monotone G →
    ∑ y, (∏ i, bern (r i) (y i)) * G y ≤ ∑ y, (∏ i, bern (r' i) (y i)) * G y
  | 0, r, r', _, _, _, G, _ => by simp
  | n + 1, r, r', h0, hle, h1, G, hG => by
    have e : ∀ s : Fin (n + 1) → ℝ, ∑ y : Fin (n + 1) → Bool, (∏ i, bern (s i) (y i)) * G y =
        ∑ b : Bool, bern (s 0) b * ∑ y : Fin n → Bool, (∏ i, bern (s i.succ) (y i)) * G (Fin.cons b y) := by
      intro s
      rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]
    rw [e r, e r']
    set S : (Fin n → ℝ) → Bool → ℝ := fun s b => ∑ y : Fin n → Bool, (∏ i, bern (s i) (y i)) * G (Fin.cons b y)
    have hS : ∀ b, S (fun i => r i.succ) b ≤ S (fun i => r' i.succ) b := fun b =>
      sum_bern_mono _ _ (fun i => h0 _) (fun i => hle _) (fun i => h1 _) _
        (fun y y' h => hG (cons_le_cons le_rfl h))
    have hft : S (fun i => r' i.succ) false ≤ S (fun i => r' i.succ) true := by
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hG (cons_le_cons (by decide) le_rfl)) ?_
      exact prod_bern_nonneg _ (fun i => (h0 _).trans (hle _)) (fun i => h1 _) y
    show ∑ b, bern (r 0) b * S (fun i => r i.succ) b ≤ ∑ b, bern (r' 0) b * S (fun i => r' i.succ) b
    simp only [Fintype.sum_bool, bern, ite_true, Bool.false_eq_true, ite_false]
    have a0 := h0 0; have a1 := hle 0; have a2 := h1 0
    have := hS true; have := hS false
    nlinarith [mul_le_mul_of_nonneg_left (hS true) a0, mul_le_mul_of_nonneg_left (hS false) (by linarith : 0 ≤ 1 - r 0),
      mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 hft)]

theorem run_mono_fun {N : ℕ} : ∀ (qs : List (Bool → ℝ)), (∀ q ∈ qs, ChanceFn q) →
    ∀ (F G : List (Fin N → Bool) → ℝ), (∀ l, F l ≤ G l) → ∀ x, run qs F x ≤ run qs G x
  | [], _, F, G, h, x => h _
  | q :: qs, hc, F, G, h, x => by
    simp only [run]
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (kern_nonneg q (hc q (by simp)) x y)
    exact run_mono_fun qs (fun q' hq' => hc q' (by simp [hq'])) _ _ (fun l => h _) y

theorem ordered_app {q : Bool → ℝ} (h : OrderedFn q) {b b' : Bool} (hb : b ≤ b') : q b ≤ q b' := by
  cases b <;> cases b' <;> simp_all [OrderedFn]
  exact absurd hb (by decide)

theorem pathMono_cons {N : ℕ} {F : List (Fin N → Bool) → ℝ} (hF : PathMono F) (x : Fin N → Bool) :
    PathMono (fun l => F (x :: l)) := fun l l' h => hF _ _ (List.Forall₂.cons le_rfl h)

/-- Lemma A: one law, monotone in the start. -/
theorem run_mono_state {N : ℕ} : ∀ (qs : List (Bool → ℝ)), (∀ q ∈ qs, ChanceFn q) → (∀ q ∈ qs, OrderedFn q) →
    ∀ (F : List (Fin N → Bool) → ℝ), PathMono F → ∀ x x' : Fin N → Bool, x ≤ x' → run qs F x ≤ run qs F x'
  | [], _, _, F, hF, x, x', hx => hF _ _ (List.Forall₂.cons hx List.Forall₂.nil)
  | q :: qs, hc, ho, F, hF, x, x', hx => by
    simp only [run]
    have hc' : ∀ q' ∈ qs, ChanceFn q' := fun q' h => hc q' (by simp [h])
    have ho' : ∀ q' ∈ qs, OrderedFn q' := fun q' h => ho q' (by simp [h])
    have hq := hc q (by simp)
    have hqo := ho q (by simp)
    calc ∑ y, kern q x y * run qs (fun l => F (x :: l)) y
        ≤ ∑ y, kern q x' y * run qs (fun l => F (x :: l)) y := by
          unfold kern
          exact sum_bern_mono _ _ (fun i => (hq _).1) (fun i => ordered_app hqo (hx i)) (fun i => (hq _).2) _
            (fun y y' h => run_mono_state qs hc' ho' _ (pathMono_cons hF x) y y' h)
      _ ≤ ∑ y, kern q x' y * run qs (fun l => F (x' :: l)) y := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (kern_nonneg q hq x' y)
          exact run_mono_fun qs hc' _ _ (fun l => hF _ _ (List.Forall₂.cons hx (List.forall₂_same.2 fun _ _ => le_rfl))) y

/-- **Proposition 46, for fixed kinds and actions.** Let two sequences of rounds have the same length, the chances of
the second no smaller round by round, every chance in [0, 1], and the parent order in every round of one of the two
(either suffices). Then from states x ≤ x' every nondecreasing functional of the path has an expectation no larger
under the first. -/
theorem run_le_run {N : ℕ} (qs qs' : List (Bool → ℝ))
    (hle : List.Forall₂ (fun q q' => ∀ b, q b ≤ q' b) qs qs')
    (hc : ∀ q ∈ qs, ChanceFn q) (hc' : ∀ q ∈ qs', ChanceFn q)
    (hord : (∀ q ∈ qs, OrderedFn q) ∨ (∀ q ∈ qs', OrderedFn q))
    (F : List (Fin N → Bool) → ℝ) (hF : PathMono F) (x x' : Fin N → Bool) (hx : x ≤ x') :
    run qs F x ≤ run qs' F x' := by
  induction hle generalizing F x x' with
  | nil => exact hF _ _ (List.Forall₂.cons hx List.Forall₂.nil)
  | @cons q q' qs qs' hqq _ ih =>
    simp only [run]
    have hcT : ∀ r ∈ qs, ChanceFn r := fun r h => hc r (by simp [h])
    have hcT' : ∀ r ∈ qs', ChanceFn r := fun r h => hc' r (by simp [h])
    have hq := hc q (by simp)
    have hq' := hc' q' (by simp)
    -- pointwise: run qs F_x y ≤ run qs' F_x' y
    have hpt : ∀ (o : (∀ r ∈ qs, OrderedFn r) ∨ (∀ r ∈ qs', OrderedFn r)) y,
        run qs (fun l => F (x :: l)) y ≤ run qs' (fun l => F (x' :: l)) y := by
      intro o y
      calc run qs (fun l => F (x :: l)) y ≤ run qs' (fun l => F (x :: l)) y :=
            ih hcT hcT' o _ (pathMono_cons hF x) y y le_rfl
        _ ≤ run qs' (fun l => F (x' :: l)) y :=
            run_mono_fun qs' hcT' _ _ (fun l => hF _ _ (List.Forall₂.cons hx (List.forall₂_same.2 fun _ _ => le_rfl))) y
    rcases hord with ho | ho
    · have hqo := ho q (by simp)
      have hoT : ∀ r ∈ qs, OrderedFn r := fun r h => ho r (by simp [h])
      calc ∑ y, kern q x y * run qs (fun l => F (x :: l)) y
          ≤ ∑ y, kern q' x' y * run qs (fun l => F (x :: l)) y := by
            unfold kern
            exact sum_bern_mono _ _ (fun i => (hq _).1)
              (fun i => (ordered_app hqo (hx i)).trans (hqq _)) (fun i => (hq' _).2) _
              (fun y y' h => run_mono_state qs hcT hoT _ (pathMono_cons hF x) y y' h)
        _ ≤ ∑ y, kern q' x' y * run qs' (fun l => F (x' :: l)) y :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt (Or.inl hoT) y) (kern_nonneg q' hq' x' y)
    · have hqo := ho q' (by simp)
      have hoT : ∀ r ∈ qs', OrderedFn r := fun r h => ho r (by simp [h])
      calc ∑ y, kern q x y * run qs (fun l => F (x :: l)) y
          ≤ ∑ y, kern q x y * run qs' (fun l => F (x' :: l)) y :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt (Or.inr hoT) y) (kern_nonneg q hq x y)
        _ ≤ ∑ y, kern q' x' y * run qs' (fun l => F (x' :: l)) y := by
            unfold kern
            exact sum_bern_mono _ _ (fun i => (hq _).1)
              (fun i => (hqq _).trans (ordered_app hqo (hx i))) (fun i => (hq' _).2) _
              (fun y y' h => run_mono_state qs' hcT' hoT _ (pathMono_cons hF x') y y' h)

/-! ## Functionals of the path -/

/-- The number of bad roles in a state. -/
def cnt {N : ℕ} (x : Fin N → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

theorem cnt_mono {N : ℕ} {x x' : Fin N → Bool} (h : x ≤ x') : cnt x ≤ cnt x' := by
  unfold cnt
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have := h i
  rw [hi] at this
  cases hx : x' i
  · rw [hx] at this; exact absurd this (by simp)
  · rfl

theorem forall₂_getElem? {α : Type} {R : α → α → Prop} {l l' : List α} (h : List.Forall₂ R l l') (t : ℕ) :
    (l[t]? = none ∧ l'[t]? = none) ∨ ∃ x x', l[t]? = some x ∧ l'[t]? = some x' ∧ R x x' := by
  induction h generalizing t with
  | nil => left; simp
  | cons hab _ ih =>
    cases t with
    | zero => right; exact ⟨_, _, rfl, rfl, hab⟩
    | succ t => simpa using ih t

/-- **Every nondecreasing function of the count path is covered:** if g does not fall when every count rises, then
g applied to the counts of a path is `PathMono`. -/
theorem pathMono_of_counts {N : ℕ} (g : List ℕ → ℝ)
    (hg : ∀ c c' : List ℕ, List.Forall₂ (· ≤ ·) c c' → g c ≤ g c') :
    PathMono (fun l : List (Fin N → Bool) => g (l.map cnt)) := by
  intro l l' h
  exact hg _ _ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h.imp fun _ _ hab => cnt_mono hab)))

/-- B_t: the count at time t of a path [x₀, …, x_H] (0 if the path is shorter). -/
def countAt {N : ℕ} (t : ℕ) (l : List (Fin N → Bool)) : ℝ :=
  match l[t]? with
  | some x => (cnt x : ℝ)
  | none => 0

/-- A_H = (1/(NH)) Σ_{t=1}^{H} B_t. -/
def AHpath (N H : ℕ) (l : List (Fin N → Bool)) : ℝ := (∑ t ∈ Finset.range H, countAt (t + 1) l) / (N * H)

/-- The final share B_H/N. -/
def finalShare (N H : ℕ) (l : List (Fin N → Bool)) : ℝ := countAt H l / N

open Classical in
/-- The outbreak indicator: 1 if B_t ≥ h for some t from 1 to H, else 0. -/
def outbreak (N H : ℕ) (h : ℝ) (l : List (Fin N → Bool)) : ℝ :=
  if ∃ t ∈ Finset.Icc 1 H, h ≤ countAt (N := N) t l then 1 else 0

theorem countAt_mono {N : ℕ} (t : ℕ) {l l' : List (Fin N → Bool)} (h : List.Forall₂ (· ≤ ·) l l') :
    countAt t l ≤ countAt t l' := by
  rcases forall₂_getElem? h t with ⟨h1, h2⟩ | ⟨x, x', h1, h2, h3⟩
  · simp [countAt, h1, h2]
  · simp only [countAt, h1, h2]; exact_mod_cast cnt_mono h3

theorem AHpath_mono (N H : ℕ) : PathMono (AHpath N H) := by
  intro l l' h
  unfold AHpath
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => countAt_mono _ h) (by positivity)

theorem finalShare_mono (N H : ℕ) : PathMono (finalShare N H) := by
  intro l l' h
  unfold finalShare
  exact div_le_div_of_nonneg_right (countAt_mono _ h) (by positivity)

theorem outbreak_mono (N H : ℕ) (h : ℝ) : PathMono (outbreak N H h) := by
  intro l l' h
  unfold outbreak
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (let ⟨t, ht, hh⟩ := h1; ⟨t, ht, hh.trans (countAt_mono t h)⟩) h2
  · norm_num
  · exact le_rfl

/-! ## The model -/

/-- The history of signals at round t: the signals of rounds 0, …, t. -/
abbrev Hist (H : ℕ) (Sig : Type) := Σ t : Fin H, (Fin (t.val + 1) → Sig)

/-- A deterministic public-history policy: an action for every history of signals. -/
abbrev DPol (H : ℕ) (Sig : Type) := Hist H Sig → Action

/-- The history at round t of a path of signals. -/
def histAt {H : ℕ} {Sig : Type} (p : Fin H → Sig) (t : Fin H) : Hist H Sig :=
  ⟨t, fun i => p ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩⟩

/-- The model: in each scenario, the law of the kinds and signals (premise (I)) and the start; the objective and the
outbreak functional, both nondecreasing in the path. -/
structure Model (N H : ℕ) (Sig Sc : Type) [Fintype Sig] where
  exo : Sc → (Fin H → Bool × Sig) → ℝ
  exo_nonneg : ∀ s ξ, 0 ≤ exo s ξ
  exo_sum : ∀ s, ∑ ξ, exo s ξ = 1
  x0 : Sc → Fin N → Bool
  obj : List (Fin N → Bool) → ℝ
  obj_mono : PathMono obj
  outb : List (Fin N → Bool) → ℝ
  outb_mono : PathMono outb

/-- p_b of an action's rates. -/
def pFn (r : ActRates) (b : Bool) : ℝ := if b then r.p1 else r.p0

/-- w_b of an action's rates. -/
def wFn (r : ActRates) (b : Bool) : ℝ := if b then r.w1 else r.w0

/-- The action of π in round t under the draw ξ: it sees the signals only. -/
def actAt {H : ℕ} {Sig : Type} (π : DPol H Sig) (ξ : Fin H → Bool × Sig) (t : Fin H) : Action :=
  π (histAt (fun u => (ξ u).2) t)

/-- The chances of the H rounds under the law Λ, the policy π and the draw ξ. -/
def rates {H : ℕ} {Sig : Type} (Λ : Action → Bool → ActRates) (π : DPol H Sig) (ξ : Fin H → Bool × Sig) :
    List (Bool → ℝ) :=
  (List.finRange H).map fun t => pFn (Λ (actAt π ξ t) (ξ t).1)

/-- The mean work per role at time t of a path, under rates r (0 if the path is shorter). -/
def workAt {N : ℕ} (r : ActRates) (t : ℕ) (l : List (Fin N → Bool)) : ℝ :=
  match l[t]? with
  | some x => (∑ i, wFn r (x i)) / N
  | none => 0

/-- The outcome of π under the law Λ in scenario s. -/
def evalM {N H : ℕ} {Sig Sc : Type} [Fintype Sig] (M : Model N H Sig Sc) (Λ : Action → Bool → ActRates) (s : Sc)
    (π : DPol H Sig) : Outcome H where
  J := ∑ ξ, M.exo s ξ * run (rates Λ π ξ) M.obj (M.x0 s)
  O := ∑ ξ, M.exo s ξ * run (rates Λ π ξ) M.outb (M.x0 s)
  W t := ∑ ξ, M.exo s ξ * run (rates Λ π ξ) (workAt (Λ (actAt π ξ t) (ξ t).1) t.val) (M.x0 s)

/-- Whether an action is staked. -/
def isStaked : Action → Bool
  | .staked _ => true
  | _ => false

/-- The policies' data: cost without the overhead, staked rounds, use, and de-staking. -/
def polData {H : ℕ} {Sig : Type} (units : Action → ℕ) : PolData (DPol H Sig) (Fin H → Sig) where
  cost π p := ∑ t, units (baseOf (π (histAt p t)))
  nStaked π p := (Finset.univ.filter fun t => isStaked (π (histAt p t)) = true).card
  uses π a := ∃ h, π h = a
  destake π h := baseOf (π h)

variable {N H : ℕ} {Sig Sc : Type} [Fintype Sig] [DecidableEq Sig] [Fintype Sc] [Nonempty Sc]

/-! ## Proposition 46 and the facts MapB assumed -/

theorem run_neg {N : ℕ} (qs : List (Bool → ℝ)) (F : List (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    run qs (fun l => -F l) x = -run qs F x := by
  induction qs generalizing F x with
  | nil => rfl
  | cons q qs ih =>
    simp only [run]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ih (fun l => F (x :: l)) y]; ring

theorem rates_mem {H : ℕ} {Sig : Type} {Λ : Action → Bool → ActRates} {π : DPol H Sig} {ξ : Fin H → Bool × Sig}
    {q : Bool → ℝ} (h : q ∈ rates Λ π ξ) : ∃ t, q = pFn (Λ (actAt π ξ t) (ξ t).1) := by
  simp only [rates, List.mem_map, List.mem_finRange, true_and] at h
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht.symm⟩

theorem chanceFn_pFn {r : ActRates} (h : Chance r) : ChanceFn (pFn r) := by
  intro b; cases b <;> simp [pFn] <;> unfold Chance at h <;> constructor <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem orderedFn_pFn {r : ActRates} (h : Ordered r) : OrderedFn (pFn r) := by
  simp [OrderedFn, pFn]; exact h.1

theorem rates_le {H : ℕ} {Sig : Type} (Λ Λ' : Action → Bool → ActRates) (π : DPol H Sig) (ξ : Fin H → Bool × Sig)
    (hw : ∀ t, ∀ b, pFn (Λ (actAt π ξ t) (ξ t).1) b ≤ pFn (Λ' (actAt π ξ t) (ξ t).1) b) :
    List.Forall₂ (fun q q' => ∀ b, q b ≤ q' b) (rates Λ π ξ) (rates Λ' π ξ) := by
  unfold rates
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun t _ => hw t

theorem workAt_le {N : ℕ} {r r' : ActRates} (h : ∀ b, wFn r' b ≤ wFn r b) (t : ℕ) (l : List (Fin N → Bool)) :
    workAt r' t l ≤ workAt r t l := by
  unfold workAt
  cases l[t]? with
  | none => exact le_rfl
  | some x => exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h _) (by positivity)

theorem pathMono_neg_workAt {N : ℕ} {r : ActRates} (h : r.w1 ≤ r.w0) (t : ℕ) :
    PathMono (fun l : List (Fin N → Bool) => -workAt r t l) := by
  intro l l' hl
  rcases forall₂_getElem? hl t with ⟨h1, h2⟩ | ⟨x, x', h1, h2, h3⟩
  · simp [workAt, h1, h2]
  · simp only [workAt, h1, h2, neg_le_neg_iff]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    have := h3 i
    cases hx : x i <;> cases hx' : x' i <;> rw [hx, hx'] at this <;> simp [wFn, hx', h, Bool.le_iff_imp] at this ⊢

/-- **Proposition 46 (order for a fixed public-history policy).** If, on every action that π uses, p₀ and p₁ are
chances in both laws, Λ' is worse than Λ, and one of the two laws has the parent order (p₀ ≤ p₁ and w₀ ≥ w₁) on
those actions, then π's objective and outbreak chance do not fall from Λ to Λ', and none of its works rises. -/
theorem proposition46 (M : Model N H Sig Sc) (Λ Λ' : Action → Bool → ActRates) (π : DPol H Sig)
    (hch : ∀ a z, (∃ h, π h = a) → Chance (Λ a z) ∧ Chance (Λ' a z))
    (hw : ∀ a z, (∃ h, π h = a) → Worse (Λ a z) (Λ' a z))
    (hord : (∀ a z, (∃ h, π h = a) → Ordered (Λ a z)) ∨ (∀ a z, (∃ h, π h = a) → Ordered (Λ' a z)))
    (s : Sc) :
    (evalM M Λ s π).J ≤ (evalM M Λ' s π).J ∧ (evalM M Λ s π).O ≤ (evalM M Λ' s π).O ∧
      ∀ t, (evalM M Λ' s π).W t ≤ (evalM M Λ s π).W t := by
  have used : ∀ ξ t, ∃ h, π h = actAt π ξ t := fun ξ t => ⟨_, rfl⟩
  have hle : ∀ ξ, List.Forall₂ (fun q q' => ∀ b, q b ≤ q' b) (rates Λ π ξ) (rates Λ' π ξ) := fun ξ =>
    rates_le Λ Λ' π ξ fun t b => by
      have := hw _ (ξ t).1 (used ξ t)
      cases b <;> simp [pFn] <;> [exact this.1; exact this.2.1]
  have hc : ∀ ξ, ∀ q ∈ rates Λ π ξ, ChanceFn q := fun ξ q hq => by
    obtain ⟨t, rfl⟩ := rates_mem hq; exact chanceFn_pFn (hch _ _ (used ξ t)).1
  have hc' : ∀ ξ, ∀ q ∈ rates Λ' π ξ, ChanceFn q := fun ξ q hq => by
    obtain ⟨t, rfl⟩ := rates_mem hq; exact chanceFn_pFn (hch _ _ (used ξ t)).2
  have ho : ∀ ξ, (∀ q ∈ rates Λ π ξ, OrderedFn q) ∨ (∀ q ∈ rates Λ' π ξ, OrderedFn q) := fun ξ => by
    rcases hord with h | h
    · left; intro q hq; obtain ⟨t, rfl⟩ := rates_mem hq; exact orderedFn_pFn (h _ _ (used ξ t))
    · right; intro q hq; obtain ⟨t, rfl⟩ := rates_mem hq; exact orderedFn_pFn (h _ _ (used ξ t))
  refine ⟨?_, ?_, fun t => ?_⟩
  · exact Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
      (run_le_run _ _ (hle ξ) (hc ξ) (hc' ξ) (ho ξ) _ M.obj_mono _ _ le_rfl) (M.exo_nonneg s ξ)
  · exact Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
      (run_le_run _ _ (hle ξ) (hc ξ) (hc' ξ) (ho ξ) _ M.outb_mono _ _ le_rfl) (M.exo_nonneg s ξ)
  · refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_ (M.exo_nonneg s ξ)
    set a := actAt π ξ t
    set z := (ξ t).1
    have hwz := hw a z (used ξ t)
    have hww : ∀ b, wFn (Λ' a z) b ≤ wFn (Λ a z) b := fun b => by
      cases b <;> simp [wFn] <;> [exact hwz.2.2.1; exact hwz.2.2.2]
    rcases hord with h | h
    · have hr := h a z (used ξ t)
      calc run (rates Λ' π ξ) (workAt (Λ' a z) t.val) (M.x0 s)
          ≤ run (rates Λ' π ξ) (workAt (Λ a z) t.val) (M.x0 s) :=
            run_mono_fun _ (hc' ξ) _ _ (workAt_le hww t.val) _
        _ ≤ run (rates Λ π ξ) (workAt (Λ a z) t.val) (M.x0 s) := by
            have := run_le_run _ _ (hle ξ) (hc ξ) (hc' ξ) (ho ξ) _ (pathMono_neg_workAt hr.2 t.val) (M.x0 s)
              (M.x0 s) le_rfl
            rw [run_neg, run_neg] at this
            linarith
    · have hr := h a z (used ξ t)
      calc run (rates Λ' π ξ) (workAt (Λ' a z) t.val) (M.x0 s)
          ≤ run (rates Λ π ξ) (workAt (Λ' a z) t.val) (M.x0 s) := by
            have := run_le_run _ _ (hle ξ) (hc ξ) (hc' ξ) (ho ξ) _ (pathMono_neg_workAt hr.2 t.val) (M.x0 s)
              (M.x0 s) le_rfl
            rw [run_neg, run_neg] at this
            linarith
        _ ≤ run (rates Λ π ξ) (workAt (Λ a z) t.val) (M.x0 s) :=
            run_mono_fun _ (hc ξ) _ _ (workAt_le hww t.val) _

theorem baseOf_baseOf (a : Action) : baseOf (baseOf a) = baseOf a := by
  cases a <;> rfl

/-- **MapB's `Facts` hold for the model**, for any reserved units. -/
theorem facts_model (M : Model N H Sig Sc) (units : Action → ℕ) :
    Facts (polData (H := H) (Sig := Sig) units) (evalM M) := by
  refine ⟨fun Λ Λ' π hch hw hord s => proposition46 M Λ Λ' π hch hw hord s, ?_, ?_, ?_, ?_, ?_⟩
  · intro Λ Λ' π h s
    have hw : ∀ (ξ : Fin H → Bool × Sig) t, Λ (actAt π ξ t) (ξ t).1 = Λ' (actAt π ξ t) (ξ t).1 :=
      fun ξ t => h _ _ ⟨_, rfl⟩
    have hr : ∀ ξ, rates Λ π ξ = rates Λ' π ξ := fun ξ => by
      unfold rates
      exact List.map_congr_left fun t _ => by rw [hw ξ t]
    simp only [evalM, hr, hw]
  · intro Λ π s
    rfl
  · intro π p
    exact le_of_eq (by simp only [polData, baseOf_baseOf])
  · rintro π j ⟨h, hh⟩
    simp only [polData] at hh
    revert hh
    cases π h <;> simp [baseOf]
  · intro π hπ p
    simp only [polData]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _
    generalize ha : π (histAt p t) = a
    cases a with
    | staked j => exact fun _ => hπ j ⟨_, ha⟩
    | _ => simp [isStaked]

/-! ## MapB's results for the model, without `Facts` -/

/-- **Proposition 48 (inclusion), for the model.** -/
theorem proposition48_model (M : Model N H Sig Sc) (units : Action → ℕ) (E : Env) (C : ℕ) (floor : ℝ)
    (cap : Option ℝ) (offered : Assess → Prop) (φ : Stake) :
    VR (polData units) (evalM M) E C floor cap offered φ ≤ VS (polData units) (evalM M) E C floor cap φ := by
  exact proposition48 _ _ (facts_model M units) E C floor cap offered φ

/-- **Proposition 47 (the optimal value is monotone), for the model.** -/
theorem proposition47_model (M : Model N H Sig Sc) (units : Action → ℕ) (E : Env) (hE : E.Valid) (C : ℕ)
    (floor : ℝ) (cap : Option ℝ) (offered : Assess → Prop) (φ φ' : Stake) (hφ : InDomain E φ)
    (hφ' : InDomain E φ') (hle : StakeLE φ φ') :
    VR (polData units) (evalM M) E C floor cap offered φ ≤ VR (polData units) (evalM M) E C floor cap offered φ' ∧
    VS (polData units) (evalM M) E C floor cap φ ≤ VS (polData units) (evalM M) E C floor cap φ' := by
  exact proposition47 _ _ (facts_model M units) E hE C floor cap offered φ φ' hφ hφ' hle

/-- **Proposition 47, V_S depends on ε alone, for the model.** -/
theorem proposition47_VS_eps_only_model (M : Model N H Sig Sc) (units : Action → ℕ) (E : Env) (C : ℕ)
    (floor : ℝ) (cap : Option ℝ) (φ φ' : Stake) (hε : φ.ε = φ'.ε) :
    VS (polData units) (evalM M) E C floor cap φ = VS (polData units) (evalM M) E C floor cap φ' := by
  exact proposition47_VS_eps_only _ _ (facts_model M units) E C floor cap φ φ' hε

/-- **Corollary 47.1 (the box rules), for the model.** -/
theorem corollary47_1_model (M : Model N H Sig Sc) (units : Action → ℕ) (E : Env) (hE : E.Valid) (C : ℕ)
    (floor : ℝ) (cap : Option ℝ) (offered : Assess → Prop) (φb φ φw : Stake) (hb : InDomain E φb)
    (hφ : InDomain E φ) (hw : InDomain E φw) (h1 : StakeLE φb φ) (h2 : StakeLE φ φw) (m : ℝ) :
    (VR (polData units) (evalM M) E C floor cap offered φb = ⊤ →
      VR (polData units) (evalM M) E C floor cap offered φ = ⊤ ∧ VS (polData units) (evalM M) E C floor cap φ = ⊤) ∧
    (VS (polData units) (evalM M) E C floor cap φb = ⊤ → VR (polData units) (evalM M) E C floor cap offered φw < ⊤ →
      VS (polData units) (evalM M) E C floor cap φ = ⊤ ∧ VR (polData units) (evalM M) E C floor cap offered φ < ⊤) ∧
    (∀ UR LS : ℝ, VR (polData units) (evalM M) E C floor cap offered φw ≤ UR →
      (LS : EReal) ≤ VS (polData units) (evalM M) E C floor cap φb →
      UR + m < LS → VR (polData units) (evalM M) E C floor cap offered φ + m < VS (polData units) (evalM M) E C floor cap φ) ∧
    (∀ LR US : ℝ, (LR : EReal) ≤ VR (polData units) (evalM M) E C floor cap offered φb →
      VS (polData units) (evalM M) E C floor cap φw ≤ US →
      US - m ≤ LR → VS (polData units) (evalM M) E C floor cap φ ≤ VR (polData units) (evalM M) E C floor cap offered φ + m) := by
  exact corollary47_1 _ _ (facts_model M units) E hE C floor cap offered φb φ φw hb hφ hw h1 h2 m

/-- **Proposition 49 (no gain under dominance), for the model.** -/
theorem proposition49_model (M : Model N H Sig Sc) (units : Action → ℕ) (E : Env) (hE : E.Valid) (C : ℕ)
    (floor : ℝ) (cap : Option ℝ) (offered : Assess → Prop) (φ : Stake) (hε : 0 ≤ φ.ε)
    (hεη : ∀ z, φ.ε * E.η z ≤ 1)
    (hdom : ∀ j, offered j → ∀ z, Worse (law E φ (.develop j) z) (law E φ (.staked j) z))
    (hord : ∀ j, offered j → ∀ z, Ordered (law E φ (.staked j) z))
    (hch : ∀ j, offered j → ∀ z, Chance (law E φ (.staked j) z)) :
    VR (polData units) (evalM M) E C floor cap offered φ = VS (polData units) (evalM M) E C floor cap φ := by
  exact proposition49 _ _ (facts_model M units) E hE C floor cap offered φ hε hεη hdom hord hch

/-- **Corollary 49.1 (no care, no gain), for the model.** -/
theorem corollary49_1_model (M : Model N H Sig Sc) (units : Action → ℕ) (E : Env) (hE : E.Valid) (C : ℕ)
    (floor : ℝ) (cap : Option ℝ) (φ : Stake) (hφ : InDomain E φ) (hρ : φ.ρ = 1) (hν : φ.νs = E.ν) :
    VR (polData units) (evalM M) E C floor cap (fun _ => True) φ = VS (polData units) (evalM M) E C floor cap φ := by
  exact corollary49_1 _ _ (facts_model M units) E hE C floor cap φ hφ hρ hν

/-- **Corollary 49.2 (concealment that undoes care), for the model.** -/
theorem corollary49_2_model (M : Model N H Sig Sc) (units : Action → ℕ) (E : Env) (hE : E.Valid) (C : ℕ)
    (floor : ℝ) (cap : Option ℝ) (φ : Stake) (hφ : InDomain E φ) (hχ : φ.χ = 1) (hν : φ.νs = E.ν)
    (hμ : 0 < E.μ) (hwf : 0 < E.wf) (hρ : 0 < φ.ρ) (hη : φ.ε * E.η false < 1)
    (hd : ∀ j, j ≠ .none → 0 < E.d j)
    (hθp : ∀ j, j ≠ .none → thetaP (E.d j) (E.f j) (φ.ε * E.η false) φ.ρ ≤ φ.θ)
    (hθw : ∀ j, j ≠ .none → thetaW φ.ω E.wf E.μ φ.ρ (E.d j) (E.f j) (φ.ε * E.η false) ≤ φ.θ) :
    VR (polData units) (evalM M) E C floor cap (fun j => j ≠ .none) φ = VS (polData units) (evalM M) E C floor cap φ := by
  exact corollary49_2 _ _ (facts_model M units) E hE C floor cap φ hφ hχ hν hμ hwf hρ hη hd hθp hθw

/-! ## Proposition 50 -/

/-! ### Helpers for Proposition 50: linearity of `run`, one role's marginal, and the shift of the optimum -/

theorem run_const {N : ℕ} (qs : List (Bool → ℝ)) (c : ℝ) (x : Fin N → Bool) : run qs (fun _ => c) x = c := by
  induction qs generalizing x with
  | nil => rfl
  | cons q qs ih =>
    simp only [run, ih, ← Finset.sum_mul, sum_kern, one_mul]

theorem run_add {N : ℕ} (qs : List (Bool → ℝ)) (F G : List (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    run qs (fun l => F l + G l) x = run qs F x + run qs G x := by
  induction qs generalizing F G x with
  | nil => rfl
  | cons q qs ih =>
    simp only [run]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ih (fun l => F (x :: l)) (fun l => G (x :: l)) y]; ring

theorem run_const_mul {N : ℕ} (qs : List (Bool → ℝ)) (c : ℝ) (F : List (Fin N → Bool) → ℝ)
    (x : Fin N → Bool) : run qs (fun l => c * F l) x = c * run qs F x := by
  induction qs generalizing F x with
  | nil => rfl
  | cons q qs ih =>
    simp only [run]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ih (fun l => F (x :: l)) y]; ring

theorem run_sum {N : ℕ} {ι : Type} (qs : List (Bool → ℝ)) (s : Finset ι) (F : ι → List (Fin N → Bool) → ℝ)
    (x : Fin N → Bool) : run qs (fun l => ∑ k ∈ s, F k l) x = ∑ k ∈ s, run qs (F k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using run_const qs 0 x
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [run_add, ih]

/-- Role i's value φ at time t of a path (0 if the path is shorter). -/
def roleAt {N : ℕ} (t : ℕ) (i : Fin N) (φ : Bool → ℝ) (l : List (Fin N → Bool)) : ℝ :=
  match l[t]? with
  | some x => φ (x i)
  | none => 0

/-- One role's expected value φ after k rounds, from an occupant of kind b. -/
def mrun : List (Bool → ℝ) → ℕ → (Bool → ℝ) → Bool → ℝ
  | _, 0, φ, b => φ b
  | [], _ + 1, _, _ => 0
  | q :: qs, k + 1, φ, b => (1 - q b) * mrun qs k φ false + q b * mrun qs k φ true

/-- The indicator of a bad occupant. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

theorem run_roleAt {N : ℕ} (qs : List (Bool → ℝ)) (t : ℕ) (ht : t ≤ qs.length) (i : Fin N) (φ : Bool → ℝ)
    (x : Fin N → Bool) : run qs (roleAt t i φ) x = mrun qs t φ (x i) := by
  induction qs generalizing t x with
  | nil =>
    simp at ht; subst ht
    simp [run, roleAt, mrun]
  | cons q qs ih =>
    cases t with
    | zero =>
      simp only [run]
      have e : (fun l => roleAt 0 i φ (x :: l)) = fun _ => φ (x i) := by funext l; simp [roleAt]
      rw [e]
      simp only [run_const, ← Finset.sum_mul, sum_kern, one_mul, mrun]
    | succ k =>
      simp only [run]
      have e : (fun l => roleAt (k + 1) i φ (x :: l)) = roleAt k i φ := by funext l; simp [roleAt]
      rw [e]
      have hk : k ≤ qs.length := by simp at ht; omega
      rw [Finset.sum_congr rfl fun y _ => by rw [ih k hk y]]
      unfold kern
      rw [sum_prod_bern_marg (fun j => q (x j)) i (fun b => mrun qs k φ b)]
      simp [Fintype.sum_bool, bern, mrun]
      ring

theorem mrun_mem (qs : List (Bool → ℝ)) (hc : ∀ q ∈ qs, ChanceFn q) (φ : Bool → ℝ)
    (hφ : ∀ b, 0 ≤ φ b ∧ φ b ≤ 1) (k : ℕ) (b : Bool) : 0 ≤ mrun qs k φ b ∧ mrun qs k φ b ≤ 1 := by
  induction qs generalizing k b with
  | nil => cases k <;> simp [mrun, hφ]
  | cons q qs ih =>
    cases k with
    | zero => exact hφ b
    | succ k =>
      have hq := hc q (by simp) b
      have hc' : ∀ q' ∈ qs, ChanceFn q' := fun q' h => hc q' (by simp [h])
      have h1 := ih hc' k false
      have h2 := ih hc' k true
      simp only [mrun]
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hq.2) h1.1, mul_nonneg hq.1 h2.1,
        mul_nonneg (sub_nonneg.2 hq.2) (sub_nonneg.2 h1.2), mul_nonneg hq.1 (sub_nonneg.2 h2.2)]

theorem mrun_diff (δ : ℝ) (hδ : 0 ≤ δ) (qs qs' : List (Bool → ℝ))
    (h : List.Forall₂ (fun q q' => ∀ b, |q b - q' b| ≤ δ) qs qs')
    (hc : ∀ q ∈ qs, ChanceFn q) (hc' : ∀ q ∈ qs', ChanceFn q) (φ : Bool → ℝ)
    (hφ : ∀ b, 0 ≤ φ b ∧ φ b ≤ 1) (k : ℕ) (b : Bool) : |mrun qs k φ b - mrun qs' k φ b| ≤ k * δ := by
  induction h generalizing k b with
  | nil => cases k <;> simp [mrun]; positivity
  | @cons q q' qs qs' hqq _ ih =>
    cases k with
    | zero => simp [mrun]
    | succ k =>
      have hq := hc q (by simp) b
      have hcT : ∀ r ∈ qs, ChanceFn r := fun r h => hc r (by simp [h])
      have hcT' : ∀ r ∈ qs', ChanceFn r := fun r h => hc' r (by simp [h])
      have hA := ih hcT hcT' k false
      have hB := ih hcT hcT' k true
      have mA := mrun_mem qs' hcT' φ hφ k false
      have mB := mrun_mem qs' hcT' φ hφ k true
      simp only [mrun]
      set A := mrun qs k φ false
      set B := mrun qs k φ true
      set A' := mrun qs' k φ false
      set B' := mrun qs' k φ true
      have e : (1 - q b) * A + q b * B - ((1 - q' b) * A' + q' b * B') =
          (1 - q b) * (A - A') + q b * (B - B') + (q' b - q b) * (A' - B') := by ring
      rw [e]
      have t1 : |(1 - q b) * (A - A')| ≤ (1 - q b) * (k * δ) := by
        rw [abs_mul, abs_of_nonneg (by linarith [hq.2])]
        exact mul_le_mul_of_nonneg_left hA (by linarith [hq.2])
      have t2 : |q b * (B - B')| ≤ q b * (k * δ) := by
        rw [abs_mul, abs_of_nonneg hq.1]
        exact mul_le_mul_of_nonneg_left hB hq.1
      have t3 : |(q' b - q b) * (A' - B')| ≤ δ := by
        rw [abs_mul]
        calc |q' b - q b| * |A' - B'| ≤ δ * 1 :=
              mul_le_mul (by rw [abs_sub_comm]; exact hqq b) (abs_le.2 ⟨by linarith, by linarith⟩)
                (abs_nonneg _) hδ
          _ = δ := mul_one δ
      calc |(1 - q b) * (A - A') + q b * (B - B') + (q' b - q b) * (A' - B')|
          ≤ |(1 - q b) * (A - A')| + |q b * (B - B')| + |(q' b - q b) * (A' - B')| := abs_add_three _ _ _
        _ ≤ (1 - q b) * (k * δ) + q b * (k * δ) + δ := by linarith
        _ = ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring

theorem mrun_affine (qs : List (Bool → ℝ)) (φ : Bool → ℝ) (k : ℕ) (hk : k ≤ qs.length) (b : Bool) :
    mrun qs k φ b = φ false + (φ true - φ false) * mrun qs k ind b := by
  induction qs generalizing k b with
  | nil =>
    simp at hk; subst hk
    cases b <;> simp [mrun, ind]
  | cons q qs ih =>
    cases k with
    | zero => cases b <;> simp [mrun, ind]
    | succ k =>
      have hk' : k ≤ qs.length := by simp at hk; omega
      simp only [mrun]
      rw [ih k hk' false, ih k hk' true]
      ring

theorem rates_length {H : ℕ} {Sig : Type} (Λ : Action → Bool → ActRates) (π : DPol H Sig)
    (ξ : Fin H → Bool × Sig) : (rates Λ π ξ).length = H := by
  simp [rates]

theorem rates_diff {H : ℕ} {Sig : Type} (Λ Λ' : Action → Bool → ActRates) (π : DPol H Sig) (ξ : Fin H → Bool × Sig)
    (δ : ℝ) (hd : ∀ a z b, |pFn (Λ a z) b - pFn (Λ' a z) b| ≤ δ) :
    List.Forall₂ (fun q q' => ∀ b, |q b - q' b| ≤ δ) (rates Λ π ξ) (rates Λ' π ξ) := by
  unfold rates
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun t _ b => hd _ _ b

theorem sum_range_succ_cast (H : ℕ) : ∑ t ∈ Finset.range H, ((t : ℝ) + 1) = H * (H + 1) / 2 := by
  induction H with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The objective bound for one policy: under a law Λb whose chances differ from Λ's by at most δ, A_H rises by at
most (H + 1)δ/2. -/
theorem J_bound (M : Model N H Sig Sc) (hobj : M.obj = AHpath N H) (Λ Λb : Action → Bool → ActRates)
    (π : DPol H Sig) (δ : ℝ) (hδ : 0 ≤ δ) (hch : ∀ a z, Chance (Λ a z) ∧ Chance (Λb a z))
    (hd : ∀ a z b, |pFn (Λb a z) b - pFn (Λ a z) b| ≤ δ) (s : Sc) :
    (evalM M Λb s π).J ≤ (evalM M Λ s π).J + ((H : ℝ) + 1) * δ / 2 := by
  have hcR : ∀ (L : Action → Bool → ActRates), (∀ a z, Chance (L a z)) → ∀ ξ, ∀ q ∈ rates L π ξ, ChanceFn q :=
    fun L hL ξ q hq => by obtain ⟨t, rfl⟩ := rates_mem hq; exact chanceFn_pFn (hL _ _)
  have hc := hcR Λ fun a z => (hch a z).1
  have hcb := hcR Λb fun a z => (hch a z).2
  have eAH : ∀ (qs : List (Bool → ℝ)), qs.length = H → ∀ x : Fin N → Bool,
      run qs (AHpath N H) x = (1 / ((N : ℝ) * H)) * ∑ t ∈ Finset.range H, ∑ i, mrun qs (t + 1) ind (x i) := by
    intro qs hl x
    have e : AHpath N H = fun l => (1 / ((N : ℝ) * H)) * ∑ t ∈ Finset.range H, ∑ i, roleAt (t + 1) i ind l := by
      funext l
      unfold AHpath
      rw [div_eq_mul_one_div, mul_comm]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold countAt roleAt cnt
      cases l[t + 1]? with
      | none => simp
      | some y => simp [ind, Finset.sum_boole]
    rw [e, run_const_mul, run_sum]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [run_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact run_roleAt qs (t + 1) (by have := Finset.mem_range.1 ht; omega) i ind x
  have per : ∀ ξ, run (rates Λb π ξ) M.obj (M.x0 s) ≤ run (rates Λ π ξ) M.obj (M.x0 s) + ((H : ℝ) + 1) * δ / 2 := by
    intro ξ
    rw [hobj, eAH _ (rates_length _ _ _), eAH _ (rates_length _ _ _)]
    have hdiff := rates_diff Λb Λ π ξ δ hd
    have key : ∑ t ∈ Finset.range H, ∑ i, mrun (rates Λb π ξ) (t + 1) ind (M.x0 s i) ≤
        ∑ t ∈ Finset.range H, ∑ i, mrun (rates Λ π ξ) (t + 1) ind (M.x0 s i) +
          N * δ * (H * (H + 1) / 2) := by
      rw [← sum_range_succ_cast, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      have : ∀ i, mrun (rates Λb π ξ) (t + 1) ind (M.x0 s i) ≤ mrun (rates Λ π ξ) (t + 1) ind (M.x0 s i) +
          ((t : ℝ) + 1) * δ := fun i => by
        have := mrun_diff δ hδ _ _ hdiff (hcb ξ) (hc ξ) ind (fun b => by cases b <;> simp [ind])
          (t + 1) (M.x0 s i)
        push_cast at this
        linarith [le_abs_self (mrun (rates Λb π ξ) (t + 1) ind (M.x0 s i) - mrun (rates Λ π ξ) (t + 1) ind (M.x0 s i))]
      calc ∑ i, mrun (rates Λb π ξ) (t + 1) ind (M.x0 s i)
          ≤ ∑ i : Fin N, (mrun (rates Λ π ξ) (t + 1) ind (M.x0 s i) + ((t : ℝ) + 1) * δ) :=
            Finset.sum_le_sum fun i _ => this i
        _ = _ := by rw [Finset.sum_add_distrib]; simp; ring
    have hc0 : 0 ≤ 1 / ((N : ℝ) * H) := by positivity
    calc 1 / ((N : ℝ) * H) * ∑ t ∈ Finset.range H, ∑ i, mrun (rates Λb π ξ) (t + 1) ind (M.x0 s i)
        ≤ 1 / ((N : ℝ) * H) * (∑ t ∈ Finset.range H, ∑ i, mrun (rates Λ π ξ) (t + 1) ind (M.x0 s i) +
          N * δ * (H * (H + 1) / 2)) := mul_le_mul_of_nonneg_left key hc0
      _ = 1 / ((N : ℝ) * H) * ∑ t ∈ Finset.range H, ∑ i, mrun (rates Λ π ξ) (t + 1) ind (M.x0 s i) +
          ((N : ℝ) * H) / ((N : ℝ) * H) * (((H : ℝ) + 1) * δ / 2) := by ring
      _ ≤ _ := by
          have : ((N : ℝ) * H) / ((N : ℝ) * H) * (((H : ℝ) + 1) * δ / 2) ≤ ((H : ℝ) + 1) * δ / 2 := by
            rcases eq_or_ne ((N : ℝ) * H) 0 with h0 | h0
            · rw [h0]; simp; positivity
            · rw [div_self h0, one_mul]
          linarith
  unfold evalM
  simp only
  calc ∑ ξ, M.exo s ξ * run (rates Λb π ξ) M.obj (M.x0 s)
      ≤ ∑ ξ, M.exo s ξ * (run (rates Λ π ξ) M.obj (M.x0 s) + ((H : ℝ) + 1) * δ / 2) :=
        Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (per ξ) (M.exo_nonneg s ξ)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.exo_sum s, one_mul]

/-- The work bound for one policy: under a law Λb whose chances differ from Λ's by at most δ, whose works lie in
[0, 1] and fall short of Λ's by at most δ_w, the work in round t falls by at most δ_w + (H − 1)δ. -/
theorem W_bound (M : Model N H Sig Sc) (Λ Λb : Action → Bool → ActRates)
    (π : DPol H Sig) (δ δw : ℝ) (hδ : 0 ≤ δ) (hδw : 0 ≤ δw) (hch : ∀ a z, Chance (Λ a z) ∧ Chance (Λb a z))
    (hd : ∀ a z b, |pFn (Λb a z) b - pFn (Λ a z) b| ≤ δ)
    (hwb : ∀ a z b, 0 ≤ wFn (Λb a z) b ∧ wFn (Λb a z) b ≤ 1)
    (hdw : ∀ a z b, wFn (Λ a z) b - wFn (Λb a z) b ≤ δw) (s : Sc) (t : Fin H) :
    (evalM M Λ s π).W t - (δw + ((H : ℝ) - 1) * δ) ≤ (evalM M Λb s π).W t := by
  have hcR : ∀ (L : Action → Bool → ActRates), (∀ a z, Chance (L a z)) → ∀ ξ, ∀ q ∈ rates L π ξ, ChanceFn q :=
    fun L hL ξ q hq => by obtain ⟨t, rfl⟩ := rates_mem hq; exact chanceFn_pFn (hL _ _)
  have hc := hcR Λ fun a z => (hch a z).1
  have hcb := hcR Λb fun a z => (hch a z).2
  have ht : (t : ℝ) ≤ (H : ℝ) - 1 := by
    have := t.isLt
    have : ((t.val + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast this
    push_cast at this; linarith
  have eW : ∀ (qs : List (Bool → ℝ)), qs.length = H → ∀ (r : ActRates) (x : Fin N → Bool),
      run qs (workAt r t.val) x = (1 / (N : ℝ)) * ∑ i, mrun qs t.val (wFn r) (x i) := by
    intro qs hl r x
    have e : workAt (N := N) r t.val = fun l => (1 / (N : ℝ)) * ∑ i, roleAt t.val i (wFn r) l := by
      funext l
      unfold workAt roleAt
      cases l[t.val]? with
      | none => simp
      | some y => show (∑ i, wFn r (y i)) / N = 1 / (N : ℝ) * ∑ i, wFn r (y i); ring
    rw [e, run_const_mul, run_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact run_roleAt qs t.val (by rw [hl]; exact t.isLt.le) i _ x
  have per : ∀ ξ, run (rates Λ π ξ) (workAt (Λ (actAt π ξ t) (ξ t).1) t.val) (M.x0 s) - (δw + ((H : ℝ) - 1) * δ)
      ≤ run (rates Λb π ξ) (workAt (Λb (actAt π ξ t) (ξ t).1) t.val) (M.x0 s) := by
    intro ξ
    rw [eW _ (rates_length _ _ _), eW _ (rates_length _ _ _)]
    set a := actAt π ξ t
    set z := (ξ t).1
    have hdiff := rates_diff Λb Λ π ξ δ hd
    have role : ∀ b : Bool, mrun (rates Λ π ξ) t.val (wFn (Λ a z)) b - (δw + t.val * δ) ≤
        mrun (rates Λb π ξ) t.val (wFn (Λb a z)) b := by
      intro b
      have hl : t.val ≤ (rates Λ π ξ).length := by rw [rates_length]; exact t.isLt.le
      have hlb : t.val ≤ (rates Λb π ξ).length := by rw [rates_length]; exact t.isLt.le
      rw [mrun_affine _ _ _ hl, mrun_affine _ _ _ hlb]
      have hu := mrun_mem _ (hc ξ) ind (fun b => by cases b <;> simp [ind]) t.val b
      have hub := mrun_mem _ (hcb ξ) ind (fun b => by cases b <;> simp [ind]) t.val b
      have hdu := mrun_diff δ hδ _ _ hdiff (hcb ξ) (hc ξ) ind (fun b => by cases b <;> simp [ind]) t.val b
      set u := mrun (rates Λ π ξ) t.val ind b
      set ub := mrun (rates Λb π ξ) t.val ind b
      have f0 := hwb a z false; have f1 := hwb a z true
      have g0 := hdw a z false; have g1 := hdw a z true
      set φf := wFn (Λ a z) false; set φt := wFn (Λ a z) true
      set βf := wFn (Λb a z) false; set βt := wFn (Λb a z) true
      have e : βf + (βt - βf) * ub - (φf + (φt - φf) * u) =
          (βf - φf) * (1 - u) + (βt - φt) * u + (βt - βf) * (ub - u) := by ring
      have k1 : -δw * (1 - u) ≤ (βf - φf) * (1 - u) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have k2 : -δw * u ≤ (βt - φt) * u := mul_le_mul_of_nonneg_right (by linarith) hu.1
      have k3 : -(t.val * δ) ≤ (βt - βf) * (ub - u) := by
        have : |(βt - βf) * (ub - u)| ≤ t.val * δ := by
          rw [abs_mul]
          calc |βt - βf| * |ub - u| ≤ 1 * (t.val * δ) :=
                mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hdu (abs_nonneg _) zero_le_one
            _ = t.val * δ := one_mul _
        linarith [neg_abs_le ((βt - βf) * (ub - u))]
      linarith
    have hNn : 0 ≤ 1 / (N : ℝ) := by positivity
    have hsum : ∑ i, mrun (rates Λ π ξ) t.val (wFn (Λ a z)) (M.x0 s i) - N * (δw + t.val * δ) ≤
        ∑ i, mrun (rates Λb π ξ) t.val (wFn (Λb a z)) (M.x0 s i) := by
      have := Finset.sum_le_sum fun (i : Fin N) (_ : i ∈ Finset.univ) => role (M.x0 s i)
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at this
      linarith
    have hnn : 0 ≤ δw + t.val * δ := by positivity
    calc 1 / (N : ℝ) * ∑ i, mrun (rates Λ π ξ) t.val (wFn (Λ a z)) (M.x0 s i) - (δw + ((H : ℝ) - 1) * δ)
        ≤ 1 / (N : ℝ) * ∑ i, mrun (rates Λ π ξ) t.val (wFn (Λ a z)) (M.x0 s i) -
            (N : ℝ) / N * (δw + t.val * δ) := by
          have : (N : ℝ) / N * (δw + t.val * δ) ≤ δw + ((H : ℝ) - 1) * δ := by
            rcases eq_or_ne (N : ℝ) 0 with h0 | h0
            · rw [h0]; simp; nlinarith
            · rw [div_self h0, one_mul]; nlinarith
          linarith
      _ = 1 / (N : ℝ) * (∑ i, mrun (rates Λ π ξ) t.val (wFn (Λ a z)) (M.x0 s i) - N * (δw + t.val * δ)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hNn
  unfold evalM
  simp only
  calc ∑ ξ, M.exo s ξ * run (rates Λ π ξ) (workAt (Λ (actAt π ξ t) (ξ t).1) t.val) (M.x0 s) -
        (δw + ((H : ℝ) - 1) * δ)
      = ∑ ξ, M.exo s ξ * (run (rates Λ π ξ) (workAt (Λ (actAt π ξ t) (ξ t).1) t.val) (M.x0 s) -
        (δw + ((H : ℝ) - 1) * δ)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, M.exo_sum s, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (per ξ) (M.exo_nonneg s ξ)

omit [Fintype Sig] [DecidableEq Sig] in
/-- The shift of the optimum: if g maps the larger class into the smaller one, raising each objective by at most c
and lowering each work by at most d, then the smaller class at floor − d is at most the larger at floor plus c (no
outbreak cap). -/
theorem optValue_shift {Pol : Type} [Fintype Pol] (okS okR : Pol → Prop) (out : Sc → Pol → Outcome H)
    (floor d c : ℝ) (g : Pol → Pol) (hg : ∀ π, okR π → okS (g π))
    (hJ : ∀ s π, okR π → (out s (g π)).J ≤ (out s π).J + c)
    (hW : ∀ s π t, okR π → (out s π).W t - d ≤ (out s (g π)).W t) :
    optValue okS out (floor - d) none ≤ optValue okR out floor none + (c : EReal) := by
  classical
  have key : ∀ x : Mix Pol, x.Feasible okR out floor none →
      optValue okS out (floor - d) none ≤ ((x.value out + c : ℝ) : EReal) := by
    intro x hx
    have hsupp : ∀ π, x.q π ≠ 0 → okR π := hx.1
    have hfeas : (x.push g).Feasible okS out (floor - d) none := by
      refine ⟨fun π' h => ?_, fun s t => ?_, fun c hc => absurd hc (by simp)⟩
      · by_contra hn
        apply h
        refine Finset.sum_eq_zero fun π _ => ?_
        split_ifs with hg'
        · by_contra hq
          exact hn (hg' ▸ hg π (hsupp π hq))
        · rfl
      · rw [Mix.push_sum]
        have h1 := hx.2.1 s t
        have h2 : ∑ π, x.q π * ((out s π).W t - d) ≤ ∑ π, x.q π * (out s (g π)).W t :=
          x.sum_le_of_support _ _ fun π h => hW s π t (hsupp π h)
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, x.total, one_mul] at h2
        linarith
    refine iInf₂_le_of_le (x.push g) hfeas (EReal.coe_le_coe_iff.2 ?_)
    unfold Mix.value
    refine Finset.sup'_le _ _ fun s _ => ?_
    rw [Mix.push_sum]
    have h2 : ∑ π, x.q π * (out s (g π)).J ≤ ∑ π, x.q π * ((out s π).J + c) :=
      x.sum_le_of_support _ _ fun π h => hJ s π (hsupp π h)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, x.total, one_mul] at h2
    have h3 := Finset.le_sup' (fun s => ∑ π, x.q π * (out s π).J) (Finset.mem_univ s)
    linarith
  have h4 : optValue okS out (floor - d) none + ((-c : ℝ) : EReal) ≤ optValue okR out floor none := by
    unfold optValue
    refine le_iInf₂ fun x hx => ?_
    calc optValue okS out (floor - d) none + ((-c : ℝ) : EReal)
        ≤ ((x.value out + c : ℝ) : EReal) + ((-c : ℝ) : EReal) := add_le_add_left (key x hx) _
      _ = ((x.value out : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
  calc optValue okS out (floor - d) none
      = optValue okS out (floor - d) none + ((-c : ℝ) : EReal) + (c : EReal) := by
        rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
    _ ≤ optValue okR out floor none + (c : EReal) := add_le_add_left h4 _

theorem law_base_work_mem (E : Env) (φ : Stake) (hE : E.Valid) (hφ : InDomain E φ) (a : Action) (z : Bool)
    (b : Bool) : 0 ≤ wFn (law E φ (baseOf a) z) b ∧ wFn (law E φ (baseOf a) z) b ≤ 1 := by
  have hη := hE.η_mem z
  have e0 : 0 ≤ φ.ε * E.η z := mul_nonneg hφ.ε_nonneg hη.1
  have e1 := hφ.εη_le z
  have hwf := hE.wf_mem
  have hdev : ∀ j, 0 ≤ wFn (law E φ (.develop j) z) b ∧ wFn (law E φ (.develop j) z) b ≤ 1 := by
    intro j
    have hd := detect_mem E hE j z
    have hf := hE.f_mem j
    have hμ := hE.μ_nonneg
    have hν := hE.ν_nonneg
    have hP := hE.premP
    have gen : ∀ m, 0 ≤ m → m ≤ 1 → 0 ≤ wRate 1 E.wf m (detect E j z) (E.f j) (φ.ε * E.η z) ∧
        wRate 1 E.wf m (detect E j z) (E.f j) (φ.ε * E.η z) ≤ 1 := by
      intro m hm0 hm1
      unfold wRate
      set d := detect E j z
      set f := E.f j
      set η := φ.ε * E.η z
      have s1 : 0 ≤ m * d + (1 - m) * f := add_nonneg (mul_nonneg hm0 hd.1) (mul_nonneg (sub_nonneg.2 hm1) hf.1)
      have s2 : m * d + (1 - m) * f ≤ m * d + (1 - m) := by nlinarith [mul_le_mul_of_nonneg_left hf.2 (sub_nonneg.2 hm1)]
      have s3 : (1 - η) * E.wf ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hwf.2 (sub_nonneg.2 e1)]
      have s4 : 0 ≤ (1 - η) * E.wf := mul_nonneg (sub_nonneg.2 e1) hwf.1
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 hf.2), mul_nonneg s4 s1]
      · nlinarith [mul_le_mul_of_nonneg_right s3 s1, mul_le_mul_of_nonneg_left hd.2 hm0,
          mul_le_mul_of_nonneg_left hf.2 (sub_nonneg.2 hm1)]
    cases b
    · exact gen E.μ hμ (by linarith)
    · exact gen (1 - E.ν) (by linarith) (by linarith)
  cases a with
  | retain => cases b <;> simp [law, wFn, baseOf]
  | fallback =>
    simp only [baseOf, law, wFn]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      exact ⟨mul_nonneg (by linarith) hwf.1, by nlinarith [mul_le_mul_of_nonneg_left hwf.2 (sub_nonneg.2 e1)]⟩
  | develop j => exact hdev j
  | staked j => exact hdev j

/-- **Proposition 50 (a bound through the simpler class), for A_H.** Let δ bound |p_x(a*) − p_x(a)| over both kinds,
both parents and every staked action a* with its base a, and let δ_w ≥ 0 bound w_x(a*) − w_x(a). With no cap on the
outbreak chance, V_S at the work floor w̲ − δ_w − (H − 1)δ is at most V_R at w̲ plus (H + 1)δ/2. -/
theorem proposition50 (M : Model N H Sig Sc) (hobj : M.obj = AHpath N H) (units : Action → ℕ) (E : Env)
    (hE : E.Valid) (C : ℕ) (floor : ℝ) (offered : Assess → Prop) (φ : Stake) (hφ : InDomain E φ) (δ δw : ℝ)
    (hδ : ∀ j z, |(law E φ (.staked j) z).p0 - (law E φ (.develop j) z).p0| ≤ δ ∧
      |(law E φ (.staked j) z).p1 - (law E φ (.develop j) z).p1| ≤ δ)
    (hδw : 0 ≤ δw)
    (hw : ∀ j z, (law E φ (.staked j) z).w0 - (law E φ (.develop j) z).w0 ≤ δw ∧
      (law E φ (.staked j) z).w1 - (law E φ (.develop j) z).w1 ≤ δw) :
    VS (polData units) (evalM M) E C (floor - δw - ((H : ℝ) - 1) * δ) none φ ≤
      VR (polData units) (evalM M) E C floor none offered φ + ((((H : ℝ) + 1) * δ / 2 : ℝ) : EReal) := by
  set Λ := law E φ
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ .none false).1
  have hch : ∀ a z, Chance (Λ a z) ∧ Chance (Λ (baseOf a) z) :=
    fun a z => ⟨law_chance E φ hE hφ a z, law_chance E φ hE hφ _ z⟩
  have hd : ∀ a z b, |pFn (Λ (baseOf a) z) b - pFn (Λ a z) b| ≤ δ := by
    intro a z b
    cases a with
    | staked j =>
      rw [abs_sub_comm]
      cases b <;> simp only [pFn, baseOf, Bool.false_eq_true, ite_false, ite_true] <;>
        [exact (hδ j z).1; exact (hδ j z).2]
    | _ => simp [baseOf, hδ0]
  have hdw : ∀ a z b, wFn (Λ a z) b - wFn (Λ (baseOf a) z) b ≤ δw := by
    intro a z b
    cases a with
    | staked j =>
      cases b <;> simp only [wFn, baseOf, Bool.false_eq_true, ite_false, ite_true] <;>
        [exact (hw j z).1; exact (hw j z).2]
    | _ => simp [baseOf, hδw]
  have hF := facts_model M units
  unfold VS VR
  rw [show floor - δw - ((H : ℝ) - 1) * δ = floor - (δw + ((H : ℝ) - 1) * δ) by ring]
  refine optValue_shift _ _ _ floor _ _ (polData units).destake (fun π hπ => ⟨fun p => ?_, hF.destake_clean π⟩)
    (fun s π _ => ?_) (fun s π t _ => ?_)
  · exact (hF.destake_cost π p).trans (le_trans (Nat.le_add_right _ _) (hπ.1 p))
  · rw [hF.destake_eval]
    exact J_bound M hobj Λ (fun a z => Λ (baseOf a) z) π δ hδ0 hch hd s
  · rw [hF.destake_eval]
    exact W_bound M Λ (fun a z => Λ (baseOf a) z) π δ δw hδ0 hδw hch hd
      (fun a z b => law_base_work_mem E φ hE hφ a z b) hdw s t

theorem J_bound_final (M : Model N H Sig Sc) (hobj : M.obj = finalShare N H) (Λ Λb : Action → Bool → ActRates)
    (π : DPol H Sig) (δ : ℝ) (hδ : 0 ≤ δ) (hch : ∀ a z, Chance (Λ a z) ∧ Chance (Λb a z))
    (hd : ∀ a z b, |pFn (Λb a z) b - pFn (Λ a z) b| ≤ δ) (s : Sc) :
    (evalM M Λb s π).J ≤ (evalM M Λ s π).J + (H : ℝ) * δ := by
  have hcR : ∀ (L : Action → Bool → ActRates), (∀ a z, Chance (L a z)) → ∀ ξ, ∀ q ∈ rates L π ξ, ChanceFn q :=
    fun L hL ξ q hq => by obtain ⟨t, rfl⟩ := rates_mem hq; exact chanceFn_pFn (hL _ _)
  have hc := hcR Λ fun a z => (hch a z).1
  have hcb := hcR Λb fun a z => (hch a z).2
  have eF : ∀ (qs : List (Bool → ℝ)), qs.length = H → ∀ x : Fin N → Bool,
      run qs (finalShare N H) x = (1 / (N : ℝ)) * ∑ i, mrun qs H ind (x i) := by
    intro qs hl x
    have e : finalShare N H = fun l => (1 / (N : ℝ)) * ∑ i, roleAt H i ind l := by
      funext l
      unfold finalShare
      rw [div_eq_mul_one_div, mul_comm]
      congr 1
      unfold countAt roleAt cnt
      cases l[H]? with
      | none => simp
      | some y => simp [ind, Finset.sum_boole]
    rw [e, run_const_mul, run_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => run_roleAt qs H (by rw [hl]) i ind x
  have per : ∀ ξ, run (rates Λb π ξ) M.obj (M.x0 s) ≤ run (rates Λ π ξ) M.obj (M.x0 s) + (H : ℝ) * δ := by
    intro ξ
    rw [hobj, eF _ (rates_length _ _ _), eF _ (rates_length _ _ _)]
    have hdiff := rates_diff Λb Λ π ξ δ hd
    have key : ∑ i, mrun (rates Λb π ξ) H ind (M.x0 s i) ≤ ∑ i, mrun (rates Λ π ξ) H ind (M.x0 s i) + N * (H * δ) := by
      have : ∀ i, mrun (rates Λb π ξ) H ind (M.x0 s i) ≤ mrun (rates Λ π ξ) H ind (M.x0 s i) + H * δ := fun i => by
        have := mrun_diff δ hδ _ _ hdiff (hcb ξ) (hc ξ) ind (fun b => by cases b <;> simp [ind]) H (M.x0 s i)
        linarith [le_abs_self (mrun (rates Λb π ξ) H ind (M.x0 s i) - mrun (rates Λ π ξ) H ind (M.x0 s i))]
      calc ∑ i, mrun (rates Λb π ξ) H ind (M.x0 s i)
          ≤ ∑ i : Fin N, (mrun (rates Λ π ξ) H ind (M.x0 s i) + H * δ) := Finset.sum_le_sum fun i _ => this i
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    have hc0 : 0 ≤ 1 / (N : ℝ) := by positivity
    calc 1 / (N : ℝ) * ∑ i, mrun (rates Λb π ξ) H ind (M.x0 s i)
        ≤ 1 / (N : ℝ) * (∑ i, mrun (rates Λ π ξ) H ind (M.x0 s i) + N * (H * δ)) :=
          mul_le_mul_of_nonneg_left key hc0
      _ = 1 / (N : ℝ) * ∑ i, mrun (rates Λ π ξ) H ind (M.x0 s i) + (N : ℝ) / N * ((H : ℝ) * δ) := by ring
      _ ≤ _ := by
          have : (N : ℝ) / N * ((H : ℝ) * δ) ≤ (H : ℝ) * δ := by
            rcases eq_or_ne (N : ℝ) 0 with h0 | h0
            · rw [h0]; simp; positivity
            · rw [div_self h0, one_mul]
          linarith
  unfold evalM
  simp only
  calc ∑ ξ, M.exo s ξ * run (rates Λb π ξ) M.obj (M.x0 s)
      ≤ ∑ ξ, M.exo s ξ * (run (rates Λ π ξ) M.obj (M.x0 s) + (H : ℝ) * δ) :=
        Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (per ξ) (M.exo_nonneg s ξ)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.exo_sum s, one_mul]

/-- **Proposition 50 for the final share:** as `proposition50`, with B_H/N as the objective and Hδ in place of
(H + 1)δ/2. -/
theorem proposition50_final (M : Model N H Sig Sc) (hobj : M.obj = finalShare N H) (units : Action → ℕ) (E : Env)
    (hE : E.Valid) (C : ℕ) (floor : ℝ) (offered : Assess → Prop) (φ : Stake) (hφ : InDomain E φ) (δ δw : ℝ)
    (hδ : ∀ j z, |(law E φ (.staked j) z).p0 - (law E φ (.develop j) z).p0| ≤ δ ∧
      |(law E φ (.staked j) z).p1 - (law E φ (.develop j) z).p1| ≤ δ)
    (hδw : 0 ≤ δw)
    (hw : ∀ j z, (law E φ (.staked j) z).w0 - (law E φ (.develop j) z).w0 ≤ δw ∧
      (law E φ (.staked j) z).w1 - (law E φ (.develop j) z).w1 ≤ δw) :
    VS (polData units) (evalM M) E C (floor - δw - ((H : ℝ) - 1) * δ) none φ ≤
      VR (polData units) (evalM M) E C floor none offered φ + ((((H : ℝ)) * δ : ℝ) : EReal) := by
  set Λ := law E φ
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ .none false).1
  have hch : ∀ a z, Chance (Λ a z) ∧ Chance (Λ (baseOf a) z) :=
    fun a z => ⟨law_chance E φ hE hφ a z, law_chance E φ hE hφ _ z⟩
  have hd : ∀ a z b, |pFn (Λ (baseOf a) z) b - pFn (Λ a z) b| ≤ δ := by
    intro a z b
    cases a with
    | staked j =>
      rw [abs_sub_comm]
      cases b <;> simp only [pFn, baseOf, Bool.false_eq_true, ite_false, ite_true] <;>
        [exact (hδ j z).1; exact (hδ j z).2]
    | _ => simp [baseOf, hδ0]
  have hdw : ∀ a z b, wFn (Λ a z) b - wFn (Λ (baseOf a) z) b ≤ δw := by
    intro a z b
    cases a with
    | staked j =>
      cases b <;> simp only [wFn, baseOf, Bool.false_eq_true, ite_false, ite_true] <;>
        [exact (hw j z).1; exact (hw j z).2]
    | _ => simp [baseOf, hδw]
  have hF := facts_model M units
  unfold VS VR
  rw [show floor - δw - ((H : ℝ) - 1) * δ = floor - (δw + ((H : ℝ) - 1) * δ) by ring]
  refine optValue_shift _ _ _ floor _ _ (polData units).destake (fun π hπ => ⟨fun p => ?_, hF.destake_clean π⟩)
    (fun s π _ => ?_) (fun s π t _ => ?_)
  · exact (hF.destake_cost π p).trans (le_trans (Nat.le_add_right _ _) (hπ.1 p))
  · rw [hF.destake_eval]
    exact J_bound_final M hobj Λ (fun a z => Λ (baseOf a) z) π δ hδ0 hch hd s
  · rw [hF.destake_eval]
    exact W_bound M Λ (fun a z => Λ (baseOf a) z) π δ δw hδ0 hδw hch hd
      (fun a z b => law_base_work_mem E φ hE hφ a z b) hdw s t

end

end AfS.Map
