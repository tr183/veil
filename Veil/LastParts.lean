/-
veil: release 57, numbered results of Section 12 that were still in part (Propositions 12.3(1), 12.21(3)(a), 12.21(5),
and 12.22(1)). PROOFS, 23 December 2026.
The statements are those of statements/LastParts_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Bottleneck
import Veil.JointDraws
import Veil.Kernel
import Veil.KernelCases
import Veil.KernelLimits
import Veil.LedgerSpace
import Veil.Panels3
import Veil.Substitution

/-!
# Veil.LastParts: numbered results of Section 12 that were still in part

1. Proposition 12.3(1), "a maximum flow finds the assignment or a set that fails". `augment` and `greatest_flow`, for
   any finite network with whole capacities; `max_flow_finds` and `assignment_iff_value`, for obligations and slots.
2. Proposition 12.21(3)(a), an excess with a finding that comes up to `d` rounds after its round. `late_excess` (from
   `late_excess_le`), `late_excess_harm`, `late_excess_over_lives`; and `late_excess_hidden`, what is left if a draw
   counts as past only once its finding is out.
3. Proposition 12.21(5), domain checks before the step. `domain_checked`, for any step function; `checked_kernel`,
   `checked_limits`, and `checked_cases`, for the kernels of Section 12.4 with their four properties; `message_checked`
   and `event_read`, for messages whose numbers are text.
4. Proposition 12.22(1), seats that read. `signed_one_run`, `acted_within_allowance`, `acted_covered`, and
   `seats_that_read`, the bound of Theorem 5.1. Two things that the text leaves unsaid are premises here: a seat signs
   the states of one log that only grows, so it signs no two conflicting ones; and a gateway acts in a round only on
   states of that round. `extracted_one_run`, the remark after part 2: extracted openings that are steps of the kernel
   are one run of it.

`Veil.LastPartsControls` shows what the premises are for, and that the bounds of 2 are attained.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.LastParts

/-! ### 1. A maximum flow finds the assignment or a set that fails (Proposition 12.3(1)) -/

section Flow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- (definition) An integral flow from `s` to `t` within the capacities `c`: `f u v` units go from `u` to `v`. -/
structure IsFlow (c : V → V → ℕ) (s t : V) (f : V → V → ℕ) : Prop where
  within : ∀ u v, f u v ≤ c u v
  keeps : ∀ v, v ≠ s → v ≠ t → ∑ u, f u v = ∑ w, f v w

/-- (definition) What leaves `v` less what enters it. At the source it is the value of the flow. -/
def net (f : V → V → ℕ) (v : V) : ℤ := ∑ w, (f v w : ℤ) - ∑ u, (f u v : ℤ)

/-- (definition) An edge of the residual network of `f`: a further unit can go from `u` to `v`, or a unit that goes
from `v` to `u` can be taken back. -/
def Residual (c f : V → V → ℕ) (u v : V) : Prop := f u v < c u v ∨ 0 < f v u

/-- (definition) `v` is reached from `s` in the residual network in `k` steps. -/
def ReachedIn (c f : V → V → ℕ) (s : V) : ℕ → V → Prop
  | 0, v => v = s
  | k + 1, v => ∃ u, ReachedIn c f s k u ∧ Residual c f u v

/-- (definition) `v` is reached from `s` in the residual network. -/
def Reached (c f : V → V → ℕ) (s v : V) : Prop := ∃ k, ReachedIn c f s k v

/-- (helper) One more unit from `u` to `v`. -/
theorem net_add (f : V → V → ℕ) (u v : V) (w : V) :
    net (fun x y => if x = u ∧ y = v then f x y + 1 else f x y) w =
      net f w + (if w = u then 1 else 0) - (if w = v then 1 else 0) := by
  have h1 : ∀ x y, (((if x = u ∧ y = v then f x y + 1 else f x y : ℕ)) : ℤ) =
      f x y + if x = u ∧ y = v then 1 else 0 := fun x y => by split_ifs <;> simp
  have h2 : ∀ w, ∑ y, (if w = u ∧ y = v then (1 : ℤ) else 0) = if w = u then 1 else 0 := fun w => by
    by_cases h : w = u <;> simp [h]
  have h3 : ∀ w, ∑ x, (if x = u ∧ w = v then (1 : ℤ) else 0) = if w = v then 1 else 0 := fun w => by
    by_cases h : w = v <;> simp [h]
  simp only [net, h1, sum_add_distrib, h2, h3]
  ring

/-- (helper) One unit from `u` to `v` taken back. -/
theorem net_sub (f : V → V → ℕ) (u v : V) (hf : 0 < f u v) (w : V) :
    net (fun x y => if x = u ∧ y = v then f x y - 1 else f x y) w =
      net f w - (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
  have h1 : ∀ x y, (((if x = u ∧ y = v then f x y - 1 else f x y : ℕ)) : ℤ) =
      f x y - if x = u ∧ y = v then 1 else 0 := fun x y => by
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; omega
    · simp
  have h2 : ∀ w, ∑ y, (if w = u ∧ y = v then (1 : ℤ) else 0) = if w = u then 1 else 0 := fun w => by
    by_cases h : w = u <;> simp [h]
  have h3 : ∀ w, ∑ x, (if x = u ∧ w = v then (1 : ℤ) else 0) = if w = v then 1 else 0 := fun w => by
    by_cases h : w = v <;> simp [h]
  simp only [net, h1, sum_sub_distrib, h2, h3]
  ring

/-- (helper) Along a shortest way from the source to `v` one more unit can be sent, and no edge is touched that has an
end the way has not reached. -/
theorem push_along (c f : V → V → ℕ) (s : V) (hf : ∀ u v, f u v ≤ c u v) : ∀ k v, ReachedIn c f s k v →
    (∀ j < k, ¬ ReachedIn c f s j v) → ∃ g : V → V → ℕ, (∀ x y, g x y ≤ c x y) ∧
      (∀ w, net g w = net f w + (if w = s then 1 else 0) - (if w = v then 1 else 0)) ∧
      ∀ x y, (∀ j ≤ k, ¬ ReachedIn c f s j x) ∨ (∀ j ≤ k, ¬ ReachedIn c f s j y) → g x y = f x y := by
  intro k
  induction k with
  | zero =>
    intro v hv _
    simp only [ReachedIn] at hv
    subst hv
    exact ⟨f, hf, fun w => by ring, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro v hv hmin
    obtain ⟨u, hu, huv⟩ := hv
    obtain ⟨g, hg1, hg2, hg3⟩ := ih u hu fun j hj h => hmin (j + 1) (by omega) ⟨u, h, huv⟩
    have hv' : ∀ j ≤ k, ¬ ReachedIn c f s j v := fun j hj => hmin j (by omega)
    have hreach : ReachedIn c f s (k + 1) v := ⟨u, hu, huv⟩
    rcases huv with h | h
    · refine ⟨fun x y => if x = u ∧ y = v then g x y + 1 else g x y, fun x y => ?_, fun w => ?_, fun x y hxy => ?_⟩
      · dsimp only
        split_ifs with h1
        · obtain ⟨rfl, rfl⟩ := h1
          rw [hg3 x y (Or.inr hv')]; omega
        · exact hg1 x y
      · rw [net_add, hg2]; ring
      · dsimp only
        have h1 : ¬ (x = u ∧ y = v) := by
          rintro ⟨rfl, rfl⟩
          rcases hxy with h2 | h2
          · exact h2 k (Nat.le_succ k) hu
          · exact h2 (k + 1) le_rfl hreach
        rw [ite_eq_right h1]
        exact hg3 x y (hxy.imp (fun h2 j hj => h2 j (by omega)) fun h2 j hj => h2 j (by omega))
    · have h0 : 0 < g v u := by rw [hg3 v u (Or.inl hv')]; exact h
      refine ⟨fun x y => if x = v ∧ y = u then g x y - 1 else g x y, fun x y => ?_, fun w => ?_, fun x y hxy => ?_⟩
      · dsimp only
        split_ifs with h1
        · exact (Nat.sub_le _ _).trans (hg1 x y)
        · exact hg1 x y
      · rw [net_sub g v u h0, hg2]; ring
      · dsimp only
        have h1 : ¬ (x = v ∧ y = u) := by
          rintro ⟨rfl, rfl⟩
          rcases hxy with h2 | h2
          · exact h2 (k + 1) le_rfl hreach
          · exact h2 k (Nat.le_succ k) hu
        rw [ite_eq_right h1]
        exact hg3 x y (hxy.imp (fun h2 j hj => h2 j (by omega)) fun h2 j hj => h2 j (by omega))

omit [DecidableEq V] in
/-- (helper) What is kept at a node, as a net of zero. -/
theorem keeps_iff (f : V → V → ℕ) (v : V) : ∑ u, f u v = ∑ w, f v w ↔ net f v = 0 := by
  unfold net
  rw [sub_eq_zero, eq_comm]
  exact_mod_cast Iff.rfl

/-- **A way to the sink makes the flow greater by one.** If the sink is reached from the source in the residual
network, there is an integral flow whose value is greater by one. So a flow can be improved step by step until the
sink is no longer reached. -/
theorem augment (c f : V → V → ℕ) (s t : V) (hst : s ≠ t) (hf : IsFlow c s t f) (h : Reached c f s t) :
    ∃ g, IsFlow c s t g ∧ net g s = net f s + 1 := by
  classical
  obtain ⟨g, h1, h2, -⟩ := push_along c f s hf.within (Nat.find h) t (Nat.find_spec h) fun j hj => Nat.find_min h hj
  refine ⟨g, ⟨h1, fun v hs ht => ?_⟩, ?_⟩
  · rw [keeps_iff, h2, ite_eq_right hs, ite_eq_right ht, (keeps_iff f v).1 (hf.keeps v hs ht)]
    norm_num
  · rw [h2, ite_eq_left rfl, ite_eq_right hst]; ring

/-- **An integral flow of greatest value exists**, on every finite network with whole capacities, and in its residual
network the sink is not reached. -/
theorem greatest_flow (c : V → V → ℕ) (s t : V) (hst : s ≠ t) :
    ∃ f, IsFlow c s t f ∧ (∀ g, IsFlow c s t g → net g s ≤ net f s) ∧ ¬ Reached c f s t := by
  classical
  have hfin : {f : V → V → ℕ | IsFlow c s t f}.Finite :=
    (Set.finite_Iic c).subset fun f hf => Set.mem_Iic.2 fun u v => hf.within u v
  have h0 : IsFlow c s t fun _ _ => 0 := ⟨fun _ _ => Nat.zero_le _, fun _ _ _ => rfl⟩
  obtain ⟨f, hf, hmax⟩ := Set.exists_max_image _ (fun f => net f s) hfin ⟨_, h0⟩
  refine ⟨f, hf, fun g hg => hmax g hg, fun h => ?_⟩
  obtain ⟨g, hg, h1⟩ := augment c f s t hst hf h
  have := hmax g hg
  omega

end Flow

section Slots

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

/-- (definition) The nodes of the network: the source and the obligations on one side, the slots and the sink on the
other. -/
abbrev Node (ι α : Type*) := (Unit ⊕ ι) ⊕ (α ⊕ Unit)

/-- (definition) The source. -/
abbrev source : Node ι α := .inl (.inl ())

/-- (definition) The obligation `i`. -/
abbrev duty (i : ι) : Node ι α := .inl (.inr i)

/-- (definition) The slot `a`. -/
abbrev slot (a : α) : Node ι α := .inr (.inl a)

/-- (definition) The sink. -/
abbrev sink : Node ι α := .inr (.inr ())

/-- (definition) The capacities: one from the source to every obligation, one from an obligation to every slot that
can serve it, one from every slot to the sink, and none elsewhere. -/
def cap (E : ι → Finset α) : Node ι α → Node ι α → ℕ
  | .inl (.inl ()), .inl (.inr _) => 1
  | .inl (.inr i), .inr (.inl a) => if a ∈ E i then 1 else 0
  | .inr (.inl _), .inr (.inr ()) => 1
  | _, _ => 0

omit [DecidableEq ι] in
/-- (helper) What a flow of this network keeps, node by node, and its value. -/
theorem flow_facts (E : ι → Finset α) (f : Node ι α → Node ι α → ℕ) (hf : IsFlow (cap E) source sink f) :
    (∀ i, f source (duty i) ≤ 1) ∧ (∀ i a, 0 < f (duty i) (slot a) → a ∈ E i) ∧ (∀ a, f (slot a) sink ≤ 1) ∧
      (∀ i, ∑ a, f (duty i) (slot a) = f source (duty i)) ∧ (∀ a, ∑ i, f (duty i) (slot a) = f (slot a) sink) ∧
      net f source = ∑ i, (f source (duty i) : ℤ) := by
  have h0 : ∀ u v, cap E u v = 0 → f u v = 0 := fun u v h => Nat.le_zero.1 (h ▸ hf.within u v)
  refine ⟨fun i => hf.within source (duty i), fun i a h => ?_, fun a => hf.within (slot a) sink, fun i => ?_,
    fun a => ?_, ?_⟩
  · by_contra h1
    have h2 := h0 (duty i) (slot a) (by simp [cap, h1])
    omega
  · have h1 := hf.keeps (duty i) (by simp) (by simp)
    simp only [Fintype.sum_sum_type, univ_unique, sum_singleton] at h1
    rw [sum_eq_zero fun j _ => h0 (duty j) (duty i) rfl, sum_eq_zero fun a _ => h0 (slot a) (duty i) rfl,
      h0 sink (duty i) rfl, h0 (duty i) source rfl, sum_eq_zero fun j _ => h0 (duty i) (duty j) rfl,
      h0 (duty i) sink rfl] at h1
    simpa using h1.symm
  · have h1 := hf.keeps (slot a) (by simp) (by simp)
    simp only [Fintype.sum_sum_type, univ_unique, sum_singleton] at h1
    rw [h0 source (slot a) rfl, sum_eq_zero fun b _ => h0 (slot b) (slot a) rfl, h0 sink (slot a) rfl,
      h0 (slot a) source rfl, sum_eq_zero fun j _ => h0 (slot a) (duty j) rfl,
      sum_eq_zero fun b _ => h0 (slot a) (slot b) rfl] at h1
    simpa using h1
  · have g1 : f source source = 0 := h0 _ _ rfl
    have g2 : f source sink = 0 := h0 _ _ rfl
    have g3 : f sink source = 0 := h0 _ _ rfl
    have g4 : ∀ a, f source (slot a) = 0 := fun a => h0 _ _ rfl
    have g5 : ∀ i, f (duty i) source = 0 := fun i => h0 _ _ rfl
    have g6 : ∀ a, f (slot a) source = 0 := fun a => h0 _ _ rfl
    simp only [net, Fintype.sum_sum_type, univ_unique, sum_singleton, PUnit.default_eq_unit, g1, g2, g3, g4, g5, g6]
    simp

/-- **Proposition 12.3(1), "a maximum flow finds the assignment or a set that fails".** `E i` is the set of slots that
can serve the obligation `i`, and `f` an integral flow of greatest value in the network of `cap`. Either its value is
the number of obligations, and the slots it sends their units to give every obligation a slot of its own among those
that can serve it. Or its value is less, and the set `R` of the obligations reached from the source in its residual
network has fewer than `|R|` slots in all. -/
theorem max_flow_finds (E : ι → Finset α) (f : Node ι α → Node ι α → ℕ) (hf : IsFlow (cap E) source sink f)
    (hmax : ∀ g, IsFlow (cap E) source sink g → net g source ≤ net f source) (R : Finset ι)
    (hR : ∀ i, i ∈ R ↔ Reached (cap E) f source (duty i)) :
    (net f source = Fintype.card ι ∧ ∃ φ : ι → α, Function.Injective φ ∧ ∀ i, φ i ∈ E i ∧ f (duty i) (slot (φ i)) = 1) ∨
      (net f source < Fintype.card ι ∧ #(R.biUnion E) < #R) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := flow_facts E f hf
  -- a slot takes one obligation at most
  have huniq : ∀ i j a, 0 < f (duty i) (slot a) → 0 < f (duty j) (slot a) → i = j := by
    intro i j a hi hj
    by_contra hij
    have h7 : ∑ k ∈ ({i, j} : Finset ι), f (duty k) (slot a) ≤ ∑ k, f (duty k) (slot a) :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_pair hij, h5 a] at h7
    have := h3 a
    omega
  by_cases hall : ∀ i, f source (duty i) = 1
  · left
    refine ⟨by rw [h6, sum_congr rfl fun i _ => by rw [hall i]]; simp, ?_⟩
    have h7 : ∀ i, ∃ a, 0 < f (duty i) (slot a) := fun i => by
      by_contra h
      simp only [not_exists, not_lt, Nat.le_zero] at h
      have h8 := h4 i
      rw [sum_eq_zero fun a _ => h a, hall i] at h8
      omega
    choose φ hφ using h7
    refine ⟨φ, fun i j hij => huniq i j (φ i) (hφ i) (hij ▸ hφ j), fun i => ⟨h2 i _ (hφ i), ?_⟩⟩
    have h8 : f (duty i) (slot (φ i)) ≤ ∑ a, f (duty i) (slot a) :=
      single_le_sum (f := fun a => f (duty i) (slot a)) (fun _ _ => Nat.zero_le _) (mem_univ _)
    rw [h4 i, hall i] at h8
    have := hφ i
    omega
  · right
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hi₀' : f source (duty i₀) = 0 := by have := h1 i₀; omega
    have hlt : net f source < Fintype.card ι := by
      rw [h6]
      calc ∑ i, (f source (duty i) : ℤ) < ∑ _i : ι, (1 : ℤ) :=
            sum_lt_sum (fun i _ => by exact_mod_cast h1 i) ⟨i₀, mem_univ _, by rw [hi₀']; norm_num⟩
        _ = Fintype.card ι := by simp
    refine ⟨hlt, ?_⟩
    have hstep : ∀ u v, Reached (cap E) f source u → Residual (cap E) f u v → Reached (cap E) f source v :=
      fun u v ⟨k, hk⟩ h => ⟨k + 1, u, hk, h⟩
    have hsink : ¬ Reached (cap E) f source sink := fun h => by
      obtain ⟨g, hg, h7⟩ := augment (cap E) f source sink (by simp) hf h
      have := hmax g hg
      omega
    have h0R : i₀ ∈ R := (hR i₀).2 (hstep source _ ⟨0, rfl⟩ (Or.inl (by rw [hi₀']; exact Nat.one_pos)))
    -- every slot of a reached obligation is reached
    have hslot : ∀ i ∈ R, ∀ a ∈ E i, Reached (cap E) f source (slot a) := by
      intro i hi a ha
      have hiR := (hR i).1 hi
      by_cases hfa : f (duty i) (slot a) = 0
      · exact hstep _ _ hiR (Or.inl (by rw [hfa]; simp [cap, ha]))
      · -- the unit of `i` came from the source, so `i` was reached back from its own slot
        have h7 : f (duty i) (slot a) ≤ ∑ b, f (duty i) (slot b) :=
          single_le_sum (f := fun b => f (duty i) (slot b)) (fun _ _ => Nat.zero_le _) (mem_univ a)
        rw [h4 i] at h7
        have h8 : f source (duty i) = 1 := by have := h1 i; omega
        obtain ⟨k, hk⟩ := hiR
        cases k with
        | zero => simp [ReachedIn] at hk
        | succ k =>
          obtain ⟨u, hu, huv⟩ := hk
          have h9 : ∀ x y, cap E x y = 0 → f x y = 0 := fun x y h => Nat.le_zero.1 (h ▸ hf.within x y)
          rcases u with (⟨⟩ | j) | (b | ⟨⟩)
          · rcases huv with h | h
            · change f source (duty i) < 1 at h; omega
            · rw [h9 (duty i) source rfl] at h; omega
          · rcases huv with h | h
            · exact absurd h (Nat.not_lt_zero _)
            · rw [h9 (duty i) (duty j) rfl] at h; omega
          · rcases huv with h | h
            · exact absurd h (Nat.not_lt_zero _)
            · have hab : a = b := by
                by_contra hab
                have h10 : ∑ e ∈ ({a, b} : Finset α), f (duty i) (slot e) ≤ ∑ e, f (duty i) (slot e) :=
                  sum_le_sum_of_subset (subset_univ _)
                rw [sum_pair hab, h4 i, h8] at h10
                change 0 < f (duty i) (slot b) at h
                omega
              rw [hab]; exact ⟨k, hu⟩
          · exact absurd ⟨k, hu⟩ hsink
    -- and it is full, with an obligation that is reached
    have hfull : ∀ a, Reached (cap E) f source (slot a) → ∃ i ∈ R, 0 < f (duty i) (slot a) := by
      intro a ha
      have h7 : f (slot a) sink = 1 := by
        by_contra h
        exact hsink (hstep _ _ ha (Or.inl (lt_of_le_of_ne (h3 a) h)))
      have h8 := h5 a
      rw [h7] at h8
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (h8.trans_ne one_ne_zero)
      exact ⟨i, (hR i).2 (hstep _ _ ha (Or.inr (Nat.pos_of_ne_zero hi))), Nat.pos_of_ne_zero hi⟩
    have h7 : ∀ a ∈ R.biUnion E, ∃ i ∈ R.erase i₀, 0 < f (duty i) (slot a) := by
      intro a ha
      obtain ⟨j, hj, haj⟩ := mem_biUnion.1 ha
      obtain ⟨i, hi, h8⟩ := hfull a (hslot j hj a haj)
      refine ⟨i, mem_erase.2 ⟨?_, hi⟩, h8⟩
      rintro rfl
      have h9 : f (duty i) (slot a) ≤ ∑ b, f (duty i) (slot b) :=
        single_le_sum (f := fun b => f (duty i) (slot b)) (fun _ _ => Nat.zero_le _) (mem_univ a)
      rw [h4 i] at h9
      omega
    have : Nonempty ι := ⟨i₀⟩
    choose! ψ hψ using h7
    have h8 : #(R.biUnion E) ≤ #(R.erase i₀) := by
      refine card_le_card_of_injOn ψ (fun a ha => (hψ a ha).1) fun a ha b hb hab => ?_
      have ha' := hψ a ha
      have hb' := hψ b hb
      rw [← hab] at hb'
      by_contra hne
      have h9 : ∑ e ∈ ({a, b} : Finset α), f (duty (ψ a)) (slot e) ≤ ∑ e, f (duty (ψ a)) (slot e) :=
        sum_le_sum_of_subset (subset_univ _)
      rw [sum_pair hne, h4] at h9
      have := h1 (ψ a)
      omega
    exact h8.trans_lt (card_erase_lt_of_mem h0R)

/-- **The value decides.** Every obligation can be given its own slot exactly when an integral flow of greatest value
has the number of the obligations as its value (Proposition 12.3(1), with Hall's theorem,
`Veil.Panels3.slots_assignable_iff`). -/
theorem assignment_iff_value (E : ι → Finset α) (f : Node ι α → Node ι α → ℕ) (hf : IsFlow (cap E) source sink f)
    (hmax : ∀ g, IsFlow (cap E) source sink g → net g source ≤ net f source) :
    (∃ φ : ι → α, Function.Injective φ ∧ ∀ i, φ i ∈ E i) ↔ net f source = Fintype.card ι := by
  classical
  have h1 := max_flow_finds E f hf hmax (univ.filter fun i => Reached (cap E) f source (duty i)) (by simp)
  constructor
  · intro h
    rcases h1 with h2 | h2
    · exact h2.1
    · exact absurd ((Panels3.slots_assignable_iff E).1 h _) (not_le.2 h2.2)
  · intro h
    rcases h1 with ⟨-, φ, h2, h3⟩ | h2
    · exact ⟨φ, h2, fun i => (h3 i).1⟩
    · exact absurd h h2.1.ne

end Slots

/-! ### 2. An excess whose finding comes late (Proposition 12.21(3)(a)) -/

section Late

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

omit mΩ in
/-- (helper) If a finding ends the gateway at most `d` rounds after its own round, then after the first round whose
excess is found the gateway runs at most `d` rounds more, each with at most `c` in excess. -/
theorem rounds_after_finding (up excess found : ℕ → Set Ω) (z : ℕ → Ω → ℝ≥0∞) (c : ℝ≥0∞) (d : ℕ)
    (hz : ∀ n ω, z n ω ≤ c)
    (hend : ∀ n k ω, ω ∈ up n → ω ∈ excess n → ω ∈ found n → n + d < k → ω ∉ up k) (ω : Ω) :
    ∑' n, (up n ∩ excess n ∩ (Substitution.clear up excess found n)ᶜ).indicator (z n) ω ≤ d * c := by
  classical
  by_cases h : ∃ k, ω ∈ up k ∩ excess k ∩ found k
  · have h1 := Nat.find_spec h
    have h2 : ∀ n, n ∉ Ioc (Nat.find h) (Nat.find h + d) →
        (up n ∩ excess n ∩ (Substitution.clear up excess found n)ᶜ).indicator (z n) ω = 0 := by
      intro n hn
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨⟨h3, h4⟩, h5⟩
      simp only [Substitution.clear, Set.mem_compl_iff, Set.mem_iInter, not_forall, not_not] at h5
      obtain ⟨k, hk, h6⟩ := h5
      have h7 : Nat.find h ≤ k := Nat.find_min' h h6
      refine hend (Nat.find h) n ω h1.1.1 h1.1.2 h1.2 ?_ h3
      rw [mem_Ioc] at hn
      omega
    rw [tsum_eq_sum fun n hn => h2 n hn]
    calc _ ≤ ∑ _n ∈ Ioc (Nat.find h) (Nat.find h + d), c :=
          sum_le_sum fun n _ => (Set.indicator_le_self _ _ ω).trans (hz n ω)
      _ = d * c := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]; congr 2; omega
  · have h2 : ∀ n, (up n ∩ excess n ∩ (Substitution.clear up excess found n)ᶜ).indicator (z n) ω = 0 := by
      intro n
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨-, h5⟩
      simp only [Substitution.clear, Set.mem_compl_iff, Set.mem_iInter, not_forall, not_not] at h5
      obtain ⟨k, -, h6⟩ := h5
      exact h ⟨k, h6⟩
    rw [tsum_congr h2, tsum_zero]
    exact zero_le

/-- **An excess whose finding comes late.** Before round `n` stands the past `F n`, which holds the draws for all
earlier rounds. In each round the operator may exceed (`excess n`), by at most `c`. Given every past in which it does
so and no earlier excess has been drawn to be found, the round's excess is found with chance at least `r`; and a
finding ends the gateway at most `d` rounds after its own round. Then the expected excess over all time is at most
`c / r + d c`: the rounds with an excess, up to and including the first whose excess will be found, number at most
`1 / r` on average, and at most `d` rounds follow. -/
theorem late_excess_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (up excess found : ℕ → Set Ω)
    (z : ℕ → Ω → ℝ≥0∞) (hup : ∀ n, MeasurableSet[F n] (up n)) (hexc : ∀ n, MeasurableSet[F n] (excess n))
    (hfound : ∀ n, MeasurableSet[F (n + 1)] (found n)) {r : ℝ} (hr : 0 < r) (c : ℝ≥0∞) (d : ℕ)
    (hz : ∀ n ω, z n ω ≤ c) (honly : ∀ n ω, ω ∉ up n ∩ excess n → z n ω = 0)
    (hcheck : ∀ n, ∀ᵐ ω ∂μ, ω ∈ up n ∩ excess n ∩ Substitution.clear up excess found n → r ≤ (μ⟦found n|F n⟧) ω)
    (hend : ∀ n k ω, ω ∈ up n → ω ∈ excess n → ω ∈ found n → n + d < k → ω ∉ up k) :
    ∫⁻ ω, ∑' n, z n ω ∂μ ≤ c / ENNReal.ofReal r + d * c := by
  have h1 : ∀ ω, ∑' n, z n ω = ∑' n, (up n ∩ excess n).indicator (z n) ω := fun ω => tsum_congr fun n => by
    by_cases h : ω ∈ up n ∩ excess n
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, honly n ω h]
  rw [lintegral_congr h1]
  exact Substitution.life_exposure_lag F up excess found z hup hexc hfound hr hz hcheck
    (rounds_after_finding up excess found z c d hz hend)

/-- (helper) In real numbers. -/
theorem late_bound_real (g E r : ℝ) (d : ℕ) (hg : 1 ≤ g) (hE : 0 ≤ E) (hr : 0 < r) :
    ENNReal.ofReal ((g - 1) * E) / ENNReal.ofReal r + d * ENNReal.ofReal ((g - 1) * E) =
      ENNReal.ofReal ((g - 1) * E / r + (g - 1) * E * d) := by
  have h1 : 0 ≤ (g - 1) * E := mul_nonneg (by linarith) hE
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_mul h1,
    ENNReal.ofReal_natCast, mul_comm (d : ℝ≥0∞)]

/-- (definition) An operator that is audited, with findings that come late. Before round `n` stands the past `F n`. The
gateway still runs in the round on the event `up n`, and `x n` is the round's excess, what runs in it beyond what the
kernel admitted. Both are settled by that past, in any way: the operator may use all of it. `found n` is the event that
the audit of round `n` finds its excess, whenever the finding comes out.
- `drawn`: the past before round `n + s + 1` holds the draw for round `n`. With `s = 0` every past holds the draws for
  all rounds before it, those whose finding is not out yet included.
- `governor`: a round's excess is at most `(g − 1) E`; `down`: a gateway that has ended runs none.
- `check`: given every past in which the gateway runs an excess, it is found with chance at least `r`.
- `ends`: a finding ends the gateway at most `d` rounds after the round it is about. -/
structure LateAudit (μ : Measure Ω) (F : Filtration ℕ mΩ) (up found : ℕ → Set Ω) (x : ℕ → Ω → ℝ) (g E r : ℝ)
    (d s : ℕ) : Prop where
  ceiling : 1 ≤ g
  admitted : 0 ≤ E
  rate : 0 < r
  running : ∀ n, MeasurableSet[F n] (up n)
  chosen : ∀ n, Measurable[F n] (x n)
  drawn : ∀ n, MeasurableSet[F (n + s + 1)] (found n)
  governor : ∀ n ω, x n ω ≤ (g - 1) * E
  down : ∀ n ω, ω ∉ up n → x n ω ≤ 0
  check : ∀ n, ∀ᵐ ω ∂μ, ω ∈ up n → 0 < x n ω → r ≤ (μ⟦found n|F n⟧) ω
  ends : ∀ n k ω, ω ∈ up n → 0 < x n ω → ω ∈ found n → n + d < k → ω ∉ up k

/-- **Proposition 12.21(3)(a), whole.** Whichever rounds the operator exceeds in, its expected excess over all time is
at most `(g − 1) E / r`, and at most `(g − 1) E d` more where the finding on a round's excess can come up to `d`
rounds after that round. What is asked of a late finding is that it is decided by the draw of its own round, with
chance at least `r` given all that came before that draw, the draws for the rounds before included (`s = 0` in
`LateAudit`), and that it ends the gateway at most `d` rounds later. The operator need not know any draw, and the
bound holds even if it knows them all. The draws may themselves be made late, if they are made in the order of the
rounds: `F n` is then all that comes before the draw for round `n`. The bound is attained
(`Veil.LastPartsControls.late_attained`). -/
theorem late_excess [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (up found : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (g E r : ℝ) (d : ℕ) (h : LateAudit μ F up found x g E r d 0) :
    ∫⁻ ω, ∑' n, ENNReal.ofReal (x n ω) ∂μ ≤ ENNReal.ofReal ((g - 1) * E / r + (g - 1) * E * d) := by
  rw [← late_bound_real g E r d h.ceiling h.admitted h.rate]
  refine late_excess_le F up (fun n => {ω | 0 < x n ω}) found _ h.running
    (fun n => measurableSet_lt measurable_const (h.chosen n)) h.drawn h.rate _ d
    (fun n ω => ENNReal.ofReal_le_ofReal (h.governor n ω)) (fun n ω h1 => ENNReal.ofReal_of_nonpos ?_)
    (fun n => (h.check n).mono fun ω h1 h2 => h1 h2.1.1 h2.1.2) h.ends
  by_contra h2
  exact h1 ⟨by_contra fun h3 => h2 (h.down n ω h3), not_le.1 h2⟩

/-- **The chance of a severe harm through that excess, ever (Proposition 12.21(3), its last sentence).** If, given
every past, a round's excess does severe harm with chance at most `γ` times its size, a severe harm ever comes through
one with chance at most `γ (g − 1) E (1 / r + d)`. This is the charge that Section 12 makes once for each deposit that
backs a gateway operator's identity ("What audits buy"). -/
theorem late_excess_harm [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (up found harm : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (g E r γ : ℝ) (d : ℕ) (h : LateAudit μ F up found x g E r d 0) (hγ : 0 ≤ γ) (hharm : ∀ n, MeasurableSet (harm n))
    (hrisk : ∀ n, ∀ᵐ ω ∂μ, ω ∈ up n → 0 < x n ω → (μ⟦harm n|F n⟧) ω ≤ γ * x n ω) :
    μ (⋃ n, up n ∩ {ω | 0 < x n ω} ∩ harm n) ≤ ENNReal.ofReal (γ * ((g - 1) * E / r + (g - 1) * E * d)) := by
  rw [ENNReal.ofReal_mul hγ, ← late_bound_real g E r d h.ceiling h.admitted h.rate]
  refine (JointDraws.life_harm_lag F up (fun n => {ω | 0 < x n ω}) found harm (fun n ω => ENNReal.ofReal (x n ω))
    h.running (fun n => measurableSet_lt measurable_const (h.chosen n)) h.drawn hharm
    (fun n => ((h.chosen n).mono (F.le n) le_rfl).ennreal_ofReal) h.rate (c := ENNReal.ofReal ((g - 1) * E))
    ENNReal.ofReal_ne_top (fun n ω => ENNReal.ofReal_le_ofReal (h.governor n ω))
    (fun n => (h.check n).mono fun ω h1 h2 => h1 h2.1.1 h2.1.2)
    (rounds_after_finding up _ found _ _ d (fun n ω => ENNReal.ofReal_le_ofReal (h.governor n ω)) h.ends) fun n => ?_).2
  filter_upwards [hrisk n] with ω h1 h2
  rw [← ENNReal.ofReal_mul hγ]
  exact ENNReal.ofReal_le_ofReal (h1 h2.1 h2.2)

/-- **Over `M` lives (Section S5.13(2)).** `M` operators' lives, each audited as in `late_excess`, that may overlap
and depend on one another in any way. The excess of all of them over all time is on average at most `M (g − 1) E / r`,
and at most `M (g − 1) E d` more where a finding can come up to `d` rounds after its round. -/
theorem late_excess_over_lives [IsProbabilityMeasure μ] (M : ℕ) (F : Fin M → Filtration ℕ mΩ)
    (up found : Fin M → ℕ → Set Ω) (x : Fin M → ℕ → Ω → ℝ) (g E r : ℝ) (d : ℕ)
    (h : ∀ j, LateAudit μ (F j) (up j) (found j) (x j) g E r d 0) :
    ∫⁻ ω, ∑ j, ∑' n, ENNReal.ofReal (x j n ω) ∂μ ≤
      ENNReal.ofReal (M * (g - 1) * E / r + M * (g - 1) * E * d) := by
  have h0 : ∀ j n, Measurable fun ω => ENNReal.ofReal (x j n ω) := fun j n =>
    (((h j).chosen n).mono ((F j).le n) le_rfl).ennreal_ofReal
  rw [lintegral_finsetSum' _ fun j _ => AEMeasurable.tsum fun n => (h0 j n).aemeasurable]
  calc _ ≤ ∑ _j : Fin M, ENNReal.ofReal ((g - 1) * E / r + (g - 1) * E * d) := sum_le_sum fun j _ =>
        late_excess (F j) (up j) (found j) (x j) g E r d (h j)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
        congr 1; ring

/-- **If a draw counts as past only once its finding is out, the bound is another one.** Let the chance `r` be given
only the past in which a draw shows `d` rounds late (`s = d` in `LateAudit`), which is all that an operator knows.
Then the expected excess over all time is at most `(d + 1) (g − 1) E / r`: each class of rounds `d + 1` apart keeps
the bound of a finding at once. That is attained too (`Veil.LastPartsControls.hidden_draws_cost`), and for `d ≥ 1` and
`r < 1` it is more than `(g − 1) E (1 / r + d)`. -/
theorem late_excess_hidden [IsProbabilityMeasure μ] (K : Filtration ℕ mΩ) (up found : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (g E r : ℝ) (d : ℕ) (h : LateAudit μ K up found x g E r d d) :
    ∫⁻ ω, ∑' n, ENNReal.ofReal (x n ω) ∂μ ≤ ENNReal.ofReal ((d + 1) * ((g - 1) * E / r)) := by
  have hpos : 0 < d + 1 := Nat.succ_pos d
  -- the rounds `a`, `a + (d + 1)`, `a + 2 (d + 1)`, …
  let e : ℕ × Fin (d + 1) ≃ ℕ := (Nat.divModEquiv (d + 1)).symm
  have he : ∀ j a, e (j, a) = j * (d + 1) + a := fun j a => rfl
  let F : Fin (d + 1) → Filtration ℕ mΩ := fun a =>
    { seq := fun j => K (e (j, a))
      mono' := fun i j hij => K.mono (by rw [he, he]; gcongr)
      le' := fun j => K.le _ }
  have hstep : ∀ j a, e (j + 1, a) = e (j, a) + d + 1 := fun j a => by rw [he, he]; ring
  have h1 : ∀ ω, ∑' n, ENNReal.ofReal (x n ω) = ∑ a : Fin (d + 1), ∑' j, ENNReal.ofReal (x (e (j, a)) ω) := by
    intro ω
    rw [← e.tsum_eq fun n => ENNReal.ofReal (x n ω), tsum_prod', tsum_comm, tsum_fintype]
  have h0 : ∀ n, Measurable fun ω => ENNReal.ofReal (x n ω) := fun n =>
    ((h.chosen n).mono (K.le n) le_rfl).ennreal_ofReal
  rw [lintegral_congr h1, lintegral_finsetSum' _ fun a _ => AEMeasurable.tsum fun j => (h0 _).aemeasurable]
  calc _ ≤ ∑ _a : Fin (d + 1), ENNReal.ofReal ((g - 1) * E / r + (g - 1) * E * (0 : ℕ)) := by
        refine sum_le_sum fun a _ => late_excess (F a) (fun j => up (e (j, a))) (fun j => found (e (j, a)))
          (fun j => x (e (j, a))) g E r 0 ⟨h.ceiling, h.admitted, h.rate, fun j => h.running _, fun j => h.chosen _,
          fun j => ?_, fun j => h.governor _, fun j => h.down _, fun j => h.check _, fun j k ω h2 h3 h4 h5 => ?_⟩
        · have := h.drawn (e (j, a)); rw [← hstep] at this; exact this
        · refine h.ends (e (j, a)) (e (k, a)) ω h2 h3 h4 ?_
          have h6 : (j + 1) * (d + 1) ≤ k * (d + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [he, he]; nlinarith
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
        congr 1; push_cast; ring

end Late

/-! ### 3. Domain checks before the step (Proposition 12.21(5)) -/

section Domain

variable {σ ε R : Type*}

/-- (definition) The run of a step function over a sequence of events: it stops at the first refusal. -/
def runOf (st : σ → ε → Option σ) : σ → List ε → Option σ
  | s, [] => some s
  | s, e :: es => (st s e).bind fun s' => runOf st s' es

/-- (definition) The step behind its domain check. `read r` is the event of the kernel's domain that the message `r`
stands for, and `none` if it stands for none; such a message is refused before the step `impl` sees it. -/
def checkedStep (read : R → Option ε) (impl : σ → R → Option σ) (s : σ) (r : R) : Option σ :=
  if (read r).isSome then impl s r else none

/-- **Domain checks before the step, for any step function (Proposition 12.21(5)).** Let the step `impl` compute the
proved function `st` on every message that stands for an event of the domain; of the others nothing is asked. Behind
the check, it accepts a sequence of messages, and ends in the state `s'`, exactly when every one of them stands for an
event of the domain and the proved function accepts these events and ends in `s'`. -/
theorem domain_checked (st : σ → ε → Option σ) (read : R → Option ε) (impl : σ → R → Option σ)
    (himpl : ∀ s r e, read r = some e → impl s r = st s e) (rs : List R) (s s' : σ) :
    runOf (checkedStep read impl) s rs = some s' ↔
      ∃ es : List ε, rs.map read = es.map some ∧ runOf st s es = some s' := by
  induction rs generalizing s with
  | nil =>
    refine ⟨fun h => ⟨[], rfl, h⟩, ?_⟩
    rintro ⟨es, h1, h2⟩
    cases es with
    | nil => exact h2
    | cons e es => simp at h1
  | cons r rs ih =>
    simp only [runOf, checkedStep]
    cases hr : read r with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.bind_none, List.map_cons, hr]
      refine ⟨fun h => absurd h (by simp), ?_⟩
      rintro ⟨es, h1, -⟩
      cases es with
      | nil => simp at h1
      | cons e es => simp at h1
    | some e =>
      rw [Option.isSome_some, ite_eq_left rfl, himpl s r e hr]
      constructor
      · intro h
        obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨es, h3, h4⟩ := (ih s₁).1 h2
        exact ⟨e :: es, by simp [hr, h3], by simp only [runOf, h1, Option.bind_some, h4]⟩
      · rintro ⟨es, h1, h2⟩
        cases es with
        | nil => simp at h1
        | cons e' es =>
          simp only [List.map_cons, hr, List.cons.injEq, Option.some.injEq] at h1
          obtain ⟨rfl, h3⟩ := h1
          simp only [runOf] at h2
          obtain ⟨s₁, h4, h5⟩ := Option.bind_eq_some_iff.1 h2
          rw [h4, Option.bind_some]
          exact (ih s₁).2 ⟨es, h3, h5⟩

variable {n : ℕ}

/-- (helper) The run of `Veil.Kernel`. -/
theorem run_kernel (P : Kernel.Params n) (es : List (Kernel.Event n)) (s : Kernel.State n) :
    runOf (Kernel.step P) s es = Kernel.run P s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [runOf, Kernel.run]
    cases Kernel.step P s e with
    | none => rfl
    | some s₁ => exact ih s₁

/-- (helper) The run of `Veil.KernelLimits`. -/
theorem run_limits (P : Kernel.Params n) (es : List (KernelLimits.Event n)) (s : KernelLimits.State n) :
    runOf (KernelLimits.step P) s es = KernelLimits.run P s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [runOf, KernelLimits.run]
    cases KernelLimits.step P s e with
    | none => rfl
    | some s₁ => exact ih s₁

/-- (helper) The run of `Veil.KernelCases`. -/
theorem run_cases (P : KernelCases.Params n) (es : List (KernelCases.Event n)) (s : KernelCases.State n) :
    runOf (KernelCases.step P) s es = KernelCases.run P s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [runOf, KernelCases.run]
    cases KernelCases.step P s e with
    | none => rfl
    | some s₁ => exact ih s₁

/-- (helper) A message whose event the kernel refuses is refused. -/
theorem checked_refuses (st : σ → ε → Option σ) (read : R → Option ε) (impl : σ → R → Option σ)
    (himpl : ∀ s r e, read r = some e → impl s r = st s e) (s : σ) (r : R) (e : ε) (hr : read r = some e)
    (h : st s e = none) : checkedStep read impl s r = none := by
  rw [checkedStep, hr, Option.isSome_some, ite_eq_left rfl, himpl s r e hr, h]

/-- **Proposition 12.21(5), for the kernel of Section 12.4 (`Veil.Kernel`).** Let a step that computes the kernel's
function on the events of its domain stand behind the check, and let it accept the messages `rs` from a fresh ledger.
Then they are a sequence of events that the kernel accepts, and the four properties hold: conservation, with at most
the allowance allotted in all; the cap within the allotment; cover, for any `m` parties; and holds and exits, since
the check and the step refuse new work and exit for a held party, and new work for a party that has exited. -/
theorem checked_kernel (P : Kernel.Params n) (read : R → Option (Kernel.Event n))
    (impl : Kernel.State n → R → Option (Kernel.State n))
    (himpl : ∀ s r e, read r = some e → impl s r = Kernel.step P s e) (s₀ s : Kernel.State n) (h0 : s₀.spent = 0)
    (hcap : s₀.cap = 0) (hexp : ∀ p, s₀.exp p = 0) (rs : List R)
    (h : runOf (checkedStep read impl) s₀ rs = some s) :
    (∃ es, rs.map read = es.map some ∧ Kernel.run P s₀ es = some s) ∧
      (s.remaining + s.spent = s₀.remaining ∧ s.spent ≤ s₀.remaining) ∧
      ((∀ p, s.exp p ≤ min (s.dem p) s.cap) ∧ Kernel.capCost P s.cap s.dem ≤ s.allot) ∧
      (∀ A : Finset (Fin n), #A ≤ P.m → P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot) ∧
      (∀ p r, s.held p = true → (∃ x, read r = some (.admit p x)) ∨ read r = some (.exit p) →
        checkedStep read impl s r = none) ∧
      ∀ p r x, s.gone p = true → read r = some (.admit p x) → checkedStep read impl s r = none := by
  obtain ⟨es, h1, h2⟩ := (domain_checked (Kernel.step P) read impl himpl rs s₀ s).1 h
  rw [run_kernel] at h2
  have h3 := (Kernel.run_conserves P es s₀ s h2).1
  rw [h0, Nat.add_zero] at h3
  refine ⟨⟨es, h1, h2⟩, ⟨h3, by omega⟩, Kernel.run_inv P es s₀ s (Kernel.fresh_inv P s₀ hcap hexp) h2,
    fun A hA => Kernel.run_cover P es s₀ s hcap hexp h2 A hA, fun p r h4 h5 => ?_, fun p r x h4 h5 =>
      checked_refuses _ read impl himpl s r _ h5 (Kernel.gone_blocks P s p h4 x)⟩
  rcases h5 with ⟨x, h5⟩ | h5
  · exact checked_refuses _ read impl himpl s r _ h5 (Kernel.held_blocks P s p h4 x).1
  · exact checked_refuses _ read impl himpl s r _ h5 (Kernel.held_blocks P s p h4 0).2

/-- **The same for the kernel with a limit for each party (`Veil.KernelLimits`)**, whose certificate `lpCost` stands in
place of the common cap's cost. -/
theorem checked_limits (P : Kernel.Params n) (read : R → Option (KernelLimits.Event n))
    (impl : KernelLimits.State n → R → Option (KernelLimits.State n))
    (himpl : ∀ s r e, read r = some e → impl s r = KernelLimits.step P s e) (s₀ s : KernelLimits.State n)
    (h0 : s₀.spent = 0) (hthr : s₀.thr = 0) (hlim : ∀ p, s₀.lim p = 0) (hexp : ∀ p, s₀.exp p = 0) (rs : List R)
    (h : runOf (checkedStep read impl) s₀ rs = some s) :
    (∃ es, rs.map read = es.map some ∧ KernelLimits.run P s₀ es = some s) ∧
      (s.remaining + s.spent = s₀.remaining ∧ s.spent ≤ s₀.remaining) ∧
      ((∀ p, s.exp p ≤ min (s.dem p) (s.lim p)) ∧ KernelLimits.lpCost P s.thr s.lim ≤ s.allot) ∧
      (∀ A : Finset (Fin n), #A ≤ P.m → P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot) ∧
      (∀ p r, s.held p = true → (∃ x, read r = some (.admit p x)) ∨ read r = some (.exit p) →
        checkedStep read impl s r = none) ∧
      ∀ p r x, s.gone p = true → read r = some (.admit p x) → checkedStep read impl s r = none := by
  obtain ⟨es, h1, h2⟩ := (domain_checked (KernelLimits.step P) read impl himpl rs s₀ s).1 h
  rw [run_limits] at h2
  have h3 := (KernelLimits.run_conserves P es s₀ s h2).1
  rw [h0, Nat.add_zero] at h3
  refine ⟨⟨es, h1, h2⟩, ⟨h3, by omega⟩,
    KernelLimits.run_inv P es s₀ s (KernelLimits.fresh_inv P s₀ hthr hlim hexp) h2,
    fun A hA => KernelLimits.run_cover P es s₀ s hthr hlim hexp h2 A hA, fun p r h4 h5 => ?_, fun p r x h4 h5 =>
      checked_refuses _ read impl himpl s r _ h5 (KernelLimits.gone_blocks P s p h4 x)⟩
  rcases h5 with ⟨x, h5⟩ | h5
  · exact checked_refuses _ read impl himpl s r _ h5 (KernelLimits.held_blocks P s p h4 x).1
  · exact checked_refuses _ read impl himpl s r _ h5 (KernelLimits.held_blocks P s p h4 0).2

/-- **The same for the kernel that keeps each referral by its case (`Veil.KernelCases`).** New work and exit are
refused while any case against the party is outstanding. -/
theorem checked_cases (P : KernelCases.Params n) (read : R → Option (KernelCases.Event n))
    (impl : KernelCases.State n → R → Option (KernelCases.State n))
    (himpl : ∀ s r e, read r = some e → impl s r = KernelCases.step P s e) (s₀ s : KernelCases.State n)
    (h0 : s₀.spent = 0) (hcap : s₀.cap = 0) (hexp : ∀ p, s₀.exp p = 0) (rs : List R)
    (h : runOf (checkedStep read impl) s₀ rs = some s) :
    (∃ es, rs.map read = es.map some ∧ KernelCases.run P s₀ es = some s) ∧
      (s.remaining + s.spent = s₀.remaining ∧ s.spent ≤ s₀.remaining) ∧
      ((∀ p, s.exp p ≤ min (s.dem p) s.cap) ∧ KernelCases.capCost P s.cap s.dem ≤ s.allot) ∧
      (∀ A : Finset (Fin n), #A ≤ P.m → P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot) ∧
      (∀ p r, (s.cases p).Nonempty → (∃ x, read r = some (.admit p x)) ∨ read r = some (.exit p) →
        checkedStep read impl s r = none) ∧
      ∀ p r x, s.gone p = true → read r = some (.admit p x) → checkedStep read impl s r = none := by
  obtain ⟨es, h1, h2⟩ := (domain_checked (KernelCases.step P) read impl himpl rs s₀ s).1 h
  rw [run_cases] at h2
  have h3 := (KernelCases.run_conserves P es s₀ s h2).1
  rw [h0, Nat.add_zero] at h3
  refine ⟨⟨es, h1, h2⟩, ⟨h3, by omega⟩, KernelCases.run_inv P es s₀ s (KernelCases.fresh_inv P s₀ hcap hexp) h2,
    fun A hA => KernelCases.run_cover P es s₀ s hcap hexp h2 A hA, fun p r h4 h5 => ?_, fun p r x h4 h5 =>
      checked_refuses _ read impl himpl s r _ h5 (KernelCases.gone_blocks P s p h4 x)⟩
  rcases h5 with ⟨x, h5⟩ | h5
  · exact checked_refuses _ read impl himpl s r _ h5 (KernelCases.open_blocks P s p h4 x).1
  · exact checked_refuses _ read impl himpl s r _ h5 (KernelCases.open_blocks P s p h4 0).2

/-! A reader for messages whose numbers are written as text. -/

/-- (definition) A message as it arrives: every number is text, a vector is a list of any length. -/
inductive Message where
  | newRound (a θ : List Char) (D : List (List Char))
  | admit (p x : List Char)
  | refer (p : List Char)
  | resolve (p : List Char)
  | exit (p : List Char)

/-- (definition) A number of the domain is one or more digits and nothing else: no sign, no separator, no point. -/
def IsNumber (l : List Char) : Prop := l ≠ [] ∧ ∀ c ∈ l, c.isDigit = true

/-- (helper) It can be checked. -/
instance (l : List Char) : Decidable (IsNumber l) := by unfold IsNumber; infer_instance

/-- (definition) The value of a row of digits. -/
def value (l : List Char) : ℕ := Nat.ofDigitChars 10 l 0

/-- (helper) Every natural number, written in digits, is a number of the domain and is read as itself. -/
theorem number_read (k : ℕ) : IsNumber (Nat.toDigits 10 k) ∧ value (Nat.toDigits 10 k) = k := by
  exact ⟨⟨Nat.toDigits_ne_nil, fun c hc => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) hc⟩,
    Nat.ofDigitChars_ten_toDigits⟩

/-- (definition) What a message must be to stand for an event of the kernel's domain: every number is a number, every
party is below `n`, and a vector has one number for each of the `n` parties. -/
def InDomain (n : ℕ) : Message → Prop
  | .newRound a θ D => IsNumber a ∧ IsNumber θ ∧ D.length = n ∧ ∀ d ∈ D, IsNumber d
  | .admit p x => (IsNumber p ∧ value p < n) ∧ IsNumber x
  | .refer p => IsNumber p ∧ value p < n
  | .resolve p => IsNumber p ∧ value p < n
  | .exit p => IsNumber p ∧ value p < n

/-- (helper) It can be checked. -/
instance (n : ℕ) (m : Message) : Decidable (InDomain n m) := by cases m <;> (unfold InDomain; infer_instance)

/-- (definition) Reading a party. -/
def readParty (n : ℕ) (p : List Char) : Option (Fin n) :=
  if h : IsNumber p ∧ value p < n then some ⟨value p, h.2⟩ else none

/-- (definition) The event a message stands for, if it is in the kernel's domain. -/
def readMessage (n : ℕ) : Message → Option (Kernel.Event n)
  | .newRound a θ D =>
    if h : IsNumber a ∧ IsNumber θ ∧ D.length = n ∧ ∀ d ∈ D, IsNumber d then
      some (.newRound (value a) (value θ) fun p => value (D[(p : ℕ)]'(by have := p.2; omega)))
    else none
  | .admit p x => (readParty n p).bind fun p => if IsNumber x then some (.admit p (value x)) else none
  | .refer p => (readParty n p).map .refer
  | .resolve p => (readParty n p).map .resolve
  | .exit p => (readParty n p).map .exit

/-- (helper) A party is read exactly when it is a number below `n`. -/
theorem party_iff (n : ℕ) (p : List Char) : (readParty n p).isSome ↔ IsNumber p ∧ value p < n := by
  unfold readParty; split_ifs with h <;> simp [h]

/-- (helper) A message is read exactly when it is in the domain. -/
theorem read_iff (n : ℕ) (m : Message) : (readMessage n m).isSome ↔ InDomain n m := by
  cases m with
  | newRound a θ D =>
    simp only [readMessage, InDomain]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by simp) h
  | admit p x =>
    simp only [readMessage, InDomain]
    rw [← party_iff n p]
    cases readParty n p with
    | none => simp
    | some q => by_cases h : IsNumber x <;> simp [h]
  | refer p => simp only [readMessage, InDomain, Option.isSome_map, party_iff]
  | resolve p => simp only [readMessage, InDomain, Option.isSome_map, party_iff]
  | exit p => simp only [readMessage, InDomain, Option.isSome_map, party_iff]

/-- (definition) An event, written out with its numbers in digits. -/
def written : Kernel.Event n → Message
  | .newRound a θ D => .newRound (Nat.toDigits 10 a) (Nat.toDigits 10 θ) (List.ofFn fun p => Nat.toDigits 10 (D p))
  | .admit p x => .admit (Nat.toDigits 10 p) (Nat.toDigits 10 x)
  | .refer p => .refer (Nat.toDigits 10 p)
  | .resolve p => .resolve (Nat.toDigits 10 p)
  | .exit p => .exit (Nat.toDigits 10 p)

/-- (helper) A party is read as itself. -/
theorem party_read (p : Fin n) : readParty n (Nat.toDigits 10 p) = some p := by
  have h := number_read (p : ℕ)
  rw [readParty, dite_eq_left ⟨h.1, h.2.trans_lt p.2⟩, Option.some.injEq]
  exact Fin.ext h.2

/-- **Nothing of the domain is lost.** Every event of the kernel, written with its numbers in digits, is read as
itself. -/
theorem event_read (e : Kernel.Event n) : readMessage n (written e) = some e := by
  cases e with
  | newRound a θ D =>
    have h : IsNumber (Nat.toDigits 10 a) ∧ IsNumber (Nat.toDigits 10 θ) ∧
        (List.ofFn fun p => Nat.toDigits 10 (D p)).length = n ∧
        ∀ d ∈ List.ofFn fun p => Nat.toDigits 10 (D p), IsNumber d := by
      refine ⟨(number_read a).1, (number_read θ).1, List.length_ofFn, fun d hd => ?_⟩
      obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hd
      exact (number_read _).1
    simp only [readMessage, written]
    rw [dite_eq_left h, (number_read a).2, (number_read θ).2, Option.some.injEq]
    congr 1
    funext p
    rw [List.getElem_ofFn]
    exact (number_read _).2
  | admit p x =>
    simp only [readMessage, written, party_read, Option.bind_some, (number_read x).1, (number_read x).2, ite_true]
  | refer p => simp only [readMessage, written, party_read, Option.map_some]
  | resolve p => simp only [readMessage, written, party_read, Option.map_some]
  | exit p => simp only [readMessage, written, party_read, Option.map_some]

/-- **What the check refuses, and what it lets through.** A message with a sign, a separator, or anything but digits
in a number, with a party out of range, or with a vector of the wrong length is refused before the step, whatever the
step would do with it. Every other message goes to the step as it is. -/
theorem message_checked (impl : Kernel.State n → Message → Option (Kernel.State n)) (s : Kernel.State n) (m : Message) :
    (¬ InDomain n m → checkedStep (readMessage n) impl s m = none) ∧
      (InDomain n m → checkedStep (readMessage n) impl s m = impl s m) := by
  rw [← read_iff, checkedStep]
  exact ⟨fun h => ite_eq_right h, fun h => ite_eq_left h⟩

end Domain

/-! ### 4. Seats that read (Proposition 12.22(1)) -/

section Seats

variable {n : ℕ}

/-- (definition) A seat that reads, through round `T`. `held t` is the log it holds at the end of round `t`, with the
figures of every entry, and `signs t l` says that in round `t` it signs the state of the registry whose log is `l`.
- `appends`: its log only grows.
- `accepts`: its own kernel, run from the first state `s₀`, accepts the log it holds.
- `signs_held`: it signs only a state whose log is a beginning of the one it holds. So it never signs two states of
  which neither extends the other. -/
structure Reads (P : Kernel.Params n) (s₀ : Kernel.State n) (held : ℕ → List (Kernel.Event n))
    (signs : ℕ → List (Kernel.Event n) → Prop) (T : ℕ) : Prop where
  appends : ∀ t < T, held t <+: held (t + 1)
  accepts : ∀ t ≤ T, ∃ s, Kernel.run P s₀ (held t) = some s
  signs_held : ∀ t ≤ T, ∀ l, signs t l → l <+: held t

/-- (definition) By the end of round `T`, `Q` of the `N` seats have signed the state with log `l`. -/
def Signed (N Q : ℕ) (signs : ℕ → ℕ → List (Kernel.Event n) → Prop) (T : ℕ) (l : List (Kernel.Event n)) : Prop :=
  ∃ A ⊆ range N, Q ≤ #A ∧ ∀ i ∈ A, ∃ t ≤ T, signs i t l

/-- (helper) A log that the kernel accepts, cut in two. -/
theorem run_append (P : Kernel.Params n) : ∀ (l r : List (Kernel.Event n)) (s s' : Kernel.State n),
    Kernel.run P s (l ++ r) = some s' → ∃ s₁, Kernel.run P s l = some s₁ ∧ Kernel.run P s₁ r = some s' := by
  intro l
  induction l with
  | nil => intro r s s' h; exact ⟨s, rfl, h⟩
  | cons e l ih =>
    intro r s s' h
    simp only [List.cons_append, Kernel.run] at h ⊢
    cases hs : Kernel.step P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s₁ => rw [hs] at h; exact ih r s₁ s' h

/-- (helper) The logs a seat holds are one log that grows. -/
theorem held_mono (P : Kernel.Params n) (s₀ : Kernel.State n) (held : ℕ → List (Kernel.Event n))
    (signs : ℕ → List (Kernel.Event n) → Prop) (T : ℕ) (h : Reads P s₀ held signs T) :
    ∀ t t', t ≤ t' → t' ≤ T → held t <+: held t' := by
  intro t t' h1
  induction h1 with
  | refl => intro _; exact List.prefix_refl _
  | step _ ih => intro h2; exact (ih (Nat.le_of_succ_le h2)).trans (h.appends _ h2)

/-- **What `Q` seats signed is one run of the kernel (Proposition 12.22(1), with Proposition 12.6(1)).** Let fewer
than `2Q − N` of the `N` seats be captured, and let the others read. Then the kernel accepts every state that `Q`
seats have signed; of any two such states one is a beginning of the other; and so any number of them are all
beginnings of the longest one. A captured seat may sign anything at any time. -/
theorem signed_one_run (P : Kernel.Params n) (s₀ : Kernel.State n) (N Q : ℕ)
    (held : ℕ → ℕ → List (Kernel.Event n)) (signs : ℕ → ℕ → List (Kernel.Event n) → Prop) (T : ℕ) (C : Finset ℕ)
    (hC : #C + N < 2 * Q) (hread : ∀ i < N, i ∉ C → Reads P s₀ (held i) (signs i) T) :
    (∀ l, Signed N Q signs T l → ∃ s, Kernel.run P s₀ l = some s) ∧
      (∀ l l', Signed N Q signs T l → Signed N Q signs T l' → l <+: l' ∨ l' <+: l) ∧
      ∀ L : Finset (List (Kernel.Event n)), L.Nonempty → (∀ l ∈ L, Signed N Q signs T l) →
        ∃ m ∈ L, ∀ l ∈ L, l <+: m := by
  have key : ∀ l l', Signed N Q signs T l → Signed N Q signs T l' →
      ∃ h, (∃ s, Kernel.run P s₀ h = some s) ∧ l <+: h ∧ l' <+: h := by
    rintro l l' ⟨A, hA, hAQ, hAs⟩ ⟨B, hB, hBQ, hBs⟩
    obtain ⟨i, hi, hiC⟩ := quorum_two_share N Q A B C hA hB hAQ hBQ hC
    rw [mem_inter] at hi
    have h1 := hread i (mem_range.1 (hA hi.1)) hiC
    obtain ⟨t, ht, h2⟩ := hAs i hi.1
    obtain ⟨t', ht', h3⟩ := hBs i hi.2
    exact ⟨held i T, h1.accepts T le_rfl, (h1.signs_held t ht l h2).trans (held_mono P s₀ _ _ T h1 t T ht le_rfl),
      (h1.signs_held t' ht' l' h3).trans (held_mono P s₀ _ _ T h1 t' T ht' le_rfl)⟩
  have hcomp : ∀ l l', Signed N Q signs T l → Signed N Q signs T l' → l <+: l' ∨ l' <+: l := by
    intro l l' h1 h2
    obtain ⟨h, -, h3, h4⟩ := key l l' h1 h2
    exact List.prefix_or_prefix_of_prefix h3 h4
  refine ⟨fun l hl => ?_, hcomp, fun L hL hs => ?_⟩
  · obtain ⟨h, ⟨s, h1⟩, ⟨r, rfl⟩, -⟩ := key l l hl hl
    obtain ⟨s₁, h2, -⟩ := run_append P l r s₀ s h1
    exact ⟨s₁, h2⟩
  · obtain ⟨m, hm, h1⟩ := L.exists_max_image List.length hL
    refine ⟨m, hm, fun l hl => ?_⟩
    rcases hcomp l m (hs l hl) (hs m hm) with h2 | h2
    · exact h2
    · rw [h2.eq_of_length_le (h1 l hl)]

/-- (definition) The rounds that a log opens. -/
def opened (l : List (Kernel.Event n)) : ℕ :=
  l.countP fun e => match e with
    | .newRound _ _ _ => true
    | _ => false

/-- (helper) What a log allots: the allotment stands as it was, or it was drawn from the allowance in this log. -/
theorem allot_spent (P : Kernel.Params n) : ∀ (l : List (Kernel.Event n)) (s s' : Kernel.State n),
    Kernel.run P s l = some s' → (opened l = 0 ∧ s'.allot = s.allot ∧ s'.spent = s.spent) ∨
      s.spent + s'.allot ≤ s'.spent := by
  intro l
  induction l with
  | nil => intro s s' h; simp only [Kernel.run, Option.some.injEq] at h; subst h; exact Or.inl ⟨rfl, rfl, rfl⟩
  | cons e l ih =>
    intro s s' h
    simp only [Kernel.run] at h
    cases hs : Kernel.step P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s₁ =>
      rw [hs] at h
      have h1 := ih s₁ s' h
      cases e with
      | newRound a θ D =>
        simp only [Kernel.step] at hs
        split_ifs at hs
        cases hs
        rcases h1 with ⟨-, h2, h3⟩ | h2
        · simp only at h2 h3; right; omega
        · simp only at h2; right; omega
      | admit p x =>
        simp only [Kernel.step] at hs
        split_ifs at hs
        cases hs
        simpa [opened] using h1
      | refer p => simp only [Kernel.step, Option.some.injEq] at hs; cases hs; simpa [opened] using h1
      | resolve p => simp only [Kernel.step, Option.some.injEq] at hs; cases hs; simpa [opened] using h1
      | exit p =>
        simp only [Kernel.step] at hs
        split_ifs at hs
        cases hs
        simpa [opened] using h1

/-- (definition) The kernel's state after a log, or the first state if the kernel refuses the log. -/
def stateOf (P : Kernel.Params n) (s₀ : Kernel.State n) (l : List (Kernel.Event n)) : Kernel.State n :=
  (Kernel.run P s₀ l).getD s₀

/-- (helper) Along states of one run that each open a further round, the allotments add up to at most what is spent.
-/
theorem allots_le_spent (P : Kernel.Params n) (s₀ : Kernel.State n) (l : ℕ → List (Kernel.Event n)) (T : ℕ)
    (hacc : ∀ t ≤ T, ∃ s, Kernel.run P s₀ (l t) = some s)
    (hone : ∀ t < T, l t <+: l (t + 1) ∨ l (t + 1) <+: l t) (hround : ∀ t ≤ T, opened (l t) = t + 1) :
    ∑ t ∈ range (T + 1), (stateOf P s₀ (l t)).allot ≤ (stateOf P s₀ (l T)).spent := by
  induction T with
  | zero =>
    obtain ⟨s, hs⟩ := hacc 0 le_rfl
    rw [zero_add, sum_range_one]
    simp only [stateOf, hs, Option.getD_some]
    rcases allot_spent P (l 0) s₀ s hs with h1 | h1
    · have := hround 0 le_rfl; omega
    · omega
  | succ T ih =>
    have h1 := ih (fun t ht => hacc t (by omega)) (fun t ht => hone t (by omega)) fun t ht => hround t (by omega)
    obtain ⟨s, hs⟩ := hacc (T + 1) le_rfl
    obtain ⟨s₁, hs₁⟩ := hacc T (Nat.le_succ T)
    have h2 : l T <+: l (T + 1) := by
      rcases hone T (Nat.lt_succ_self T) with h | ⟨r, hr⟩
      · exact h
      · have h3 := hround T (Nat.le_succ T)
        have h4 := hround (T + 1) le_rfl
        rw [← hr] at h3
        simp only [opened, List.countP_append] at h3 h4
        omega
    obtain ⟨r, hr⟩ := h2
    rw [← hr] at hs
    obtain ⟨s₂, h3, h4⟩ := run_append P _ _ _ _ hs
    rw [hs₁, Option.some.injEq] at h3
    subst h3
    rw [sum_range_succ]
    have h5 : stateOf P s₀ (l (T + 1)) = s := by simp only [stateOf, ← hr, hs, Option.getD_some]
    have h6 : stateOf P s₀ (l T) = s₁ := by simp only [stateOf, hs₁, Option.getD_some]
    rw [h6] at h1
    rw [h5]
    rcases allot_spent P r s₁ s h4 with ⟨h7, -⟩ | h7
    · have h8 := hround T (Nat.le_succ T)
      have h9 := hround (T + 1) le_rfl
      rw [← hr] at h9
      simp only [opened, List.countP_append] at h7 h8 h9
      omega
    · omega

/-- (helper) A log that opens no round leaves the allotment as it was. -/
theorem same_round (P : Kernel.Params n) (l : List (Kernel.Event n)) (hl : opened l = 0) :
    ∀ s s' : Kernel.State n, Kernel.run P s l = some s' → s'.allot = s.allot := by
  induction l with
  | nil => intro s s' h; simp only [Kernel.run, Option.some.injEq] at h; subst h; rfl
  | cons e l ih =>
    intro s s' h
    simp only [Kernel.run] at h
    cases hs : Kernel.step P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s₁ =>
      rw [hs] at h
      have h1 : opened l = 0 → s'.allot = s₁.allot := fun h2 => ih h2 s₁ s' h
      cases e with
      | newRound a θ D => simp [opened] at hl
      | admit p x =>
        simp only [Kernel.step] at hs
        split_ifs at hs
        cases hs
        exact h1 (by simpa [opened] using hl)
      | refer p =>
        simp only [Kernel.step, Option.some.injEq] at hs; cases hs; exact h1 (by simpa [opened] using hl)
      | resolve p =>
        simp only [Kernel.step, Option.some.injEq] at hs; cases hs; exact h1 (by simpa [opened] using hl)
      | exit p =>
        simp only [Kernel.step] at hs
        split_ifs at hs
        cases hs
        exact h1 (by simpa [opened] using hl)

/-- (definition) What gateways act on in round `t`, with the seats `C` captured by the end of it: the state `opening t`,
which opens the round, and states of the round up to `last t`.
- `few`: fewer than `2Q − N` seats are captured (Proposition 12.6(1)).
- `reads`: every other seat reads.
- `opening_signed`, `last_signed`: a gateway acts only on a state that `Q` seats have signed.
- `opening_fresh`, `last_fresh`: and only on a state of round `t`, whose log has opened the rounds `0` to `t` and no
  later one. -/
structure ActsOnSigned (P : Kernel.Params n) (s₀ : Kernel.State n) (N Q : ℕ) (held : ℕ → ℕ → List (Kernel.Event n))
    (signs : ℕ → ℕ → List (Kernel.Event n) → Prop) (C : Finset ℕ) (opening last : ℕ → List (Kernel.Event n))
    (t : ℕ) : Prop where
  few : #C + N < 2 * Q
  reads : ∀ i < N, i ∉ C → Reads P s₀ (held i) (signs i) t
  opening_signed : Signed N Q signs t (opening t)
  last_signed : Signed N Q signs t (last t)
  opening_fresh : opened (opening t) = t + 1
  last_fresh : opened (last t) = t + 1

/-- (definition) What the round's exposures carry: `c` times what the parties `A` of the adversary were admitted, and
every party's own hazard, in units of `scale`. It is the bound of premise (H) for the round. -/
noncomputable def hazard (P : Kernel.Params n) (scale : ℝ) (s : Kernel.State n) (A : Finset (Fin n)) : ℝ :=
  ((P.c : ℝ) * ∑ p ∈ A, (s.exp p : ℝ) + ∑ p, (P.u p : ℝ) * (s.exp p : ℝ)) / scale

/-- (helper) A state signed by the end of a round is signed by the end of any later one. -/
theorem signed_later (N Q : ℕ) (signs : ℕ → ℕ → List (Kernel.Event n) → Prop) (T T' : ℕ) (h : T ≤ T')
    (l : List (Kernel.Event n)) (hl : Signed N Q signs T l) : Signed N Q signs T' l := by
  obtain ⟨A, hA, hQ, hs⟩ := hl
  exact ⟨A, hA, hQ, fun i hi => let ⟨t, ht, h1⟩ := hs i hi; ⟨t, ht.trans h, h1⟩⟩

/-- **Its spend is within `L₀` (Proposition 12.22(1)).** Whatever the seats captured by each round sign, the
allotments of the states that gateways act on, one opening a round, add up to at most the allowance of the fresh
ledger. -/
theorem acted_within_allowance (P : Kernel.Params n) (s₀ : Kernel.State n) (N Q : ℕ)
    (held : ℕ → ℕ → List (Kernel.Event n)) (signs : ℕ → ℕ → List (Kernel.Event n) → Prop) (C : ℕ → Finset ℕ)
    (opening last : ℕ → List (Kernel.Event n)) (T : ℕ) (h0 : s₀.spent = 0)
    (h : ∀ t ≤ T, ActsOnSigned P s₀ N Q held signs (C t) opening last t) :
    ∑ t ∈ range (T + 1), (stateOf P s₀ (opening t)).allot ≤ s₀.remaining := by
  obtain ⟨h1, h2, -⟩ := signed_one_run P s₀ N Q held signs T (C T) (h T le_rfl).few (h T le_rfl).reads
  have h3 : ∀ t ≤ T, Signed N Q signs T (opening t) := fun t ht =>
    signed_later N Q signs t T ht _ (h t ht).opening_signed
  have h4 := allots_le_spent P s₀ opening T (fun t ht => h1 _ (h3 t ht))
    (fun t ht => h2 _ _ (h3 t ht.le) (h3 (t + 1) ht)) fun t ht => (h t ht).opening_fresh
  obtain ⟨s, hs⟩ := h1 _ (h3 T le_rfl)
  have h5 := Kernel.run_spent_le P _ s₀ s h0 hs
  simp only [stateOf, hs, Option.getD_some] at h4
  exact h4.trans h5

/-- **And its cover (Proposition 12.22(1)).** In every round, what the parties of the adversary, at most `m`, and all
parties were admitted on signed states carries at most the allotment of the round's signed opening. -/
theorem acted_covered (P : Kernel.Params n) (s₀ : Kernel.State n) (N Q : ℕ)
    (held : ℕ → ℕ → List (Kernel.Event n)) (signs : ℕ → ℕ → List (Kernel.Event n) → Prop) (C : Finset ℕ)
    (opening last : ℕ → List (Kernel.Event n)) (t : ℕ) (hcap : s₀.cap = 0) (hexp : ∀ p, s₀.exp p = 0)
    (h : ActsOnSigned P s₀ N Q held signs C opening last t) (A : Finset (Fin n)) (hA : #A ≤ P.m) (scale : ℝ)
    (hscale : 0 < scale) :
    hazard P scale (stateOf P s₀ (last t)) A ≤ (stateOf P s₀ (opening t)).allot / scale := by
  obtain ⟨h1, h2, -⟩ := signed_one_run P s₀ N Q held signs t C h.few h.reads
  obtain ⟨s, hs⟩ := h1 _ h.opening_signed
  obtain ⟨s', hs'⟩ := h1 _ h.last_signed
  have h3 : s'.allot = s.allot := by
    rcases h2 _ _ h.opening_signed h.last_signed with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [← hr] at hs'
      obtain ⟨s₁, h4, h5⟩ := run_append P _ _ _ _ hs'
      rw [hs, Option.some.injEq] at h4
      subst h4
      have h6 := h.opening_fresh
      have h7 := h.last_fresh
      rw [← hr] at h7
      simp only [opened, List.countP_append] at h6 h7
      exact same_round P r (by simp only [opened]; omega) s s' h5
    · rw [← hr] at hs
      obtain ⟨s₁, h4, h5⟩ := run_append P _ _ _ _ hs
      rw [hs', Option.some.injEq] at h4
      subst h4
      have h6 := h.opening_fresh
      have h7 := h.last_fresh
      rw [← hr] at h6
      simp only [opened, List.countP_append] at h6 h7
      exact (same_round P r (by simp only [opened]; omega) s' s h5).symm
  have h4 := Kernel.cover_real P s' (Kernel.run_inv P _ s₀ s' (Kernel.fresh_inv P s₀ hcap hexp) hs') A hA scale
    (hazard P scale s' A) hscale le_rfl
  simp only [stateOf, hs, hs', Option.getD_some]
  rwa [h3] at h4

/-- (helper) Steps that the kernel accepts, one after another, are one run of it. -/
theorem steps_run (P : Kernel.Params n) (s : ℕ → Kernel.State n) (e : ℕ → Kernel.Event n) (T : ℕ)
    (h : ∀ k < T, Kernel.step P (s k) (e k) = some (s (k + 1))) :
    Kernel.run P (s 0) ((List.range T).map e) = some (s T) := by
  induction T generalizing s e with
  | zero => rfl
  | succ T ih =>
    have h1 := ih (fun k => s (k + 1)) (fun k => e (k + 1)) fun k hk => h (k + 1) (by omega)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Kernel.run, h 0 (Nat.succ_pos T)]
    exact h1

/-- **The remark after Proposition 12.22(2): the extracted openings are one run of the kernel, and the round's cost fits
its allotment.** Let `s 0` be a fresh ledger, and let every opening `s (k + 1)` extracted for an entry `e k`, up to the
entry `T`, be the step that the kernel accepts from the opening `s k` extracted for the entry before, which is the case
outside the event `B_t`. Then the kernel accepts the entries as one run that ends in `s T`; any parties, at most `m`,
carry there, with every party's own hazard, at most the round's allotment; and at most the allowance is spent. -/
theorem extracted_one_run (P : Kernel.Params n) (s : ℕ → Kernel.State n) (e : ℕ → Kernel.Event n) (T : ℕ)
    (h0 : (s 0).spent = 0) (hcap : (s 0).cap = 0) (hexp : ∀ p, (s 0).exp p = 0)
    (h : ∀ k < T, Kernel.step P (s k) (e k) = some (s (k + 1))) :
    Kernel.run P (s 0) ((List.range T).map e) = some (s T) ∧
      (∀ A : Finset (Fin n), #A ≤ P.m → P.c * ∑ p ∈ A, (s T).exp p + ∑ p, P.u p * (s T).exp p ≤ (s T).allot) ∧
      (s T).spent ≤ (s 0).remaining := by
  have h1 := steps_run P s e T h
  exact ⟨h1, fun A hA => Kernel.run_cover P _ (s 0) (s T) hcap hexp h1 A hA, Kernel.run_spent_le P _ _ _ h0 h1⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- **Proposition 12.22(1), seats that read.** `G t`, known when round `t` begins, is the event that the certificates
hold through round `t`: then fewer than `2Q − N` seats are captured by its end, the other seats read, gateways act
only on states of the round that `Q` seats have signed (`ActsOnSigned`), and the adversary holds at most `m` parties.
The signed opening of a round is known when the round begins. Premise (H): given the history, the chance of a severe
harm through the bottleneck in the round is at most the mean of what the admitted exposures carry (`hazard`). Then the
chance of a severe harm through the bottleneck, ever, is at most `L₀ + δ`, where `L₀` is the kernel's allowance and
`δ` bounds the chance that the certificates ever fail. No premise names a commitment, a proof, or a reader of the
public log. The proof is that of Theorem 5.1 (`Veil.LedgerSpace.ledger_space_ever`), whose two premises on the
allotments, cover and spend, are derived here from the signatures. -/
theorem seats_that_read [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S G : ℕ → Set Ω)
    (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G)
    (P : Kernel.Params n) (s₀ : Kernel.State n) (h0 : s₀.spent = 0) (hcap : s₀.cap = 0) (hexp : ∀ p, s₀.exp p = 0)
    (N Q : ℕ) (held : ℕ → ℕ → Ω → List (Kernel.Event n)) (signs : ℕ → ℕ → Ω → List (Kernel.Event n) → Prop)
    (captured : ℕ → Ω → Finset ℕ) (opening last : ℕ → Ω → List (Kernel.Event n))
    (hacts : ∀ t, ∀ ω ∈ G t, ActsOnSigned P s₀ N Q (fun i k => held i k ω) (fun i k => signs i k ω) (captured t ω)
      (fun k => opening k ω) (fun k => last k ω) t)
    (hknown : ∀ t, @Measurable Ω (List (Kernel.Event n)) (F t) ⊤ (opening t)) (scale : ℝ) (hscale : 0 < scale)
    (party : ℕ → Ω → Finset (Fin n)) (hparty : ∀ t, ∀ ω ∈ G t, #(party t ω) ≤ P.m)
    (hH : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t →
      (μ⟦S (t + 1)|F t⟧) ω ≤ (μ[fun ω => hazard P scale (stateOf P s₀ (last t ω)) (party t ω) | F t]) ω)
    (δ : ℝ) (hδ : 0 ≤ δ) (hcert : μ (⋃ t, (G t)ᶜ) ≤ ENNReal.ofReal δ) :
    μ (⋃ t, S (t + 1)) ≤ ENNReal.ofReal (s₀.remaining / scale + δ) := by
  set a : ℕ → Ω → ℝ := fun t ω => ((stateOf P s₀ (opening t ω)).allot : ℝ) / scale with ha
  have ha0 : ∀ t ω, 0 ≤ a t ω := fun t ω => by positivity
  have ham : ∀ t, Measurable[F t] (a t) := fun t =>
    (measurable_from_top (f := fun l => ((stateOf P s₀ l).allot : ℝ) / scale)).comp (hknown t)
  have hspent : ∀ t, ∀ ω ∈ G t, ∑ i ∈ range (t + 1), a i ω ≤ s₀.remaining / scale := by
    intro t ω hω
    have h1 := acted_within_allowance P s₀ N Q (fun i k => held i k ω) (fun i k => signs i k ω) (fun t => captured t ω)
      (fun k => opening k ω) (fun k => last k ω) t h0 fun i hi => hacts i ω (hanti hi hω)
    simp only [ha]
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hscale.le
  have hcover : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦S (t + 1)|F t⟧) ω ≤ a t ω := by
    intro t
    set H : Ω → ℝ := fun ω => hazard P scale (stateOf P s₀ (last t ω)) (party t ω) with hHdef
    suffices h : ∀ᵐ ω ∂μ, ω ∈ G t → (μ[H | F t]) ω ≤ a t ω by
      filter_upwards [hH t, h] with ω h1 h2 h3 using (h1 h3).trans (h2 h3)
    by_cases hi : Integrable H μ
    · have h1 : ∀ ω, (G t).indicator H ω ≤ (G t).indicator (a t) ω := fun ω => by
        by_cases hω : ω ∈ G t
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
          exact acted_covered P s₀ N Q _ _ (captured t ω) _ _ t hcap hexp (hacts t ω hω) _ (hparty t ω hω) scale hscale
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
      have h2 : Measurable[F t] ((G t).indicator (a t)) := (ham t).indicator (hG t)
      have h3 : Integrable ((G t).indicator (a t)) μ := by
        refine Integrable.of_bound (h2.mono (F.le t) le_rfl).aestronglyMeasurable (s₀.remaining / scale)
          (Eventually.of_forall fun ω => ?_)
        by_cases hω : ω ∈ G t
        · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (ha0 t ω)]
          exact (single_le_sum (f := fun i => a i ω) (fun i _ => ha0 i ω) (self_mem_range_succ t)).trans (hspent t ω hω)
        · rw [Set.indicator_of_notMem hω, norm_zero]; positivity
      have h4 := condExp_mono (m := F t) (hi.indicator (F.le t _ (hG t))) h3 (Eventually.of_forall h1)
      rw [condExp_of_stronglyMeasurable (F.le t) h2.stronglyMeasurable h3] at h4
      filter_upwards [h4, condExp_indicator hi (hG t)] with ω h5 h6 hω
      rw [h6, Set.indicator_of_mem hω, Set.indicator_of_mem hω] at h5
      exact h5
    · rw [condExp_of_not_integrable hi]
      exact Eventually.of_forall fun ω _ => ha0 t ω
  have h1 := LedgerSpace.ledger_space_ever F S G hS hG hanti a ham ha0 (s₀.remaining / scale) hcover fun t =>
    Eventually.of_forall fun ω hω => by
      have h2 := hspent t ω hω
      rw [sum_range_succ] at h2
      simp only [LedgerSpace.allowance]
      linarith
  rw [ENNReal.ofReal_add (by positivity) hδ, add_comm]
  exact h1.trans (add_le_add hcert le_rfl)

end Seats

end Veil.LastParts
