/-
veil: release 55, order of service when each review stays on one seat (Proposition 13.5). PROOFS, 22 December 2026.
The statements are those of statements/ServiceOrder_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.ServiceOrder: order of service when each review stays on one seat

Proposition 13.5 as version 4 prints it bounds the wait of a class by `T_c + Y0/R_c`, with `b` the review work in
progress. For a pool of two or more seats, with each review on one seat, that is false (`printed_bound_false`). This
module proves the corrected bounds, for a finite set of reviews with admissions, starts, sizes, and seats, in
continuous time. The theorems of `Veil.Spillover` (`class_wait_le` and the rest) stand: they bound amounts of work, and
assume a bound on what later classes complete. A review *waits* until a seat starts it; once started it keeps its seat
until it is finished.

1. `exists_stretch`, `start_amount`: a review of size `w` starts at most `T + (b + Y − w) / Ω` after the last moment at
   which no review of its class or an earlier one was waiting; `b` is the work in progress at that moment, `Y` the work
   of its class and of earlier ones admitted since.
2. `finish_amount`: on a seat of rate `r` it ends within `T + (b + Y) / Ω + (1 − r / Ω) · (its time on the seat)`;
   `equal_seats_finish`: with `n` equal seats the last term is `(w / r) (1 − 1 / n)`.
3. `class_start_le`, `class_finish_le`: the same with arrival bounds `Y0 + Y1 x`, for every class;
   `first_class_finish_le`, `equal_seats_first_class` for the first class. `kept_seats_start_le`,
   `kept_seats_finish_le`, and, with the paper's `b₁ + b'`, `kept_seats_finish_split` are part 2 of 13.5; part 3 of
   13.5 is `class_finish_le` with `J` the reviews on the qualified seats.
4. `one_seat_first_class`: with one seat the printed bound holds.
5. `rate_serves`, `inProg_le`: seats of constant rate that never stand idle while a review waits meet the premise with
   `T = 0`, and `b` is at most `Ω` times the longest time a review holds a seat.
6. `extra_term_attained`: for every number of seats the bound of `equal_seats_first_class` is attained.
   `last_class_needs_b`: the last class needs the work in progress too.
7. `class_finish_le_of_guarantee`: seats that may pause with a review in hand.
8. `first_class_rounds`, `real_windows`: arrival bounds that hold for whole rounds only.
-/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace Veil.ServiceOrder

/-- A record of reviews on seats. Review `i` is admitted at `adm i`, holds seat `seat i` from `start i` to `stop i`,
and is `size i` units of work, of which `prog i t` are complete at time `t`: none before the start, all from the stop
on. No seat holds two reviews at once. -/
structure Pool (ι κ : Type*) where
  seat : ι → κ
  adm : ι → ℝ
  start : ι → ℝ
  stop : ι → ℝ
  size : ι → ℝ
  prog : ι → ℝ → ℝ
  adm_le : ∀ i, adm i ≤ start i
  start_le : ∀ i, start i ≤ stop i
  size_nonneg : ∀ i, 0 ≤ size i
  mono : ∀ i, Monotone (prog i)
  before : ∀ i t, t ≤ start i → prog i t = 0
  after : ∀ i t, stop i ≤ t → prog i t = size i
  alone : ∀ i j, i ≠ j → seat i = seat j → stop i ≤ start j ∨ stop j ≤ start i

variable {ι κ : Type*}

/-- Review `i` waits at time `x`: it has been admitted and no seat has started it. -/
def Pool.Waits (P : Pool ι κ) (i : ι) (x : ℝ) : Prop := P.adm i < x ∧ x < P.start i

/-- From `σ` to `t` is a stretch for the reviews `E`: none of them admitted before `σ` is still to be started at `σ`,
and at every moment between, one of them waits. -/
def Pool.IsStretch (P : Pool ι κ) (E : Finset ι) (σ t : ℝ) : Prop :=
  (∀ i ∈ E, P.adm i < σ → P.start i ≤ σ) ∧ ∀ x, σ < x → x < t → ∃ i ∈ E, P.Waits i x

/-- The work in progress at `σ` among the counted reviews `J`: what is left of each one started by then. A review of
`E` admitted at `σ` itself is not counted here, since it is counted as an arrival. -/
noncomputable def Pool.inProg (P : Pool ι κ) (J E : Finset ι) (σ : ℝ) : ℝ :=
  ∑ j ∈ J with P.start j ≤ σ ∧ (j ∈ E → P.adm j < σ), (P.size j - P.prog j σ)

/-- The work of the reviews `A` admitted from `s` to `t`, both ends included. -/
noncomputable def Pool.arr (P : Pool ι κ) (A : Finset ι) (s t : ℝ) : ℝ :=
  ∑ i ∈ A with s ≤ P.adm i ∧ P.adm i ≤ t, P.size i

/-- Order of service between classes: none of the reviews `J` outside `E` starts while a review of `E` waits. -/
def Pool.Yields (P : Pool ι κ) (J E : Finset ι) : Prop :=
  ∀ i ∈ E, ∀ j ∈ J, j ∉ E → ¬ P.Waits i (P.start j)

/-- Order of service within a class: reviews of `M` start in the order of their admission. -/
def Pool.InOrder (P : Pool ι κ) (M : Finset ι) : Prop :=
  ∀ i ∈ M, ∀ j ∈ M, P.adm i < P.adm j → P.start i ≤ P.start j

/-- The service premise: over every stretch for `E`, the counted reviews `J` are completed at rate `Ω` at least,
after a delay `T`. -/
def Pool.Serves (P : Pool ι κ) (J E : Finset ι) (Ω T : ℝ) : Prop :=
  ∀ s t, s ≤ t → P.IsStretch E s t → Ω * ((t - s) - T) ≤ ∑ j ∈ J, (P.prog j t - P.prog j s)

/-- The premise on the work in progress: when a stretch for `E` that ends with the start of `q` begins, at most `b` is
in progress among the counted reviews `J`. Nothing is asked at other moments. -/
def Pool.BeginsWithin (P : Pool ι κ) (J E : Finset ι) (q : ι) (b : ℝ) : Prop :=
  ∀ σ, σ ≤ P.adm q → P.IsStretch E σ (P.start q) → P.inProg J E σ ≤ b

/-- **A bound at every moment is enough** for the premise on the work in progress, such as that of `inProg_le`. -/
theorem beginsWithin_of_forall (P : Pool ι κ) (J E : Finset ι) (q : ι) (b : ℝ) (h : ∀ σ, P.inProg J E σ ≤ b) :
    P.BeginsWithin J E q b := by
  exact fun σ _ _ => h σ

/-- **A strict guarantee is enough for every class.** If the premise holds over every stretch throughout which some
review waits, wherever it starts, it holds for every set `E` of classes. -/
theorem serves_of_strict (P : Pool ι κ) (J E : Finset ι) (Ω T : ℝ)
    (h : ∀ s t, s ≤ t → (∀ x, s < x → x < t → ∃ i, P.Waits i x) →
      Ω * ((t - s) - T) ≤ ∑ j ∈ J, (P.prog j t - P.prog j s)) : P.Serves J E Ω T := by
  exact fun s t hst hE => h s t hst fun x h1 h2 => let ⟨i, _, hi⟩ := hE.2 x h1 h2; ⟨i, hi⟩

/-! ### 1. The start -/

/-- (helper) Progress is never negative. -/
theorem prog_nonneg (P : Pool ι κ) (i : ι) (t : ℝ) : 0 ≤ P.prog i t := by
  rcases le_total t (P.start i) with h | h
  · rw [P.before i t h]
  · rw [← P.before i (P.start i) le_rfl]; exact P.mono i h

/-- (helper) Progress is never more than the size. -/
theorem prog_le_size (P : Pool ι κ) (i : ι) (t : ℝ) : P.prog i t ≤ P.size i := by
  rcases le_total t (P.stop i) with h | h
  · rw [← P.after i (P.stop i) le_rfl]; exact P.mono i h
  · rw [P.after i t h]

/-- **Every wait lies in a stretch.** For a review `q` of `E` there is a moment `σ`, no later than its admission and
itself the admission of a review of `E`, from which to the start of `q` some review of `E` always waits, and at which
none admitted before was still to be started. -/
theorem exists_stretch (P : Pool ι κ) (E : Finset ι) (q : ι) (hq : q ∈ E) :
    ∃ σ, σ ≤ P.adm q ∧ (∃ i ∈ E, P.adm i = σ) ∧ P.IsStretch E σ (P.start q) := by
  set C : Finset ι := {i ∈ E | P.adm i ≤ P.adm q ∧ ∀ j ∈ E, P.adm j < P.adm i → P.start j ≤ P.adm i} with hC
  have hne : C.Nonempty := by
    obtain ⟨m, hm, hmin⟩ := E.exists_min_image P.adm ⟨q, hq⟩
    exact ⟨m, by rw [hC, mem_filter]; exact ⟨hm, hmin q hq, fun j hj h => absurd (hmin j hj) (not_le.2 h)⟩⟩
  obtain ⟨m, hm, hmax⟩ := C.exists_max_image P.adm hne
  rw [hC, mem_filter] at hm
  refine ⟨P.adm m, hm.2.1, ⟨m, hm.1, rfl⟩, hm.2.2, fun x hx1 hx2 => ?_⟩
  by_contra hno
  have hall : ∀ i ∈ E, P.adm i < x → P.start i ≤ x := fun i hi h1 => by
    by_contra h2
    exact hno ⟨i, hi, h1, not_le.1 h2⟩
  have hqx : x ≤ P.adm q := by
    by_contra h
    exact absurd (hall q hq (not_le.1 h)) (not_le.2 hx2)
  obtain ⟨m', hm', hmin'⟩ := (E.filter fun i => x ≤ P.adm i).exists_min_image P.adm
    ⟨q, mem_filter.2 ⟨hq, hqx⟩⟩
  rw [mem_filter] at hm'
  have hmem : m' ∈ C := by
    rw [hC, mem_filter]
    refine ⟨hm'.1, hmin' q (mem_filter.2 ⟨hq, hqx⟩), fun j hj h => ?_⟩
    have hjx : P.adm j < x := by
      by_contra h'
      exact absurd (hmin' j (mem_filter.2 ⟨hj, not_lt.1 h'⟩)) (not_le.2 h)
    exact (hall j hj hjx).trans hm'.2
  have := hmax m' hmem
  linarith [hm'.2]

/-- (helper) What the counted reviews complete over a stretch was in progress when it began, or belongs to a review
of `E` admitted since and started before the end. -/
theorem work_le (P : Pool ι κ) (J E : Finset ι) (σ s : ℝ) (hst : P.IsStretch E σ s)
    (hy : P.Yields J E) :
    ∑ j ∈ J, (P.prog j s - P.prog j σ)
      ≤ P.inProg J E σ + ∑ j ∈ E with σ ≤ P.adm j ∧ P.start j < s, P.size j := by
  have h2 : ∑ j ∈ J with j ∈ E ∧ σ ≤ P.adm j ∧ P.start j < s, P.size j
      ≤ ∑ j ∈ E with σ ≤ P.adm j ∧ P.start j < s, P.size j :=
    sum_le_sum_of_subset_of_nonneg (fun j hj => by
      rw [mem_filter] at hj ⊢; exact hj.2) fun j _ _ => P.size_nonneg j
  refine le_trans ?_ (add_le_add le_rfl h2)
  rw [Pool.inProg, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have h0 := prog_nonneg P j σ
  have h1 := prog_le_size P j s
  have h3 := prog_le_size P j σ
  have h4 := P.size_nonneg j
  by_cases hA : P.start j ≤ σ ∧ (j ∈ E → P.adm j < σ)
  · rw [ite_eq_left hA]
    split_ifs <;> linarith
  · rw [ite_eq_right hA, zero_add]
    by_cases hs : s ≤ P.start j
    · rw [P.before j s hs]
      split_ifs <;> linarith
    · have hs' : P.start j < s := not_le.1 hs
      have hB : j ∈ E ∧ σ ≤ P.adm j ∧ P.start j < s := by
        by_cases hE : j ∈ E
        · refine ⟨hE, ?_, hs'⟩
          by_contra h
          exact hA ⟨hst.1 j hE (not_le.1 h), fun _ => not_le.1 h⟩
        · exfalso
          have hσj : σ < P.start j := by
            by_contra h
            exact hA ⟨not_lt.1 h, fun h' => absurd h' hE⟩
          obtain ⟨i, hi, hw⟩ := hst.2 _ hσj hs'
          exact hy i hi j hj hE hw
      rw [ite_eq_left hB]
      linarith

/-- (helper) The reviews of `H ∪ M` admitted since `σ` and started before `q ∈ M`, first in, first out within `M`,
are at most the work of `H` admitted until `q` starts and the work of `M` admitted until `q` is, less `q` itself. -/
theorem started_le (P : Pool ι κ) (H M : Finset ι) (hd : Disjoint H M) (hf : P.InOrder M) (q : ι) (hq : q ∈ M)
    (σ : ℝ) (hσ : σ ≤ P.adm q) :
    ∑ j ∈ H ∪ M with σ ≤ P.adm j ∧ P.start j < P.start q, P.size j
      ≤ P.arr H σ (P.start q) + P.arr M σ (P.adm q) - P.size q := by
  rw [filter_union, sum_union (disjoint_filter_filter hd)]
  have h1 : ∑ j ∈ H with σ ≤ P.adm j ∧ P.start j < P.start q, P.size j ≤ P.arr H σ (P.start q) :=
    sum_le_sum_of_subset_of_nonneg (fun j hj => by
      rw [mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.1, (P.adm_le j).trans hj.2.2.le⟩) fun j _ _ => P.size_nonneg j
  have hqm : q ∈ M.filter fun i => σ ≤ P.adm i ∧ P.adm i ≤ P.adm q := mem_filter.2 ⟨hq, hσ, le_rfl⟩
  have h2 : ∑ j ∈ M with σ ≤ P.adm j ∧ P.start j < P.start q, P.size j + P.size q ≤ P.arr M σ (P.adm q) := by
    rw [Pool.arr, ← add_sum_erase _ _ hqm, add_comm]
    refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => P.size_nonneg j)
    rw [mem_filter] at hj
    rw [mem_erase, mem_filter]
    refine ⟨fun h => ?_, hj.1, hj.2.1, ?_⟩
    · rw [h] at hj; exact lt_irrefl _ hj.2.2
    · by_contra h
      exact absurd (hf q hq j hj.1 (not_le.1 h)) (not_le.2 hj.2.2)
  linarith

/-- **The start, in amounts.** `M` is the class of review `q`, `H` the earlier classes, `J` the reviews on the seats
that count (all of them in part 1, those on the seats qualified for the class in part 3). Over a stretch from `σ` to
the start of `q`: `Ω (start − σ − T) ≤ b + Y − w`, with `b` the work in progress at `σ`, `Y` the work of the class
admitted from `σ` until `q` was, `q` included, and of the earlier classes until `q` starts, and `w` the size of
`q`. -/
theorem start_amount (P : Pool ι κ) (J H M : Finset ι) (hd : Disjoint H M) (Ω T : ℝ)
    (hserv : P.Serves J (H ∪ M) Ω T) (hy : P.Yields J (H ∪ M)) (hf : P.InOrder M) (q : ι) (hq : q ∈ M)
    (σ : ℝ) (hσ : σ ≤ P.adm q) (hst : P.IsStretch (H ∪ M) σ (P.start q)) :
    Ω * ((P.start q - σ) - T)
      ≤ P.inProg J (H ∪ M) σ + (P.arr H σ (P.start q) + P.arr M σ (P.adm q)) - P.size q := by
  have h1 := hserv σ (P.start q) (hσ.trans (P.adm_le q)) hst
  have h2 := work_le P J (H ∪ M) σ (P.start q) hst hy
  have h3 := started_le P H M hd hf q hq σ hσ
  linarith

/-! ### 2. The end -/

/-- **The end, in amounts.** If the seat of `q` works on it at a rate of at least `r` while it holds it, `q` ends
within `T + (b + Y) / Ω + (1 − r / Ω) · (its time on the seat)` of the start of the stretch. -/
theorem finish_amount (P : Pool ι κ) (J H M : Finset ι) (hd : Disjoint H M) (Ω T r : ℝ) (hΩ : 0 < Ω)
    (hserv : P.Serves J (H ∪ M) Ω T) (hy : P.Yields J (H ∪ M)) (hf : P.InOrder M) (q : ι) (hq : q ∈ M)
    (hr : r * (P.stop q - P.start q) ≤ P.size q)
    (σ : ℝ) (hσ : σ ≤ P.adm q) (hst : P.IsStretch (H ∪ M) σ (P.start q)) :
    P.stop q - σ ≤ T + (P.inProg J (H ∪ M) σ + (P.arr H σ (P.start q) + P.arr M σ (P.adm q))) / Ω
      + (1 - r / Ω) * (P.stop q - P.start q) := by
  have h1 := start_amount P J H M hd Ω T hserv hy hf q hq σ hσ hst
  set b := P.inProg J (H ∪ M) σ + (P.arr H σ (P.start q) + P.arr M σ (P.adm q))
  have e : T + b / Ω + (1 - r / Ω) * (P.stop q - P.start q)
      = (Ω * T + b - r * (P.stop q - P.start q)) / Ω + (P.stop q - P.start q) := by
    field_simp; ring
  rw [e]
  have : P.start q - σ ≤ (Ω * T + b - r * (P.stop q - P.start q)) / Ω := by
    rw [le_div_iff₀ hΩ]; linarith
  linarith

/-- Every seat `k` works at its own constant rate `r k` for as long as it holds a review, so a review of size `w` holds
it `w / r k` rounds. -/
def Pool.AtRate (P : Pool ι κ) (r : κ → ℝ) : Prop :=
  (∀ i, P.stop i = P.start i + P.size i / r (P.seat i)) ∧
    ∀ i t, P.start i ≤ t → t ≤ P.stop i → P.prog i t = r (P.seat i) * (t - P.start i)

/-- No seat of `S` stands idle while a review of `E` waits. -/
def Pool.Busy (P : Pool ι κ) (S : Finset κ) (E : Finset ι) : Prop :=
  ∀ i ∈ E, ∀ x, P.Waits i x → ∀ k ∈ S, ∃ j, P.seat j = k ∧ P.start j ≤ x ∧ x ≤ P.stop j

/-- (helper) If closed intervals cover an open one, the lengths of their parts inside it add to at least its
length. -/
theorem cover_le (A : Finset ι) (u v : ι → ℝ) (s t : ℝ)
    (h : ∀ x, s < x → x < t → ∃ j ∈ A, u j ≤ x ∧ x ≤ v j) :
    t - s ≤ ∑ j ∈ A, max 0 (min (v j) t - max (u j) s) := by
  have h1 : Set.Ioo s t ⊆ ⋃ j ∈ A, Set.Icc (max (u j) s) (min (v j) t) := by
    intro x hx
    obtain ⟨j, hj, h1, h2⟩ := h x hx.1 hx.2
    exact Set.mem_biUnion hj ⟨max_le h1 hx.1.le, le_min h2 hx.2.le⟩
  have h2 := (measure_mono h1).trans (measure_biUnion_finset_le (μ := volume) A _)
  simp only [Real.volume_Ioo, Real.volume_Icc] at h2
  have h3 : ∑ j ∈ A, ENNReal.ofReal (min (v j) t - max (u j) s)
      = ENNReal.ofReal (∑ j ∈ A, max 0 (min (v j) t - max (u j) s)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => le_max_left _ _]
    refine sum_congr rfl fun j _ => ?_
    rcases le_total 0 (min (v j) t - max (u j) s) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  rw [h3] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun j _ => le_max_left _ _)).1 h2

/-- (helper) At a constant rate, progress over `s, t` is the rate times the time on the seat within `s, t`. -/
theorem rate_prog (P : Pool ι κ) (r : κ → ℝ) (hP : P.AtRate r) (i : ι) (s t : ℝ) (hst : s ≤ t) :
    r (P.seat i) * max 0 (min (P.stop i) t - max (P.start i) s) = P.prog i t - P.prog i s := by
  have hs := P.start_le i
  have hstop : P.size i = r (P.seat i) * (P.stop i - P.start i) := by
    rw [← hP.2 i (P.stop i) hs le_rfl, P.after i _ le_rfl]
  rcases le_total t (P.start i) with h1 | h1
  · rw [P.before i t h1, P.before i s (hst.trans h1), max_eq_left, mul_zero, sub_zero]
    linarith [min_le_right (P.stop i) t, le_max_left (P.start i) s]
  · rcases le_total (P.stop i) s with h2 | h2
    · rw [P.after i t (h2.trans hst), P.after i s h2, max_eq_left, mul_zero, sub_self]
      linarith [min_le_left (P.stop i) t, le_max_right (P.start i) s]
    · have ht : P.prog i t = r (P.seat i) * (min (P.stop i) t - P.start i) := by
        rcases le_total (P.stop i) t with h | h
        · rw [min_eq_left h, P.after i t h, hstop]
        · rw [min_eq_right h, hP.2 i t h1 h]
      have hs' : P.prog i s = r (P.seat i) * (max (P.start i) s - P.start i) := by
        rcases le_total (P.start i) s with h | h
        · rw [max_eq_right h, hP.2 i s h h2]
        · rw [max_eq_left h, P.before i s h, sub_self, mul_zero]
      rw [ht, hs', max_eq_right]
      · ring
      · rw [sub_nonneg]; exact max_le (le_min hs h1) (le_min h2 hst)

/-- **Seats of constant rate meet the service premise.** Seats `S` of rates `r k` that never stand idle while a review
of `E` waits complete, over every stretch for `E`, at least their total rate, with no delay. -/
theorem rate_serves [Fintype ι] (P : Pool ι κ) (S : Finset κ) (E : Finset ι) (r : κ → ℝ) (hr : ∀ k, 0 < r k)
    (hP : P.AtRate r) (hb : P.Busy S E) :
    P.Serves {j | P.seat j ∈ S} E (∑ k ∈ S, r k) 0 := by
  intro s t hst hstr
  rw [sub_zero, sum_mul]
  have h1 : ∑ j ∈ ({j | P.seat j ∈ S} : Finset ι), (P.prog j t - P.prog j s)
      = ∑ k ∈ S, ∑ j ∈ ({j | P.seat j ∈ S} : Finset ι) with P.seat j = k, (P.prog j t - P.prog j s) :=
    (sum_fiberwise_of_maps_to (fun j hj => by simpa using hj) _).symm
  rw [h1]
  refine sum_le_sum fun k hk => ?_
  have h2 : ∑ j ∈ ({j | P.seat j ∈ S} : Finset ι) with P.seat j = k, (P.prog j t - P.prog j s)
      = r k * ∑ j ∈ ({j | P.seat j ∈ S} : Finset ι) with P.seat j = k,
          max 0 (min (P.stop j) t - max (P.start j) s) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← rate_prog P r hP j s t hst, (mem_filter.1 hj).2]
  rw [h2]
  refine mul_le_mul_of_nonneg_left (cover_le _ P.start P.stop s t fun x hx1 hx2 => ?_) (hr k).le
  obtain ⟨i, hi, hw⟩ := hstr.2 x hx1 hx2
  obtain ⟨j, hj, h3, h4⟩ := hb i hi x hw k hk
  exact ⟨j, by simp [hj, hk], h3, h4⟩

/-- **The work in progress.** On seats `S` of constant rates `r k`, if none holds a review longer than `τ`, the work
in progress at any moment is at most `(∑ r k) τ`. -/
theorem inProg_le [Fintype ι] (P : Pool ι κ) (S : Finset κ) (E : Finset ι) (r : κ → ℝ) (hr : ∀ k, 0 < r k)
    (hP : P.AtRate r) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ : ∀ i, P.stop i - P.start i ≤ τ) (σ : ℝ) :
    P.inProg {j | P.seat j ∈ S} E σ ≤ (∑ k ∈ S, r k) * τ := by
  rw [Pool.inProg, sum_mul]
  set A : Finset ι := {j ∈ ({j | P.seat j ∈ S} : Finset ι) | P.start j ≤ σ ∧ (j ∈ E → P.adm j < σ)} with hA
  have h1 : ∑ j ∈ A, (P.size j - P.prog j σ) = ∑ k ∈ S, ∑ j ∈ A with P.seat j = k, (P.size j - P.prog j σ) :=
    (sum_fiberwise_of_maps_to (fun j hj => by
      rw [hA, mem_filter] at hj; simpa using hj.1) _).symm
  rw [h1]
  refine sum_le_sum fun k _ => ?_
  by_cases hex : ∃ j ∈ A.filter (fun j => P.seat j = k), σ < P.stop j
  · obtain ⟨j, hj, hjσ⟩ := hex
    have hj' := mem_filter.1 hj
    have hjA := hj'.1
    rw [hA, mem_filter] at hjA
    rw [sum_eq_single_of_mem j hj]
    · have h2 := rate_prog P r hP j (P.start j) (P.stop j) (P.start_le j)
      rw [min_self, max_self, P.after j _ le_rfl, P.before j _ le_rfl, sub_zero,
        max_eq_right (sub_nonneg.2 (P.start_le j)), hj'.2] at h2
      have h3 := prog_nonneg P j σ
      have h4 := mul_le_mul_of_nonneg_left (hτ j) (hr k).le
      linarith
    · intro i hi hij
      have hi' := mem_filter.1 hi
      have hiA := hi'.1
      rw [hA, mem_filter] at hiA
      rcases P.alone i j hij (hi'.2.trans hj'.2.symm) with h | h
      · rw [P.after i σ (h.trans hjA.2.1), sub_self]
      · exact absurd (h.trans hiA.2.1) (not_le.2 hjσ)
  · rw [sum_eq_zero fun j hj => ?_]
    · exact mul_nonneg (hr k).le hτ0
    · rw [P.after j σ (not_lt.1 fun h => hex ⟨j, hj, h⟩), sub_self]

/-- **`n` equal seats.** For seats of one rate `r`, `n` of them, that never stand idle while a review of the class of
`q` or of an earlier one waits: `q`, of size `w`, starts within `(b + Y − w) / Ω` of the start of the stretch and ends
within `(b + Y) / Ω + (w / r) (1 − 1 / n)` of it, with `Ω = n r`. -/
theorem equal_seats_finish [Fintype ι] [Fintype κ] [Nonempty κ] (P : Pool ι κ) (H M : Finset ι)
    (hd : Disjoint H M) (r : ℝ) (hr : 0 < r) (hP : P.AtRate fun _ => r) (hb : P.Busy univ (H ∪ M))
    (hy : P.Yields univ (H ∪ M)) (hf : P.InOrder M) (q : ι) (hq : q ∈ M)
    (σ : ℝ) (hσ : σ ≤ P.adm q) (hst : P.IsStretch (H ∪ M) σ (P.start q)) :
    let b := P.inProg univ (H ∪ M) σ
    let Y := P.arr H σ (P.start q) + P.arr M σ (P.adm q)
    P.start q - σ ≤ (b + Y - P.size q) / (Fintype.card κ * r) ∧
      P.stop q - σ ≤ (b + Y) / (Fintype.card κ * r) + P.size q / r * (1 - 1 / Fintype.card κ) := by
  have hn : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hs := rate_serves P univ (H ∪ M) (fun _ => r) (fun _ => hr) hP hb
  have e1 : ({j | P.seat j ∈ (univ : Finset κ)} : Finset ι) = univ := by ext; simp
  rw [e1, sum_const, card_univ, nsmul_eq_mul] at hs
  have hΩ : (0 : ℝ) < Fintype.card κ * r := mul_pos hn hr
  have hw : P.stop q - P.start q = P.size q / r := by rw [hP.1 q]; ring
  have h1 := start_amount P univ H M hd _ 0 hs hy hf q hq σ hσ hst
  have h2 := finish_amount P univ H M hd _ 0 r hΩ hs hy hf q hq (by rw [hw, mul_div_cancel₀ _ hr.ne']) σ hσ hst
  refine ⟨by rw [le_div_iff₀ hΩ]; linarith, ?_⟩
  rw [zero_add, hw] at h2
  have e2 : r / (Fintype.card κ * r) = 1 / (Fintype.card κ : ℝ) := by field_simp
  rw [e2] at h2
  linarith

/-! ### 3. With arrival bounds -/

/-- **The start, for every class.** Let the work in progress when the stretch before the start of `q` begins be at most
`b`, the work of the earlier classes admitted from any moment `s` to any later `t` be at most `Y0H + Y1H (t − s)`, that
of the class at most `Y0 + Y1 (t − s)`, `R = Ω − Y1H > 0`, and `Y1 ≤ R`. A review of size `w` then starts within `(Ω T
+ b + Y0H) / R + (Y0 − w) / R` of its admission. -/
theorem class_start_le (P : Pool ι κ) (J H M : Finset ι) (hd : Disjoint H M) (Ω T b Y0H Y1H Y0 Y1 : ℝ)
    (hserv : P.Serves J (H ∪ M) Ω T) (hy : P.Yields J (H ∪ M)) (hf : P.InOrder M)
    (harrH : ∀ s t, s ≤ t → P.arr H s t ≤ Y0H + Y1H * (t - s))
    (harrM : ∀ s t, s ≤ t → P.arr M s t ≤ Y0 + Y1 * (t - s))
    (hR : 0 < Ω - Y1H) (hY1 : Y1 ≤ Ω - Y1H) (q : ι) (hq : q ∈ M) (hbl : P.BeginsWithin J (H ∪ M) q b) :
    P.start q - P.adm q ≤ (Ω * T + b + Y0H) / (Ω - Y1H) + (Y0 - P.size q) / (Ω - Y1H) := by
  obtain ⟨σ, hσ, -, hst⟩ := exists_stretch P (H ∪ M) q (mem_union_right _ hq)
  have h1 := start_amount P J H M hd Ω T hserv hy hf q hq σ hσ hst
  have h2 := hbl σ hσ hst
  have h3 := harrH σ (P.start q) (hσ.trans (P.adm_le q))
  have h4 := harrM σ (P.adm q) hσ
  have h5 := mul_le_mul_of_nonneg_right hY1 (sub_nonneg.2 hσ)
  rw [← add_div, le_div_iff₀ hR]
  nlinarith

/-- **The end, for every class.** On a seat that works on it at a rate of at least `r` while it holds it, and holds it
at most `τ`, the review ends within `T_c + Y0 / R + max(0, 1 − r / R) τ` of its admission,
`T_c = (Ω T + b + Y0H) / R`. -/
theorem class_finish_le (P : Pool ι κ) (J H M : Finset ι) (hd : Disjoint H M) (Ω T b Y0H Y1H Y0 Y1 r τ : ℝ)
    (hserv : P.Serves J (H ∪ M) Ω T) (hy : P.Yields J (H ∪ M)) (hf : P.InOrder M)
    (harrH : ∀ s t, s ≤ t → P.arr H s t ≤ Y0H + Y1H * (t - s))
    (harrM : ∀ s t, s ≤ t → P.arr M s t ≤ Y0 + Y1 * (t - s))
    (hR : 0 < Ω - Y1H) (hY1 : Y1 ≤ Ω - Y1H) (q : ι) (hq : q ∈ M) (hbl : P.BeginsWithin J (H ∪ M) q b)
    (hr : r * (P.stop q - P.start q) ≤ P.size q) (hτ : P.stop q - P.start q ≤ τ) :
    P.stop q - P.adm q
      ≤ (Ω * T + b + Y0H) / (Ω - Y1H) + Y0 / (Ω - Y1H) + max 0 (1 - r / (Ω - Y1H)) * τ := by
  have h1 := class_start_le P J H M hd Ω T b Y0H Y1H Y0 Y1 hserv hy hf harrH harrM hR hY1 q hq hbl
  have h0 : 0 ≤ P.stop q - P.start q := sub_nonneg.2 (P.start_le q)
  have h2 : r * (P.stop q - P.start q) / (Ω - Y1H) ≤ P.size q / (Ω - Y1H) := div_le_div_of_nonneg_right hr hR.le
  have h3 : (1 - r / (Ω - Y1H)) * (P.stop q - P.start q) ≤ max 0 (1 - r / (Ω - Y1H)) * τ :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) h0).trans (mul_le_mul_of_nonneg_left hτ (le_max_left _ _))
  have e : (1 - r / (Ω - Y1H)) * (P.stop q - P.start q)
      = (P.stop q - P.start q) - r * (P.stop q - P.start q) / (Ω - Y1H) := by ring
  rw [sub_div] at h1
  linarith

/-- (helper) With no earlier class there are no earlier arrivals. -/
theorem arr_empty (P : Pool ι κ) (s t : ℝ) : P.arr ∅ s t = 0 := by simp [Pool.arr]

/-- **The first class.** A review of the first class ends within `T + (b + Y0) / Ω + max(0, 1 − r / Ω) τ` of its
admission. -/
theorem first_class_finish_le (P : Pool ι κ) (J M : Finset ι) (Ω T b Y0 Y1 r τ : ℝ) (hΩ : 0 < Ω)
    (hserv : P.Serves J M Ω T) (hy : P.Yields J M) (hf : P.InOrder M)
    (harr : ∀ s t, s ≤ t → P.arr M s t ≤ Y0 + Y1 * (t - s)) (hY1 : Y1 ≤ Ω) (q : ι) (hq : q ∈ M)
    (hbl : P.BeginsWithin J M q b) (hr : r * (P.stop q - P.start q) ≤ P.size q) (hτ : P.stop q - P.start q ≤ τ) :
    P.stop q - P.adm q ≤ T + (b + Y0) / Ω + max 0 (1 - r / Ω) * τ := by
  have h := class_finish_le P J ∅ M (disjoint_empty_left M) Ω T b 0 0 Y0 Y1 r τ (by simpa using hserv)
    (by simpa using hy) hf (fun s t _ => by simp [arr_empty]) harr (by simpa using hΩ)
    (by simpa using hY1) q hq (by simpa using hbl) hr hτ
  simp only [sub_zero, add_zero] at h
  have e : (Ω * T + b) / Ω + Y0 / Ω = T + (b + Y0) / Ω := by field_simp; ring
  rwa [e] at h

/-- **The first class on `n` equal seats of rate `r`, `Ω = n r`.** Its reviews end within `(b + Y0) / Ω + (1 − 1 / n)
τ` of their admission, where `b` bounds the work in progress when the stretch before its start begins and `τ` the time
a review holds a seat: `(1 − 1 / n) τ` more than printed. -/
theorem equal_seats_first_class [Fintype ι] [Fintype κ] [Nonempty κ] (P : Pool ι κ) (M : Finset ι)
    (r b Y0 Y1 τ : ℝ) (hr : 0 < r) (hP : P.AtRate fun _ => r) (hb : P.Busy univ M) (hy : P.Yields univ M)
    (hf : P.InOrder M) (harr : ∀ s t, s ≤ t → P.arr M s t ≤ Y0 + Y1 * (t - s))
    (hY1 : Y1 ≤ Fintype.card κ * r) (hτ : ∀ i, P.stop i - P.start i ≤ τ) (q : ι) (hq : q ∈ M)
    (hbl : P.BeginsWithin univ M q b) :
    P.stop q - P.adm q ≤ (b + Y0) / (Fintype.card κ * r) + (1 - 1 / Fintype.card κ) * τ := by
  have hn1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card κ := by linarith
  have hs := rate_serves P univ M (fun _ => r) (fun _ => hr) hP hb
  have e1 : ({j | P.seat j ∈ (univ : Finset κ)} : Finset ι) = univ := by ext; simp
  rw [e1, sum_const, card_univ, nsmul_eq_mul] at hs
  have hw : P.stop q - P.start q = P.size q / r := by rw [hP.1 q]; ring
  have h := first_class_finish_le P univ M _ 0 b Y0 Y1 r τ (mul_pos hn hr) hs hy hf harr hY1 q hq hbl
    (by rw [hw, mul_div_cancel₀ _ hr.ne']) (hτ q)
  have e2 : r / (Fintype.card κ * r) = 1 / (Fintype.card κ : ℝ) := by field_simp
  have h1 : 1 / (Fintype.card κ : ℝ) ≤ 1 := by rw [div_le_one hn]; exact hn1
  rw [e2, max_eq_right (by linarith), zero_add] at h
  exact h

/-- **One seat.** With a single seat of rate `r` the printed bound holds: `(b + Y0) / r`. -/
theorem one_seat_first_class [Fintype ι] [Unique κ] (P : Pool ι κ) (M : Finset ι) (r b Y0 Y1 : ℝ)
    (hr : 0 < r) (hP : P.AtRate fun _ => r) (hb : P.Busy univ M) (hy : P.Yields univ M) (hf : P.InOrder M)
    (harr : ∀ s t, s ≤ t → P.arr M s t ≤ Y0 + Y1 * (t - s)) (hY1 : Y1 ≤ r) (q : ι) (hq : q ∈ M)
    (hbl : P.BeginsWithin univ M q b) : P.stop q - P.adm q ≤ (b + Y0) / r := by
  obtain ⟨m, _, hm⟩ := (univ : Finset ι).exists_max_image (fun i => P.stop i - P.start i) ⟨q, mem_univ q⟩
  have h := equal_seats_first_class P M r b Y0 Y1 _ hr hP hb hy hf harr (by simpa using hY1)
    (fun i => hm i (mem_univ i)) q hq hbl
  simpa using h

/-- **Part 2, seats kept for the first class.** The reviews `K` of the first class `M` that run on the kept seats are
completed at `Ωr` at least after `T` over every stretch in which a first-class review waits, and all seats together
complete `Ω` after `T`. With `b₁` the first-class work in progress on the kept seats and `b'` the work in progress on
all seats (reviews `J`), both when the stretch before its start begins, a first-class review of size `w` starts within
`T + min((b₁ + Y0 − w) / Ωr, (b' + Y0 − w) / Ω)` of its admission. -/
theorem kept_seats_start_le (P : Pool ι κ) (J K M : Finset ι) (hKM : K ⊆ M) (Ω Ωr T b' b₁ Y0 Y1 : ℝ) (hΩr : 0 < Ωr)
    (hΩ : 0 < Ω) (hK : P.Serves K M Ωr T) (hJ : P.Serves J M Ω T) (hy : P.Yields J M) (hf : P.InOrder M)
    (harr : ∀ s t, s ≤ t → P.arr M s t ≤ Y0 + Y1 * (t - s)) (hY1 : Y1 ≤ Ωr) (hY1' : Y1 ≤ Ω) (q : ι) (hq : q ∈ M)
    (hb1 : P.BeginsWithin K M q b₁) (hb' : P.BeginsWithin J M q b') :
    P.start q - P.adm q ≤ T + min ((b₁ + Y0 - P.size q) / Ωr) ((b' + Y0 - P.size q) / Ω) := by
  have key : ∀ (A : Finset ι) (W c : ℝ), 0 < W → Y1 ≤ W → P.Serves A M W T → P.Yields A M →
      P.BeginsWithin A M q c → P.start q - P.adm q ≤ T + (c + Y0 - P.size q) / W := by
    intro A W c hW hYW hs hyA hc
    have h := class_start_le P A ∅ M (disjoint_empty_left M) W T c 0 0 Y0 Y1 (by simpa using hs)
      (by simpa using hyA) hf (fun s t _ => by simp [arr_empty]) harr (by simpa using hW)
      (by simpa using hYW) q hq (by simpa using hc)
    simp only [sub_zero, add_zero] at h
    have e : (W * T + c) / W + (Y0 - P.size q) / W = T + (c + Y0 - P.size q) / W := by field_simp; ring
    rwa [e] at h
  have h1 := key K Ωr b₁ hΩr hY1 hK (fun _ _ _ hj hjM => absurd (hKM hj) hjM) hb1
  have h2 := key J Ω b' hΩ hY1' hJ hy hb'
  rcases min_choice ((b₁ + Y0 - P.size q) / Ωr) ((b' + Y0 - P.size q) / Ω) with h | h <;> rw [h] <;> assumption

/-- **Part 2, the end.** With the seat of the review working on it at a rate of at least `r` while it holds it, for at
most `τ` rounds, the review ends within the smaller of the two bounds of `first_class_finish_le`: that of the kept
seats at their rate `Ωr`, and that of all seats at the rate `Ω`. -/
theorem kept_seats_finish_le (P : Pool ι κ) (J K M : Finset ι) (hKM : K ⊆ M) (Ω Ωr T b' b₁ Y0 Y1 r τ : ℝ)
    (hΩr : 0 < Ωr) (hΩ : 0 < Ω) (hK : P.Serves K M Ωr T) (hJ : P.Serves J M Ω T) (hy : P.Yields J M)
    (hf : P.InOrder M)
    (harr : ∀ s t, s ≤ t → P.arr M s t ≤ Y0 + Y1 * (t - s)) (hY1 : Y1 ≤ Ωr) (hY1' : Y1 ≤ Ω) (q : ι) (hq : q ∈ M)
    (hb1 : P.BeginsWithin K M q b₁) (hb' : P.BeginsWithin J M q b')
    (hr : r * (P.stop q - P.start q) ≤ P.size q) (hτ : P.stop q - P.start q ≤ τ) :
    P.stop q - P.adm q ≤ min (T + (b₁ + Y0) / Ωr + max 0 (1 - r / Ωr) * τ)
      (T + (b' + Y0) / Ω + max 0 (1 - r / Ω) * τ) := by
  exact le_min
    (first_class_finish_le P K M Ωr T b₁ Y0 Y1 r τ hΩr hK (fun _ _ _ hj hjM => absurd (hKM hj) hjM) hf harr hY1 q
      hq hb1 hr hτ)
    (first_class_finish_le P J M Ω T b' Y0 Y1 r τ hΩ hJ hy hf harr hY1' q hq hb' hr hτ)

/-- **Part 2 as Proposition 13.5 states it.** `b₁` bounds the first-class work in progress on the kept seats (reviews
`K`) and `b'` the review work in progress on the other seats (the reviews of `J` outside `K`), both when the stretch
before the start of the review begins. Then all seats start with at most `b₁ + b'` in progress, and the review ends
within the smaller of the two bounds. -/
theorem kept_seats_finish_split (P : Pool ι κ) (J K M : Finset ι) (hKM : K ⊆ M) (hKJ : K ⊆ J)
    (Ω Ωr T b' b₁ Y0 Y1 r τ : ℝ) (hΩr : 0 < Ωr) (hΩ : 0 < Ω) (hK : P.Serves K M Ωr T) (hJ : P.Serves J M Ω T)
    (hy : P.Yields J M) (hf : P.InOrder M) (harr : ∀ s t, s ≤ t → P.arr M s t ≤ Y0 + Y1 * (t - s)) (hY1 : Y1 ≤ Ωr)
    (hY1' : Y1 ≤ Ω) (q : ι) (hq : q ∈ M) (hb1 : P.BeginsWithin K M q b₁) (hb' : P.BeginsWithin (J \ K) M q b')
    (hr : r * (P.stop q - P.start q) ≤ P.size q) (hτ : P.stop q - P.start q ≤ τ) :
    P.stop q - P.adm q ≤ min (T + (b₁ + Y0) / Ωr + max 0 (1 - r / Ωr) * τ)
      (T + (b₁ + b' + Y0) / Ω + max 0 (1 - r / Ω) * τ) := by
  refine kept_seats_finish_le P J K M hKM Ω Ωr T (b₁ + b') b₁ Y0 Y1 r τ hΩr hΩ hK hJ hy hf harr hY1 hY1' q hq hb1
    (fun σ hσ hst => ?_) hr hτ
  have h1 := hb1 σ hσ hst
  have h2 := hb' σ hσ hst
  have h3 : P.inProg J M σ = P.inProg K M σ + P.inProg (J \ K) M σ := by
    simp only [Pool.inProg, sum_filter]
    rw [add_comm, sum_sdiff hKJ]
  linarith

/-! ### 4. Seats that may pause with a review in hand -/

/-- **A guarantee that runs to the end of the review.** Suppose the service premise holds over the whole time from
`σ` to the end of `q`, not only to its start, and that while the seat of `q` holds it the other seats complete at most
`Ω − r` a round. Then the last term is `(1 − r / R) · (the time on the seat, pauses included)`, whatever the pauses. -/
theorem class_finish_le_of_guarantee (P : Pool ι κ) (J H M : Finset ι) (hd : Disjoint H M)
    (Ω T b Y0H Y1H Y0 Y1 r : ℝ) (hy : P.Yields J (H ∪ M)) (hf : P.InOrder M)
    (harrH : ∀ s t, s ≤ t → P.arr H s t ≤ Y0H + Y1H * (t - s))
    (harrM : ∀ s t, s ≤ t → P.arr M s t ≤ Y0 + Y1 * (t - s))
    (hR : 0 < Ω - Y1H) (hY1 : Y1 ≤ Ω - Y1H) (q : ι) (hq : q ∈ M) (hqJ : q ∈ J)
    (hbl : P.BeginsWithin J (H ∪ M) q b)
    (hserv : ∀ σ, σ ≤ P.adm q → P.IsStretch (H ∪ M) σ (P.start q) →
      Ω * ((P.stop q - σ) - T) ≤ ∑ j ∈ J, (P.prog j (P.stop q) - P.prog j σ))
    (hcap : ∑ j ∈ J with P.seat j ≠ P.seat q, (P.prog j (P.stop q) - P.prog j (P.start q))
      ≤ (Ω - r) * (P.stop q - P.start q)) :
    P.stop q - P.adm q ≤ (Ω * T + b + Y0H) / (Ω - Y1H) + Y0 / (Ω - Y1H)
      + (1 - r / (Ω - Y1H)) * (P.stop q - P.start q) := by
  obtain ⟨σ, hσ, -, hst⟩ := exists_stretch P (H ∪ M) q (mem_union_right _ hq)
  have h1 := hserv σ hσ hst
  have hσs := hσ.trans (P.adm_le q)
  have h2 := work_le P J (H ∪ M) σ (P.start q) hst hy
  have h3 := started_le P H M hd hf q hq σ hσ
  have h4 := hbl σ hσ hst
  have h5 := harrH σ (P.start q) hσs
  have h6 := harrM σ (P.adm q) hσ
  have h7 := mul_le_mul_of_nonneg_right hY1 (sub_nonneg.2 hσ)
  have hsplit : ∑ j ∈ J, (P.prog j (P.stop q) - P.prog j σ)
      = ∑ j ∈ J, (P.prog j (P.start q) - P.prog j σ)
        + ∑ j ∈ J, (P.prog j (P.stop q) - P.prog j (P.start q)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  have hsame : ∑ j ∈ J with P.seat j = P.seat q, (P.prog j (P.stop q) - P.prog j (P.start q)) = P.size q := by
    rw [sum_eq_single_of_mem (s := {j ∈ J | P.seat j = P.seat q}) q (mem_filter.2 ⟨hqJ, rfl⟩)]
    · rw [P.after q _ le_rfl, P.before q _ le_rfl, sub_zero]
    · intro j hj hjq
      rcases P.alone j q hjq (mem_filter.1 hj).2 with h | h
      · rw [P.after j _ h, P.after j _ (h.trans (P.start_le q)), sub_self]
      · rw [P.before j _ h, P.before j _ ((P.start_le q).trans h), sub_self]
  have h8 : ∑ j ∈ J, (P.prog j (P.stop q) - P.prog j (P.start q))
      ≤ P.size q + (Ω - r) * (P.stop q - P.start q) := by
    rw [← sum_filter_add_sum_filter_not J (fun j => P.seat j = P.seat q), hsame]
    exact add_le_add le_rfl hcap
  have e : (Ω * T + b + Y0H) / (Ω - Y1H) + Y0 / (Ω - Y1H) + (1 - r / (Ω - Y1H)) * (P.stop q - P.start q)
      = (Ω * T + b + Y0H + Y0 + ((Ω - Y1H) - r) * (P.stop q - P.start q)) / (Ω - Y1H) := by
    field_simp
  rw [e, le_div_iff₀ hR]
  nlinarith

/-! ### 5. Arrival bounds that hold for whole rounds only -/

/-- **Whole rounds, the first class.** Let the work of the class admitted in any whole rounds `m, …, n − 1` be at most
`Y0 + Y1 (n − m)`, and let every admission fall within the first `δ` of its round (`δ = 0`: when the round begins). A
review admitted in round `u` ends within `T + (b + Y0) / Ω + max(0, 1 − r / Ω) τ + δ Y1 / Ω` of the end of round
`u`. -/
theorem first_class_rounds (P : Pool ι κ) (J M : Finset ι) (Ω T b Y0 Y1 r τ δ : ℝ) (hΩ : 0 < Ω)
    (hserv : P.Serves J M Ω T) (hy : P.Yields J M) (hf : P.InOrder M)
    (harr : ∀ m n : ℤ, m ≤ n → ∑ i ∈ M with (m : ℝ) ≤ P.adm i ∧ P.adm i < n, P.size i ≤ Y0 + Y1 * ((n : ℝ) - m))
    (hδ : ∀ i ∈ M, Int.fract (P.adm i) ≤ δ) (hY0 : 0 ≤ Y1) (hY1 : Y1 ≤ Ω) (q : ι) (hq : q ∈ M)
    (hbl : P.BeginsWithin J M q b)
    (hr : r * (P.stop q - P.start q) ≤ P.size q) (hτ : P.stop q - P.start q ≤ τ) :
    P.stop q ≤ ⌊P.adm q⌋ + 1 + (T + (b + Y0) / Ω + max 0 (1 - r / Ω) * τ + δ * Y1 / Ω) := by
  obtain ⟨σ, hσ, ⟨i, hi, hiσ⟩, hst⟩ := exists_stretch P M q hq
  have h1 := start_amount P J ∅ M (disjoint_empty_left M) Ω T (by simpa using hserv) (by simpa using hy) hf q hq σ hσ
    (by simpa using hst)
  rw [empty_union, arr_empty, zero_add] at h1
  have h2 := hbl σ hσ hst
  have hfl : ⌊σ⌋ ≤ ⌊P.adm q⌋ + 1 := (Int.floor_le_floor hσ).trans (by omega)
  have h3 := harr ⌊σ⌋ (⌊P.adm q⌋ + 1) hfl
  have h4 : P.arr M σ (P.adm q)
      ≤ ∑ i ∈ M with ((⌊σ⌋ : ℤ) : ℝ) ≤ P.adm i ∧ P.adm i < ((⌊P.adm q⌋ + 1 : ℤ) : ℝ), P.size i :=
    sum_le_sum_of_subset_of_nonneg (fun j hj => by
      rw [mem_filter] at hj ⊢
      refine ⟨hj.1, (Int.floor_le σ).trans hj.2.1, hj.2.2.trans_lt ?_⟩
      push_cast; exact Int.lt_floor_add_one _) fun j _ _ => P.size_nonneg j
  have h5 : Int.fract σ ≤ δ := hiσ ▸ hδ i hi
  have h6 : σ = ⌊σ⌋ + Int.fract σ := (Int.floor_add_fract σ).symm
  have h7 : (1 : ℝ) ≤ (⌊P.adm q⌋ : ℝ) + 1 - ⌊σ⌋ := by
    have : ⌊σ⌋ ≤ ⌊P.adm q⌋ := Int.floor_le_floor hσ
    have : ((⌊σ⌋ : ℤ) : ℝ) ≤ ⌊P.adm q⌋ := by exact_mod_cast this
    linarith
  have h8 := Int.fract_lt_one σ
  have h9 := Int.fract_nonneg σ
  push_cast at h3 h4
  set L : ℝ := (⌊P.adm q⌋ : ℝ) + 1 - ⌊σ⌋ with hL
  set φ := Int.fract σ
  have h0 : 0 ≤ P.stop q - P.start q := sub_nonneg.2 (P.start_le q)
  have h10 : (1 - r / Ω) * (P.stop q - P.start q) ≤ max 0 (1 - r / Ω) * τ :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) h0).trans (mul_le_mul_of_nonneg_left hτ (le_max_left _ _))
  -- the start, from the end of the round of admission
  have h11 : Ω * (P.start q - (⌊P.adm q⌋ + 1)) ≤ Ω * T + b + Y0 + Y1 * L - Ω * L + Ω * φ - P.size q := by
    have e : P.start q - (⌊P.adm q⌋ + 1) = ((P.start q - σ) - T) + T - L + φ := by
      rw [hL]; nth_rewrite 1 [h6]; ring
    rw [e]; linarith
  have h12 : Y1 * L - Ω * L + Ω * φ ≤ δ * Y1 := by
    have a1 : (Ω - Y1) * 1 ≤ (Ω - Y1) * L := mul_le_mul_of_nonneg_left h7 (by linarith)
    have a2 : (Ω - Y1) * φ ≤ (Ω - Y1) * 1 := mul_le_mul_of_nonneg_left h8.le (by linarith)
    have a3 : Y1 * φ ≤ Y1 * δ := mul_le_mul_of_nonneg_left h5 hY0
    linarith
  have h13 : P.start q - (⌊P.adm q⌋ + 1) ≤ (Ω * T + b + Y0 + δ * Y1 - r * (P.stop q - P.start q)) / Ω := by
    rw [le_div_iff₀ hΩ]; linarith
  have e : (Ω * T + b + Y0 + δ * Y1 - r * (P.stop q - P.start q)) / Ω + (P.stop q - P.start q)
      = T + (b + Y0) / Ω + (1 - r / Ω) * (P.stop q - P.start q) + δ * Y1 / Ω := by
    field_simp; ring
  linarith

/-- **Whole rounds, every class.** If the work admitted in any whole rounds `m, …, n − 1` is at most
`Y0 + Y1 (n − m)`, the work admitted from any moment `s` to any later `t` is at most `(Y0 + 2 Y1) + Y1 (t − s)`. -/
theorem real_windows (P : Pool ι κ) (M : Finset ι) (Y0 Y1 : ℝ) (hY1 : 0 ≤ Y1)
    (harr : ∀ m n : ℤ, m ≤ n → ∑ i ∈ M with (m : ℝ) ≤ P.adm i ∧ P.adm i < n, P.size i ≤ Y0 + Y1 * ((n : ℝ) - m))
    (s t : ℝ) (hst : s ≤ t) : P.arr M s t ≤ (Y0 + 2 * Y1) + Y1 * (t - s) := by
  have h1 := harr ⌊s⌋ (⌊t⌋ + 1) ((Int.floor_le_floor hst).trans (by omega))
  have h2 : P.arr M s t ≤ ∑ i ∈ M with ((⌊s⌋ : ℤ) : ℝ) ≤ P.adm i ∧ P.adm i < ((⌊t⌋ + 1 : ℤ) : ℝ), P.size i :=
    sum_le_sum_of_subset_of_nonneg (fun j hj => by
      rw [mem_filter] at hj ⊢
      refine ⟨hj.1, (Int.floor_le s).trans hj.2.1, hj.2.2.trans_lt ?_⟩
      push_cast; exact Int.lt_floor_add_one _) fun j _ _ => P.size_nonneg j
  push_cast at h1 h2
  have h3 := mul_le_mul_of_nonneg_left
    (show ((⌊t⌋ : ℝ) + 1 - ⌊s⌋) ≤ 2 + (t - s) by linarith [Int.floor_le t, Int.lt_floor_add_one s]) hY1
  linarith

/-! ### 6. The extra term is attained, and the printed bound fails -/

/-- (helper) The record of reviews on seats of constant rates `r k`, from their seats, admissions, starts, and
sizes. -/
noncomputable def Pool.ofRate (seat : ι → κ) (adm start size : ι → ℝ) (r : κ → ℝ) (hr : ∀ k, 0 < r k)
    (hadm : ∀ i, adm i ≤ start i) (hsize : ∀ i, 0 ≤ size i)
    (halone : ∀ i j, i ≠ j → seat i = seat j →
      start i + size i / r (seat i) ≤ start j ∨ start j + size j / r (seat j) ≤ start i) : Pool ι κ where
  seat := seat
  adm := adm
  start := start
  stop i := start i + size i / r (seat i)
  size := size
  prog i t := max 0 (min (size i) (r (seat i) * (t - start i)))
  adm_le := hadm
  start_le i := by linarith [div_nonneg (hsize i) (hr (seat i)).le]
  size_nonneg := hsize
  mono i s t hst := max_le_max le_rfl (min_le_min le_rfl
    (mul_le_mul_of_nonneg_left (by linarith) (hr (seat i)).le))
  before i t ht := max_eq_left ((min_le_right _ _).trans
    (mul_nonpos_of_nonneg_of_nonpos (hr (seat i)).le (by linarith)))
  after i t ht := by
    have h : size i ≤ r (seat i) * (t - start i) := by
      rw [← div_le_iff₀' (hr (seat i))]; linarith
    rw [min_eq_left h, max_eq_right (hsize i)]
  alone := halone

/-- (helper) Such a record is at the rates `r`. -/
theorem ofRate_atRate (seat : ι → κ) (adm start size : ι → ℝ) (r : κ → ℝ) (hr : ∀ k, 0 < r k)
    (hadm : ∀ i, adm i ≤ start i) (hsize : ∀ i, 0 ≤ size i)
    (halone : ∀ i j, i ≠ j → seat i = seat j →
      start i + size i / r (seat i) ≤ start j ∨ start j + size j / r (seat j) ≤ start i) :
    (Pool.ofRate seat adm start size r hr hadm hsize halone).AtRate r := by
  refine ⟨fun i => rfl, fun i t h1 h2 => ?_⟩
  have h1' : start i ≤ t := h1
  have h2' : t ≤ start i + size i / r (seat i) := h2
  have h : r (seat i) * (t - start i) ≤ size i := by
    rw [← le_div_iff₀' (hr (seat i))]; linarith
  change max 0 (min (size i) (r (seat i) * (t - start i))) = r (seat i) * (t - start i)
  rw [min_eq_right h, max_eq_right (mul_nonneg (hr (seat i)).le (by linarith))]

/-- **The extra term is attained, for every number of seats.** `n + 1` seats of rate one each start an ordinary review
of `τ` units just before one urgent review of `τ` units is admitted (`none`). The urgent review ends exactly at the
bound of `equal_seats_first_class`, with `b = (n + 1) τ`, `Y0 = τ`, and `Y1 = 0`, all of whose premises hold. -/
theorem extra_term_attained (n : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ P : Pool (Option (Fin (n + 1))) (Fin (n + 1)),
      P.AtRate (fun _ => 1) ∧ P.Busy univ {none} ∧ P.Yields univ {none} ∧ P.InOrder {none} ∧
      (∀ σ, P.inProg univ {none} σ ≤ ((n : ℝ) + 1) * τ) ∧
      (∀ s t, s ≤ t → P.arr {none} s t ≤ τ + 0 * (t - s)) ∧ (∀ i, P.stop i - P.start i ≤ τ) ∧
      P.stop none - P.adm none
        = (((n : ℝ) + 1) * τ + τ) / (((n : ℝ) + 1) * 1) + (1 - 1 / ((n : ℝ) + 1)) * τ := by
  let seat : Option (Fin (n + 1)) → Fin (n + 1) := fun i => i.elim 0 id
  let start : Option (Fin (n + 1)) → ℝ := fun i => i.elim τ fun _ => 0
  have hstart : ∀ i, 0 ≤ start i := by rintro (_ | i) <;> simp [start, hτ.le]
  let P := Pool.ofRate seat (fun _ => 0) start (fun _ => τ) (fun _ => 1) (fun _ => one_pos) hstart
    (fun _ => hτ.le) (by
      rintro (_ | i) (_ | j) hij hs
      · exact absurd rfl hij
      · right; simp [start]
      · left; simp [start]
      · exact absurd (congrArg some (show i = j from hs)) hij)
  have hP : P.AtRate fun _ => 1 := ofRate_atRate _ _ _ _ _ _ _ _ _
  have hold : ∀ i, P.stop i - P.start i ≤ τ := fun i => by
    change start i + τ / 1 - start i ≤ τ
    rw [div_one]; linarith
  refine ⟨P, hP, ?_, ?_, ?_, fun σ => ?_, fun s t _ => ?_, hold, ?_⟩
  · intro i hi x hx k _
    rw [mem_singleton] at hi
    subst hi
    have h1 : (0 : ℝ) < x := hx.1
    have h2 : x < τ := hx.2
    refine ⟨some k, rfl, h1.le, ?_⟩
    change x ≤ 0 + τ / 1
    rw [div_one]; linarith
  · intro i hi j _ hj hw
    rw [mem_singleton] at hi hj
    subst hi
    cases j with
    | none => exact hj rfl
    | some k => exact lt_irrefl (0 : ℝ) hw.1
  · intro i _ j _ h
    exact absurd h (lt_irrefl (0 : ℝ))
  · have h := inProg_le P univ {none} (fun _ => 1) (fun _ => one_pos) hP τ hτ.le hold σ
    simpa using h
  · rw [Pool.arr, zero_mul, add_zero, filter_singleton]
    split_ifs
    · rw [sum_singleton]; exact le_rfl
    · rw [sum_empty]; exact hτ.le
  · change τ + τ / 1 - 0 = _
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- **The printed bound is false for two seats.** Two seats of rate one; three ordinary reviews of four units and one
urgent review of four units, all admitted at time `0`, the first two ordinary reviews started just before the urgent
one came. Every seat works at every moment, so the pool completes two units a round from `0` to `8`, and no ordinary
review starts while the urgent one waits. The work in progress is never above `8`, the urgent work is `4`, and the
printed bound is `(8 + 4) / 2 = 6` rounds, by round `0 + 1 + 6 = 7`. The urgent review ends at `8`. -/
theorem printed_bound_false :
    ∃ P : Pool (Fin 4) (Fin 2), P.AtRate (fun _ => 1) ∧ P.Busy univ {2} ∧ P.Yields univ {2} ∧ P.InOrder {2} ∧
      (∀ t, 0 ≤ t → t ≤ 8 → ∑ i, P.prog i t = 2 * t) ∧
      (∀ σ, P.inProg univ {2} σ ≤ 8) ∧ (∀ s t, s ≤ t → P.arr {2} s t ≤ 4 + 0 * (t - s)) ∧
      (∀ i, P.stop i - P.start i ≤ 4) ∧ P.adm 2 = 0 ∧ P.stop 2 = 8 ∧
      ¬ P.stop 2 - P.adm 2 ≤ (8 + 4) / 2 ∧ ¬ P.stop 2 ≤ ⌊P.adm 2⌋ + 1 + (8 + 4) / 2 := by
  let seat : Fin 4 → Fin 2 := ![0, 1, 0, 1]
  let start : Fin 4 → ℝ := ![0, 0, 4, 4]
  let P := Pool.ofRate seat (fun _ => 0) start (fun _ => 4) (fun _ => 1) (fun _ => one_pos)
    (by intro i; fin_cases i <;> simp [start]) (fun _ => by norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [seat, start])
  have hP : P.AtRate fun _ => 1 := ofRate_atRate _ _ _ _ _ _ _ _ _
  have hold : ∀ i, P.stop i - P.start i ≤ 4 := fun i => by
    change start i + 4 / 1 - start i ≤ 4
    linarith
  have hstop : P.stop 2 = 8 := by
    change (4 : ℝ) + 4 / 1 = 8
    norm_num
  have hadm : P.adm 2 = 0 := rfl
  refine ⟨P, hP, ?_, ?_, ?_, fun t h0 h8 => ?_, fun σ => ?_, fun s t _ => ?_, hold, hadm, hstop, ?_, ?_⟩
  · intro i hi x hx k _
    rw [mem_singleton] at hi
    subst hi
    have h1 : (0 : ℝ) < x := hx.1
    have h2 : x < 4 := hx.2
    fin_cases k
    · refine ⟨0, rfl, h1.le, ?_⟩
      change x ≤ 0 + 4 / 1
      linarith
    · refine ⟨1, rfl, h1.le, ?_⟩
      change x ≤ 0 + 4 / 1
      linarith
  · intro i hi j _ hj hw
    rw [mem_singleton] at hi hj
    subst hi
    have h1 : (0 : ℝ) < start j := hw.1
    have h2 : start j < 4 := hw.2
    fin_cases j
    · exact lt_irrefl (0 : ℝ) h1
    · exact lt_irrefl (0 : ℝ) h1
    · exact hj rfl
    · exact lt_irrefl (4 : ℝ) h2
  · intro i _ j _ h
    exact absurd h (lt_irrefl (0 : ℝ))
  · rw [Fin.sum_univ_four]
    change max 0 (min 4 (1 * (t - 0))) + max 0 (min 4 (1 * (t - 0))) + max 0 (min 4 (1 * (t - 4)))
      + max 0 (min 4 (1 * (t - 4))) = 2 * t
    rcases le_total t 4 with h | h
    · rw [min_eq_right (by linarith : 1 * (t - 0) ≤ 4), min_eq_right (by linarith : 1 * (t - 4) ≤ 4),
        max_eq_right (by linarith : 0 ≤ 1 * (t - 0)), max_eq_left (by linarith : 1 * (t - 4) ≤ 0)]
      ring
    · rw [min_eq_left (by linarith : 4 ≤ 1 * (t - 0)), min_eq_right (by linarith : 1 * (t - 4) ≤ 4),
        max_eq_right (by norm_num : (0 : ℝ) ≤ 4), max_eq_right (by linarith : 0 ≤ 1 * (t - 4))]
      ring
  · have h := inProg_le P univ {2} (fun _ => 1) (fun _ => one_pos) hP 4 (by norm_num) hold σ
    exact (show P.inProg univ {2} σ ≤ 2 * 4 by simpa using h).trans (by norm_num)
  · rw [Pool.arr, zero_mul, add_zero, filter_singleton]
    split_ifs
    · rw [sum_singleton]; exact le_rfl
    · rw [sum_empty]; norm_num
  · rw [hstop, hadm]; norm_num
  · rw [hstop, hadm, Int.floor_zero]; norm_num

/-- **The last class has its work in progress to wait for too.** Two seats of rate one and a single class: a review of
one unit at `0`, then at `1/2` a review of half a unit and one of one unit. The work admitted from `s` to `t` is at most
`3/2 + 2 (t − s)`, reviews hold a seat at most one round, and the last review ends `3/2` rounds after its admission:
more than `(0 + 3/2) / 2 + (1 − 1/2) · 1 = 5/4`, the bound with no work in progress counted, and exactly the bound with
the half unit in progress at `1/2`. -/
theorem last_class_needs_b :
    ∃ P : Pool (Fin 3) (Fin 2), P.AtRate (fun _ => 1) ∧ P.Busy univ univ ∧ P.InOrder univ ∧
      (∀ s t, s ≤ t → P.arr univ s t ≤ 3 / 2 + 2 * (t - s)) ∧ (∀ i, P.stop i - P.start i ≤ 1) ∧
      P.inProg univ univ (1 / 2) = 1 / 2 ∧
      ¬ P.stop 2 - P.adm 2 ≤ (0 + 3 / 2) / (2 * 1) + (1 - 1 / 2) * 1 ∧
      P.stop 2 - P.adm 2 = (1 / 2 + 3 / 2) / (2 * 1) + (1 - 1 / 2) * 1 := by
  let seat : Fin 3 → Fin 2 := ![0, 1, 0]
  let adm : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
  let start : Fin 3 → ℝ := ![0, 1 / 2, 1]
  let size : Fin 3 → ℝ := ![1, 1 / 2, 1]
  let P := Pool.ofRate seat adm start size (fun _ => 1) (fun _ => one_pos)
    (by intro i; fin_cases i <;> norm_num [start, adm]) (by intro i; fin_cases i <;> norm_num [size])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [seat, start, size])
  have hP : P.AtRate fun _ => 1 := ofRate_atRate _ _ _ _ _ _ _ _ _
  have h2 : P.stop 2 - P.adm 2 = 3 / 2 := by
    change (1 : ℝ) + 1 / 1 - 1 / 2 = 3 / 2
    norm_num
  refine ⟨P, hP, ?_, ?_, fun s t hst => ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ x hx k _
    have h3 : (1 : ℝ) / 2 < x ∧ x < 1 := by
      have a1 : adm i < x := hx.1
      have a2 : x < start i := hx.2
      fin_cases i
      · exact absurd (a1.trans a2) (lt_irrefl (0 : ℝ))
      · exact absurd (a1.trans a2) (lt_irrefl (1 / 2 : ℝ))
      · exact ⟨a1, a2⟩
    fin_cases k
    · refine ⟨0, rfl, ?_, ?_⟩
      · change (0 : ℝ) ≤ x; linarith
      · change x ≤ 0 + 1 / 1; linarith
    · refine ⟨1, rfl, h3.1.le, ?_⟩
      change x ≤ 1 / 2 + 1 / 2 / 1; linarith
  · intro i _ j _ h
    change start i ≤ start j
    have h' : adm i < adm j := h
    revert h'
    fin_cases i <;> fin_cases j <;> norm_num [adm, start]
  · have h3 : P.arr univ s t = (if s ≤ 0 ∧ 0 ≤ t then 1 else 0) + (if s ≤ 1 / 2 ∧ 1 / 2 ≤ t then 1 / 2 else 0)
        + (if s ≤ 1 / 2 ∧ 1 / 2 ≤ t then 1 else 0) := by
      rw [Pool.arr, sum_filter, Fin.sum_univ_three]; rfl
    rw [h3]
    split_ifs with a b b <;> first | linarith [a.1, a.2, b.1, b.2] | linarith
  · intro i
    change start i + size i / 1 - start i ≤ 1
    fin_cases i <;> norm_num [size]
  · rw [Pool.inProg, sum_filter, Fin.sum_univ_three]
    have e0 : (P.start 0 ≤ 1 / 2 ∧ ((0 : Fin 3) ∈ (univ : Finset (Fin 3)) → P.adm 0 < 1 / 2)) :=
      ⟨show (0 : ℝ) ≤ 1 / 2 by norm_num, fun _ => show (0 : ℝ) < 1 / 2 by norm_num⟩
    have e1 : ¬ (P.start 1 ≤ 1 / 2 ∧ ((1 : Fin 3) ∈ (univ : Finset (Fin 3)) → P.adm 1 < 1 / 2)) :=
      fun h => lt_irrefl (1 / 2 : ℝ) (h.2 (mem_univ _))
    have e2 : ¬ (P.start 2 ≤ 1 / 2 ∧ ((2 : Fin 3) ∈ (univ : Finset (Fin 3)) → P.adm 2 < 1 / 2)) :=
      fun h => lt_irrefl (1 / 2 : ℝ) (h.2 (mem_univ _))
    rw [ite_eq_left e0, ite_eq_right e1, ite_eq_right e2]
    change (1 : ℝ) - max 0 (min 1 (1 * (1 / 2 - 0))) + 0 + 0 = 1 / 2
    norm_num
  · rw [h2]; norm_num
  · rw [h2]; norm_num

/-! ### 7. The worked numbers -/

/-- **The worked numbers.** Twenty seats of one unit a round, `T = 1`, an urgent burst of `10`, and reviews that hold a
seat up to `τ` rounds: the urgent bound is `1 + (20 τ + 10) / 20 + (1 − 1 / 20) τ`, that is `1.5`, `2.475`, `3.45`,
and `5.4` at `τ = 0, 1/2, 1, 2`. A reserve held at three rounds is less exactly for `τ > 10/13`. Where each review
stays on one seat on the reserve too, and none is in progress on it when the burst comes, the reserve of `5` gives
`1 + 10 / 5 + (1 − 1 / 5) τ`, less exactly for `τ > 30/23`, and the reserve of `10` gives
`1 + 10 / 10 + (1 − 1 / 10) τ`, less exactly for `τ > 10/21`. Seats of `5` a round that start nothing they cannot
leave give, in the same case, the smaller of `1 + 10 / 5 + (1 − 1 / 5) τ` and
`1 + (15 τ + 10) / 20 + (1 − 1 / 20) τ`: `1.5`, `2.35`, `3.2`, and `4.6`. The rest, of burst `40` after an urgent class
of rate `2`, end within `(20 + 20 τ + 10 + 40) / 18 + (1 − 1 / 18) τ`. -/
theorem worked_numbers :
    let W : ℝ → ℝ := fun τ => 1 + (20 * τ + 10) / 20 + (1 - 1 / 20) * τ
    let K : ℝ → ℝ := fun τ => min (1 + 10 / 5 + (1 - 1 / 5) * τ) (1 + (15 * τ + 10) / 20 + (1 - 1 / 20) * τ)
    let R : ℝ → ℝ := fun τ => (20 * 1 + 20 * τ + 10) / (20 - 2) + 40 / (20 - 2) + (1 - 1 / (20 - 2)) * τ
    (W 0 = 1.5 ∧ W (1 / 2) = 2.475 ∧ W 1 = 3.45 ∧ W 2 = 5.4) ∧
      (∀ τ, 3 < W τ ↔ 10 / 13 < τ) ∧ (∀ τ, 1 + 10 / 5 + (1 - 1 / 5) * τ < W τ ↔ 30 / 23 < τ) ∧
      (∀ τ, 1 + 10 / 10 + (1 - 1 / 10) * τ < W τ ↔ 10 / 21 < τ) ∧
      (K 0 = 1.5 ∧ K (1 / 2) = 2.35 ∧ K 1 = 3.2 ∧ K 2 = 4.6) ∧
      (R 0 = 35 / 9 ∧ R (1 / 2) = 59 / 12 ∧ R 1 = 107 / 18 ∧ R 2 = 8) := by
  refine ⟨by norm_num, fun τ => ?_, fun τ => ?_, fun τ => ?_, by norm_num, by norm_num⟩ <;>
    constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

end Veil.ServiceOrder
