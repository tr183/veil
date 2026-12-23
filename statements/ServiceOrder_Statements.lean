/-
veil: release 55, order of service when each review stays on one seat (Proposition 13.5). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/ServiceOrder.lean` repeats every statement word for word. Helper lemmas carry docstrings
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
  sorry

/-- **A strict guarantee is enough for every class.** If the premise holds over every stretch throughout which some
review waits, wherever it starts, it holds for every set `E` of classes. -/
theorem serves_of_strict (P : Pool ι κ) (J E : Finset ι) (Ω T : ℝ)
    (h : ∀ s t, s ≤ t → (∀ x, s < x → x < t → ∃ i, P.Waits i x) →
      Ω * ((t - s) - T) ≤ ∑ j ∈ J, (P.prog j t - P.prog j s)) : P.Serves J E Ω T := by
  sorry

/-! ### 1. The start -/

/-- (helper) Progress is never negative. -/
theorem prog_nonneg (P : Pool ι κ) (i : ι) (t : ℝ) : 0 ≤ P.prog i t := by
  sorry

/-- (helper) Progress is never more than the size. -/
theorem prog_le_size (P : Pool ι κ) (i : ι) (t : ℝ) : P.prog i t ≤ P.size i := by
  sorry

/-- **Every wait lies in a stretch.** For a review `q` of `E` there is a moment `σ`, no later than its admission and
itself the admission of a review of `E`, from which to the start of `q` some review of `E` always waits, and at which
none admitted before was still to be started. -/
theorem exists_stretch (P : Pool ι κ) (E : Finset ι) (q : ι) (hq : q ∈ E) :
    ∃ σ, σ ≤ P.adm q ∧ (∃ i ∈ E, P.adm i = σ) ∧ P.IsStretch E σ (P.start q) := by
  sorry

/-- (helper) What the counted reviews complete over a stretch was in progress when it began, or belongs to a review
of `E` admitted since and started before the end. -/
theorem work_le (P : Pool ι κ) (J E : Finset ι) (σ s : ℝ) (hst : P.IsStretch E σ s)
    (hy : P.Yields J E) :
    ∑ j ∈ J, (P.prog j s - P.prog j σ)
      ≤ P.inProg J E σ + ∑ j ∈ E with σ ≤ P.adm j ∧ P.start j < s, P.size j := by
  sorry

/-- (helper) The reviews of `H ∪ M` admitted since `σ` and started before `q ∈ M`, first in, first out within `M`,
are at most the work of `H` admitted until `q` starts and the work of `M` admitted until `q` is, less `q` itself. -/
theorem started_le (P : Pool ι κ) (H M : Finset ι) (hd : Disjoint H M) (hf : P.InOrder M) (q : ι) (hq : q ∈ M)
    (σ : ℝ) (hσ : σ ≤ P.adm q) :
    ∑ j ∈ H ∪ M with σ ≤ P.adm j ∧ P.start j < P.start q, P.size j
      ≤ P.arr H σ (P.start q) + P.arr M σ (P.adm q) - P.size q := by
  sorry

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
  sorry

/-! ### 2. The end -/

/-- **The end, in amounts.** If the seat of `q` works on it at a rate of at least `r` while it holds it, `q` ends
within `T + (b + Y) / Ω + (1 − r / Ω) · (its time on the seat)` of the start of the stretch. -/
theorem finish_amount (P : Pool ι κ) (J H M : Finset ι) (hd : Disjoint H M) (Ω T r : ℝ) (hΩ : 0 < Ω)
    (hserv : P.Serves J (H ∪ M) Ω T) (hy : P.Yields J (H ∪ M)) (hf : P.InOrder M) (q : ι) (hq : q ∈ M)
    (hr : r * (P.stop q - P.start q) ≤ P.size q)
    (σ : ℝ) (hσ : σ ≤ P.adm q) (hst : P.IsStretch (H ∪ M) σ (P.start q)) :
    P.stop q - σ ≤ T + (P.inProg J (H ∪ M) σ + (P.arr H σ (P.start q) + P.arr M σ (P.adm q))) / Ω
      + (1 - r / Ω) * (P.stop q - P.start q) := by
  sorry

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
  sorry

/-- (helper) At a constant rate, progress over `s, t` is the rate times the time on the seat within `s, t`. -/
theorem rate_prog (P : Pool ι κ) (r : κ → ℝ) (hP : P.AtRate r) (i : ι) (s t : ℝ) (hst : s ≤ t) :
    r (P.seat i) * max 0 (min (P.stop i) t - max (P.start i) s) = P.prog i t - P.prog i s := by
  sorry

/-- **Seats of constant rate meet the service premise.** Seats `S` of rates `r k` that never stand idle while a review
of `E` waits complete, over every stretch for `E`, at least their total rate, with no delay. -/
theorem rate_serves [Fintype ι] (P : Pool ι κ) (S : Finset κ) (E : Finset ι) (r : κ → ℝ) (hr : ∀ k, 0 < r k)
    (hP : P.AtRate r) (hb : P.Busy S E) :
    P.Serves {j | P.seat j ∈ S} E (∑ k ∈ S, r k) 0 := by
  sorry

/-- **The work in progress.** On seats `S` of constant rates `r k`, if none holds a review longer than `τ`, the work
in progress at any moment is at most `(∑ r k) τ`. -/
theorem inProg_le [Fintype ι] (P : Pool ι κ) (S : Finset κ) (E : Finset ι) (r : κ → ℝ) (hr : ∀ k, 0 < r k)
    (hP : P.AtRate r) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ : ∀ i, P.stop i - P.start i ≤ τ) (σ : ℝ) :
    P.inProg {j | P.seat j ∈ S} E σ ≤ (∑ k ∈ S, r k) * τ := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- (helper) With no earlier class there are no earlier arrivals. -/
theorem arr_empty (P : Pool ι κ) (s t : ℝ) : P.arr ∅ s t = 0 := by
  sorry

/-- **The first class.** A review of the first class ends within `T + (b + Y0) / Ω + max(0, 1 − r / Ω) τ` of its
admission. -/
theorem first_class_finish_le (P : Pool ι κ) (J M : Finset ι) (Ω T b Y0 Y1 r τ : ℝ) (hΩ : 0 < Ω)
    (hserv : P.Serves J M Ω T) (hy : P.Yields J M) (hf : P.InOrder M)
    (harr : ∀ s t, s ≤ t → P.arr M s t ≤ Y0 + Y1 * (t - s)) (hY1 : Y1 ≤ Ω) (q : ι) (hq : q ∈ M)
    (hbl : P.BeginsWithin J M q b) (hr : r * (P.stop q - P.start q) ≤ P.size q) (hτ : P.stop q - P.start q ≤ τ) :
    P.stop q - P.adm q ≤ T + (b + Y0) / Ω + max 0 (1 - r / Ω) * τ := by
  sorry

/-- **The first class on `n` equal seats of rate `r`, `Ω = n r`.** Its reviews end within `(b + Y0) / Ω + (1 − 1 / n)
τ` of their admission, where `b` bounds the work in progress when the stretch before its start begins and `τ` the time
a review holds a seat: `(1 − 1 / n) τ` more than printed. -/
theorem equal_seats_first_class [Fintype ι] [Fintype κ] [Nonempty κ] (P : Pool ι κ) (M : Finset ι)
    (r b Y0 Y1 τ : ℝ) (hr : 0 < r) (hP : P.AtRate fun _ => r) (hb : P.Busy univ M) (hy : P.Yields univ M)
    (hf : P.InOrder M) (harr : ∀ s t, s ≤ t → P.arr M s t ≤ Y0 + Y1 * (t - s))
    (hY1 : Y1 ≤ Fintype.card κ * r) (hτ : ∀ i, P.stop i - P.start i ≤ τ) (q : ι) (hq : q ∈ M)
    (hbl : P.BeginsWithin univ M q b) :
    P.stop q - P.adm q ≤ (b + Y0) / (Fintype.card κ * r) + (1 - 1 / Fintype.card κ) * τ := by
  sorry

/-- **One seat.** With a single seat of rate `r` the printed bound holds: `(b + Y0) / r`. -/
theorem one_seat_first_class [Fintype ι] [Unique κ] (P : Pool ι κ) (M : Finset ι) (r b Y0 Y1 : ℝ)
    (hr : 0 < r) (hP : P.AtRate fun _ => r) (hb : P.Busy univ M) (hy : P.Yields univ M) (hf : P.InOrder M)
    (harr : ∀ s t, s ≤ t → P.arr M s t ≤ Y0 + Y1 * (t - s)) (hY1 : Y1 ≤ r) (q : ι) (hq : q ∈ M)
    (hbl : P.BeginsWithin univ M q b) : P.stop q - P.adm q ≤ (b + Y0) / r := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **Whole rounds, every class.** If the work admitted in any whole rounds `m, …, n − 1` is at most
`Y0 + Y1 (n − m)`, the work admitted from any moment `s` to any later `t` is at most `(Y0 + 2 Y1) + Y1 (t − s)`. -/
theorem real_windows (P : Pool ι κ) (M : Finset ι) (Y0 Y1 : ℝ) (hY1 : 0 ≤ Y1)
    (harr : ∀ m n : ℤ, m ≤ n → ∑ i ∈ M with (m : ℝ) ≤ P.adm i ∧ P.adm i < n, P.size i ≤ Y0 + Y1 * ((n : ℝ) - m))
    (s t : ℝ) (hst : s ≤ t) : P.arr M s t ≤ (Y0 + 2 * Y1) + Y1 * (t - s) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Veil.ServiceOrder
