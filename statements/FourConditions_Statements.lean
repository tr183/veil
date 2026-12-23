/-
veil: release 55, harm that recovers: the four conditions under which constant work is safe on every path, what each
costs when it fails, and gates that read them (Section 11, "Four conditions"). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/FourConditions.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.FourConditions: harm that recovers, the four conditions

The level of a round is what the start and the outside add, `out t`, and what each round's work still adds at its age,
`y s k`. The paper's four conditions are premises here: (1) a threshold `x`; (2) at levels up to `x`, a unit of work adds
at most `h k` at age `k` on every path, and `h` sums to at most `H`; (3) the start and the outside add at most `w t`;
(4) no round's work is more than `e`. That a level at most `x` does no severe harm is what makes `x` a threshold; it is
not a statement about numbers, and it is not here.

1. `four_conditions`, `four_conditions_stocks`: if `w t + e H ≤ x` in every round, the level is at most `x` in every
   round, on every path. The bounds need hold only while the level has stayed at most `x`. Several stocks, and several
   moments of a round, are indices of one family. `late_landing`, `late_landing_sum`, `late_work_iff`: effects that
   land up to `D` rounds late add exactly `D` times the first residue to `H`. `coupled_stocks`: stocks that feed each
   other.
2. `constant_work_iff`, `largest_constant_work`, `larger_work_crosses`: with `w` constant and the bounds attained, no
   larger constant work is safe on every path. `safe_iff_each_round`: the exact test when `w` varies.
   `fading_start_not_sharp`: with a start that fades, `w t + e H ≤ x` is sufficient and not necessary.
3. `gate_reads_level`, `gate_safe`: a gate that admits a round only if its worst case fits keeps the level at most `x`
   on every path, for any requests. The first reads the level, for effects that land at once; the second also counts
   what was admitted and has not landed. `gate_admits_constant`, `gate_refuses_larger`: when it refuses.
4. `steady_summable`, `summable_recovers`: a fixed share gone in every `N` rounds gives a finite sum, and a finite sum
   gives fading. `inverse_square_constant_work`, `inverse_square_not_steady`: the residue `1 / (k + 1)²` has no such
   share and carries constant work. `harmonic_recovers_and_fails`: fading does not give a finite sum.
5. Failures: `inflow_too_large`, `coupled_feed_crosses`, `late_or_not_chance`, `late_or_not_certain`,
   `no_latest_landing`, `level_gate_misses_late`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology Matrix

namespace Veil.FourConditions

/-- The level in round `t`: `out t` is what the start and the outside add, and `y s k` is what the work of round `s`
still adds `k` rounds later. -/
def fullLevel (out : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (t : ℕ) : ℝ := out t + ∑ k ∈ range (t + 1), y (t - k) k

/-! ### 1. The four conditions suffice -/

/-- **The four conditions, for several stocks.** `I` indexes the stocks, or the stocks and the moments of a round, each
with its threshold `x i`. While every level has stayed at most its threshold, a unit of work adds at most `h i k` to
stock `i` at age `k`, through the other stocks included, and the start and the outside add at most `w t i`. No round's
work `a s` is more than `e`. If `w t i + e · H i ≤ x i` always, no level ever passes its threshold. -/
theorem four_conditions_stocks {I : Type*} (h : I → ℕ → ℝ) (H x : I → ℝ) (w : ℕ → I → ℝ) (a : ℕ → ℝ) (e : ℝ)
    (out : ℕ → I → ℝ) (y : ℕ → ℕ → I → ℝ) (he : 0 ≤ e) (hh : ∀ i k, 0 ≤ h i k)
    (hH : ∀ i n, ∑ k ∈ range n, h i k ≤ H i) (ha : ∀ s, a s ≤ e)
    (hout : ∀ t, (∀ j < t, ∀ i, fullLevel (fun t => out t i) (fun s k => y s k i) j ≤ x i) → ∀ i, out t i ≤ w t i)
    (hy : ∀ t, (∀ j < t, ∀ i, fullLevel (fun t => out t i) (fun s k => y s k i) j ≤ x i) →
      ∀ i, ∀ k ≤ t, y (t - k) k i ≤ a (t - k) * h i k)
    (hfit : ∀ t i, w t i + e * H i ≤ x i) (t : ℕ) :
    ∀ i, fullLevel (fun t => out t i) (fun s k => y s k i) t ≤ x i := by
  sorry

/-- **The four conditions suffice.** One stock. While the level has stayed at most `x`, a unit of work adds at most
`h k` at age `k` and the start and the outside add at most `w t`; no round's work is more than `e`. If `w t + e H ≤ x`
in every round, the level is at most `x` in every round. -/
theorem four_conditions (h : ℕ → ℝ) (H x : ℝ) (w a : ℕ → ℝ) (e : ℝ) (out : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (he : 0 ≤ e)
    (hh : ∀ k, 0 ≤ h k) (hH : ∀ n, ∑ k ∈ range n, h k ≤ H) (ha : ∀ s, a s ≤ e)
    (hout : ∀ t, (∀ j < t, fullLevel out y j ≤ x) → out t ≤ w t)
    (hy : ∀ t, (∀ j < t, fullLevel out y j ≤ x) → ∀ k ≤ t, y (t - k) k ≤ a (t - k) * h k)
    (hfit : ∀ t, w t + e * H ≤ x) (t : ℕ) : fullLevel out y t ≤ x := by
  sorry

/-- What a dose of round `s` adds at age `k`, when the part `p s j` of it lands `j` rounds late, `j ≤ D`, and `r i` of
what has landed is left `i` rounds after it landed. -/
def lateY (r : ℕ → ℝ) (D : ℕ) (p : ℕ → ℕ → ℝ) (s k : ℕ) : ℝ :=
  ∑ j ∈ range (D + 1), if j ≤ k then p s j * r (k - j) else 0

/-- **Late landings.** However a dose of at most `a` is split over the rounds up to `D` rounds late, at age `k` it adds
at most `a · r (k − D)`: the bound by age is the residue moved back by `D` rounds. -/
theorem late_landing (r : ℕ → ℝ) (hr : Antitone r) (hr0 : ∀ k, 0 ≤ r k) (D : ℕ) (p : ℕ → ℕ → ℝ) (a : ℝ) (s : ℕ)
    (hp : ∀ j, 0 ≤ p s j) (hsum : ∑ j ∈ range (D + 1), p s j ≤ a) (k : ℕ) : lateY r D p s k ≤ a * r (k - D) := by
  sorry

/-- **What lateness costs.** If the residues sum to `R`, the bounds by age with landings up to `D` rounds late sum to
`D · r 0 + R`. -/
theorem late_landing_sum (r : ℕ → ℝ) (R : ℝ) (hR : HasSum r R) (D : ℕ) :
    HasSum (fun k => r (k - D)) (D * r 0 + R) := by
  sorry

/-! ### 2. No larger constant work is safe -/

/-- A path within the bounds, with work `e` in every round: the start and the outside add at most `w t`, and a round's
work adds between `0` and `e · h k` at age `k`. -/
def Within (h w : ℕ → ℝ) (e : ℝ) (out : ℕ → ℝ) (y : ℕ → ℕ → ℝ) : Prop :=
  (∀ t, out t ≤ w t) ∧ ∀ s k, 0 ≤ y s k ∧ y s k ≤ e * h k

/-- **The exact test, with `w` varying.** Constant work `e` keeps the level at most `x` on every path within the bounds
exactly when `w t + e · (h 0 + … + h t) ≤ x` in every round `t`. -/
theorem safe_iff_each_round (h w : ℕ → ℝ) (e x : ℝ) (he : 0 ≤ e) (hh : ∀ k, 0 ≤ h k) :
    (∀ out y, Within h w e out y → ∀ t, fullLevel out y t ≤ x) ↔ ∀ t, w t + e * ∑ k ∈ range (t + 1), h k ≤ x := by
  sorry

/-- (helper) The sums up to round `t` tend to the whole sum. -/
theorem tendsto_test (h : ℕ → ℝ) (H w e : ℝ) (hH : HasSum h H) :
    Tendsto (fun t : ℕ => w + e * ∑ k ∈ range (t + 1), h k) atTop (𝓝 (w + e * H)) := by
  sorry

/-- **No larger constant work is safe on every path.** With `w` the same in every round, constant work `e` keeps the
level at most `x` on every path within the bounds exactly when `w + e H ≤ x`. -/
theorem constant_work_iff (h : ℕ → ℝ) (H w e x : ℝ) (he : 0 ≤ e) (hh : ∀ k, 0 ≤ h k) (hH : HasSum h H) :
    (∀ out y, Within h (fun _ => w) e out y → ∀ t, fullLevel out y t ≤ x) ↔ w + e * H ≤ x := by
  sorry

/-- **The largest constant work** is `(x − w) / H`. -/
theorem largest_constant_work (h : ℕ → ℝ) (H w e x : ℝ) (he : 0 ≤ e) (hh : ∀ k, 0 ≤ h k) (hH : HasSum h H)
    (hpos : 0 < H) :
    (∀ out y, Within h (fun _ => w) e out y → ∀ t, fullLevel out y t ≤ x) ↔ e ≤ (x - w) / H := by
  sorry

/-- **The same, asking less of the paths.** `P` is any class of paths, with contributions not negative. It is enough
that the bounds are attained across rounds: for every `n` some path of `P` has a round in which the work of `k` rounds
before adds its bound `e · h k`, for each `k < n`. No single dose need attain its bound at two ages. If `w + e H > x`,
some path of `P` passes `x`. -/
theorem larger_work_crosses (P : (ℕ → ℝ) → (ℕ → ℕ → ℝ) → Prop) (h : ℕ → ℝ) (H w e x : ℝ) (hH : HasSum h H)
    (hpos : ∀ out y, P out y → ∀ s k, 0 ≤ y s k)
    (hatt : ∀ n, ∃ out y, P out y ∧ ∃ t, n ≤ t + 1 ∧ w ≤ out t ∧ ∀ k < n, e * h k ≤ y (t - k) k)
    (hx : x < w + e * H) : ∃ out y, P out y ∧ ∃ t, x < fullLevel out y t := by
  sorry

/-- **Without a finite sum no constant work is safe.** If the bounds by age do not have a finite sum, every constant
work `e > 0` passes every threshold on some path within the bounds. -/
theorem no_constant_work (h : ℕ → ℝ) (hh : ∀ k, 0 ≤ h k) (hns : ¬ Summable h) (w e x : ℝ) (he : 0 < e) :
    ∃ out y, Within h (fun _ => w) e out y ∧ ∃ t, x < fullLevel out y t := by
  sorry

/-- **A start that fades: the test is not sharp.** Half recovers each round, `h k = (1/2)^k` with sum `2`, the
threshold is `1`, and the start, at `1`, still adds `(1/2)^(t+1)` in round `t`. Work `1/2` a round is safe on every
path, though `w 0 + (1/2) · 2 = 3/2`. The test of `four_conditions` charges the whole sum `H` from the first round. -/
theorem fading_start_not_sharp :
    (∀ out y, Within (fun k => (1 / 2 : ℝ) ^ k) (fun t => (1 / 2 : ℝ) ^ (t + 1)) (1 / 2) out y →
      ∀ t, fullLevel out y t ≤ 1) ∧ HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 ∧
      (1 : ℝ) < (1 / 2 : ℝ) ^ (0 + 1) + 1 / 2 * 2 := by
  sorry

/-- **Late landings, exactly.** Each round's dose is `e`, split in any way over the `D + 1` rounds from its own on, and
`r i` of what has landed is left `i` rounds later. The level is at most `x` on every path exactly when
`w + e (D · r 0 + R) ≤ x`. -/
theorem late_work_iff (r : ℕ → ℝ) (R w e x : ℝ) (D : ℕ) (hr : Antitone r) (hr0 : ∀ k, 0 ≤ r k) (hR : HasSum r R)
    (he : 0 ≤ e) :
    (∀ p : ℕ → ℕ → ℝ, (∀ s j, 0 ≤ p s j) → (∀ s, ∑ j ∈ range (D + 1), p s j = e) →
      ∀ t, fullLevel (fun _ => w) (lateY r D p) t ≤ x) ↔ w + e * (D * r 0 + R) ≤ x := by
  sorry

/-- **Stocks that feed each other.** The stocks obey `X (t+1) = A t · X t + b t · a t`, with `0 ≤ A t ≤ Ā`,
`0 ≤ b t ≤ b̄`, and work `a t ≤ e`. Then `Ā^t u`, from the start, and `Ā^k b̄`, a unit's response at age `k`, are the
bounds that `four_conditions_stocks` asks for: if `(Ā^t u) i + e · H i ≤ x i` always, with `H i` at least the sum of
`(Ā^k b̄) i` over the ages, no stock passes its threshold. (Proposition 11.5 has the gate for such stocks.) -/
theorem coupled_stocks {I : Type*} [Fintype I] [DecidableEq I] (A : ℕ → Matrix I I ℝ) (Abar : Matrix I I ℝ)
    (b : ℕ → I → ℝ) (bbar u H x : I → ℝ) (a : ℕ → ℝ) (e : ℝ) (X : ℕ → I → ℝ) (he : 0 ≤ e)
    (hA : ∀ t i j, 0 ≤ A t i j ∧ A t i j ≤ Abar i j) (hb : ∀ t i, 0 ≤ b t i ∧ b t i ≤ bbar i)
    (ha : ∀ t, 0 ≤ a t ∧ a t ≤ e) (hX0 : ∀ i, 0 ≤ X 0 i ∧ X 0 i ≤ u i)
    (hX : ∀ t i, X (t + 1) i = ∑ j, A t i j * X t j + b t i * a t)
    (hH : ∀ i n, ∑ k ∈ range n, (Abar ^ k *ᵥ bbar) i ≤ H i)
    (hfit : ∀ t i, (Abar ^ t *ᵥ u) i + e * H i ≤ x i) (t : ℕ) (i : I) : X t i ≤ x i := by
  sorry

/-! ### 3. A gate that admits a round only if its worst case fits -/

open Classical in
/-- **A gate that reads the level.** `left t z` is the most that a level `z` can have become a round later with nothing
admitted, the inflow included, and `add t r` is the most that a request `r` can add. The gate admits a request only if
the two together are at most `x`. If a level at most `x` stays so when nothing is admitted, the level is at most `x` in
every round, on every path, for any requests. -/
theorem gate_reads_level {Q : Type*} (X : ℕ → ℝ) (r : ℕ → Q) (left : ℕ → ℝ → ℝ) (add : ℕ → Q → ℝ) (x : ℝ)
    (h0 : X 0 ≤ x) (hleft : ∀ t z, z ≤ x → left t z ≤ x)
    (hX : ∀ t, X (t + 1) ≤ left t (X t) + if left t (X t) + add t (r t) ≤ x then add t (r t) else 0) (t : ℕ) :
    X t ≤ x := by
  sorry

/-- **When a level stays below its threshold with nothing admitted.** If a share `ϱ ≤ 1` recovers and at most `w̄`
comes in from outside, exactly when `w̄ ≤ ϱ x`. This is what "leaves room" must mean for `gate_reads_level`. -/
theorem room_iff (ϱ wbar x : ℝ) (hϱ : ϱ ≤ 1) : (∀ z ≤ x, (1 - ϱ) * z + wbar ≤ x) ↔ wbar ≤ ϱ * x := by
  sorry

/-- **A gate keeps a level whose worst cases sum to more than the threshold.** A twentieth recovers each round, and a
request adds at most `x/5`. The gate admits a round only if `19/20` of the level and `x/5` fit. The level is at most
`x` in every round, on every path, though the worst cases by age sum to `4 x`, so that without a gate independent
rounds would cross for certain (Proposition 11.17(b)). -/
theorem gate_admits_on_worst_case (X d : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x) (h0 : X 0 ≤ x) (hd : ∀ t, d t ≤ x / 5)
    (hX : ∀ t, X (t + 1) = 19 / 20 * X t + if 19 / 20 * X t + x / 5 ≤ x then d t else 0) :
    (∀ t, X t ≤ x) ∧ HasSum (fun k : ℕ => (19 / 20 : ℝ) ^ k * (x / 5)) (4 * x) := by
  sorry

open Classical in
/-- The gate's register before round `t`: for each round `u`, the most that the start, the outside, and the work
admitted before round `t` can add to the level of round `u`. The gate admits a request `r t` only if, with it, the
register is at most `x` in round `t` and in every later round. -/
noncomputable def register (h w r : ℕ → ℝ) (x : ℝ) : ℕ → ℕ → ℝ
  | 0 => w
  | t + 1 => fun u => register h w r x t u +
      (if ∀ v, t ≤ v → register h w r x t v + r t * h (v - t) ≤ x then r t else 0) * h (u - t)

open Classical in
/-- What the gate admits in round `t`: the request, if its worst case fits in this round and in every later one, and
otherwise nothing. -/
noncomputable def admitted (h w r : ℕ → ℝ) (x : ℝ) (t : ℕ) : ℝ :=
  if ∀ v, t ≤ v → register h w r x t v + r t * h (v - t) ≤ x then r t else 0

/-- (helper) One round of the register. -/
theorem register_succ (h w r : ℕ → ℝ) (x : ℝ) (t u : ℕ) :
    register h w r x (t + 1) u = register h w r x t u + admitted h w r x t * h (u - t) := by
  sorry

/-- (helper) The register is the sum of what was admitted, at its bounds. -/
theorem register_eq (h w r : ℕ → ℝ) (x : ℝ) (t u : ℕ) :
    register h w r x t u = w u + ∑ s ∈ range t, admitted h w r x s * h (u - s) := by
  sorry

/-- (helper) The register never passes the threshold, in the round it is read for or in a later one. -/
theorem register_le (h w r : ℕ → ℝ) (x : ℝ) (hw : ∀ u, w u ≤ x) (t : ℕ) :
    ∀ u, t ≤ u + 1 → register h w r x t u ≤ x := by
  sorry

/-- (helper) The register of round `t`, after its admission, by age. -/
theorem register_by_age (h w r : ℕ → ℝ) (x : ℝ) (t : ℕ) :
    register h w r x (t + 1) t = w t + ∑ k ∈ range (t + 1), admitted h w r x (t - k) * h k := by
  sorry

/-- **A gate that also counts what has not landed.** The requests are any numbers. While the level has stayed at most
`x`, what round `s` admitted adds at most `admitted s · h k` at age `k`, late landings included, and the start and the
outside add at most `w t`, which alone is never more than `x`. Then the level is at most `x` in every round, on every
path. -/
theorem gate_safe (h w r : ℕ → ℝ) (x : ℝ) (out : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (hw : ∀ u, w u ≤ x)
    (hout : ∀ t, (∀ j < t, fullLevel out y j ≤ x) → out t ≤ w t)
    (hy : ∀ t, (∀ j < t, fullLevel out y j ≤ x) → ∀ k ≤ t, y (t - k) k ≤ admitted h w r x (t - k) * h k) (t : ℕ) :
    fullLevel out y t ≤ x := by
  sorry

/-- **The gate never refuses the work of the four conditions.** If `w t + e H ≤ x` in every round, a constant request
`e` is admitted in every round. -/
theorem gate_admits_constant (h w : ℕ → ℝ) (H e x : ℝ) (he : 0 ≤ e) (hh : ∀ k, 0 ≤ h k)
    (hH : ∀ n, ∑ k ∈ range n, h k ≤ H) (hfit : ∀ t, w t + e * H ≤ x) (t : ℕ) :
    admitted h w (fun _ => e) x t = e := by
  sorry

/-- **The price.** With `w` constant, a constant request with `w + e H > x` is refused in some round. -/
theorem gate_refuses_larger (h : ℕ → ℝ) (H w e x : ℝ) (hH : HasSum h H) (hw : w ≤ x) (hx : x < w + e * H) :
    ∃ t, admitted h (fun _ => w) (fun _ => e) x t ≠ e := by
  sorry

/-! ### 4. A fixed share gone, a finite sum, and fading -/

/-- **A fixed share gone in every `N` rounds bounds the sum.** `h k` is what is left of a dose after `k` rounds. If at
least the share `1 − q` of it is gone in every `N` rounds, what is left sums over the ages to at most what is left in
the first `N`, over `1 − q`. -/
theorem steady_bound (h : ℕ → ℝ) (hh : ∀ k, 0 ≤ h k) (N : ℕ) (q : ℝ) (hq1 : q < 1)
    (h5 : ∀ k, h (k + N) ≤ q * h k) (n : ℕ) : ∑ k ∈ range n, h k ≤ (∑ k ∈ range N, h k) / (1 - q) := by
  sorry

/-- **One bound for every round.** If every round's residues shrink by the share `q` in every `N` rounds and are at
most `B` in the first `N`, their sums are at most `N B / (1 − q)`, the same bound for every round. -/
theorem steady_uniform (h : ℕ → ℕ → ℝ) (hh : ∀ s k, 0 ≤ h s k) (N : ℕ) (q B : ℝ) (hq1 : q < 1)
    (hB : ∀ s, ∀ k < N, h s k ≤ B) (h5 : ∀ s k, h s (k + N) ≤ q * h s k) (s n : ℕ) :
    ∑ k ∈ range n, h s k ≤ N * B / (1 - q) := by
  sorry

/-- **A fixed share gone in every `N` rounds gives a finite sum.** -/
theorem steady_summable (h : ℕ → ℝ) (hh : ∀ k, 0 ≤ h k)
    (h5 : ∃ (N : ℕ) (q : ℝ), q < 1 ∧ ∀ k, h (k + N) ≤ q * h k) : Summable h := by
  sorry

/-- **A finite sum gives fading.** Residues with a finite sum tend to zero. -/
theorem summable_recovers (h : ℕ → ℝ) (h3 : Summable h) : Tendsto h atTop (𝓝 0) := by
  sorry

/-- The residues `1 / (k + 1)²` sum to `π² / 6`. -/
theorem inverse_square_sum : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  sorry

/-- **Constant work does not need a fixed share gone: here there is none.** With the residue `1 / (k + 1)²`, no fixed
share is gone in any fixed number of rounds. -/
theorem inverse_square_not_steady (N : ℕ) (q : ℝ) (hq : q < 1) :
    ¬ ∀ k : ℕ, 1 / (((k + N : ℕ) : ℝ) + 1) ^ 2 ≤ q * (1 / ((k : ℝ) + 1) ^ 2) := by
  sorry

/-- **And constant work stands.** With the residue `1 / (k + 1)²` and nothing from outside, constant work `e` is safe
on every path exactly up to `6 x / π²`. -/
theorem inverse_square_constant_work (e x : ℝ) (he : 0 ≤ e) :
    (∀ out y, Within (fun k => 1 / ((k : ℝ) + 1) ^ 2) (fun _ => 0) e out y → ∀ t, fullLevel out y t ≤ x) ↔
      e ≤ 6 * x / Real.pi ^ 2 := by
  sorry

/-- **Fading does not give a finite sum.** The residue `1 / (k + 1)` tends to zero and has no finite sum, and with it
every constant work passes every threshold on some path. -/
theorem harmonic_recovers_and_fails :
    Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) ∧ ¬ Summable (fun k : ℕ => 1 / ((k : ℝ) + 1)) ∧
      ∀ w e x : ℝ, 0 < e →
        ∃ out y, Within (fun k => 1 / ((k : ℝ) + 1)) (fun _ => w) e out y ∧ ∃ t, x < fullLevel out y t := by
  sorry

/-! ### 5. What fails when a condition does -/

/-- **Control (i): an inflow that is counted and too large.** Half recovers, the threshold is `1`, the inflow is `3/4`
a round, and nothing is admitted. The level is `3/4` and then `9/8`. The inflow fails `room_iff`: `3/4 > 1/2`. -/
theorem inflow_too_large (X : ℕ → ℝ) (h0 : X 0 = 0) (hX : ∀ t, X (t + 1) = (1 - 1 / 2) * X t + 3 / 4) :
    X 1 = 3 / 4 ∧ X 2 = 9 / 8 ∧ 1 < X 2 ∧ ¬ (3 / 4 : ℝ) ≤ 1 / 2 * 1 := by
  sorry

/-- (helper) Two stocks that each lose half a round and feed it to the other, with `e` a round into the first. -/
theorem coupled_feed_eq (e : ℝ) (p q : ℕ → ℝ) (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hp : ∀ t, p (t + 1) = 1 / 2 * p t + 1 / 2 * q t + e) (hq : ∀ t, q (t + 1) = 1 / 2 * q t + 1 / 2 * p t) (t : ℕ) :
    p (t + 1) = ((t : ℝ) + 2) * e / 2 ∧ q (t + 1) = (t : ℝ) * e / 2 := by
  sorry

/-- **Control (ii): coupled stocks.** Two stocks each lose half a round, and each feeds the lost half to the other. At
`1/10` a round into the first, the first is at most `1` through round 19 and `21/20` in round 20, and any constant work
passes any threshold. Alone, the first stock would never pass `1/5`. -/
theorem coupled_feed_crosses (e : ℝ) (he : 0 < e) (p q p' : ℕ → ℝ) (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hp : ∀ t, p (t + 1) = 1 / 2 * p t + 1 / 2 * q t + e) (hq : ∀ t, q (t + 1) = 1 / 2 * q t + 1 / 2 * p t)
    (hp0' : p' 0 = 0) (hp' : ∀ t, p' (t + 1) = 1 / 2 * p' t + e) :
    (e = 1 / 10 → (∀ t ≤ 19, p t ≤ 1) ∧ p 20 = 21 / 20) ∧ (∀ x, ∃ t, x < p t) ∧ ∀ t, p' t ≤ 2 * e := by
  sorry

/-- A unit dose that lands in its own round, or in the next if `late s`, and is gone one round after it lands. -/
def lateDose (late : ℕ → Bool) (s k : ℕ) : ℝ := if k = (if late s then 1 else 0) then 1 else 0

/-- (helper) The level of round 0. -/
theorem late_level_zero (late : ℕ → Bool) :
    fullLevel (fun _ => 0) (lateDose late) 0 = if late 0 then 0 else 1 := by
  sorry

/-- (helper) The level of a later round: its own dose, if on time, and the last round's, if late. -/
theorem late_level_succ (late : ℕ → Bool) (t : ℕ) :
    fullLevel (fun _ => 0) (lateDose late) (t + 1) = (if late (t + 1) then 0 else 1) + if late t then 1 else 0 := by
  sorry

/-- (helper) The level never passes `1` in the first `n` rounds exactly when all doses are on time up to some round and
late from it on. -/
theorem late_no_cross_iff (late : ℕ → Bool) (n : ℕ) :
    (∀ t < n, fullLevel (fun _ => 0) (lateDose late) t ≤ 1) ↔ ∃ i ≤ n, ∀ s < n, late s = decide (i ≤ s) := by
  sorry

/-- **Control (iii): each dose adds the same total on every path,** which is the threshold `1`, and every bound by age
is `1` at two ages, so that `H = 2`: the test must add the worst cases and not take the worst case of the sum. -/
theorem late_or_not_sums (late : ℕ → Bool) (s : ℕ) :
    HasSum (lateDose late s) 1 ∧ (∀ k, lateDose late s k ≤ if k ≤ 1 then 1 else 0) ∧
      HasSum (fun k : ℕ => if k ≤ 1 then (1 : ℝ) else 0) 2 := by
  sorry

section Coins

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Control (iii): the chance of no crossing.** Each dose is late with chance `1/2`, independently. The level stays
at most the threshold `1` through the first `n` rounds with chance exactly `(n + 1) / 2^n`. -/
theorem late_or_not_chance (c : ℕ → Ω → Bool) (hm : ∀ s, Measurable (c s)) (hind : iIndepFun c μ)
    (hfair : ∀ s b, μ.real (c s ⁻¹' {b}) = 1 / 2) (n : ℕ) :
    μ.real {ω | ∀ t < n, fullLevel (fun _ => 0) (lateDose fun s => c s ω) t ≤ 1} = ((n : ℝ) + 1) / 2 ^ n := by
  sorry

/-- **Control (iii): 20 rounds.** The chance is `21 / 2^20`. -/
theorem late_or_not_twenty (c : ℕ → Ω → Bool) (hm : ∀ s, Measurable (c s)) (hind : iIndepFun c μ)
    (hfair : ∀ s b, μ.real (c s ⁻¹' {b}) = 1 / 2) :
    μ.real {ω | ∀ t < 20, fullLevel (fun _ => 0) (lateDose fun s => c s ω) t ≤ 1} = 21 / 2 ^ 20 := by
  sorry

/-- **Control (iii): in the end two doses meet for certain.** Almost surely the level passes the threshold `1`, though
every dose is bounded, adds the same total on every path, and leaves in full. -/
theorem late_or_not_certain (c : ℕ → Ω → Bool) (hm : ∀ s, Measurable (c s)) (hind : iIndepFun c μ)
    (hfair : ∀ s b, μ.real (c s ⁻¹' {b}) = 1 / 2) :
    ∀ᵐ ω ∂μ, ∃ t, 1 < fullLevel (fun _ => 0) (lateDose fun s => c s ω) t := by
  sorry

end Coins

/-- **Such doses exist.** On the space of all sequences of coins, with the product of fair coins. -/
theorem fair_coins : ∃ μ : Measure (ℕ → Bool), (∀ s, Measurable fun ω : ℕ → Bool => ω s) ∧
    iIndepFun (fun (s : ℕ) (ω : ℕ → Bool) => ω s) μ ∧ ∀ s b, μ.real ((fun ω : ℕ → Bool => ω s) ⁻¹' {b}) = 1 / 2 := by
  sorry

/-- **Control (iii), with no latest landing round.** Every dose is `e`, lands whole in some round, and is gone one
round later, so on every path it adds `e` in all. For every threshold there are landing rounds with which the level
passes it. -/
theorem no_latest_landing (e x : ℝ) (he : 0 < e) :
    ∃ delay : ℕ → ℕ, (∀ s, HasSum (fun k => if k = delay s then e else 0) e) ∧
      ∃ t, x < fullLevel (fun _ => 0) (fun s k => if k = delay s then e else 0) t := by
  sorry

/-- **A gate that reads the level alone misses what has not landed.** The threshold is `1`, a unit dose lands in its
round or the next, and what has landed is gone a round later, so before each round nothing is left and a unit fits. The
first dose is late and the second on time: the level is `0` and then `2`. `gate_safe` counts the dose that has not
landed. -/
theorem level_gate_misses_late :
    fullLevel (fun _ => 0) (lateDose fun s => decide (s = 0)) 0 = 0 ∧
      fullLevel (fun _ => 0) (lateDose fun s => decide (s = 0)) 1 = 2 := by
  sorry

end Veil.FourConditions
