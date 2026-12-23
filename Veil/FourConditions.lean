/-
veil: release 55, harm that recovers: the four conditions under which constant work is safe on every path, what each
costs when it fails, and gates that read them (Section 11, "Four conditions"). PROOFS, 22 December 2026.
The statements are those of statements/FourConditions_Statements.lean, word for word. Helper lemmas carry docstrings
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
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i
    have h1 := hout t ih i
    have h2 : ∑ k ∈ range (t + 1), y (t - k) k i ≤ ∑ k ∈ range (t + 1), e * h i k :=
      sum_le_sum fun k hk => (hy t ih i k (Nat.lt_succ_iff.1 (mem_range.1 hk))).trans
        (mul_le_mul_of_nonneg_right (ha _) (hh i k))
    rw [← mul_sum] at h2
    have h3 := mul_le_mul_of_nonneg_left (hH i (t + 1)) he
    have h4 := hfit t i
    simp only [fullLevel]
    linarith

/-- **The four conditions suffice.** One stock. While the level has stayed at most `x`, a unit of work adds at most
`h k` at age `k` and the start and the outside add at most `w t`; no round's work is more than `e`. If `w t + e H ≤ x`
in every round, the level is at most `x` in every round. -/
theorem four_conditions (h : ℕ → ℝ) (H x : ℝ) (w a : ℕ → ℝ) (e : ℝ) (out : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (he : 0 ≤ e)
    (hh : ∀ k, 0 ≤ h k) (hH : ∀ n, ∑ k ∈ range n, h k ≤ H) (ha : ∀ s, a s ≤ e)
    (hout : ∀ t, (∀ j < t, fullLevel out y j ≤ x) → out t ≤ w t)
    (hy : ∀ t, (∀ j < t, fullLevel out y j ≤ x) → ∀ k ≤ t, y (t - k) k ≤ a (t - k) * h k)
    (hfit : ∀ t, w t + e * H ≤ x) (t : ℕ) : fullLevel out y t ≤ x := by
  exact four_conditions_stocks (I := Unit) (fun _ => h) (fun _ => H) (fun _ => x) (fun t _ => w t) a e (fun t _ => out t)
    (fun s k _ => y s k) he (fun _ => hh) (fun _ => hH) ha (fun t ht _ => hout t fun j hj => ht j hj ())
    (fun t ht _ => hy t fun j hj => ht j hj ()) (fun t _ => hfit t) t ()

/-- What a dose of round `s` adds at age `k`, when the part `p s j` of it lands `j` rounds late, `j ≤ D`, and `r i` of
what has landed is left `i` rounds after it landed. -/
def lateY (r : ℕ → ℝ) (D : ℕ) (p : ℕ → ℕ → ℝ) (s k : ℕ) : ℝ :=
  ∑ j ∈ range (D + 1), if j ≤ k then p s j * r (k - j) else 0

/-- **Late landings.** However a dose of at most `a` is split over the rounds up to `D` rounds late, at age `k` it adds
at most `a · r (k − D)`: the bound by age is the residue moved back by `D` rounds. -/
theorem late_landing (r : ℕ → ℝ) (hr : Antitone r) (hr0 : ∀ k, 0 ≤ r k) (D : ℕ) (p : ℕ → ℕ → ℝ) (a : ℝ) (s : ℕ)
    (hp : ∀ j, 0 ≤ p s j) (hsum : ∑ j ∈ range (D + 1), p s j ≤ a) (k : ℕ) : lateY r D p s k ≤ a * r (k - D) := by
  calc lateY r D p s k ≤ ∑ j ∈ range (D + 1), p s j * r (k - D) := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.1 hj
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (hr (by omega)) (hp j)
        · exact mul_nonneg (hp j) (hr0 _)
    _ = (∑ j ∈ range (D + 1), p s j) * r (k - D) := (sum_mul ..).symm
    _ ≤ a * r (k - D) := mul_le_mul_of_nonneg_right hsum (hr0 _)

/-- **What lateness costs.** If the residues sum to `R`, the bounds by age with landings up to `D` rounds late sum to
`D · r 0 + R`. -/
theorem late_landing_sum (r : ℕ → ℝ) (R : ℝ) (hR : HasSum r R) (D : ℕ) :
    HasSum (fun k => r (k - D)) (D * r 0 + R) := by
  rw [← hasSum_nat_add_iff' D]
  have h1 : ∑ i ∈ range D, r (i - D) = D * r 0 := by
    rw [sum_congr rfl fun i hi => by rw [Nat.sub_eq_zero_of_le (mem_range.1 hi).le], sum_const, card_range,
      nsmul_eq_mul]
  rw [h1, add_sub_cancel_left]
  simpa only [Nat.add_sub_cancel] using hR

/-! ### 2. No larger constant work is safe -/

/-- A path within the bounds, with work `e` in every round: the start and the outside add at most `w t`, and a round's
work adds between `0` and `e · h k` at age `k`. -/
def Within (h w : ℕ → ℝ) (e : ℝ) (out : ℕ → ℝ) (y : ℕ → ℕ → ℝ) : Prop :=
  (∀ t, out t ≤ w t) ∧ ∀ s k, 0 ≤ y s k ∧ y s k ≤ e * h k

/-- **The exact test, with `w` varying.** Constant work `e` keeps the level at most `x` on every path within the bounds
exactly when `w t + e · (h 0 + … + h t) ≤ x` in every round `t`. -/
theorem safe_iff_each_round (h w : ℕ → ℝ) (e x : ℝ) (he : 0 ≤ e) (hh : ∀ k, 0 ≤ h k) :
    (∀ out y, Within h w e out y → ∀ t, fullLevel out y t ≤ x) ↔ ∀ t, w t + e * ∑ k ∈ range (t + 1), h k ≤ x := by
  constructor
  · intro hs t
    have h1 := hs w (fun _ k => e * h k) ⟨fun _ => le_rfl, fun _ k => ⟨mul_nonneg he (hh k), le_rfl⟩⟩ t
    simpa only [fullLevel, ← mul_sum] using h1
  · rintro hb out y ⟨h1, h2⟩ t
    have h3 : ∑ k ∈ range (t + 1), y (t - k) k ≤ ∑ k ∈ range (t + 1), e * h k := sum_le_sum fun k _ => (h2 _ k).2
    rw [← mul_sum] at h3
    have h4 := hb t
    have h5 := h1 t
    simp only [fullLevel]
    linarith

/-- (helper) The sums up to round `t` tend to the whole sum. -/
theorem tendsto_test (h : ℕ → ℝ) (H w e : ℝ) (hH : HasSum h H) :
    Tendsto (fun t : ℕ => w + e * ∑ k ∈ range (t + 1), h k) atTop (𝓝 (w + e * H)) := by
  exact ((hH.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul e).const_add w

/-- **No larger constant work is safe on every path.** With `w` the same in every round, constant work `e` keeps the
level at most `x` on every path within the bounds exactly when `w + e H ≤ x`. -/
theorem constant_work_iff (h : ℕ → ℝ) (H w e x : ℝ) (he : 0 ≤ e) (hh : ∀ k, 0 ≤ h k) (hH : HasSum h H) :
    (∀ out y, Within h (fun _ => w) e out y → ∀ t, fullLevel out y t ≤ x) ↔ w + e * H ≤ x := by
  rw [safe_iff_each_round h _ e x he hh]
  constructor
  · intro hb
    exact le_of_tendsto' (tendsto_test h H w e hH) hb
  · intro hb t
    have h1 := mul_le_mul_of_nonneg_left (sum_le_hasSum (range (t + 1)) (fun k _ => hh k) hH) he
    linarith

/-- **The largest constant work** is `(x − w) / H`. -/
theorem largest_constant_work (h : ℕ → ℝ) (H w e x : ℝ) (he : 0 ≤ e) (hh : ∀ k, 0 ≤ h k) (hH : HasSum h H)
    (hpos : 0 < H) :
    (∀ out y, Within h (fun _ => w) e out y → ∀ t, fullLevel out y t ≤ x) ↔ e ≤ (x - w) / H := by
  rw [constant_work_iff h H w e x he hh hH, le_div_iff₀ hpos]
  constructor <;> intro h1 <;> linarith

/-- **The same, asking less of the paths.** `P` is any class of paths, with contributions not negative. It is enough
that the bounds are attained across rounds: for every `n` some path of `P` has a round in which the work of `k` rounds
before adds its bound `e · h k`, for each `k < n`. No single dose need attain its bound at two ages. If `w + e H > x`,
some path of `P` passes `x`. -/
theorem larger_work_crosses (P : (ℕ → ℝ) → (ℕ → ℕ → ℝ) → Prop) (h : ℕ → ℝ) (H w e x : ℝ) (hH : HasSum h H)
    (hpos : ∀ out y, P out y → ∀ s k, 0 ≤ y s k)
    (hatt : ∀ n, ∃ out y, P out y ∧ ∃ t, n ≤ t + 1 ∧ w ≤ out t ∧ ∀ k < n, e * h k ≤ y (t - k) k)
    (hx : x < w + e * H) : ∃ out y, P out y ∧ ∃ t, x < fullLevel out y t := by
  obtain ⟨n, hn⟩ := ((tendsto_test h H w e hH).eventually_const_lt hx).exists
  obtain ⟨out, y, hP, t, hnt, hw, hk⟩ := hatt (n + 1)
  refine ⟨out, y, hP, t, hn.trans_le ?_⟩
  have h1 : ∑ k ∈ range (n + 1), e * h k ≤ ∑ k ∈ range (n + 1), y (t - k) k :=
    sum_le_sum fun k hk' => hk k (mem_range.1 hk')
  have h2 : ∑ k ∈ range (n + 1), y (t - k) k ≤ ∑ k ∈ range (t + 1), y (t - k) k :=
    sum_le_sum_of_subset_of_nonneg (range_mono hnt) fun k _ _ => hpos out y hP _ _
  rw [← mul_sum] at h1
  simp only [fullLevel]
  linarith

/-- **Without a finite sum no constant work is safe.** If the bounds by age do not have a finite sum, every constant
work `e > 0` passes every threshold on some path within the bounds. -/
theorem no_constant_work (h : ℕ → ℝ) (hh : ∀ k, 0 ≤ h k) (hns : ¬ Summable h) (w e x : ℝ) (he : 0 < e) :
    ∃ out y, Within h (fun _ => w) e out y ∧ ∃ t, x < fullLevel out y t := by
  by_contra hcon
  push Not at hcon
  have h1 := (safe_iff_each_round h _ e x he.le hh).1 hcon
  refine hns (summable_of_sum_range_le (c := (x - w) / e) hh fun n => ?_)
  have h2 := h1 n
  have h3 : ∑ k ∈ range n, h k ≤ ∑ k ∈ range (n + 1), h k := by
    rw [sum_range_succ]; linarith [hh n]
  rw [le_div_iff₀ he]
  nlinarith

/-- **A start that fades: the test is not sharp.** Half recovers each round, `h k = (1/2)^k` with sum `2`, the
threshold is `1`, and the start, at `1`, still adds `(1/2)^(t+1)` in round `t`. Work `1/2` a round is safe on every
path, though `w 0 + (1/2) · 2 = 3/2`. The test of `four_conditions` charges the whole sum `H` from the first round. -/
theorem fading_start_not_sharp :
    (∀ out y, Within (fun k => (1 / 2 : ℝ) ^ k) (fun t => (1 / 2 : ℝ) ^ (t + 1)) (1 / 2) out y →
      ∀ t, fullLevel out y t ≤ 1) ∧ HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 ∧
      (1 : ℝ) < (1 / 2 : ℝ) ^ (0 + 1) + 1 / 2 * 2 := by
  refine ⟨?_, hasSum_geometric_two, by norm_num⟩
  rw [safe_iff_each_round _ _ _ _ (by norm_num) fun k => by positivity]
  intro t
  have h1 : ∀ n : ℕ, ∑ k ∈ range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h1, pow_succ]
  linarith

/-- **Late landings, exactly.** Each round's dose is `e`, split in any way over the `D + 1` rounds from its own on, and
`r i` of what has landed is left `i` rounds later. The level is at most `x` on every path exactly when
`w + e (D · r 0 + R) ≤ x`. -/
theorem late_work_iff (r : ℕ → ℝ) (R w e x : ℝ) (D : ℕ) (hr : Antitone r) (hr0 : ∀ k, 0 ≤ r k) (hR : HasSum r R)
    (he : 0 ≤ e) :
    (∀ p : ℕ → ℕ → ℝ, (∀ s j, 0 ≤ p s j) → (∀ s, ∑ j ∈ range (D + 1), p s j = e) →
      ∀ t, fullLevel (fun _ => w) (lateY r D p) t ≤ x) ↔ w + e * (D * r 0 + R) ≤ x := by
  have hH := late_landing_sum r R hR D
  constructor
  · intro hs
    by_contra hx
    let P : (ℕ → ℝ) → (ℕ → ℕ → ℝ) → Prop := fun out y => ∃ p : ℕ → ℕ → ℝ, (∀ s j, 0 ≤ p s j) ∧
      (∀ s, ∑ j ∈ range (D + 1), p s j = e) ∧ out = (fun _ => w) ∧ y = lateY r D p
    have hpos : ∀ out y, P out y → ∀ s k, 0 ≤ y s k := by
      rintro out y ⟨p, hp, -, -, rfl⟩ s k
      refine sum_nonneg fun j _ => ?_
      split_ifs
      · exact mul_nonneg (hp s j) (hr0 _)
      · exact le_rfl
    have hatt : ∀ n, ∃ out y, P out y ∧ ∃ t, n ≤ t + 1 ∧ w ≤ out t ∧ ∀ k < n, e * r (k - D) ≤ y (t - k) k := by
      intro n
      refine ⟨fun _ => w, _, ⟨fun s j => if j = min (n - s) D then e else 0, fun s j => ?_, fun s => ?_, rfl, rfl⟩,
        n, Nat.le_succ n, le_rfl, fun k hk => ?_⟩
      · dsimp only
        split_ifs
        · exact he
        · exact le_rfl
      · rw [sum_ite_eq' (range (D + 1)) (min (n - s) D) fun _ => e, ite_eq_left (mem_range.2 (by omega))]
      · have h1 : n - (n - k) = k := by omega
        have h2 : min k D ∈ range (D + 1) := mem_range.2 (by omega)
        have h3 : k - min k D = k - D := by omega
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => if j ≤ k then
          (if j = min (n - (n - k)) D then e else 0) * r (k - j) else 0) (fun j _ => ?_) h2)
        · rw [h1, ite_eq_left (min_le_left k D), ite_eq_left rfl, h3]
        · split_ifs
          · exact mul_nonneg he (hr0 _)
          · simp
          · exact le_rfl
    obtain ⟨out, y, ⟨p, hp, hsum, rfl, rfl⟩, t, ht⟩ :=
      larger_work_crosses P (fun k => r (k - D)) _ w e x hH hpos hatt (not_le.1 hx)
    exact absurd (hs p hp hsum t) (not_le.2 ht)
  · intro hb p hp hsum t
    have h1 : ∑ k ∈ range (t + 1), lateY r D p (t - k) k ≤ ∑ k ∈ range (t + 1), e * r (k - D) :=
      sum_le_sum fun k _ => late_landing r hr hr0 D p e (t - k) (hp _) (hsum _).le k
    rw [← mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left (sum_le_hasSum (range (t + 1)) (fun k _ => hr0 (k - D)) hH) he
    simp only [fullLevel]
    linarith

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
  have key : ∀ t i, 0 ≤ X t i ∧ X t i ≤ (Abar ^ t *ᵥ u) i + e * ∑ k ∈ range t, (Abar ^ k *ᵥ bbar) i := by
    intro t
    induction t with
    | zero => intro i; simpa using hX0 i
    | succ t ih =>
      intro i
      rw [hX t i]
      refine ⟨add_nonneg (sum_nonneg fun j _ => mul_nonneg (hA t i j).1 (ih j).1)
        (mul_nonneg (hb t i).1 (ha t).1), ?_⟩
      have h1 : ∑ j, A t i j * X t j ≤
          ∑ j, Abar i j * ((Abar ^ t *ᵥ u) j + e * ∑ k ∈ range t, (Abar ^ k *ᵥ bbar) j) :=
        sum_le_sum fun j _ => mul_le_mul (hA t i j).2 (ih j).2 (ih j).1 ((hA t i j).1.trans (hA t i j).2)
      have h2 : b t i * a t ≤ bbar i * e := mul_le_mul (hb t i).2 (ha t).2 (ha t).1 ((hb t i).1.trans (hb t i).2)
      have h3 : ∀ (k : ℕ) (v : I → ℝ), (Abar ^ (k + 1) *ᵥ v) i = ∑ j, Abar i j * (Abar ^ k *ᵥ v) j := by
        intro k v
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        rfl
      have h4 : ∑ j, Abar i j * ((Abar ^ t *ᵥ u) j + e * ∑ k ∈ range t, (Abar ^ k *ᵥ bbar) j) =
          (Abar ^ (t + 1) *ᵥ u) i + e * ∑ k ∈ range t, (Abar ^ (k + 1) *ᵥ bbar) i := by
        rw [h3 t u, sum_congr rfl fun k _ => h3 k bbar, sum_comm, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_sum]
        ring
      have h5 : (Abar ^ 0 *ᵥ bbar) i = bbar i := by rw [pow_zero, Matrix.one_mulVec]
      rw [sum_range_succ' (fun k => (Abar ^ k *ᵥ bbar) i), h5]
      linarith
  linarith [(key t i).2, hfit t i, mul_le_mul_of_nonneg_left (hH i t) he]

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
  induction t with
  | zero => exact h0
  | succ t ih =>
    refine (hX t).trans ?_
    split_ifs with h
    · exact h
    · rw [add_zero]; exact hleft t _ ih

/-- **When a level stays below its threshold with nothing admitted.** If a share `ϱ ≤ 1` recovers and at most `w̄`
comes in from outside, exactly when `w̄ ≤ ϱ x`. This is what "leaves room" must mean for `gate_reads_level`. -/
theorem room_iff (ϱ wbar x : ℝ) (hϱ : ϱ ≤ 1) : (∀ z ≤ x, (1 - ϱ) * z + wbar ≤ x) ↔ wbar ≤ ϱ * x := by
  constructor
  · intro h; linarith [h x le_rfl]
  · intro h z hz
    linarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.2 hϱ)]

/-- **A gate keeps a level whose worst cases sum to more than the threshold.** A twentieth recovers each round, and a
request adds at most `x/5`. The gate admits a round only if `19/20` of the level and `x/5` fit. The level is at most
`x` in every round, on every path, though the worst cases by age sum to `4 x`, so that without a gate independent
rounds would cross for certain (Proposition 11.17(b)). -/
theorem gate_admits_on_worst_case (X d : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x) (h0 : X 0 ≤ x) (hd : ∀ t, d t ≤ x / 5)
    (hX : ∀ t, X (t + 1) = 19 / 20 * X t + if 19 / 20 * X t + x / 5 ≤ x then d t else 0) :
    (∀ t, X t ≤ x) ∧ HasSum (fun k : ℕ => (19 / 20 : ℝ) ^ k * (x / 5)) (4 * x) := by
  constructor
  · refine gate_reads_level (Q := Unit) X (fun _ => ()) (fun _ z => 19 / 20 * z) (fun _ _ => x / 5) x h0
      (fun _ z hz => by linarith) fun t => ?_
    rw [hX t]
    split_ifs
    · linarith [hd t]
    · exact le_rfl
  · have h1 := (hasSum_geometric_of_lt_one (r := (19 / 20 : ℝ)) (by norm_num) (by norm_num)).mul_right (x / 5)
    convert h1 using 1
    norm_num
    ring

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
  exact rfl

/-- (helper) The register is the sum of what was admitted, at its bounds. -/
theorem register_eq (h w r : ℕ → ℝ) (x : ℝ) (t u : ℕ) :
    register h w r x t u = w u + ∑ s ∈ range t, admitted h w r x s * h (u - s) := by
  induction t with
  | zero => simp [register]
  | succ t ih => rw [register_succ, ih, sum_range_succ, add_assoc]

/-- (helper) The register never passes the threshold, in the round it is read for or in a later one. -/
theorem register_le (h w r : ℕ → ℝ) (x : ℝ) (hw : ∀ u, w u ≤ x) (t : ℕ) :
    ∀ u, t ≤ u + 1 → register h w r x t u ≤ x := by
  induction t with
  | zero => intro u _; exact hw u
  | succ t ih =>
    intro u hu
    rw [register_succ, admitted]
    split_ifs with hf
    · exact hf u (by omega)
    · rw [zero_mul, add_zero]; exact ih u (by omega)

/-- (helper) The register of round `t`, after its admission, by age. -/
theorem register_by_age (h w r : ℕ → ℝ) (x : ℝ) (t : ℕ) :
    register h w r x (t + 1) t = w t + ∑ k ∈ range (t + 1), admitted h w r x (t - k) * h k := by
  rw [register_eq, ← sum_flip fun s => admitted h w r x s * h (t - s)]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have h1 : t - (t - k) = k := by have := mem_range.1 hk; omega
  rw [h1]

/-- **A gate that also counts what has not landed.** The requests are any numbers. While the level has stayed at most
`x`, what round `s` admitted adds at most `admitted s · h k` at age `k`, late landings included, and the start and the
outside add at most `w t`, which alone is never more than `x`. Then the level is at most `x` in every round, on every
path. -/
theorem gate_safe (h w r : ℕ → ℝ) (x : ℝ) (out : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (hw : ∀ u, w u ≤ x)
    (hout : ∀ t, (∀ j < t, fullLevel out y j ≤ x) → out t ≤ w t)
    (hy : ∀ t, (∀ j < t, fullLevel out y j ≤ x) → ∀ k ≤ t, y (t - k) k ≤ admitted h w r x (t - k) * h k) (t : ℕ) :
    fullLevel out y t ≤ x := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have h1 := register_le h w r x hw (t + 1) t le_rfl
    rw [register_by_age] at h1
    have h2 := hout t ih
    have h3 : ∑ k ∈ range (t + 1), y (t - k) k ≤ ∑ k ∈ range (t + 1), admitted h w r x (t - k) * h k :=
      sum_le_sum fun k hk => hy t ih k (Nat.lt_succ_iff.1 (mem_range.1 hk))
    simp only [fullLevel]
    linarith

/-- **The gate never refuses the work of the four conditions.** If `w t + e H ≤ x` in every round, a constant request
`e` is admitted in every round. -/
theorem gate_admits_constant (h w : ℕ → ℝ) (H e x : ℝ) (he : 0 ≤ e) (hh : ∀ k, 0 ≤ h k)
    (hH : ∀ n, ∑ k ∈ range n, h k ≤ H) (hfit : ∀ t, w t + e * H ≤ x) (t : ℕ) :
    admitted h w (fun _ => e) x t = e := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [admitted, ite_eq_left]
    intro v hv
    have h1 : register h w (fun _ => e) x t v + e * h (v - t) = w v + e * ∑ s ∈ range (t + 1), h (v - s) := by
      rw [register_eq, sum_congr rfl fun s hs => by rw [ih s (mem_range.1 hs)], ← mul_sum, sum_range_succ]
      ring
    have h2 : ∑ s ∈ range (t + 1), h (v - s) ≤ ∑ k ∈ range (v + 1), h k := by
      rw [← sum_flip h]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun s _ _ => hh _
    rw [h1]
    linarith [hfit v, mul_le_mul_of_nonneg_left (h2.trans (hH (v + 1))) he]

/-- **The price.** With `w` constant, a constant request with `w + e H > x` is refused in some round. -/
theorem gate_refuses_larger (h : ℕ → ℝ) (H w e x : ℝ) (hH : HasSum h H) (hw : w ≤ x) (hx : x < w + e * H) :
    ∃ t, admitted h (fun _ => w) (fun _ => e) x t ≠ e := by
  by_contra hcon
  push Not at hcon
  refine absurd (le_of_tendsto' (tendsto_test h H w e hH) fun t => ?_) (not_le.2 hx)
  have h1 := register_le h (fun _ => w) (fun _ => e) x (fun _ => hw) (t + 1) t le_rfl
  rw [register_by_age, sum_congr rfl fun k _ => by rw [hcon (t - k)], ← mul_sum] at h1
  exact h1

/-! ### 4. A fixed share gone, a finite sum, and fading -/

/-- **A fixed share gone in every `N` rounds bounds the sum.** `h k` is what is left of a dose after `k` rounds. If at
least the share `1 − q` of it is gone in every `N` rounds, what is left sums over the ages to at most what is left in
the first `N`, over `1 − q`. -/
theorem steady_bound (h : ℕ → ℝ) (hh : ∀ k, 0 ≤ h k) (N : ℕ) (q : ℝ) (hq1 : q < 1)
    (h5 : ∀ k, h (k + N) ≤ q * h k) (n : ℕ) : ∑ k ∈ range n, h k ≤ (∑ k ∈ range N, h k) / (1 - q) := by
  have h1 : ∑ k ∈ range (N + n), h k ≤ ∑ k ∈ range N, h k + q * ∑ k ∈ range n, h k := by
    rw [sum_range_add, mul_sum]
    refine add_le_add_right (sum_le_sum fun k _ => ?_) _
    rw [add_comm]
    exact h5 k
  have h2 : ∑ k ∈ range n, h k ≤ ∑ k ∈ range (N + n), h k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => hh k
  rw [le_div_iff₀ (sub_pos.2 hq1)]
  linarith

/-- **One bound for every round.** If every round's residues shrink by the share `q` in every `N` rounds and are at
most `B` in the first `N`, their sums are at most `N B / (1 − q)`, the same bound for every round. -/
theorem steady_uniform (h : ℕ → ℕ → ℝ) (hh : ∀ s k, 0 ≤ h s k) (N : ℕ) (q B : ℝ) (hq1 : q < 1)
    (hB : ∀ s, ∀ k < N, h s k ≤ B) (h5 : ∀ s k, h s (k + N) ≤ q * h s k) (s n : ℕ) :
    ∑ k ∈ range n, h s k ≤ N * B / (1 - q) := by
  refine (steady_bound (h s) (hh s) N q hq1 (h5 s) n).trans ?_
  refine div_le_div_of_nonneg_right ?_ (sub_pos.2 hq1).le
  calc ∑ k ∈ range N, h s k ≤ ∑ _k ∈ range N, B := sum_le_sum fun k hk => hB s k (mem_range.1 hk)
    _ = N * B := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **A fixed share gone in every `N` rounds gives a finite sum.** -/
theorem steady_summable (h : ℕ → ℝ) (hh : ∀ k, 0 ≤ h k)
    (h5 : ∃ (N : ℕ) (q : ℝ), q < 1 ∧ ∀ k, h (k + N) ≤ q * h k) : Summable h := by
  obtain ⟨N, q, hq1, h5⟩ := h5
  exact summable_of_sum_range_le hh (steady_bound h hh N q hq1 h5)

/-- **A finite sum gives fading.** Residues with a finite sum tend to zero. -/
theorem summable_recovers (h : ℕ → ℝ) (h3 : Summable h) : Tendsto h atTop (𝓝 0) := by
  exact h3.tendsto_atTop_zero

/-- The residues `1 / (k + 1)²` sum to `π² / 6`. -/
theorem inverse_square_sum : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have h1 := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simpa using h1

/-- **Constant work does not need a fixed share gone: here there is none.** With the residue `1 / (k + 1)²`, no fixed
share is gone in any fixed number of rounds. -/
theorem inverse_square_not_steady (N : ℕ) (q : ℝ) (hq : q < 1) :
    ¬ ∀ k : ℕ, 1 / (((k + N : ℕ) : ℝ) + 1) ^ 2 ≤ q * (1 / ((k : ℝ) + 1) ^ 2) := by
  intro h
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (N : ℝ) / (1 - q))
  rw [div_lt_iff₀ (sub_pos.2 hq)] at hk
  have h1 := h k
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast at h1
  have hK : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hKN : (0 : ℝ) < (k : ℝ) + N + 1 := by linarith
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at h1
  -- `K² ≤ q (K + N)²` is impossible once `K (1 − q) > 2 N`
  have h2 : 2 * (N : ℝ) < ((k : ℝ) + 1) * (1 - q) := by nlinarith
  have h3 : 2 * (N : ℝ) * (N : ℝ) ≤ ((k : ℝ) + 1) * (1 - q) * N := mul_le_mul_of_nonneg_right h2.le hN
  have h4 : 0 < ((k : ℝ) + 1) * (((k : ℝ) + 1) * (1 - q) - 2 * N) := mul_pos hK (by linarith)
  have h5 : 0 ≤ (1 - q) * ((N : ℝ) * N) := mul_nonneg (by linarith) (mul_nonneg hN hN)
  nlinarith [mul_nonneg hN hN]

/-- **And constant work stands.** With the residue `1 / (k + 1)²` and nothing from outside, constant work `e` is safe
on every path exactly up to `6 x / π²`. -/
theorem inverse_square_constant_work (e x : ℝ) (he : 0 ≤ e) :
    (∀ out y, Within (fun k => 1 / ((k : ℝ) + 1) ^ 2) (fun _ => 0) e out y → ∀ t, fullLevel out y t ≤ x) ↔
      e ≤ 6 * x / Real.pi ^ 2 := by
  have hpi : 0 < Real.pi ^ 2 := by positivity
  rw [largest_constant_work _ _ 0 e x he (fun k => by positivity) inverse_square_sum (by positivity)]
  have h1 : (x - 0) / (Real.pi ^ 2 / 6) = 6 * x / Real.pi ^ 2 := by field_simp; ring
  rw [h1]

/-- **Fading does not give a finite sum.** The residue `1 / (k + 1)` tends to zero and has no finite sum, and with it
every constant work passes every threshold on some path. -/
theorem harmonic_recovers_and_fails :
    Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) ∧ ¬ Summable (fun k : ℕ => 1 / ((k : ℝ) + 1)) ∧
      ∀ w e x : ℝ, 0 < e →
        ∃ out y, Within (fun k => 1 / ((k : ℝ) + 1)) (fun _ => w) e out y ∧ ∃ t, x < fullLevel out y t := by
  have hns : ¬ Summable (fun k : ℕ => 1 / ((k : ℝ) + 1)) := by
    intro h
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
    simpa using h
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, hns, fun w e x he =>
    no_constant_work _ (fun k => by positivity) hns w e x he⟩

/-! ### 5. What fails when a condition does -/

/-- **Control (i): an inflow that is counted and too large.** Half recovers, the threshold is `1`, the inflow is `3/4`
a round, and nothing is admitted. The level is `3/4` and then `9/8`. The inflow fails `room_iff`: `3/4 > 1/2`. -/
theorem inflow_too_large (X : ℕ → ℝ) (h0 : X 0 = 0) (hX : ∀ t, X (t + 1) = (1 - 1 / 2) * X t + 3 / 4) :
    X 1 = 3 / 4 ∧ X 2 = 9 / 8 ∧ 1 < X 2 ∧ ¬ (3 / 4 : ℝ) ≤ 1 / 2 * 1 := by
  have h1 : X 1 = 3 / 4 := by rw [hX 0, h0]; norm_num
  have h2 : X 2 = 9 / 8 := by rw [hX 1, h1]; norm_num
  exact ⟨h1, h2, by rw [h2]; norm_num, by norm_num⟩

/-- (helper) Two stocks that each lose half a round and feed it to the other, with `e` a round into the first. -/
theorem coupled_feed_eq (e : ℝ) (p q : ℕ → ℝ) (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hp : ∀ t, p (t + 1) = 1 / 2 * p t + 1 / 2 * q t + e) (hq : ∀ t, q (t + 1) = 1 / 2 * q t + 1 / 2 * p t) (t : ℕ) :
    p (t + 1) = ((t : ℝ) + 2) * e / 2 ∧ q (t + 1) = (t : ℝ) * e / 2 := by
  induction t with
  | zero => rw [hp 0, hq 0, hp0, hq0]; norm_num
  | succ t ih => rw [hp (t + 1), hq (t + 1), ih.1, ih.2]; push_cast; constructor <;> ring

/-- **Control (ii): coupled stocks.** Two stocks each lose half a round, and each feeds the lost half to the other. At
`1/10` a round into the first, the first is at most `1` through round 19 and `21/20` in round 20, and any constant work
passes any threshold. Alone, the first stock would never pass `1/5`. -/
theorem coupled_feed_crosses (e : ℝ) (he : 0 < e) (p q p' : ℕ → ℝ) (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hp : ∀ t, p (t + 1) = 1 / 2 * p t + 1 / 2 * q t + e) (hq : ∀ t, q (t + 1) = 1 / 2 * q t + 1 / 2 * p t)
    (hp0' : p' 0 = 0) (hp' : ∀ t, p' (t + 1) = 1 / 2 * p' t + e) :
    (e = 1 / 10 → (∀ t ≤ 19, p t ≤ 1) ∧ p 20 = 21 / 20) ∧ (∀ x, ∃ t, x < p t) ∧ ∀ t, p' t ≤ 2 * e := by
  have key := coupled_feed_eq e p q hp0 hq0 hp hq
  refine ⟨fun h => ⟨fun t ht => ?_, ?_⟩, fun x => ?_, fun t => ?_⟩
  · rcases t with _ | t
    · rw [hp0]; norm_num
    · rw [(key t).1, h]
      have h1 : (t : ℝ) ≤ 18 := by exact_mod_cast (by omega : t ≤ 18)
      linarith
  · rw [(key 19).1, h]; norm_num
  · obtain ⟨n, hn⟩ := exists_nat_gt (2 * x / e)
    rw [div_lt_iff₀ he] at hn
    exact ⟨n + 1, by rw [(key n).1]; linarith⟩
  · induction t with
    | zero => rw [hp0']; linarith
    | succ t ih => rw [hp' t]; linarith

/-- A unit dose that lands in its own round, or in the next if `late s`, and is gone one round after it lands. -/
def lateDose (late : ℕ → Bool) (s k : ℕ) : ℝ := if k = (if late s then 1 else 0) then 1 else 0

/-- (helper) The level of round 0. -/
theorem late_level_zero (late : ℕ → Bool) :
    fullLevel (fun _ => 0) (lateDose late) 0 = if late 0 then 0 else 1 := by
  cases h : late 0 <;> simp [fullLevel, lateDose, h]

/-- (helper) The level of a later round: its own dose, if on time, and the last round's, if late. -/
theorem late_level_succ (late : ℕ → Bool) (t : ℕ) :
    fullLevel (fun _ => 0) (lateDose late) (t + 1) = (if late (t + 1) then 0 else 1) + if late t then 1 else 0 := by
  have h1 : ∑ k ∈ range t, lateDose late (t + 1 - (k + 1 + 1)) (k + 1 + 1) = 0 := by
    have h2 : ∀ (k : ℕ) (b : Bool), ¬ k + 1 + 1 = if b then 1 else 0 := by
      intro k b
      cases b <;> simp
    exact sum_eq_zero fun k _ => ite_eq_right (h2 k _)
  unfold fullLevel
  rw [sum_range_succ', sum_range_succ', h1]
  cases h2 : late t <;> cases h3 : late (t + 1) <;> simp [lateDose, h2, h3]

/-- (helper) The level never passes `1` in the first `n` rounds exactly when all doses are on time up to some round and
late from it on. -/
theorem late_no_cross_iff (late : ℕ → Bool) (n : ℕ) :
    (∀ t < n, fullLevel (fun _ => 0) (lateDose late) t ≤ 1) ↔ ∃ i ≤ n, ∀ s < n, late s = decide (i ≤ s) := by
  constructor
  · intro h
    induction n with
    | zero => exact ⟨0, le_rfl, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
    | succ n ih =>
      obtain ⟨i, hi, h1⟩ := ih fun t ht => h t (by omega)
      cases h2 : late n with
      | true =>
        refine ⟨i, by omega, fun s hs => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h3 | rfl
        · exact h1 s h3
        · rw [h2]; simpa using hi
      | false =>
        have hin : i = n := by
          by_contra hne
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have h3 := h (m + 1) (by omega)
          have h4 : late m = true := by rw [h1 m (by omega)]; simpa using by omega
          rw [late_level_succ, h2, h4] at h3
          norm_num at h3
        refine ⟨n + 1, le_rfl, fun s hs => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h3 | rfl
        · rw [h1 s h3, hin]
          have h4 : ¬ n ≤ s := by omega
          have h5 : ¬ n + 1 ≤ s := by omega
          simp [h4, h5]
        · rw [h2]; simp
  · rintro ⟨i, -, h⟩ t ht
    rcases t with _ | t
    · rw [late_level_zero]; split_ifs <;> norm_num
    · rw [late_level_succ, h (t + 1) ht, h t (by omega)]
      by_cases h1 : i ≤ t
      · have h2 : i ≤ t + 1 := by omega
        simp [h1, h2]
      · simp only [h1, decide_false, Bool.false_eq_true, ite_false, add_zero]
        split_ifs <;> norm_num

/-- **Control (iii): each dose adds the same total on every path,** which is the threshold `1`, and every bound by age
is `1` at two ages, so that `H = 2`: the test must add the worst cases and not take the worst case of the sum. -/
theorem late_or_not_sums (late : ℕ → Bool) (s : ℕ) :
    HasSum (lateDose late s) 1 ∧ (∀ k, lateDose late s k ≤ if k ≤ 1 then 1 else 0) ∧
      HasSum (fun k : ℕ => if k ≤ 1 then (1 : ℝ) else 0) 2 := by
  refine ⟨hasSum_ite_eq _ _, fun k => ?_, ?_⟩
  · unfold lateDose
    cases late s
    · by_cases h : k = 0 <;> by_cases h' : k ≤ 1 <;> simp [h, h']
    · by_cases h : k = 1 <;> by_cases h' : k ≤ 1 <;> simp [h, h']
  · have h1 : HasSum (fun k : ℕ => if k ≤ 1 then (1 : ℝ) else 0) (∑ k ∈ range 2, if k ≤ 1 then (1 : ℝ) else 0) :=
      hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right (by rw [mem_range] at hk; omega)
    convert h1 using 1
    rw [sum_range_succ, sum_range_succ, sum_range_zero]
    norm_num

section Coins

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Control (iii): the chance of no crossing.** Each dose is late with chance `1/2`, independently. The level stays
at most the threshold `1` through the first `n` rounds with chance exactly `(n + 1) / 2^n`. -/
theorem late_or_not_chance (c : ℕ → Ω → Bool) (hm : ∀ s, Measurable (c s)) (hind : iIndepFun c μ)
    (hfair : ∀ s b, μ.real (c s ⁻¹' {b}) = 1 / 2) (n : ℕ) :
    μ.real {ω | ∀ t < n, fullLevel (fun _ => 0) (lateDose fun s => c s ω) t ≤ 1} = ((n : ℝ) + 1) / 2 ^ n := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have h1 : {ω | ∀ t < n, fullLevel (fun _ => 0) (lateDose fun s => c s ω) t ≤ 1} =
      ⋃ i ∈ range (n + 1), ⋂ s ∈ range n, c s ⁻¹' {decide (i ≤ s)} := by
    ext ω
    have h2 := late_no_cross_iff (fun s => c s ω) n
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, mem_range, exists_prop,
      Nat.lt_succ_iff]
    exact h2
  have hmeas : ∀ i ∈ range (n + 1), MeasurableSet (⋂ s ∈ range n, c s ⁻¹' {decide (i ≤ s)}) := fun i _ =>
    Finset.measurableSet_biInter _ fun s _ => hm s (measurableSet_singleton _)
  have hdisj : Set.PairwiseDisjoint (↑(range (n + 1)))
      fun i : ℕ => ⋂ s ∈ range n, c s ⁻¹' {decide (i ≤ s)} := by
    have key : ∀ i j : ℕ, i < j → j ≤ n → Disjoint (⋂ s ∈ range n, c s ⁻¹' {decide (i ≤ s)})
        (⋂ s ∈ range n, c s ⁻¹' {decide (j ≤ s)}) := by
      intro i j hij hj
      rw [Set.disjoint_left]
      intro ω h3 h4
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, mem_range] at h3 h4
      have h5 := (h3 i (by omega)).symm.trans (h4 i (by omega))
      have h6 : ¬ j ≤ i := by omega
      simp [h6] at h5
    intro i hi j hj hij
    have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
    rcases Nat.lt_or_gt_of_ne hij with h3 | h3
    · exact key i j h3 hj'
    · exact (key j i h3 hi').symm
  have heach : ∀ i ∈ range (n + 1), μ.real (⋂ s ∈ range n, c s ⁻¹' {decide (i ≤ s)}) = (1 / 2) ^ n := by
    intro i _
    have h3 := hind.measure_inter_preimage_eq_mul (range n) (sets := fun s => {decide (i ≤ s)})
      fun s _ => measurableSet_singleton _
    rw [measureReal_def, h3, ENNReal.toReal_prod]
    calc ∏ s ∈ range n, (μ (c s ⁻¹' {decide (i ≤ s)})).toReal = ∏ _s ∈ range n, (1 / 2 : ℝ) :=
          prod_congr rfl fun s _ => hfair s _
      _ = (1 / 2) ^ n := by rw [prod_const, card_range]
  rw [h1, measureReal_biUnion_finset hdisj hmeas, sum_congr rfl heach, sum_const, card_range, nsmul_eq_mul]
  push_cast
  rw [one_div, inv_pow, div_eq_mul_inv]

/-- **Control (iii): 20 rounds.** The chance is `21 / 2^20`. -/
theorem late_or_not_twenty (c : ℕ → Ω → Bool) (hm : ∀ s, Measurable (c s)) (hind : iIndepFun c μ)
    (hfair : ∀ s b, μ.real (c s ⁻¹' {b}) = 1 / 2) :
    μ.real {ω | ∀ t < 20, fullLevel (fun _ => 0) (lateDose fun s => c s ω) t ≤ 1} = 21 / 2 ^ 20 := by
  rw [late_or_not_chance c hm hind hfair 20]
  norm_num

/-- **Control (iii): in the end two doses meet for certain.** Almost surely the level passes the threshold `1`, though
every dose is bounded, adds the same total on every path, and leaves in full. -/
theorem late_or_not_certain (c : ℕ → Ω → Bool) (hm : ∀ s, Measurable (c s)) (hind : iIndepFun c μ)
    (hfair : ∀ s b, μ.real (c s ⁻¹' {b}) = 1 / 2) :
    ∀ᵐ ω ∂μ, ∃ t, 1 < fullLevel (fun _ => 0) (lateDose fun s => c s ω) t := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have h1 : ∀ n : ℕ, μ.real {ω | ∀ t, fullLevel (fun _ => 0) (lateDose fun s => c s ω) t ≤ 1} ≤
      (n : ℝ) * (1 / 2) ^ n + (1 / 2) ^ n := by
    intro n
    have h2 := late_or_not_chance c hm hind hfair n
    have h3 : μ.real {ω | ∀ t, fullLevel (fun _ => 0) (lateDose fun s => c s ω) t ≤ 1} ≤
        μ.real {ω | ∀ t < n, fullLevel (fun _ => 0) (lateDose fun s => c s ω) t ≤ 1} :=
      measureReal_mono fun ω hω t _ => hω t
    rw [h2, div_eq_mul_inv, ← inv_pow, ← one_div] at h3
    linarith
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2) ^ n + (1 / 2) ^ n) atTop (𝓝 0) := by
    have h3 := (tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    simpa using h3
  have h3 : μ.real {ω | ∀ t, fullLevel (fun _ => 0) (lateDose fun s => c s ω) t ≤ 1} = 0 :=
    le_antisymm (ge_of_tendsto' h2 h1) measureReal_nonneg
  rw [measureReal_eq_zero_iff] at h3
  rw [ae_iff]
  simpa only [not_exists, not_lt] using h3

end Coins

/-- **Such doses exist.** On the space of all sequences of coins, with the product of fair coins. -/
theorem fair_coins : ∃ μ : Measure (ℕ → Bool), (∀ s, Measurable fun ω : ℕ → Bool => ω s) ∧
    iIndepFun (fun (s : ℕ) (ω : ℕ → Bool) => ω s) μ ∧ ∀ s b, μ.real ((fun ω : ℕ → Bool => ω s) ⁻¹' {b}) = 1 / 2 := by
  let ρ : Measure Bool := (2⁻¹ : ENNReal) • Measure.count
  have hρ : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, _root_.smul_apply, Measure.count_univ, smul_eq_mul]
    simpa using ENNReal.inv_mul_cancel (two_ne_zero) (ENNReal.ofNat_ne_top)⟩
  refine ⟨Measure.infinitePi fun _ : ℕ => ρ, fun s => measurable_pi_apply s,
    iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ : ℕ => id) fun _ => measurable_id, fun s b => ?_⟩
  have h1 := Measure.infinitePi_map_eval (fun _ : ℕ => ρ) s
  rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply s) (measurableSet_singleton b), h1]
  simp [ρ]

/-- **Control (iii), with no latest landing round.** Every dose is `e`, lands whole in some round, and is gone one
round later, so on every path it adds `e` in all. For every threshold there are landing rounds with which the level
passes it. -/
theorem no_latest_landing (e x : ℝ) (he : 0 < e) :
    ∃ delay : ℕ → ℕ, (∀ s, HasSum (fun k => if k = delay s then e else 0) e) ∧
      ∃ t, x < fullLevel (fun _ => 0) (fun s k => if k = delay s then e else 0) t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (x / e)
  rw [div_lt_iff₀ he] at hn
  refine ⟨fun s => n - s, fun s => hasSum_ite_eq _ _, n, ?_⟩
  have h1 : ∑ k ∈ range (n + 1), (if k = n - (n - k) then e else 0) = ((n : ℝ) + 1) * e := by
    rw [sum_congr rfl fun k hk => ite_eq_left (by have := mem_range.1 hk; omega), sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  simp only [fullLevel]
  rw [h1]
  linarith

/-- **A gate that reads the level alone misses what has not landed.** The threshold is `1`, a unit dose lands in its
round or the next, and what has landed is gone a round later, so before each round nothing is left and a unit fits. The
first dose is late and the second on time: the level is `0` and then `2`. `gate_safe` counts the dose that has not
landed. -/
theorem level_gate_misses_late :
    fullLevel (fun _ => 0) (lateDose fun s => decide (s = 0)) 0 = 0 ∧
      fullLevel (fun _ => 0) (lateDose fun s => decide (s = 0)) 1 = 2 := by
  refine ⟨by rw [late_level_zero]; simp, ?_⟩
  rw [late_level_succ]
  norm_num

end Veil.FourConditions
