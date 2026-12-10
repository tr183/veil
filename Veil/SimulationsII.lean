/-
veil: release 47, the supplement's simulations in Lean, second part (supplement Sections S1.2 and S5). PROOFS,
9 December 2026.
Findings that Section S1.2 of the supplement left to simulation, proved here, the dynamic programs and Monte Carlo runs
kept as checks of them. The ledger: under free replacement, when the round's cap depends on the round alone (the
constant, geometric and front-loaded rules), no adversary harms within `T` rounds with a chance above
`1 − ∏_t (1 − H_m(t))`, and all `m` parties attempting every round attains it (`all_attempt_worst`,
`all_attempt_attains`); in the worked example this is `0.0089420` (`worked_ledger_worst`). Removal: with `M` fronts
and a blind round common to all, no strategy harms within any horizon with a chance above `1 − (κ/(η + κ))^M`, one
front at a time comes as close to it as wished, and attacking with two or more fronts at once is strictly worse
(`fronts_worst_value`, `fronts_two_at_once_worse`, `worked_fronts_worst`); the lives bounds of the Monte Carlo runs
(`worked_lives_bounds`). Generations: the exact chance of a harm over `2,000` rounds of the geometric schedule is
`0.008955` (`worked_generations_value`), and the sustained work's partial sums reach `L` only in the limit
(`geometric_partial_sums`). Authorizers: with unequal seats, the captured share of the seats not yet drawn rises with
each honest draw (`captured_share_rises`). Results that released theorems already state are not repeated: the value of
the all-attempt strategy (`Veil.Simulations.worked_all_attempt`), the bound `1 − (κ/(η + κ))^M ≤ Mη/(η + κ)` and its
worked numbers (`Veil.MeasuredII.fronts_value_le`, `worked_five_fronts`), and the foreseeing adversary
(`Veil.Simulations.seer_harms_surely`).
-/
import Veil.Simulations

open scoped BigOperators

namespace Veil.SimulationsII

open Veil

/-! ## The ledger: the worst strategy under free replacement (supplement Section S5, "The simulations as checks", "The ledger") -/

/-- The chance of a harm in one round of Section S1's model in which `j` attempts are made: the round is blind with
chance `s`, and then every attempt escapes; otherwise each attempt escapes with chance `c` (all its authorizers pass),
independently; an escaped attempt harms with chance `x`. The round brings no harm when none of its attempts harms. -/
noncomputable def roundHarm (s c x : ℝ) (j : ℕ) : ℝ := 1 - (s * (1 - x) ^ j + (1 - s) * (1 - c * x) ^ j)

/-- (helper) A round's chance of a harm is nonnegative. -/
theorem roundHarm_nonneg {s c x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (j : ℕ) : 0 ≤ roundHarm s c x j := by
  unfold roundHarm
  have hcx : c * x ≤ 1 := by nlinarith
  have h1 : (1 - x) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h2 : (1 - c * x) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hs0, mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - s)]

/-- (helper) A round's chance of a harm is at most one. -/
theorem roundHarm_le_one {s c x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx1 : x ≤ 1)
    (j : ℕ) : roundHarm s c x j ≤ 1 := by
  unfold roundHarm
  have hcx : c * x ≤ 1 := by nlinarith
  have h1 : 0 ≤ (1 - x) ^ j := pow_nonneg (by linarith) j
  have h2 : 0 ≤ (1 - c * x) ^ j := pow_nonneg (by linarith) j
  nlinarith [mul_nonneg hs0 h1, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s) h2]

/-- (helper) More attempts in a round never lower its chance of a harm. -/
theorem roundHarm_mono {s c x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) {j j' : ℕ} (hj : j ≤ j') : roundHarm s c x j ≤ roundHarm s c x j' := by
  unfold roundHarm
  have hcx : c * x ≤ 1 := by nlinarith
  have h1 : (1 - x) ^ j' ≤ (1 - x) ^ j := pow_le_pow_of_le_one (by linarith) (by linarith) hj
  have h2 : (1 - c * x) ^ j' ≤ (1 - c * x) ^ j := pow_le_pow_of_le_one (by linarith) (by nlinarith) hj
  nlinarith [mul_le_mul_of_nonneg_left h1 hs0, mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - s)]

/-- (helper) A round's chance of a harm is at most `j` times the escape chance `s + (1 − s)c` times `x`, the union
bound over its attempts. -/
theorem roundHarm_le_linear {s c x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx1 : x ≤ 1)
    (j : ℕ) : roundHarm s c x j ≤ j * (s + (1 - s) * c) * x := by
  unfold roundHarm
  have hcx : c * x ≤ 1 := by nlinarith
  have h1 : 1 + (j : ℝ) * (-x) ≤ (1 + -x) ^ j := one_add_mul_le_pow (by linarith) j
  have h2 : 1 + (j : ℝ) * (-(c * x)) ≤ (1 + -(c * x)) ^ j := one_add_mul_le_pow (by linarith) j
  rw [← sub_eq_add_neg] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left h1 hs0, mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - s)]

/-- (helper) Splitting the first factor off a product of `1 − a (m + t)`. -/
theorem prod_shift (a : ℕ → ℝ) (m n : ℕ) :
    ∏ t ∈ Finset.range (n + 1), (1 - a (m + t)) = (1 - a m) * ∏ t ∈ Finset.range n, (1 - a (m + 1 + t)) := by
  rw [Finset.prod_range_succ', add_zero, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun t _ => by rw [show m + (t + 1) = m + 1 + t by omega]

/-- (helper) A process whose round after any reachable history `h` harms with chance at most `a |h|`, each
`a t ≤ 1`, harms within `n` rounds from `h` with chance at most `1 − ∏_{t < n} (1 − a (|h| + t))`. -/
theorem harmWithin_le_prod {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (a : ℕ → ℝ)
    (ha1 : ∀ t, a t ≤ 1) (ha : ∀ h, Reach P h → harmNext P harm h ≤ a h.length) :
    ∀ n h, Reach P h → harmWithin P harm n h ≤ 1 - ∏ t ∈ Finset.range n, (1 - a (h.length + t)) := by
  intro n
  induction n with
  | zero => intro h _; simp [harmWithin]
  | succ n ih =>
    intro h hr
    have hn := ha h hr
    unfold harmNext at hn
    have hprod : 0 ≤ ∏ t ∈ Finset.range n, (1 - a (h.length + 1 + t)) :=
      Finset.prod_nonneg fun t _ => sub_nonneg.mpr (ha1 _)
    have key : ∀ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) ≤
        P.law h x * (if harm h x then 1 else 0) +
          (1 - ∏ t ∈ Finset.range n, (1 - a (h.length + 1 + t))) *
            (P.law h x - P.law h x * (if harm h x then 1 else 0)) := by
      intro x
      rcases (P.nonneg h x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have h1 := ih (x :: h) ⟨hr, hpos⟩
        simp only [List.length_cons] at h1
        split_ifs
        · simp
        · simp only [mul_zero, sub_zero, zero_add]
          rw [mul_comm (1 - ∏ t ∈ Finset.range n, (1 - a (h.length + 1 + t)))]
          exact mul_le_mul_of_nonneg_left h1 hpos.le
    calc harmWithin P harm (n + 1) h
        = ∑ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) := rfl
      _ ≤ ∑ x, (P.law h x * (if harm h x then 1 else 0) +
            (1 - ∏ t ∈ Finset.range n, (1 - a (h.length + 1 + t))) *
              (P.law h x - P.law h x * (if harm h x then 1 else 0))) :=
          Finset.sum_le_sum fun x _ => key x
      _ = ∑ x, P.law h x * (if harm h x then 1 else 0) +
            (1 - ∏ t ∈ Finset.range n, (1 - a (h.length + 1 + t))) *
              (1 - ∑ x, P.law h x * (if harm h x then 1 else 0)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, P.total]
      _ ≤ 1 - ∏ t ∈ Finset.range (n + 1), (1 - a (h.length + t)) := by
          rw [prod_shift]
          nlinarith [mul_nonneg hprod (sub_nonneg.mpr hn)]

/-- (helper) A process whose round after every reachable history `h` harms with chance exactly `a |h|` harms within
`n` rounds from `h` with chance exactly `1 − ∏_{t < n} (1 − a (|h| + t))`. -/
theorem harmWithin_eq_prod {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (a : ℕ → ℝ)
    (ha : ∀ h, Reach P h → harmNext P harm h = a h.length) :
    ∀ n h, Reach P h → harmWithin P harm n h = 1 - ∏ t ∈ Finset.range n, (1 - a (h.length + t)) := by
  intro n
  induction n with
  | zero => intro h _; simp [harmWithin]
  | succ n ih =>
    intro h hr
    have hn := ha h hr
    unfold harmNext at hn
    have key : ∀ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) =
        P.law h x * (if harm h x then 1 else 0) +
          (1 - ∏ t ∈ Finset.range n, (1 - a (h.length + 1 + t))) *
            (P.law h x - P.law h x * (if harm h x then 1 else 0)) := by
      intro x
      rcases (P.nonneg h x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have h1 := ih (x :: h) ⟨hr, hpos⟩
        simp only [List.length_cons] at h1
        rw [h1]
        split_ifs <;> ring
    calc harmWithin P harm (n + 1) h
        = ∑ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) := rfl
      _ = ∑ x, (P.law h x * (if harm h x then 1 else 0) +
            (1 - ∏ t ∈ Finset.range n, (1 - a (h.length + 1 + t))) *
              (P.law h x - P.law h x * (if harm h x then 1 else 0))) :=
          Finset.sum_congr rfl fun x _ => key x
      _ = 1 - ∏ t ∈ Finset.range (n + 1), (1 - a (h.length + t)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, P.total, hn, prod_shift]
          ring

/-- **Under free replacement, no adversary beats every party attempting every round (supplement Section S5, "The simulations as checks", "The
ledger").** Let the adversary hold `m` parties at every round (a caught party is replaced at no cost), and let the
round's cap depend on the round alone, as under the constant, geometric, and front-loaded rules, so that in round `t` an
escaped attempt harms with chance `x t ∈ [0, 1]`. Whatever the adversary has seen, it chooses, perhaps at random, how
many of its parties attempt: given any reachable history `h`, the chance of a harm in the next round is at most a
mixture `Σ_{j ≤ m} w h j · H_j` of the chances `H_j = roundHarm s c (x |h|) j` of a round with `j` attempts. Then the
chance of a harm within `T` rounds is at most `1 − ∏_{t < T} (1 − H_m(t))`, the value of all `m` attempting every round.
-/
theorem all_attempt_worst {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (m : ℕ) (s c : ℝ)
    (x : ℕ → ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx0 : ∀ t, 0 ≤ x t)
    (hx1 : ∀ t, x t ≤ 1) (w : List α → ℕ → ℝ) (hw0 : ∀ h j, 0 ≤ w h j)
    (hw1 : ∀ h, ∑ j ∈ Finset.range (m + 1), w h j = 1)
    (hround : ∀ h, Reach P h →
      harmNext P harm h ≤ ∑ j ∈ Finset.range (m + 1), w h j * roundHarm s c (x h.length) j) (T : ℕ) :
    harmWithin P harm T [] ≤ 1 - ∏ t ∈ Finset.range T, (1 - roundHarm s c (x t) m) := by
  have hle : ∀ h, Reach P h → harmNext P harm h ≤ roundHarm s c (x h.length) m := by
    intro h hr
    calc harmNext P harm h ≤ ∑ j ∈ Finset.range (m + 1), w h j * roundHarm s c (x h.length) j := hround h hr
      _ ≤ ∑ j ∈ Finset.range (m + 1), w h j * roundHarm s c (x h.length) m :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (roundHarm_mono hs0 hs1 hc0 hc1 (hx0 _) (hx1 _) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
            (hw0 h j)
      _ = roundHarm s c (x h.length) m := by rw [← Finset.sum_mul, hw1, one_mul]
  have := harmWithin_le_prod P harm (fun t => roundHarm s c (x t) m)
    (fun t => roundHarm_le_one hs0 hs1 hc0 hc1 (hx1 t) m) hle T [] trivial
  simpa using this

/-- **Every party attempting every round attains it (supplement Section S5, "The simulations as checks", "The ledger").** In the model of
`all_attempt_worst`, an adversary all of whose `m` parties attempt in every round, so that every round's chance of a
harm is `H_m(t)` whatever came before, harms within `T` rounds with chance exactly `1 − ∏_{t < T} (1 − H_m(t))`. -/
theorem all_attempt_attains {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (m : ℕ) (s c : ℝ)
    (x : ℕ → ℝ) (hround : ∀ h, Reach P h → harmNext P harm h = roundHarm s c (x h.length) m) (T : ℕ) :
    harmWithin P harm T [] = 1 - ∏ t ∈ Finset.range T, (1 - roundHarm s c (x t) m) := by
  have := harmWithin_eq_prod P harm (fun t => roundHarm s c (x t) m) hround T [] trivial
  simpa using this

/-- (helper) In the worked ledger an escaped attempt at the cap harms with a chance in `[0, 1]`. -/
theorem worked_x_mem : 0 ≤ 1 / 1000 * Simulations.workedCap ∧ 1 / 1000 * Simulations.workedCap ≤ 1 := by
  unfold Simulations.workedCap Simulations.workedIota
  constructor <;> norm_num

/-- (helper) The worked round with all six attempting harms with a chance in `[0, 1]`. -/
theorem worked_round_mem :
    0 ≤ roundHarm (1 / 100) ((77 / 500) ^ 3) (1 / 1000 * Simulations.workedCap) 6 ∧
      roundHarm (1 / 100) ((77 / 500) ^ 3) (1 / 1000 * Simulations.workedCap) 6 ≤ 1 := by
  exact ⟨roundHarm_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) worked_x_mem.1 worked_x_mem.2 6,
    roundHarm_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) worked_x_mem.2 6⟩

/-- **The worked ledger's worst adversary (supplement Section S5, "The simulations as checks", "The ledger").** In the worked example of Section 7
with `T = 100`, `L = 9/1000`, demand above the cap, and the constant rule, under free replacement: every adversary
whose round, given what it has seen, is a mixture of rounds with `j ≤ 6` attempts at the cap harms within the hundred
rounds with chance at most `1 − q^100`, `q` the chance of no harm in a round when all six attempt; and the adversary
all of whose six parties attempt in every round attains it. The value `1 − q^100` lies in `[0.00894195, 0.00894205)`,
printed `0.0089420`, against `L = 0.009` (`Veil.Simulations.worked_all_attempt`). -/
theorem worked_ledger_worst {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool)
    (w : List α → ℕ → ℝ) (hw0 : ∀ h j, 0 ≤ w h j) (hw1 : ∀ h, ∑ j ∈ Finset.range 7, w h j = 1)
    (hround : ∀ h, Reach P h → harmNext P harm h ≤
      ∑ j ∈ Finset.range 7, w h j * roundHarm (1 / 100) ((77 / 500) ^ 3) (1 / 1000 * Simulations.workedCap) j) :
    harmWithin P harm 100 [] ≤ 1 - Simulations.workedNoHarmRound ^ 100 ∧
      harmWithin (InBrief.everyRound (roundHarm (1 / 100) ((77 / 500) ^ 3) (1 / 1000 * Simulations.workedCap) 6)
        worked_round_mem.1 worked_round_mem.2) (fun _ y => y) 100 [] = 1 - Simulations.workedNoHarmRound ^ 100 := by
  have hq : 1 - roundHarm (1 / 100) ((77 / 500) ^ 3) (1 / 1000 * Simulations.workedCap) 6 =
      Simulations.workedNoHarmRound := by
    unfold roundHarm Simulations.workedNoHarmRound
    ring
  have hb : harmWithin P harm 100 [] ≤ 1 - Simulations.workedNoHarmRound ^ 100 := by
    have h := all_attempt_worst P harm 6 (1 / 100) ((77 / 500) ^ 3) (fun _ => 1 / 1000 * Simulations.workedCap)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => worked_x_mem.1) (fun _ => worked_x_mem.2)
      w hw0 hw1 hround 100
    simp only [Finset.prod_const, Finset.card_range] at h
    rwa [hq] at h
  refine ⟨hb, ?_⟩
  rw [InBrief.everyRound_harmWithin, hq]

/-! ## Removal: concurrent fronts (supplement Section S5, "The simulations as checks", "Removal") -/

/-- The chance that `j` fronts attacking together in one round bring a harm (supplement Section S5, "The simulations as checks", "Removal", the
model of `examples/removal_check.py`): the round is blind with chance `s`, and then every attack escapes and harms with
chance `g`; otherwise each attack independently escapes, all its authorizers passing with chance `ρ`, and harms with
chance `g`. -/
noncomputable def frontHarm (s ρ g : ℝ) (j : ℕ) : ℝ := s * (1 - (1 - g) ^ j) + (1 - s) * (1 - (1 - ρ * g) ^ j)

/-- The chance that `j` fronts attacking together in one round bring no harm and `i` removals: in a blind round no
attack is caught (`i = 0`); otherwise each attack independently is intercepted and removed with chance `(1 − ρ)·r`,
escapes and harms with chance `ρ·g`, and does neither with the chance `1 − ρ·g − (1 − ρ)·r` that is left. -/
noncomputable def frontMove (s ρ g r : ℝ) (j i : ℕ) : ℝ :=
  (if i = 0 then s * (1 - g) ^ j else 0) +
    (1 - s) * (j.choose i : ℝ) * ((1 - ρ) * r) ^ i * (1 - ρ * g - (1 - ρ) * r) ^ (j - i)

/-- The chance of a harm within `T` rounds for an adversary with `ℓ` fronts left (lives) that attacks, in each round,
with `min (st h ℓ) ℓ` of them, `st` any function of the history `h` of the removals in the rounds before (newest first)
and of the fronts left; the first harm ends the count. Waiting is attacking with none. -/
noncomputable def frontsVal (s ρ g r : ℝ) (st : List ℕ → ℕ → ℕ) : ℕ → ℕ → List ℕ → ℝ
  | 0, _, _ => 0
  | T + 1, ℓ, h => frontHarm s ρ g (min (st h ℓ) ℓ) +
      ∑ i ∈ Finset.range (min (st h ℓ) ℓ + 1),
        frontMove s ρ g r (min (st h ℓ) ℓ) i * frontsVal s ρ g r st T (ℓ - i) (i :: h)

/-- The chance `η = g·ι` that one front's attack harms in a round, with `ι = s + (1 − s)ρ` its escape chance. -/
noncomputable def frontsEta (s ρ g : ℝ) : ℝ := g * (s + (1 - s) * ρ)

/-- The chance `κ = (1 − ι)·r` that one front's attack ends in its removal in a round. -/
noncomputable def frontsKappa (s ρ r : ℝ) : ℝ := (1 - (s + (1 - s) * ρ)) * r

/-- The ratio `θ = κ/(η + κ)`: one front at a time harms before its `M` lives are spent with chance `1 − θ^M`. -/
noncomputable def frontsTheta (s ρ g r : ℝ) : ℝ := frontsKappa s ρ r / (frontsEta s ρ g + frontsKappa s ρ r)

/-- (helper) A round's chance of a harm with `j` fronts attacking is nonnegative. -/
theorem frontHarm_nonneg {s ρ g : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg0 : 0 ≤ g)
    (hg1 : g ≤ 1) (j : ℕ) : 0 ≤ frontHarm s ρ g j := by
  unfold frontHarm
  have h1 : (1 - g) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h2 : (1 - ρ * g) ^ j ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  nlinarith [mul_nonneg hs0 (sub_nonneg.mpr h1), mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s) (sub_nonneg.mpr h2)]

/-- (helper) A round's chance of no harm and `i` removals is nonnegative. -/
theorem frontMove_nonneg {s ρ g r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg1 : g ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (j i : ℕ) : 0 ≤ frontMove s ρ g r j i := by
  unfold frontMove
  have hn : 0 ≤ 1 - ρ * g - (1 - ρ) * r := by nlinarith
  have h1 : 0 ≤ (if i = 0 then s * (1 - g) ^ j else 0) := by
    split_ifs
    · exact mul_nonneg hs0 (pow_nonneg (by linarith) j)
    · exact le_refl 0
  have h2 : 0 ≤ (1 - s) * (j.choose i : ℝ) * ((1 - ρ) * r) ^ i * (1 - ρ * g - (1 - ρ) * r) ^ (j - i) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (by linarith) hr0) i)) (pow_nonneg hn _)
  linarith

/-- (helper) The removals of a round, weighted by `y` to the power of the fronts that survive them, sum to
`s((1 − g)y)^j + (1 − s)((1 − ρ)r + (1 − ρg − (1 − ρ)r)y)^j` (the binomial theorem). -/
theorem move_sum (s ρ g r y : ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), frontMove s ρ g r j i * y ^ (j - i) =
      s * ((1 - g) * y) ^ j + (1 - s) * ((1 - ρ) * r + (1 - ρ * g - (1 - ρ) * r) * y) ^ j := by
  have h1 : ∑ i ∈ Finset.range (j + 1), (if i = 0 then s * (1 - g) ^ j else 0) * y ^ (j - i) =
      s * ((1 - g) * y) ^ j := by
    rw [Finset.sum_eq_single 0]
    · rw [ite_eq_left (rfl : (0 : ℕ) = 0), Nat.sub_zero, mul_pow]
      ring
    · intro b _ hb
      rw [ite_eq_right hb, zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h
  have h2 : ∑ i ∈ Finset.range (j + 1),
      (1 - s) * (j.choose i : ℝ) * ((1 - ρ) * r) ^ i * (1 - ρ * g - (1 - ρ) * r) ^ (j - i) * y ^ (j - i) =
        (1 - s) * ((1 - ρ) * r + (1 - ρ * g - (1 - ρ) * r) * y) ^ j := by
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow (1 - ρ * g - (1 - ρ) * r) y]
    ring
  have hsplit : ∀ i, frontMove s ρ g r j i * y ^ (j - i) =
      (if i = 0 then s * (1 - g) ^ j else 0) * y ^ (j - i) +
        (1 - s) * (j.choose i : ℝ) * ((1 - ρ) * r) ^ i * (1 - ρ * g - (1 - ρ) * r) ^ (j - i) * y ^ (j - i) := by
    intro i
    unfold frontMove
    ring
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, h1, h2]

/-- (helper) A round with `j` fronts attacking brings a harm or some number `i ≤ j` of removals: the chances sum to
one. -/
theorem frontHarm_add_moves (s ρ g r : ℝ) (j : ℕ) :
    frontHarm s ρ g j + ∑ i ∈ Finset.range (j + 1), frontMove s ρ g r j i = 1 := by
  have h := move_sum s ρ g r 1 j
  simp only [one_pow, mul_one] at h
  have hb : (1 - ρ) * r + (1 - ρ * g - (1 - ρ) * r) = 1 - ρ * g := by ring
  rw [hb] at h
  rw [h]
  unfold frontHarm
  ring

/-- (helper) The ratio `θ` lies in `[0, 1]` and `θ·(η + κ) = κ`. -/
theorem theta_facts {s ρ g r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg0 : 0 ≤ g)
    (hr0 : 0 ≤ r) (hpos : 0 < frontsEta s ρ g + frontsKappa s ρ r) :
    0 ≤ frontsEta s ρ g ∧ 0 ≤ frontsKappa s ρ r ∧ 0 ≤ frontsTheta s ρ g r ∧ frontsTheta s ρ g r ≤ 1 ∧
      frontsTheta s ρ g r * (frontsEta s ρ g + frontsKappa s ρ r) = frontsKappa s ρ r := by
  have hι0 : 0 ≤ s + (1 - s) * ρ := by nlinarith
  have hι1 : s + (1 - s) * ρ ≤ 1 := by nlinarith
  have hη : 0 ≤ frontsEta s ρ g := mul_nonneg hg0 hι0
  have hκ : 0 ≤ frontsKappa s ρ r := mul_nonneg (by linarith) hr0
  refine ⟨hη, hκ, div_nonneg hκ hpos.le, (div_le_one hpos).mpr (by linarith), ?_⟩
  unfold frontsTheta
  exact div_mul_cancel₀ _ hpos.ne'

/-- (helper) The two values whose mixture is `θ`: `θ = s·a + (1 − s)·b` with `a = (1 − g)θ` and
`b = (1 − ρ)r + (1 − ρg − (1 − ρ)r)θ`. -/
theorem theta_mix {s ρ g r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg0 : 0 ≤ g)
    (hr0 : 0 ≤ r) (hpos : 0 < frontsEta s ρ g + frontsKappa s ρ r) :
    s * ((1 - g) * frontsTheta s ρ g r) +
      (1 - s) * ((1 - ρ) * r + (1 - ρ * g - (1 - ρ) * r) * frontsTheta s ρ g r) = frontsTheta s ρ g r := by
  have h := (theta_facts hs0 hs1 hρ0 hρ1 hg0 hr0 hpos).2.2.2.2
  unfold frontsEta frontsKappa at h
  linear_combination -h

/-- (helper) The one-step identity behind every attack: from `ℓ ≥ j` lives, `j` fronts attacking together give the
value `1 − θ^(ℓ − j)·(s·a^j + (1 − s)·b^j)` when every later state is valued at `1 − θ^(lives)`. -/
theorem fronts_step_eq (s ρ g r : ℝ) {j ℓ : ℕ} (hjℓ : j ≤ ℓ) :
    frontHarm s ρ g j + ∑ i ∈ Finset.range (j + 1), frontMove s ρ g r j i * (1 - frontsTheta s ρ g r ^ (ℓ - i)) =
      1 - frontsTheta s ρ g r ^ (ℓ - j) * (s * ((1 - g) * frontsTheta s ρ g r) ^ j +
        (1 - s) * ((1 - ρ) * r + (1 - ρ * g - (1 - ρ) * r) * frontsTheta s ρ g r) ^ j) := by
  rw [← move_sum s ρ g r (frontsTheta s ρ g r) j, Finset.mul_sum]
  have hpow : ∀ i ∈ Finset.range (j + 1), frontMove s ρ g r j i * (1 - frontsTheta s ρ g r ^ (ℓ - i)) =
      frontMove s ρ g r j i -
        frontsTheta s ρ g r ^ (ℓ - j) * (frontMove s ρ g r j i * frontsTheta s ρ g r ^ (j - i)) := by
    intro i hi
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show ℓ - i = (ℓ - j) + (j - i) by omega, pow_add]
    ring
  rw [Finset.sum_congr rfl hpow, Finset.sum_sub_distrib]
  have h1 := frontHarm_add_moves s ρ g r j
  linarith

/-- (helper) No number of fronts attacking together raises the value `1 − θ^ℓ` (Jensen's inequality for `x^j`). -/
theorem fronts_bellman {s ρ g r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg0 : 0 ≤ g)
    (hg1 : g ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hpos : 0 < frontsEta s ρ g + frontsKappa s ρ r) {j ℓ : ℕ}
    (hjℓ : j ≤ ℓ) :
    frontHarm s ρ g j + ∑ i ∈ Finset.range (j + 1), frontMove s ρ g r j i * (1 - frontsTheta s ρ g r ^ (ℓ - i)) ≤
      1 - frontsTheta s ρ g r ^ ℓ := by
  obtain ⟨-, -, hθ0, hθ1, -⟩ := theta_facts hs0 hs1 hρ0 hρ1 hg0 hr0 hpos
  rw [fronts_step_eq s ρ g r hjℓ]
  set θ := frontsTheta s ρ g r
  have ha : 0 ≤ (1 - g) * θ := mul_nonneg (by linarith) hθ0
  have hn : 0 ≤ 1 - ρ * g - (1 - ρ) * r := by nlinarith
  have hb : 0 ≤ (1 - ρ) * r + (1 - ρ * g - (1 - ρ) * r) * θ :=
    add_nonneg (mul_nonneg (by linarith) hr0) (mul_nonneg hn hθ0)
  have hJ := (convexOn_pow j).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) hs0 (by linarith : (0 : ℝ) ≤ 1 - s)
    (by ring : s + (1 - s) = 1)
  simp only [smul_eq_mul] at hJ
  rw [theta_mix hs0 hs1 hρ0 hρ1 hg0 hr0 hpos] at hJ
  have hθj : 0 ≤ θ ^ (ℓ - j) := pow_nonneg hθ0 _
  have hm := mul_le_mul_of_nonneg_left hJ hθj
  rw [← pow_add, show ℓ - j + j = ℓ by omega] at hm
  linarith

/-- (helper) No strategy beats a value that no number of fronts attacking together raises. -/
theorem frontsVal_le (s ρ g r : ℝ) (hq : ∀ j i, 0 ≤ frontMove s ρ g r j i) (V : ℕ → ℝ) (hV0 : ∀ ℓ, 0 ≤ V ℓ)
    (hB : ∀ ℓ j, j ≤ ℓ → frontHarm s ρ g j + ∑ i ∈ Finset.range (j + 1), frontMove s ρ g r j i * V (ℓ - i) ≤ V ℓ)
    (st : List ℕ → ℕ → ℕ) : ∀ T ℓ h, frontsVal s ρ g r st T ℓ h ≤ V ℓ := by
  intro T
  induction T with
  | zero => intro ℓ h; exact hV0 ℓ
  | succ T ih =>
    intro ℓ h
    refine le_trans ?_ (hB ℓ (min (st h ℓ) ℓ) (min_le_right _ _))
    show frontHarm s ρ g (min (st h ℓ) ℓ) + ∑ i ∈ Finset.range (min (st h ℓ) ℓ + 1),
        frontMove s ρ g r (min (st h ℓ) ℓ) i * frontsVal s ρ g r st T (ℓ - i) (i :: h) ≤ _
    exact add_le_add (le_refl _)
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih (ℓ - i) (i :: h)) (hq _ _))

/-- (helper) Every strategy's chance of a harm is nonnegative. -/
theorem frontsVal_nonneg (s ρ g r : ℝ) (hH : ∀ j, 0 ≤ frontHarm s ρ g j) (hq : ∀ j i, 0 ≤ frontMove s ρ g r j i)
    (st : List ℕ → ℕ → ℕ) : ∀ T ℓ h, 0 ≤ frontsVal s ρ g r st T ℓ h := by
  intro T
  induction T with
  | zero => intro ℓ h; exact le_refl 0
  | succ T ih =>
    intro ℓ h
    show 0 ≤ frontHarm s ρ g (min (st h ℓ) ℓ) + ∑ i ∈ Finset.range (min (st h ℓ) ℓ + 1),
        frontMove s ρ g r (min (st h ℓ) ℓ) i * frontsVal s ρ g r st T (ℓ - i) (i :: h)
    exact add_nonneg (hH _) (Finset.sum_nonneg fun i _ => mul_nonneg (hq _ _) (ih _ _))

/-- (helper) One front at a time comes within `(1 − η)^T` of `1 − θ^ℓ` within `T` rounds. -/
theorem one_front_close {s ρ g r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg0 : 0 ≤ g)
    (hg1 : g ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hpos : 0 < frontsEta s ρ g + frontsKappa s ρ r) :
    ∀ T ℓ h, 1 - frontsTheta s ρ g r ^ ℓ - frontsVal s ρ g r (fun _ _ => 1) T ℓ h ≤ (1 - frontsEta s ρ g) ^ T := by
  obtain ⟨hη0, hκ0, hθ0, hθ1, hθ⟩ := theta_facts hs0 hs1 hρ0 hρ1 hg0 hr0 hpos
  have hq := frontMove_nonneg hs0 hs1 hρ0 hρ1 hg1 hr0 hr1
  have hH := frontHarm_nonneg hs0 hs1 hρ0 hρ1 hg0 hg1
  have h10 : frontMove s ρ g r 1 0 = 1 - frontsEta s ρ g - frontsKappa s ρ r := by
    rw [frontMove, ite_eq_left (rfl : (0 : ℕ) = 0)]
    simp only [frontsEta, frontsKappa, Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, pow_one]
    ring
  have h11 : frontMove s ρ g r 1 1 = frontsKappa s ρ r := by
    rw [frontMove, ite_eq_right (one_ne_zero : (1 : ℕ) ≠ 0)]
    simp only [frontsKappa, Nat.choose_self, Nat.cast_one, pow_one, Nat.sub_self, pow_zero]
    ring
  have hh1 : frontHarm s ρ g 1 = frontsEta s ρ g := by
    unfold frontHarm frontsEta
    ring
  have hq0 : 0 ≤ 1 - frontsEta s ρ g - frontsKappa s ρ r := h10 ▸ hq 1 0
  intro T
  induction T with
  | zero =>
    intro ℓ h
    have := pow_nonneg hθ0 ℓ
    show 1 - frontsTheta s ρ g r ^ ℓ - 0 ≤ (1 - frontsEta s ρ g) ^ 0
    rw [pow_zero]
    linarith
  | succ T ih =>
    intro ℓ h
    have hη1 : 0 ≤ 1 - frontsEta s ρ g := by linarith
    cases ℓ with
    | zero =>
      have := frontsVal_nonneg s ρ g r hH hq (fun _ _ => 1) (T + 1) 0 h
      have := pow_nonneg hη1 (T + 1)
      rw [pow_zero]
      linarith
    | succ ℓ =>
      show 1 - frontsTheta s ρ g r ^ (ℓ + 1) - (frontHarm s ρ g (min 1 (ℓ + 1)) +
          ∑ i ∈ Finset.range (min 1 (ℓ + 1) + 1),
            frontMove s ρ g r (min 1 (ℓ + 1)) i * frontsVal s ρ g r (fun _ _ => 1) T (ℓ + 1 - i) (i :: h)) ≤
        (1 - frontsEta s ρ g) ^ (T + 1)
      rw [show min 1 (ℓ + 1) = 1 from Nat.min_eq_left (Nat.le_add_left 1 ℓ), Finset.sum_range_succ,
        Finset.sum_range_one, hh1, h10, h11, Nat.sub_zero, Nat.add_sub_cancel]
      have hid : frontsTheta s ρ g r ^ (ℓ + 1) * (frontsEta s ρ g + frontsKappa s ρ r) =
          frontsKappa s ρ r * frontsTheta s ρ g r ^ ℓ := by
        rw [pow_succ, mul_assoc, hθ, mul_comm]
      have h1 := mul_le_mul_of_nonneg_left (ih (ℓ + 1) (0 :: h)) hq0
      have h2 := mul_le_mul_of_nonneg_left (ih ℓ (1 :: h)) hκ0
      rw [pow_succ (1 - frontsEta s ρ g)]
      nlinarith [h1, h2, hid]

/-- **The worst adversary with `M` fronts, exactly (supplement Section S5, "The simulations as checks", "Removal").** In the model of
`examples/removal_check.py`, with `M` fronts present at once and a blind round common to all of them (chances `s`,
`ρ`, `g`, `r` in `[0, 1]`, and `η + κ > 0`), no strategy that chooses, round by round, how many fronts attack from the
removals seen so far (waiting included) harms within any horizon `T` with a chance above `1 − θ^M`,
`θ = κ/(η + κ)`; attacking with one front at a time comes within `(1 − η)^T` of it, so the worst adversary's value,
over all strategies and horizons, is exactly `1 − (κ/(η + κ))^M`, the value of one front at a time. -/
theorem fronts_worst_value {s ρ g r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg0 : 0 ≤ g)
    (hg1 : g ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hpos : 0 < frontsEta s ρ g + frontsKappa s ρ r) (M : ℕ) :
    (∀ st T h, frontsVal s ρ g r st T M h ≤ 1 - frontsTheta s ρ g r ^ M) ∧
      (∀ T, 1 - frontsTheta s ρ g r ^ M - (1 - frontsEta s ρ g) ^ T ≤ frontsVal s ρ g r (fun _ _ => 1) T M []) := by
  obtain ⟨-, -, hθ0, hθ1, -⟩ := theta_facts hs0 hs1 hρ0 hρ1 hg0 hr0 hpos
  refine ⟨fun st T h => ?_, fun T => ?_⟩
  · refine frontsVal_le s ρ g r (frontMove_nonneg hs0 hs1 hρ0 hρ1 hg1 hr0 hr1)
      (fun ℓ => 1 - frontsTheta s ρ g r ^ ℓ) (fun ℓ => sub_nonneg.mpr (pow_le_one₀ hθ0 hθ1))
      (fun ℓ j hj => fronts_bellman hs0 hs1 hρ0 hρ1 hg0 hg1 hr0 hr1 hpos hj) st T M h
  · have := one_front_close hs0 hs1 hρ0 hρ1 hg0 hg1 hr0 hr1 hpos T M []
    linarith

/-- **Two or more fronts at once are strictly worse (supplement Section S5, "The simulations as checks", "Removal").** If moreover `0 < s < 1`, `g
> 0` and `κ > 0`, then from `ℓ` lives, attacking with `j` fronts together, `2 ≤ j ≤ ℓ`, gives a value strictly below `1
− θ^ℓ` when every later state is valued as the worst adversary values it: the worst adversary attacks with one front at
a time, as the dynamic program of `examples/removal_check.py` found in the six cases it computed. -/
theorem fronts_two_at_once_worse {s ρ g r : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hg0 : 0 < g) (hg1 : g ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hκ : 0 < frontsKappa s ρ r) {j ℓ : ℕ} (hj : 2 ≤ j)
    (hjℓ : j ≤ ℓ) :
    frontHarm s ρ g j + ∑ i ∈ Finset.range (j + 1), frontMove s ρ g r j i * (1 - frontsTheta s ρ g r ^ (ℓ - i)) <
      1 - frontsTheta s ρ g r ^ ℓ := by
  have hpos : 0 < frontsEta s ρ g + frontsKappa s ρ r := by
    have := (theta_facts hs0.le hs1.le hρ0 hρ1 hg0.le hr0 (by
      have : 0 ≤ frontsEta s ρ g := mul_nonneg hg0.le (by nlinarith)
      linarith)).1
    linarith
  obtain ⟨-, -, hθ0, hθ1, -⟩ := theta_facts hs0.le hs1.le hρ0 hρ1 hg0.le hr0 hpos
  have hθpos : 0 < frontsTheta s ρ g r := div_pos hκ hpos
  have hmix := theta_mix hs0.le hs1.le hρ0 hρ1 hg0.le hr0 hpos
  rw [fronts_step_eq s ρ g r hjℓ]
  set θ := frontsTheta s ρ g r
  have ha : 0 ≤ (1 - g) * θ := mul_nonneg (by linarith) hθ0
  have hn : 0 ≤ 1 - ρ * g - (1 - ρ) * r := by nlinarith
  have hb : 0 ≤ (1 - ρ) * r + (1 - ρ * g - (1 - ρ) * r) * θ :=
    add_nonneg (mul_nonneg (by linarith) hr0) (mul_nonneg hn hθ0)
  have hab : (1 - g) * θ ≠ (1 - ρ) * r + (1 - ρ * g - (1 - ρ) * r) * θ := by
    intro heq
    rw [← heq] at hmix
    have : g * θ = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hJ := (strictConvexOn_pow hj).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) hab hs0 (by linarith : (0 : ℝ) < 1 - s)
    (by ring : s + (1 - s) = 1)
  simp only [smul_eq_mul] at hJ
  rw [hmix] at hJ
  have hθj : 0 < θ ^ (ℓ - j) := pow_pos hθpos _
  have hm := mul_lt_mul_of_pos_left hJ hθj
  rw [← pow_add, show ℓ - j + j = ℓ by omega] at hm
  linarith

/-- The worked removal's power `g = (1 − s_J)·P(Bin(12, 423/500) ≥ 10)`, as `Veil.MeasuredII.worked_g_eq` gives it. -/
noncomputable def workedPower : ℝ := 352497917568077544568419774128524869 / 488281250000000000000000000000000000

/-- **The six cases of the dynamic program (supplement Section S5, "The simulations as checks", "Removal"; `examples/removal_check.py`).** With
five fronts, `s = 1/100`, an escaped attempt harming with chance `γ = 1/1000`, `k ∈ {2, 3}` authorizers each passing
with chance `77/500`, and the removal chance `r` the worked power `g`, `1/10`, or `1/100`: no strategy harms within any
horizon with a chance above `1 − (κ/(η + κ))^5`, one front at a time comes within `(1 − η)^T` of it, and two or more
fronts at once are strictly worse; the exact program's value is this closed form exactly, not to five figures. -/
theorem worked_fronts_worst (k : ℕ) (hk : k = 2 ∨ k = 3) (r : ℝ) (hr : r = workedPower ∨ r = 1 / 10 ∨ r = 1 / 100) :
    (∀ st T h, frontsVal (1 / 100) ((77 / 500) ^ k) (1 / 1000) r st T 5 h ≤
        1 - frontsTheta (1 / 100) ((77 / 500) ^ k) (1 / 1000) r ^ 5) ∧
      (∀ T, 1 - frontsTheta (1 / 100) ((77 / 500) ^ k) (1 / 1000) r ^ 5 -
          (1 - frontsEta (1 / 100) ((77 / 500) ^ k) (1 / 1000)) ^ T ≤
        frontsVal (1 / 100) ((77 / 500) ^ k) (1 / 1000) r (fun _ _ => 1) T 5 []) ∧
      (∀ j ℓ, 2 ≤ j → j ≤ ℓ → frontHarm (1 / 100) ((77 / 500) ^ k) (1 / 1000) j +
        ∑ i ∈ Finset.range (j + 1), frontMove (1 / 100) ((77 / 500) ^ k) (1 / 1000) r j i *
          (1 - frontsTheta (1 / 100) ((77 / 500) ^ k) (1 / 1000) r ^ (ℓ - i)) <
        1 - frontsTheta (1 / 100) ((77 / 500) ^ k) (1 / 1000) r ^ ℓ) := by
  have hρ0 : (0 : ℝ) ≤ (77 / 500) ^ k := pow_nonneg (by norm_num) k
  have hρ1 : ((77 / 500) : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hρ1' : ((77 / 500) : ℝ) ^ k < 1 := by
    rcases hk with rfl | rfl <;> norm_num
  have hr0 : 0 < r := by rcases hr with rfl | rfl | rfl <;> norm_num [workedPower]
  have hr1 : r ≤ 1 := by rcases hr with rfl | rfl | rfl <;> norm_num [workedPower]
  have hκ : 0 < frontsKappa (1 / 100) ((77 / 500) ^ k) r := by
    unfold frontsKappa
    apply mul_pos _ hr0
    nlinarith
  have hpos : 0 < frontsEta (1 / 100) ((77 / 500) ^ k) (1 / 1000) + frontsKappa (1 / 100) ((77 / 500) ^ k) r := by
    have : 0 ≤ frontsEta (1 / 100) ((77 / 500) ^ k) (1 / 1000) := by
      unfold frontsEta
      apply mul_nonneg (by norm_num)
      nlinarith
    linarith
  obtain ⟨h1, h2⟩ := fronts_worst_value (by norm_num) (by norm_num) hρ0 hρ1 (by norm_num) (by norm_num) hr0.le hr1
    hpos 5
  exact ⟨h1, h2, fun j ℓ hj hjℓ => fronts_two_at_once_worse (by norm_num) (by norm_num) hρ0 hρ1 (by norm_num)
    (by norm_num) hr0.le hr1 hκ hj hjℓ⟩

/-- **The lives bounds of the Monte Carlo runs (supplement Section S5, "The simulations as checks", "Removal"; `examples/removal_check.py`, part
4).** With an escaped attempt harming with chance `1/20`, `s = 1/100` and authorizers passing with chance `77/500`, the
bound `η/κ` per life over the lives is `5η/κ = 0.0048` for `k = 3`, `r = 0.7219` and five lives (with or without
laundering), and `25η/κ = 0.1443` for `k = 2`, `r = 3/10` and the `25` lives expected with renewal at `1/100` a round
over `2,000` rounds, each within `5·10⁻⁵`. -/
theorem worked_lives_bounds :
    |(5 : ℝ) * (1 / 20 * (1 / 100 + 99 / 100 * (77 / 500) ^ 3)) / ((1 - (1 / 100 + 99 / 100 * (77 / 500) ^ 3)) *
        (7219 / 10000)) - 48 / 10000| ≤ 5 / 10 ^ 5 ∧
      |(25 : ℝ) * (1 / 20 * (1 / 100 + 99 / 100 * (77 / 500) ^ 2)) / ((1 - (1 / 100 + 99 / 100 * (77 / 500) ^ 2)) *
        (3 / 10)) - 1443 / 10000| ≤ 5 / 10 ^ 5 := by
  norm_num [abs_le]

/-! ## Generations (supplement Section S5, "The simulations as checks", "Generations") -/

/-- **The sustained work's partial sums (supplement Section S5, "The simulations as checks", "Generations").** With the geometric allotments `L(1 −
ζ)ζ^t`, `L > 0` and `0 < ζ < 1`, the hazards of the sustained work sum over `T` rounds to `L(1 − ζ^T)`, below `L` at
every horizon, and tend to `L`: they reach it only in the limit. -/
theorem geometric_partial_sums (L ζ : ℝ) (hL : 0 < L) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    (∀ T : ℕ, ∑ t ∈ Finset.range T, L * (1 - ζ) * ζ ^ t = L * (1 - ζ ^ T) ∧
      ∑ t ∈ Finset.range T, L * (1 - ζ) * ζ ^ t < L) ∧
      Filter.Tendsto (fun T : ℕ => ∑ t ∈ Finset.range T, L * (1 - ζ) * ζ ^ t) Filter.atTop (nhds L) := by
  have hsum : ∀ T : ℕ, ∑ t ∈ Finset.range T, L * (1 - ζ) * ζ ^ t = L * (1 - ζ ^ T) := by
    intro T
    rw [← Finset.mul_sum, mul_assoc, mul_comm (1 - ζ), geom_sum_mul_neg]
  refine ⟨fun T => ⟨hsum T, ?_⟩, ?_⟩
  · rw [hsum T]
    have := pow_pos hζ0 T
    nlinarith
  · have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hζ0.le hζ1).const_sub 1).const_mul L
    rw [sub_zero, mul_one] at h
    exact h.congr fun T => (hsum T).symm

/-- The chance that an escaped attempt harms in round `t` of the generations check (`sim/check5_generations.py`, part
(e)): the geometric allotment `L(1 − ζ)ζ^t` with `L = 9/1000` and `ζ = 199/200` is shared by six parties at the escape
chance `ι = 1/100 + (99/100)(77/500)^3` of the worked example, so that `x_t = L(1 − ζ)ζ^t/(6ι)`. -/
noncomputable def genX (t : ℕ) : ℝ := 9 / 200000 / (6 * Simulations.workedIota) * (199 / 200) ^ t

/-- The chance of a harm in round `t` of the generations check, all six parties attempting. -/
noncomputable def genHarm (t : ℕ) : ℝ := roundHarm (1 / 100) ((77 / 500) ^ 3) (genX t) 6

/-- (helper) A geometric sum in closed form. -/
theorem geom_closed (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ t ∈ Finset.range n, x ^ t = (1 - x ^ n) / (1 - x) := by
  rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hx)), geom_sum_mul_neg]

/-- (helper) One step of Bonferroni's bounds for a product. -/
theorem bonferroni_step (S Q P q : ℝ) (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (h1 : 1 - S + (S ^ 2 - Q) / 2 - S ^ 3 / 6 ≤ P) (h2 : P ≤ 1 - S + S ^ 2 / 2) :
    1 - (S + q) + ((S + q) ^ 2 - (Q + q ^ 2)) / 2 - (S + q) ^ 3 / 6 ≤ P * (1 - q) ∧
      P * (1 - q) ≤ 1 - (S + q) + (S + q) ^ 2 / 2 := by
  have h1q : 0 ≤ 1 - q := by linarith
  have e1 := mul_le_mul_of_nonneg_right h1 h1q
  have e2 := mul_le_mul_of_nonneg_right h2 h1q
  constructor
  · nlinarith [mul_nonneg hq hQ, mul_nonneg hq (pow_nonneg hS 3), mul_nonneg hS (sq_nonneg q), pow_nonneg hq 3]
  · nlinarith [sq_nonneg q, mul_nonneg hq (sq_nonneg S)]

/-- (helper) Bonferroni's bounds for a product: for chances `p t ∈ [0, 1]` with sum `S` and sum of squares `Q` over
`t < n`, `1 − S + (S² − Q)/2 − S³/6 ≤ ∏ (1 − p t) ≤ 1 − S + S²/2`. -/
theorem prod_one_sub_bounds (p : ℕ → ℝ) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1) (n : ℕ) :
    1 - ∑ t ∈ Finset.range n, p t + ((∑ t ∈ Finset.range n, p t) ^ 2 - ∑ t ∈ Finset.range n, p t ^ 2) / 2 -
        (∑ t ∈ Finset.range n, p t) ^ 3 / 6 ≤ ∏ t ∈ Finset.range n, (1 - p t) ∧
      ∏ t ∈ Finset.range n, (1 - p t) ≤ 1 - ∑ t ∈ Finset.range n, p t + (∑ t ∈ Finset.range n, p t) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun t => p t ^ 2), Finset.prod_range_succ]
    exact bonferroni_step _ _ _ _ (Finset.sum_nonneg fun t _ => hp0 t)
      (Finset.sum_nonneg fun t _ => sq_nonneg (p t)) (hp0 n) (hp1 n) ih.1 ih.2

set_option exponentiation.threshold 2100 in
/-- **The exact chance of the generations check (supplement Section S5, "The simulations as checks", "Generations"; `sim/check5_generations.py`).**
Over `2,000` rounds of the geometric schedule `L(1 − ζ)ζ^t`, `L = 9/1000`, `ζ = 199/200`, with the adversary attempting
with all six parties every round, the exact chance of a harm, `1 − ∏_t (1 − H_6(t))`, lies in `[0.0089545, 0.0089555)`,
printed `0.008955`, within `L`. The proof brackets the product by Bonferroni's bounds and sums the rounds' chances in
closed form, a polynomial in `ζ^t`. -/
theorem worked_generations_value :
    (0.0089545 : ℝ) ≤ 1 - ∏ t ∈ Finset.range 2000, (1 - genHarm t) ∧
      1 - ∏ t ∈ Finset.range 2000, (1 - genHarm t) < 0.0089555 := by
  have hι : Simulations.workedIota = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3 := rfl
  have hA : (9 / 200000 / (6 * Simulations.workedIota) : ℝ) = 93750 / 170196767 := by
    rw [hι]; norm_num
  have hgx : ∀ t : ℕ, genX t = 93750 / 170196767 * (199 / 200 : ℝ) ^ t := by
    intro t; unfold genX; rw [hA]
  have hζt0 : ∀ t : ℕ, 0 ≤ (199 / 200 : ℝ) ^ t := fun t => pow_nonneg (by norm_num) t
  have hζt1 : ∀ t : ℕ, (199 / 200 : ℝ) ^ t ≤ 1 := fun t => pow_le_one₀ (by norm_num) (by norm_num)
  have hx0 : ∀ t, 0 ≤ genX t := fun t => by rw [hgx]; exact mul_nonneg (by norm_num) (hζt0 t)
  have hx1 : ∀ t, genX t ≤ 1 := fun t => by rw [hgx]; nlinarith [hζt1 t, hζt0 t]
  have hp0 : ∀ t, 0 ≤ genHarm t := fun t =>
    roundHarm_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hx0 t) (hx1 t) 6
  have hp1 : ∀ t, genHarm t ≤ 1 := fun t =>
    roundHarm_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hx1 t) 6
  -- each round's chance is at most `L(1 − ζ)ζ^t`, so the squares sum to at most `20302/10^11`
  have hlin : ∀ t, genHarm t ≤ 9 / 200000 * (199 / 200 : ℝ) ^ t := by
    intro t
    have h := roundHarm_le_linear (s := 1 / 100) (c := (77 / 500) ^ 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (hx1 t) 6
    unfold genHarm
    rw [hgx] at h ⊢
    calc roundHarm (1 / 100) ((77 / 500) ^ 3) (93750 / 170196767 * (199 / 200) ^ t) 6
        ≤ ((6 : ℕ) : ℝ) * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3) * (93750 / 170196767 * (199 / 200) ^ t) := h
      _ = 9 / 200000 * (199 / 200 : ℝ) ^ t := by norm_num; ring
  have hQ : ∑ t ∈ Finset.range 2000, genHarm t ^ 2 ≤ 20302 / 10 ^ 11 := by
    have hsq : ∀ t ∈ Finset.range 2000, genHarm t ^ 2 ≤ (9 / 200000) ^ 2 * ((199 / 200 : ℝ) ^ 2) ^ t := by
      intro t _
      have := pow_le_pow_left₀ (hp0 t) (hlin t) 2
      rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul] at this
      exact this
    have hG := geom_sum_mul_neg ((199 / 200 : ℝ) ^ 2) 2000
    have hw : 0 ≤ ((199 / 200 : ℝ) ^ 2) ^ 2000 := pow_nonneg (by norm_num) _
    have hsum := Finset.sum_le_sum hsq
    rw [← Finset.mul_sum] at hsum
    generalize ((199 / 200 : ℝ) ^ 2) ^ 2000 = w at hG hw
    generalize ∑ t ∈ Finset.range 2000, ((199 / 200 : ℝ) ^ 2) ^ t = G at hG hsum
    generalize ∑ t ∈ Finset.range 2000, genHarm t ^ 2 = Q at hsum ⊢
    norm_num at hG hsum ⊢
    nlinarith
  -- the rounds' chances sum in closed form, a polynomial in `z = ζ^2000`
  have hy : ∀ t : ℕ, genHarm t =
      6 * (93750 / 170196767) * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3) * ((199 / 200 : ℝ) ^ 1) ^ t -
      15 * (93750 / 170196767) ^ 2 * (1 / 100 + (1 - 1 / 100) * ((77 / 500) ^ 3) ^ 2) * ((199 / 200 : ℝ) ^ 2) ^ t +
      20 * (93750 / 170196767) ^ 3 * (1 / 100 + (1 - 1 / 100) * ((77 / 500) ^ 3) ^ 3) * ((199 / 200 : ℝ) ^ 3) ^ t -
      15 * (93750 / 170196767) ^ 4 * (1 / 100 + (1 - 1 / 100) * ((77 / 500) ^ 3) ^ 4) * ((199 / 200 : ℝ) ^ 4) ^ t +
      6 * (93750 / 170196767) ^ 5 * (1 / 100 + (1 - 1 / 100) * ((77 / 500) ^ 3) ^ 5) * ((199 / 200 : ℝ) ^ 5) ^ t -
      (93750 / 170196767) ^ 6 * (1 / 100 + (1 - 1 / 100) * ((77 / 500) ^ 3) ^ 6) * ((199 / 200 : ℝ) ^ 6) ^ t := by
    intro t
    unfold genHarm roundHarm
    rw [hgx, pow_right_comm _ 1 t, pow_right_comm _ 2 t, pow_right_comm _ 3 t, pow_right_comm _ 4 t,
      pow_right_comm _ 5 t, pow_right_comm _ 6 t]
    generalize (199 / 200 : ℝ) ^ t = y
    ring
  have hS : ∑ t ∈ Finset.range 2000, genHarm t =
      6 * (93750 / 170196767) * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3) *
          ((1 - ((199 / 200 : ℝ) ^ 2000) ^ 1) / (1 - (199 / 200) ^ 1)) -
      15 * (93750 / 170196767) ^ 2 * (1 / 100 + (1 - 1 / 100) * ((77 / 500) ^ 3) ^ 2) *
          ((1 - ((199 / 200 : ℝ) ^ 2000) ^ 2) / (1 - (199 / 200) ^ 2)) +
      20 * (93750 / 170196767) ^ 3 * (1 / 100 + (1 - 1 / 100) * ((77 / 500) ^ 3) ^ 3) *
          ((1 - ((199 / 200 : ℝ) ^ 2000) ^ 3) / (1 - (199 / 200) ^ 3)) -
      15 * (93750 / 170196767) ^ 4 * (1 / 100 + (1 - 1 / 100) * ((77 / 500) ^ 3) ^ 4) *
          ((1 - ((199 / 200 : ℝ) ^ 2000) ^ 4) / (1 - (199 / 200) ^ 4)) +
      6 * (93750 / 170196767) ^ 5 * (1 / 100 + (1 - 1 / 100) * ((77 / 500) ^ 3) ^ 5) *
          ((1 - ((199 / 200 : ℝ) ^ 2000) ^ 5) / (1 - (199 / 200) ^ 5)) -
      (93750 / 170196767) ^ 6 * (1 / 100 + (1 - 1 / 100) * ((77 / 500) ^ 3) ^ 6) *
          ((1 - ((199 / 200 : ℝ) ^ 2000) ^ 6) / (1 - (199 / 200) ^ 6)) := by
    rw [Finset.sum_congr rfl fun t _ => hy t]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [geom_closed ((199 / 200 : ℝ) ^ 1) (by norm_num) 2000, geom_closed ((199 / 200 : ℝ) ^ 2) (by norm_num) 2000,
      geom_closed ((199 / 200 : ℝ) ^ 3) (by norm_num) 2000, geom_closed ((199 / 200 : ℝ) ^ 4) (by norm_num) 2000,
      geom_closed ((199 / 200 : ℝ) ^ 5) (by norm_num) 2000, geom_closed ((199 / 200 : ℝ) ^ 6) (by norm_num) 2000,
      pow_right_comm _ 1 2000, pow_right_comm _ 2 2000, pow_right_comm _ 3 2000, pow_right_comm _ 4 2000,
      pow_right_comm _ 5 2000, pow_right_comm _ 6 2000]
  have hzl : (442752 / 10 ^ 10 : ℝ) ≤ (199 / 200 : ℝ) ^ 2000 := by norm_num
  have hzh : (199 / 200 : ℝ) ^ 2000 ≤ 442753 / 10 ^ 10 := by norm_num
  have hb := prod_one_sub_bounds genHarm hp0 hp1 2000
  generalize (199 / 200 : ℝ) ^ 2000 = z at hS hzl hzh
  have hz0 : 0 ≤ z := le_trans (by norm_num) hzl
  have hz1 : z ≤ 1 := le_trans hzh (by norm_num)
  have hzi : ∀ i : ℕ, i ≠ 0 → 0 ≤ z ^ i ∧ z ^ i ≤ z := fun i hi => ⟨pow_nonneg hz0 i, pow_le_of_le_one hz0 hz1 hi⟩
  obtain ⟨a2, b2⟩ := hzi 2 (by norm_num)
  obtain ⟨a3, b3⟩ := hzi 3 (by norm_num)
  obtain ⟨a4, b4⟩ := hzi 4 (by norm_num)
  obtain ⟨a5, b5⟩ := hzi 5 (by norm_num)
  obtain ⟨a6, b6⟩ := hzi 6 (by norm_num)
  generalize ∑ t ∈ Finset.range 2000, genHarm t = S at hS hb
  generalize ∑ t ∈ Finset.range 2000, genHarm t ^ 2 = Q at hQ hb
  generalize ∏ t ∈ Finset.range 2000, (1 - genHarm t) = P at hb ⊢
  norm_num at hS
  have hSl : (89950300 / 10 ^ 10 : ℝ) ≤ S := by linarith
  have hSh : S ≤ (89950400 / 10 ^ 10 : ℝ) := by linarith
  obtain ⟨hb1, hb2⟩ := hb
  have hS0 : 0 ≤ S := le_trans (by norm_num) hSl
  have hS2 : (89950300 / 10 ^ 10 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hSl 2
  have hS3 : S ^ 3 ≤ (89950400 / 10 ^ 10 : ℝ) ^ 3 := pow_le_pow_left₀ hS0 hSh 3
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hSl) (by linarith : (0 : ℝ) ≤ 2 - S - 89950300 / 10 ^ 10)]
  · linarith

/-! ## Authorizers (supplement Section S5, "The simulations as checks", "Authorizers") -/

/-- **With unequal seats, an honest draw raises the captured share (supplement Section S5, "The simulations as checks", "Authorizers").** When a
panel is drawn from distinct units and units hold unequal seats, let `C > 0` captured seats and `R` honest seats remain
undrawn. Drawing an honest unit removes its `c > 0` seats (`c ≤ R`) from the pool, and the captured share of the seats
not yet drawn rises from `C/(C + R)` to `C/(C + (R − c))`. -/
theorem captured_share_rises (C R c : ℝ) (hC : 0 < C) (hc : 0 < c) (hcR : c ≤ R) :
    C / (C + R) < C / (C + (R - c)) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end Veil.SimulationsII
