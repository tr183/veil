/-
veil: release 47, the supplement's simulations in Lean, second part (supplement Sections S1.2 and S5). STATEMENTS,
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
  sorry

/-- (helper) A round's chance of a harm is at most one. -/
theorem roundHarm_le_one {s c x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx1 : x ≤ 1)
    (j : ℕ) : roundHarm s c x j ≤ 1 := by
  sorry

/-- (helper) More attempts in a round never lower its chance of a harm. -/
theorem roundHarm_mono {s c x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) {j j' : ℕ} (hj : j ≤ j') : roundHarm s c x j ≤ roundHarm s c x j' := by
  sorry

/-- (helper) A round's chance of a harm is at most `j` times the escape chance `s + (1 − s)c` times `x`, the union
bound over its attempts. -/
theorem roundHarm_le_linear {s c x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx1 : x ≤ 1)
    (j : ℕ) : roundHarm s c x j ≤ j * (s + (1 - s) * c) * x := by
  sorry

/-- (helper) Splitting the first factor off a product of `1 − a (m + t)`. -/
theorem prod_shift (a : ℕ → ℝ) (m n : ℕ) :
    ∏ t ∈ Finset.range (n + 1), (1 - a (m + t)) = (1 - a m) * ∏ t ∈ Finset.range n, (1 - a (m + 1 + t)) := by
  sorry

/-- (helper) A process whose round after any reachable history `h` harms with chance at most `a |h|`, each
`a t ≤ 1`, harms within `n` rounds from `h` with chance at most `1 − ∏_{t < n} (1 − a (|h| + t))`. -/
theorem harmWithin_le_prod {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (a : ℕ → ℝ)
    (ha1 : ∀ t, a t ≤ 1) (ha : ∀ h, Reach P h → harmNext P harm h ≤ a h.length) :
    ∀ n h, Reach P h → harmWithin P harm n h ≤ 1 - ∏ t ∈ Finset.range n, (1 - a (h.length + t)) := by
  sorry

/-- (helper) A process whose round after every reachable history `h` harms with chance exactly `a |h|` harms within
`n` rounds from `h` with chance exactly `1 − ∏_{t < n} (1 − a (|h| + t))`. -/
theorem harmWithin_eq_prod {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (a : ℕ → ℝ)
    (ha : ∀ h, Reach P h → harmNext P harm h = a h.length) :
    ∀ n h, Reach P h → harmWithin P harm n h = 1 - ∏ t ∈ Finset.range n, (1 - a (h.length + t)) := by
  sorry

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
  sorry

/-- **Every party attempting every round attains it (supplement Section S5, "The simulations as checks", "The ledger").** In the model of
`all_attempt_worst`, an adversary all of whose `m` parties attempt in every round, so that every round's chance of a
harm is `H_m(t)` whatever came before, harms within `T` rounds with chance exactly `1 − ∏_{t < T} (1 − H_m(t))`. -/
theorem all_attempt_attains {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (m : ℕ) (s c : ℝ)
    (x : ℕ → ℝ) (hround : ∀ h, Reach P h → harmNext P harm h = roundHarm s c (x h.length) m) (T : ℕ) :
    harmWithin P harm T [] = 1 - ∏ t ∈ Finset.range T, (1 - roundHarm s c (x t) m) := by
  sorry

/-- (helper) In the worked ledger an escaped attempt at the cap harms with a chance in `[0, 1]`. -/
theorem worked_x_mem : 0 ≤ 1 / 1000 * Simulations.workedCap ∧ 1 / 1000 * Simulations.workedCap ≤ 1 := by
  sorry

/-- (helper) The worked round with all six attempting harms with a chance in `[0, 1]`. -/
theorem worked_round_mem :
    0 ≤ roundHarm (1 / 100) ((77 / 500) ^ 3) (1 / 1000 * Simulations.workedCap) 6 ∧
      roundHarm (1 / 100) ((77 / 500) ^ 3) (1 / 1000 * Simulations.workedCap) 6 ≤ 1 := by
  sorry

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
  sorry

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
  sorry

/-- (helper) A round's chance of no harm and `i` removals is nonnegative. -/
theorem frontMove_nonneg {s ρ g r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg1 : g ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (j i : ℕ) : 0 ≤ frontMove s ρ g r j i := by
  sorry

/-- (helper) The removals of a round, weighted by `y` to the power of the fronts that survive them, sum to
`s((1 − g)y)^j + (1 − s)((1 − ρ)r + (1 − ρg − (1 − ρ)r)y)^j` (the binomial theorem). -/
theorem move_sum (s ρ g r y : ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), frontMove s ρ g r j i * y ^ (j - i) =
      s * ((1 - g) * y) ^ j + (1 - s) * ((1 - ρ) * r + (1 - ρ * g - (1 - ρ) * r) * y) ^ j := by
  sorry

/-- (helper) A round with `j` fronts attacking brings a harm or some number `i ≤ j` of removals: the chances sum to
one. -/
theorem frontHarm_add_moves (s ρ g r : ℝ) (j : ℕ) :
    frontHarm s ρ g j + ∑ i ∈ Finset.range (j + 1), frontMove s ρ g r j i = 1 := by
  sorry

/-- (helper) The ratio `θ` lies in `[0, 1]` and `θ·(η + κ) = κ`. -/
theorem theta_facts {s ρ g r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg0 : 0 ≤ g)
    (hr0 : 0 ≤ r) (hpos : 0 < frontsEta s ρ g + frontsKappa s ρ r) :
    0 ≤ frontsEta s ρ g ∧ 0 ≤ frontsKappa s ρ r ∧ 0 ≤ frontsTheta s ρ g r ∧ frontsTheta s ρ g r ≤ 1 ∧
      frontsTheta s ρ g r * (frontsEta s ρ g + frontsKappa s ρ r) = frontsKappa s ρ r := by
  sorry

/-- (helper) The two values whose mixture is `θ`: `θ = s·a + (1 − s)·b` with `a = (1 − g)θ` and
`b = (1 − ρ)r + (1 − ρg − (1 − ρ)r)θ`. -/
theorem theta_mix {s ρ g r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg0 : 0 ≤ g)
    (hr0 : 0 ≤ r) (hpos : 0 < frontsEta s ρ g + frontsKappa s ρ r) :
    s * ((1 - g) * frontsTheta s ρ g r) +
      (1 - s) * ((1 - ρ) * r + (1 - ρ * g - (1 - ρ) * r) * frontsTheta s ρ g r) = frontsTheta s ρ g r := by
  sorry

/-- (helper) The one-step identity behind every attack: from `ℓ ≥ j` lives, `j` fronts attacking together give the
value `1 − θ^(ℓ − j)·(s·a^j + (1 − s)·b^j)` when every later state is valued at `1 − θ^(lives)`. -/
theorem fronts_step_eq (s ρ g r : ℝ) {j ℓ : ℕ} (hjℓ : j ≤ ℓ) :
    frontHarm s ρ g j + ∑ i ∈ Finset.range (j + 1), frontMove s ρ g r j i * (1 - frontsTheta s ρ g r ^ (ℓ - i)) =
      1 - frontsTheta s ρ g r ^ (ℓ - j) * (s * ((1 - g) * frontsTheta s ρ g r) ^ j +
        (1 - s) * ((1 - ρ) * r + (1 - ρ * g - (1 - ρ) * r) * frontsTheta s ρ g r) ^ j) := by
  sorry

/-- (helper) No number of fronts attacking together raises the value `1 − θ^ℓ` (Jensen's inequality for `x^j`). -/
theorem fronts_bellman {s ρ g r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg0 : 0 ≤ g)
    (hg1 : g ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hpos : 0 < frontsEta s ρ g + frontsKappa s ρ r) {j ℓ : ℕ}
    (hjℓ : j ≤ ℓ) :
    frontHarm s ρ g j + ∑ i ∈ Finset.range (j + 1), frontMove s ρ g r j i * (1 - frontsTheta s ρ g r ^ (ℓ - i)) ≤
      1 - frontsTheta s ρ g r ^ ℓ := by
  sorry

/-- (helper) No strategy beats a value that no number of fronts attacking together raises. -/
theorem frontsVal_le (s ρ g r : ℝ) (hq : ∀ j i, 0 ≤ frontMove s ρ g r j i) (V : ℕ → ℝ) (hV0 : ∀ ℓ, 0 ≤ V ℓ)
    (hB : ∀ ℓ j, j ≤ ℓ → frontHarm s ρ g j + ∑ i ∈ Finset.range (j + 1), frontMove s ρ g r j i * V (ℓ - i) ≤ V ℓ)
    (st : List ℕ → ℕ → ℕ) : ∀ T ℓ h, frontsVal s ρ g r st T ℓ h ≤ V ℓ := by
  sorry

/-- (helper) Every strategy's chance of a harm is nonnegative. -/
theorem frontsVal_nonneg (s ρ g r : ℝ) (hH : ∀ j, 0 ≤ frontHarm s ρ g j) (hq : ∀ j i, 0 ≤ frontMove s ρ g r j i)
    (st : List ℕ → ℕ → ℕ) : ∀ T ℓ h, 0 ≤ frontsVal s ρ g r st T ℓ h := by
  sorry

/-- (helper) One front at a time comes within `(1 − η)^T` of `1 − θ^ℓ` within `T` rounds. -/
theorem one_front_close {s ρ g r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg0 : 0 ≤ g)
    (hg1 : g ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hpos : 0 < frontsEta s ρ g + frontsKappa s ρ r) :
    ∀ T ℓ h, 1 - frontsTheta s ρ g r ^ ℓ - frontsVal s ρ g r (fun _ _ => 1) T ℓ h ≤ (1 - frontsEta s ρ g) ^ T := by
  sorry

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
  sorry

/-- **Two or more fronts at once are strictly worse (supplement Section S5, "The simulations as checks", "Removal").** If moreover `0 < s < 1`, `g
> 0` and `κ > 0`, then from `ℓ` lives, attacking with `j` fronts together, `2 ≤ j ≤ ℓ`, gives a value strictly below `1
− θ^ℓ` when every later state is valued as the worst adversary values it: the worst adversary attacks with one front at
a time, as the dynamic program of `examples/removal_check.py` found in the six cases it computed. -/
theorem fronts_two_at_once_worse {s ρ g r : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hg0 : 0 < g) (hg1 : g ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hκ : 0 < frontsKappa s ρ r) {j ℓ : ℕ} (hj : 2 ≤ j)
    (hjℓ : j ≤ ℓ) :
    frontHarm s ρ g j + ∑ i ∈ Finset.range (j + 1), frontMove s ρ g r j i * (1 - frontsTheta s ρ g r ^ (ℓ - i)) <
      1 - frontsTheta s ρ g r ^ ℓ := by
  sorry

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
  sorry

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
  sorry

/-! ## Generations (supplement Section S5, "The simulations as checks", "Generations") -/

/-- **The sustained work's partial sums (supplement Section S5, "The simulations as checks", "Generations").** With the geometric allotments `L(1 −
ζ)ζ^t`, `L > 0` and `0 < ζ < 1`, the hazards of the sustained work sum over `T` rounds to `L(1 − ζ^T)`, below `L` at
every horizon, and tend to `L`: they reach it only in the limit. -/
theorem geometric_partial_sums (L ζ : ℝ) (hL : 0 < L) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    (∀ T : ℕ, ∑ t ∈ Finset.range T, L * (1 - ζ) * ζ ^ t = L * (1 - ζ ^ T) ∧
      ∑ t ∈ Finset.range T, L * (1 - ζ) * ζ ^ t < L) ∧
      Filter.Tendsto (fun T : ℕ => ∑ t ∈ Finset.range T, L * (1 - ζ) * ζ ^ t) Filter.atTop (nhds L) := by
  sorry

/-- The chance that an escaped attempt harms in round `t` of the generations check (`sim/check5_generations.py`, part
(e)): the geometric allotment `L(1 − ζ)ζ^t` with `L = 9/1000` and `ζ = 199/200` is shared by six parties at the escape
chance `ι = 1/100 + (99/100)(77/500)^3` of the worked example, so that `x_t = L(1 − ζ)ζ^t/(6ι)`. -/
noncomputable def genX (t : ℕ) : ℝ := 9 / 200000 / (6 * Simulations.workedIota) * (199 / 200) ^ t

/-- The chance of a harm in round `t` of the generations check, all six parties attempting. -/
noncomputable def genHarm (t : ℕ) : ℝ := roundHarm (1 / 100) ((77 / 500) ^ 3) (genX t) 6

/-- (helper) A geometric sum in closed form. -/
theorem geom_closed (x : ℝ) (hx : x ≠ 1) (n : ℕ) : ∑ t ∈ Finset.range n, x ^ t = (1 - x ^ n) / (1 - x) := by
  sorry

/-- (helper) One step of Bonferroni's bounds for a product. -/
theorem bonferroni_step (S Q P q : ℝ) (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (h1 : 1 - S + (S ^ 2 - Q) / 2 - S ^ 3 / 6 ≤ P) (h2 : P ≤ 1 - S + S ^ 2 / 2) :
    1 - (S + q) + ((S + q) ^ 2 - (Q + q ^ 2)) / 2 - (S + q) ^ 3 / 6 ≤ P * (1 - q) ∧
      P * (1 - q) ≤ 1 - (S + q) + (S + q) ^ 2 / 2 := by
  sorry

/-- (helper) Bonferroni's bounds for a product: for chances `p t ∈ [0, 1]` with sum `S` and sum of squares `Q` over
`t < n`, `1 − S + (S² − Q)/2 − S³/6 ≤ ∏ (1 − p t) ≤ 1 − S + S²/2`. -/
theorem prod_one_sub_bounds (p : ℕ → ℝ) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1) (n : ℕ) :
    1 - ∑ t ∈ Finset.range n, p t + ((∑ t ∈ Finset.range n, p t) ^ 2 - ∑ t ∈ Finset.range n, p t ^ 2) / 2 -
        (∑ t ∈ Finset.range n, p t) ^ 3 / 6 ≤ ∏ t ∈ Finset.range n, (1 - p t) ∧
      ∏ t ∈ Finset.range n, (1 - p t) ≤ 1 - ∑ t ∈ Finset.range n, p t + (∑ t ∈ Finset.range n, p t) ^ 2 / 2 := by
  sorry

set_option exponentiation.threshold 2100 in
/-- **The exact chance of the generations check (supplement Section S5, "The simulations as checks", "Generations"; `sim/check5_generations.py`).**
Over `2,000` rounds of the geometric schedule `L(1 − ζ)ζ^t`, `L = 9/1000`, `ζ = 199/200`, with the adversary attempting
with all six parties every round, the exact chance of a harm, `1 − ∏_t (1 − H_6(t))`, lies in `[0.0089545, 0.0089555)`,
printed `0.008955`, within `L`. The proof brackets the product by Bonferroni's bounds and sums the rounds' chances in
closed form, a polynomial in `ζ^t`. -/
theorem worked_generations_value :
    (0.0089545 : ℝ) ≤ 1 - ∏ t ∈ Finset.range 2000, (1 - genHarm t) ∧
      1 - ∏ t ∈ Finset.range 2000, (1 - genHarm t) < 0.0089555 := by
  sorry

/-! ## Authorizers (supplement Section S5, "The simulations as checks", "Authorizers") -/

/-- **With unequal seats, an honest draw raises the captured share (supplement Section S5, "The simulations as checks", "Authorizers").** When a
panel is drawn from distinct units and units hold unequal seats, let `C > 0` captured seats and `R` honest seats remain
undrawn. Drawing an honest unit removes its `c > 0` seats (`c ≤ R`) from the pool, and the captured share of the seats
not yet drawn rises from `C/(C + R)` to `C/(C + (R − c))`. -/
theorem captured_share_rises (C R c : ℝ) (hC : 0 < C) (hc : 0 < c) (hcR : c ≤ R) :
    C / (C + R) < C / (C + (R - c)) := by
  sorry

end Veil.SimulationsII
