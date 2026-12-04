/-
veil: generations, levels of capability and the one allowance (Section 8). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Levels.lean` repeats every definition and statement word for word.
Section 8 bounds the hazard of a round below by a floor per unit of work and asks how one allowance, never refilled,
pays for every generation. The parts of Proposition 8.1 already in `Veil.Generations` (`work_floor_le`,
`no_work_floor_forever`, `geometric_work_sustained`, `sum_le_neg_log`) are not repeated; this module states the
derivation of the floor, the independence step of 8.1(d) and the floor's being intrinsic; Proposition 8.2 (sharing one
allowance); Proposition 8.5 (seats held by the new level); Proposition 8.6 (a level's slice of the allowance); and the
section's other claims that are mathematics: one allowance for the whole horizon, work forced toward zero by a constant
floor, the floor with lineages and lineages added at a constant rate, logarithmic sums, the seats a new level's flaw
needs, best-of-`n` and quantilizing samplers, the conditions for spreading the fall, fresh lives under removal, and the
worked numbers. Proposition 8.3 is in `Veil.Evidence`; 8.4 and 8.7 are in `Veil.Levers`.
`topSum` is that of `Veil.TopSum`. Chances are real numbers; independent rounds, draws and seats are finite product laws
with explicit weights, as in `Veil.Ledger` and `Veil.Guarantee`. The blind read changed one statement:
`worked_lineage_floor` checks the paper's corrected digits (`36.3`, `84.1`, `129.7`) and says "at most".
-/
import Veil.TopSum

open scoped BigOperators

namespace Veil.Levels

open Veil

/-! ## The floor per unit of work, and Proposition 8.1 -/

/-- **The floor per unit of work (Section 8).** A round's certified hazard `h` is at least its certified deliberate term
`γ·ῑ·Top_m(e)`, with potency `γ ≥ 0`, certified escape chance `ῑ` (here `iota`) at least `s ≥ 0`, and exposures `e ≥ 0`
over the `n` parties, `m ≤ n`. Then `h ≥ φ·W`, where `W = Σ_p e_p` is the round's work and `φ = γ·s·m/n` the floor per
unit of work. -/
theorem floor_per_work {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (γ s iota h : ℝ) (e : ι → ℝ) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hsι : s ≤ iota) (he : ∀ p, 0 ≤ e p)
    (hh : γ * iota * topSum m e ≤ h) :
    γ * s * ((m : ℝ) / Fintype.card ι) * ∑ p, e p ≤ h := by
  sorry

/-- The chance of a record `ω` of `T` rounds (`ω t = true`: harm in round `t`) when the rounds are independent and
round `t` harms with chance `x t`. -/
noncomputable def roundsLaw {T : ℕ} (x : ℕ → ℝ) (ω : Fin T → Bool) : ℝ :=
  ∏ t, if ω t then x t else 1 - x t

/-- **Proposition 8.1(d), the chance of no harm.** If the rounds are independent and round `t` harms with chance `x t`,
the records of `T` rounds with no harm carry, together, the chance `∏_{t<T} (1 − x t)`; and the weights of all records
sum to one. -/
theorem no_harm_prod (T : ℕ) (x : ℕ → ℝ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin T → Bool => ∀ t, ω t = false), roundsLaw x ω =
        ∏ t ∈ Finset.range T, (1 - x t) ∧
      ∑ ω : Fin T → Bool, roundsLaw x ω = 1 := by
  sorry

/-- **The floor is intrinsic (Proposition 8.1(a) with (d)).** Let an adversary attempt in every round and harm in round
`t` with chance `x t ∈ [0, 1]`, independently across rounds, at least the floor `φ t ≥ 0` times the round's work
`w t ≥ W` (as when it holds `m` parties and meets potency at least `γ` and blind rounds at the lower bound). If no harm
occurs in `T` rounds with chance at least `1 − ε`, `ε < 1`, then `W·Σ_{t<T} φ t ≤ −log(1 − ε)`. -/
theorem intrinsic_floor (T : ℕ) (x φ w : ℕ → ℝ) (W ε : ℝ) (hx0 : ∀ t, 0 ≤ x t) (hx1 : ∀ t, x t ≤ 1)
    (hφ : ∀ t, 0 ≤ φ t) (hxφ : ∀ t < T, φ t * w t ≤ x t) (hW : ∀ t < T, W ≤ w t) (hε : ε < 1)
    (hsurv : 1 - ε ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin T → Bool => ∀ t, ω t = false), roundsLaw x ω) :
    W * ∑ t ∈ Finset.range T, φ t ≤ -Real.log (1 - ε) := by
  sorry

/-- **An allowance for each generation bounds nothing.** If every round may spend an allowance of its own, `ℓ ∈ (0, 1]`,
and does, the rounds independent, a member of a late generation, who bears every earlier round's chance of harm, meets a
harm before round `T` with chance `1 − P(no harm in T rounds)`, and for every `B < 1` some `T` makes that chance exceed
`B`. -/
theorem own_allowance_unbounded (ℓ B : ℝ) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hB : B < 1) :
    ∃ T : ℕ, B < 1 - ∑ ω ∈ Finset.univ.filter (fun ω : Fin T → Bool => ∀ t, ω t = false),
      roundsLaw (fun _ => ℓ) ω := by
  sorry

/-! ## Proposition 8.2 (sharing one allowance) -/

/-- The allowance left before round `t` under the generation rule of Proposition 8.2: `L 0 = L₀` and
`L (t + 1) = L t − a t`, where round `t` takes `a t = L t·κ̂ t t/Σ_{s ≥ t} κ̂ t s`. Here `κ t s` is the certified hazard
per unit of work projected at round `t` for round `s ≥ t`, so the projections may be revised from round to round in
any way; a path of the regime fixes one such `κ`. -/
noncomputable def remaining (L₀ : ℝ) (κ : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => L₀
  | t + 1 => remaining L₀ κ t - remaining L₀ κ t * (κ t t / ∑' j, κ t (t + j))

/-- The allotment of round `t` under the generation rule: `a t = L t·κ̂ t t/Σ_{s ≥ t} κ̂ t s`. -/
noncomputable def allot (L₀ : ℝ) (κ : ℕ → ℕ → ℝ) (t : ℕ) : ℝ :=
  remaining L₀ κ t * (κ t t / ∑' j, κ t (t + j))

/-- **Proposition 8.2(a), the rule never overspends.** Let `L₀ ≥ 0`, and let every projection `κ t s` for `s ≥ t` be
positive, with a finite sum over `s ≥ t`. Whatever the projections and however they are revised, every allotment is
nonnegative, the allowance left is never negative (the rule never borrows), and the allotments of the first `T` rounds
sum to `L₀ − L T ≤ L₀`. -/
theorem share_rule_spends (L₀ : ℝ) (κ : ℕ → ℕ → ℝ) (hL₀ : 0 ≤ L₀) (hκ : ∀ t j, 0 < κ t (t + j))
    (hsum : ∀ t, Summable (fun j => κ t (t + j))) :
    (∀ t, 0 ≤ allot L₀ κ t) ∧ (∀ t, 0 ≤ remaining L₀ κ t) ∧
      ∀ T, ∑ t ∈ Finset.range T, allot L₀ κ t = L₀ - remaining L₀ κ T ∧
        ∑ t ∈ Finset.range T, allot L₀ κ t ≤ L₀ := by
  sorry

/-- **Proposition 8.2(b), equal work when the projections hold.** If the projections are never revised, `κ t s = k s`
for `s ≥ t`, with every `k s > 0` and `Σ_s k s` finite, then the work `a t/k t` that round `t`'s allotment buys at its
projected hazard is `L₀/Σ_s k s` in every round. -/
theorem share_rule_equal (L₀ : ℝ) (κ : ℕ → ℕ → ℝ) (k : ℕ → ℝ) (hk : ∀ s, 0 < k s) (hks : Summable k)
    (hκ : ∀ t j, κ t (t + j) = k (t + j)) (t : ℕ) :
    allot L₀ κ t / k t = L₀ / ∑' s, k s := by
  sorry

/-- **Proposition 8.2(b), no rule gives every round more (by Proposition 8.1(a)).** Let round `t`'s certified hazard per
unit of work be `k t > 0`. Every policy whose rounds' certified hazards `h t ≥ k t·w t` are paid from `L₀` (every
partial sum at most `L₀`) and whose work `w t` is at least `W` in every round has `W ≤ L₀/Σ_t k t`, the work the rule
gives every round. -/
theorem share_rule_best (L₀ W : ℝ) (k w h : ℕ → ℝ) (hk : ∀ s, 0 < k s) (hh : ∀ t, k t * w t ≤ h t)
    (hL : ∀ T, ∑ t ∈ Finset.range T, h t ≤ L₀) (hW : ∀ t, W ≤ w t) :
    W ≤ L₀ / ∑' s, k s := by
  sorry

/-! ## What the floor asks over an unbounded horizon -/

/-- **A constant floor forces later work toward zero.** If every round's certified hazard is at least `φ > 0` times its
work `w t ≥ 0`, and the hazards of every horizon are paid from one allowance `L`, the work tends to `0`. -/
theorem constant_floor_work_tendsto_zero (φ L : ℝ) (w h : ℕ → ℝ) (hφ : 0 < φ) (hw : ∀ t, 0 ≤ w t)
    (hh : ∀ t, φ * w t ≤ h t) (hL : ∀ T, ∑ t ∈ Finset.range T, h t ≤ L) :
    Filter.Tendsto w Filter.atTop (nhds 0) := by
  sorry

/-- **The share an adversary with lineages controls.** Parties `p` (a finite type of `n` members) route their work among
`n_L > 0` lineages, `r p ℓ ≥ 0`. The two forms of the share agree,
`(1 − m_L/n_L)(m/n) + m_L/n_L = m/n + (m_L/n_L)(1 − m/n)`; and whatever the routing, some adversary holding a set `A` of
exactly `m ≤ n` parties and a set `Λ` of exactly `m_L ≤ n_L` lineages controls (the work of its parties and the work on
its lineages) at least that share of the round's work `Σ_p Σ_ℓ r p ℓ`. -/
theorem lineage_share_ge {ι : Type} [Fintype ι] [DecidableEq ι] (nL mL m : ℕ) (hnL : 0 < nL) (hmL : mL ≤ nL)
    (hm : m ≤ Fintype.card ι) (r : ι → Fin nL → ℝ) (hr : ∀ p ℓ, 0 ≤ r p ℓ) :
    (1 - (mL : ℝ) / nL) * ((m : ℝ) / Fintype.card ι) + (mL : ℝ) / nL =
        (m : ℝ) / Fintype.card ι + ((mL : ℝ) / nL) * (1 - (m : ℝ) / Fintype.card ι) ∧
      ∃ A : Finset ι, A.card = m ∧ ∃ Λ : Finset (Fin nL), Λ.card = mL ∧
        ((m : ℝ) / Fintype.card ι + ((mL : ℝ) / nL) * (1 - (m : ℝ) / Fintype.card ι)) * ∑ p, ∑ ℓ, r p ℓ ≤
          ∑ p, ∑ ℓ, (if p ∈ A ∨ ℓ ∈ Λ then r p ℓ else 0) := by
  sorry

/-- **The floor per unit of work with lineages.** Under the premises of `lineage_share_ge`, if the round's certified
hazard `h` is at least `γ·s ≥ 0` times the work that every adversary holding `m` parties and `m_L` lineages controls,
then `h ≥ φ·W` with `W = Σ_p Σ_ℓ r p ℓ` and `φ = γ·s·(m/n + (m_L/n_L)(1 − m/n))`. -/
theorem lineage_floor_ge {ι : Type} [Fintype ι] [DecidableEq ι] (nL mL m : ℕ) (hnL : 0 < nL) (hmL : mL ≤ nL)
    (hm : m ≤ Fintype.card ι) (r : ι → Fin nL → ℝ) (hr : ∀ p ℓ, 0 ≤ r p ℓ) (γ s h : ℝ) (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (hh : ∀ A : Finset ι, A.card = m → ∀ Λ : Finset (Fin nL), Λ.card = mL →
      γ * s * ∑ p, ∑ ℓ, (if p ∈ A ∨ ℓ ∈ Λ then r p ℓ else 0) ≤ h) :
    γ * s * ((m : ℝ) / Fintype.card ι + ((mL : ℝ) / nL) * (1 - (m : ℝ) / Fintype.card ι)) * ∑ p, ∑ ℓ, r p ℓ ≤ h := by
  sorry

/-- **Lineages added at a constant rate do not make the floor summable alone.** Let round `t`'s floor be
`φ t = c t·(μ t + (m_L/n_L t)(1 − μ t))`, with `c t = γ_t·s_t ≥ 0`, `μ t = m/n ∈ [0, 1]`, `m_L ≥ 1` lineages that may be
adversarial and `0 < n_L t ≤ n₀ + b·t` lineages, `n₀, b > 0`. If the other factors do not fall, `c t·(1 − μ t) ≥ g > 0`
in every round, the floors have no finite sum. -/
theorem constant_rate_lineages (c μ nL : ℕ → ℝ) (mL n₀ b g : ℝ) (hmL : 1 ≤ mL) (hn₀ : 0 < n₀) (hb : 0 < b)
    (hg : 0 < g) (hnL0 : ∀ t, 0 < nL t) (hnL : ∀ t, nL t ≤ n₀ + b * t) (hμ0 : ∀ t, 0 ≤ μ t) (hμ1 : ∀ t, μ t ≤ 1)
    (hc0 : ∀ t, 0 ≤ c t) (hc : ∀ t, g ≤ c t * (1 - μ t)) :
    ¬ Summable (fun t => c t * (μ t + (mL / nL t) * (1 - μ t))) := by
  sorry

/-- **Sums that grow like a logarithm.** For `a ≥ 0`, `b > 0` and `c₀ > 0`, the sum `Σ_{t<T} a/(c₀ + b·t)` lies between
`(a/b)·log((c₀ + b·T)/c₀)` and that plus `a/c₀`. With `a = m_L` it is the lineage term of lineages added at a constant
rate ("whose sum grows like `ln t`"); with `c₀ = N₀ + a` and `b = B` it is the sum of the zero-record bounds
`a/(N₀ + B·t + a)`, "close to `(a/B)·ln((N₀ + B·T + a)/(N₀ + a))`". -/
theorem sum_log_bounds (a b c₀ : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hc₀ : 0 < c₀) (T : ℕ) :
    a / b * Real.log ((c₀ + b * T) / c₀) ≤ ∑ t ∈ Finset.range T, a / (c₀ + b * t) ∧
      ∑ t ∈ Finset.range T, a / (c₀ + b * t) ≤ a / c₀ + a / b * Real.log ((c₀ + b * T) / c₀) := by
  sorry

/-- **Draws that grow like `t·(ln t)²` keep the sum finite.** For `a, B > 0`, the zero-record bounds `a/(N_t + a)` after
`N_t = B·t·(log t)²` draws have a finite sum. -/
theorem log_sq_draws_summable (a B : ℝ) (ha : 0 < a) (hB : 0 < B) :
    Summable (fun t : ℕ => a / (B * t * Real.log t ^ 2 + a)) := by
  sorry

/-- **The constant floor of the worked example.** With `γ = 1/1000`, `s = 1/100`, `m/n = 6/100` and `L = 9/1000`,
Proposition 8.1(a) caps the constant work of `T` rounds at `L/(T·γ·s·m/n)`: `1.5` for `T = 10⁴` and `0.015` for
`T = 10⁶`. Section 10's work, `100·θ* = 100·1125000/3873413` (`29.04`), fits the allowance for `T` rounds at that floor
exactly when `T ≤ 516`. -/
theorem worked_constant_floor :
    (9 / 1000 : ℝ) / (10 ^ 4 * (1 / 1000 * (1 / 100) * (6 / 100))) = 3 / 2 ∧
      (9 / 1000 : ℝ) / (10 ^ 6 * (1 / 1000 * (1 / 100) * (6 / 100))) = 3 / 200 ∧
      ∀ T : ℕ, (T : ℝ) * (1 / 1000 * (1 / 100) * (6 / 100) * (100 * (1125000 / 3873413))) ≤ 9 / 1000 ↔
        T ≤ 516 := by
  sorry

/-- **One adversarial lineage raises the floor.** With `γ = 1/1000`, `s = 1/100`, `m/n = 6/100`, `L = 9/1000` and full
service `W = 100` a round, the floor without lineages is `φ₀ = 3/5000000`; with one adversarial lineage among `n_L` it
is `φ = γ·s·(m/n + (1/n_L)(1 − m/n))`. Among five, `φ` is `4.1` times `φ₀`. At a certified hazard of at least `φ·W` a
round, full service lasts at most `L/(W·φ)` rounds: `36.3` among five, `84.1` among twenty and `129.7` among a hundred
(each to the digits shown, as the paper reads). -/
theorem worked_lineage_floor :
    (1 / 1000 : ℝ) * (1 / 100) * (6 / 100) = 3 / 5000000 ∧
      |(1 / 1000 * (1 / 100) * (6 / 100 + 1 / 5 * (1 - 6 / 100)) : ℝ) / (3 / 5000000) - 41 / 10| ≤ 1 / 20 ∧
      |(9 / 1000 : ℝ) / (100 * (1 / 1000 * (1 / 100) * (6 / 100 + 1 / 5 * (1 - 6 / 100)))) - 363 / 10| ≤ 1 / 20 ∧
      |(9 / 1000 : ℝ) / (100 * (1 / 1000 * (1 / 100) * (6 / 100 + 1 / 20 * (1 - 6 / 100)))) - 841 / 10| ≤ 1 / 20 ∧
      |(9 / 1000 : ℝ) / (100 * (1 / 1000 * (1 / 100) * (6 / 100 + 1 / 100 * (1 - 6 / 100)))) - 1297 / 10| ≤
        1 / 20 := by
  sorry

/-! ## A jump in capability, and Proposition 8.5 (seats held by the new level) -/

/-- **Seats against a shared blind spot.** If each of `k` seats detects a flaw independently with chance `d ≤ 1` outside
a blind spot of chance `c ≤ 1` that they share, the flaw passes with chance `c + (1 − c)(1 − d)^k`, which is at least
`c` for every `k`. And the number of seats needed to bring that chance to a target `τ < 1` grows without bound as `d`
falls: for every `K` there is `d₀ > 0` such that, for every `d ∈ (0, d₀]`, every `k` with `c + (1 − c)(1 − d)^k ≤ τ` has
`k ≥ K`. -/
theorem seats_floor_and_growth (c τ : ℝ) (hc1 : c ≤ 1) (hτ : τ < 1) :
    (∀ (d : ℝ) (k : ℕ), d ≤ 1 → c ≤ c + (1 - c) * (1 - d) ^ k) ∧
      ∀ K : ℕ, ∃ d₀ : ℝ, 0 < d₀ ∧
        ∀ d : ℝ, 0 < d → d ≤ d₀ → ∀ k : ℕ, c + (1 - c) * (1 - d) ^ k ≤ τ → K ≤ k := by
  sorry

/-- The chance of one drawn seat's outcome: `0`, a seat of the new level, blind to the flaw (chance `σ`); `1`, another
seat that misses the flaw (chance `(1 − σ)(1 − d)`); `2`, another seat that detects it (chance `(1 − σ)·d`). -/
noncomputable def seatWeight (σ d : ℝ) : Fin 3 → ℝ := ![σ, (1 - σ) * (1 - d), (1 - σ) * d]

/-- The chance that the flaw passes a panel of `k` seats drawn independently, on the outcomes `(b, ω)`: `b = true`
(chance `c`) when the flaw lies in the blind spot the other seats share, so that every seat misses it; otherwise the
flaw passes exactly when no seat `i` has outcome `ω i = 2` (detects). -/
noncomputable def panelPass (c σ d : ℝ) (k : ℕ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Bool × (Fin k → Fin 3) => x.1 = true ∨ ∀ i, x.2 i ≠ 2),
    (if x.1 then c else 1 - c) * ∏ i, seatWeight σ d (x.2 i)

/-- **Proposition 8.5, the closed form.** A share `σ` of a pool's seats belongs to the new level and is blind to a flaw
that level shares; each other seat detects it with chance `d`, independently outside a blind spot of chance `c` that
they share; `k` seats are drawn independently. The flaw passes with chance `c + (1 − c)(σ + (1 − σ)(1 − d))^k`; and
averaging `(1 − d)^(k − X)` over the number `X` of new-level seats, binomial in `k` draws of chance `σ`, gives the same
power. -/
theorem newlevel_pass_eq (c σ d : ℝ) (k : ℕ) :
    panelPass c σ d k = c + (1 - c) * (σ + (1 - σ) * (1 - d)) ^ k ∧
      ∑ x ∈ Finset.range (k + 1), (k.choose x : ℝ) * σ ^ x * ((1 - σ) * (1 - d)) ^ (k - x) =
        (σ + (1 - σ) * (1 - d)) ^ k := by
  sorry

/-- **Proposition 8.5, the comparison.** For `c ≤ 1`, `d ∈ [0, 1]` and `0 ≤ σ ≤ σ'`, the pass chance is at least
`c + (1 − c)(1 − d)^k`, its value when the new level holds no seat, and it rises with the share:
`panelPass c σ d k ≤ panelPass c σ' d k`. -/
theorem newlevel_pass_ge_mono (c σ σ' d : ℝ) (k : ℕ) (hc : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hσ0 : 0 ≤ σ)
    (hσσ' : σ ≤ σ') :
    c + (1 - c) * (1 - d) ^ k ≤ panelPass c σ d k ∧ panelPass c σ d k ≤ panelPass c σ' d k := by
  sorry

/-- **Seats of the new level, worked.** At `c = 0` and `d = 1/5` the closed form of Proposition 8.5 is
`(σ + (1 − σ)·4/5)^k`. Ten seats of the level below (`σ = 0`) let the flaw pass with chance `0.107` and twenty with
`0.0115`; when the new level holds a fifth of the seats, `0.175` and `0.0306`; half, `0.349` and `0.122` (to the digits
shown). Matching twenty seats of the level below, `(4/5)^20`, takes `26` seats when the new level holds a fifth and `43`
when it holds half. -/
theorem worked_newlevel_seats :
    |(4 / 5 : ℝ) ^ 10 - 107 / 1000| ≤ 1 / 2000 ∧ |(4 / 5 : ℝ) ^ 20 - 115 / 10000| ≤ 1 / 20000 ∧
      |(1 / 5 + (1 - 1 / 5) * (4 / 5) : ℝ) ^ 10 - 175 / 1000| ≤ 1 / 2000 ∧
      |(1 / 5 + (1 - 1 / 5) * (4 / 5) : ℝ) ^ 20 - 306 / 10000| ≤ 1 / 20000 ∧
      |(1 / 2 + (1 - 1 / 2) * (4 / 5) : ℝ) ^ 10 - 349 / 1000| ≤ 1 / 2000 ∧
      |(1 / 2 + (1 - 1 / 2) * (4 / 5) : ℝ) ^ 20 - 122 / 1000| ≤ 1 / 2000 ∧
      (∀ k : ℕ, (1 / 5 + (1 - 1 / 5) * (4 / 5) : ℝ) ^ k ≤ (4 / 5) ^ 20 ↔ 26 ≤ k) ∧
      (∀ k : ℕ, (1 / 2 + (1 - 1 / 2) * (4 / 5) : ℝ) ^ k ≤ (4 / 5) ^ 20 ↔ 43 ≤ k) := by
  sorry

/-! ## Proposition 8.6 (a level's slice of the allowance) -/

/-- The least valid bound on a class's escape chance after `P` independent draws, none passed:
`β(P) = 1 − δ^(1/P)` for `P ≥ 1`, and `β(0) = 1`. -/
noncomputable def zeroBound (δ : ℝ) (P : ℕ) : ℝ := if P = 0 then 1 else 1 - δ ^ ((1 : ℝ) / P)

/-- **A valid bound on the record with no pass (the first step of Proposition 8.6(a), by the argument of Proposition
8.3(a)).** A certificate maps each record of `P` independent draws (`ω i = true`: draw `i` passed) to a bound on the
class's escape chance. It is valid at level `δ ∈ (0, 1)` against the laws under which each draw passes independently
with chance `x ∈ [0, 1]` if, under each of them, it falls below `x` with chance at most `δ`. Its value on the record in
which no draw passed is then at least `β(P)`: `1 − δ^(1/P)` after `P ≥ 1` draws and `1` before any. -/
theorem zero_record_ge (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (P : ℕ) (bnd : (Fin P → Bool) → ℝ)
    (hvalid : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ∑ ω ∈ Finset.univ.filter (fun ω => bnd ω < x), roundsLaw (fun _ => x) ω ≤ δ) :
    zeroBound δ P ≤ bnd (fun _ => false) := by
  sorry

/-- **Proposition 8.6(a), a level's first round.** Let a new level's first round have exposures `e ≥ 0` over the `n`
parties with work `Σ_p e_p ≥ W`, potency `γ ≥ γ̲ ≥ 0` (here `γlow`), and certified escape chance the value, on the
record with no pass, of a certificate valid at level `δ ∈ (0, 1)` from `P` independent draws of the level's class; and
let the round's certified hazard `h` be at least its certified deliberate term `γ·ῑ·Top_m(e)`, `m ≤ n`. Then
`h ≥ γ̲·(m/n)·W·β(P)`. -/
theorem level_first_round_ge {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (δ γ γlow W h : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ : γlow ≤ γ) (hγlow : 0 ≤ γlow) (P : ℕ)
    (bnd : (Fin P → Bool) → ℝ)
    (hvalid : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ∑ ω ∈ Finset.univ.filter (fun ω => bnd ω < x), roundsLaw (fun _ => x) ω ≤ δ)
    (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (hW : W ≤ ∑ p, e p) (hh : γ * bnd (fun _ => false) * topSum m e ≤ h) :
    γlow * ((m : ℝ) / Fintype.card ι) * W * zeroBound δ P ≤ h := by
  sorry

/-- **Proposition 8.6(b), how many levels one allowance pays for.** Let each of `N` levels have a first round whose
certified hazard `h i` is at least `γ̲·(m/n)·W·β(P_i)`, with `γ̲, W > 0`, `m, n > 0`, `δ ∈ (0, 1)` and every `P_i ≤ P̄`,
and let those hazards be paid from one allowance `L`. Then `N ≤ L/(γ̲·(m/n)·W·β(P̄))`. -/
theorem levels_paid_le (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (δ γlow W L : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hγ : 0 < γlow) (hW : 0 < W) (N Pbar : ℕ) (P : ℕ → ℕ) (h : ℕ → ℝ) (hP : ∀ i < N, P i ≤ Pbar)
    (hh : ∀ i < N, γlow * ((m : ℝ) / n) * W * zeroBound δ (P i) ≤ h i)
    (hL : ∑ i ∈ Finset.range N, h i ≤ L) :
    (N : ℝ) ≤ L / (γlow * ((m : ℝ) / n) * W * zeroBound δ Pbar) := by
  sorry

/-- **Proposition 8.6(c), levels without end.** If level `i`'s first-round certified hazard is at least `g·β(P_i)`,
`g > 0` (`g = γ̲·(m/n)·W`), `δ ∈ (0, 1)`, and the hazards of every finite set of levels are paid from one allowance `L`,
then `Σ_i 1/(P_i + a)` is finite, `a = log(1/δ)`. -/
theorem levels_without_end (δ g L : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hg : 0 < g) (P : ℕ → ℕ) (h : ℕ → ℝ)
    (hh : ∀ i, g * zeroBound δ (P i) ≤ h i) (hL : ∀ N, ∑ i ∈ Finset.range N, h i ≤ L) :
    Summable (fun i => 1 / ((P i : ℝ) + Real.log (1 / δ))) := by
  sorry

/-- **Proposition 8.6(c), evidence in proportion to the levels is not enough.** If the draws graded before level `i`
grow at most in proportion to `i`, `P_i ≤ P₀ + B·i`, and level `i`'s first-round certified hazard is at least
`g·β(P_i)`, `g > 0`, `δ ∈ (0, 1)`, then the first rounds of finitely many levels already exceed any allowance `L`. -/
theorem levels_linear_evidence (δ g L : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hg : 0 < g) (P : ℕ → ℕ) (P₀ B : ℕ)
    (hP : ∀ i, P i ≤ P₀ + B * i) (h : ℕ → ℝ) (hh : ∀ i, g * zeroBound δ (P i) ≤ h i) :
    ∃ N, L < ∑ i ∈ Finset.range N, h i := by
  sorry

/-- **A level's slice, worked.** In the round of Section 10 (`W = 100·1125000/3873413`, about `29.04`; `γ = 1/1000`;
`m/n = 6/100`; `δ_s = 1/6000`): a level that starts with no plants of its strength spends `γ·(m/n)·W`, `1.74·10⁻³` to
the digits shown, in its first round; the round's allotment `a_t = 9/100000` serves such a level at
`a_t/(γ·m + U) = 0.015` a party, with `m = 6` and `U = 90·10⁻⁷ + 10·10⁻⁵`; and one that starts with `866` draws spends
at least `1.74·10⁻⁵`. -/
theorem worked_levels :
    |(1 / 1000 : ℝ) * (6 / 100) * (100 * (1125000 / 3873413)) - 174 / 100000| ≤ 1 / 200000 ∧
      |(9 / 100000 : ℝ) / (1 / 1000 * 6 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) - 15 / 1000| ≤ 1 / 2000 ∧
      (174 / 10000000 : ℝ) ≤ 1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * zeroBound (1 / 6000) 866 := by
  sorry

/-! ## A change with a certified ratio (before and after Proposition 8.7) -/

/-- **Best of `n`.** A sampler draws `n` outputs independently from a law `P₀` on a finite set of outputs and keeps one
of them by any rule `pick`. Each output `y` is kept with chance at most `n·P₀(y)`. -/
theorem best_of_n_ratio {Y : Type} [Fintype Y] [DecidableEq Y] (P₀ : Y → ℝ) (hP₀ : ∀ y, 0 ≤ P₀ y)
    (hP₁ : ∑ y, P₀ y = 1) (n : ℕ) (pick : (Fin n → Y) → Fin n) (y : Y) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Y => ω (pick ω) = y), ∏ i, P₀ (ω i) ≤ n * P₀ y := by
  sorry

/-- **A quantilizer (Taylor 2016, Definition 1 and Lemma 1).** A sampler that keeps a draw from the top share `q > 0` of
the old law `P₀` keeps output `y` with chance `P₀ y·f y/q`, where `f y ∈ [0, 1]` is the part of `y` in the top share and
`Σ_y P₀ y·f y = q`. That is a law, and it gives each output at most `1/q` times its old chance. -/
theorem quantilizer_ratio {Y : Type} [Fintype Y] (P₀ f : Y → ℝ) (q : ℝ) (hq : 0 < q) (hP₀ : ∀ y, 0 ≤ P₀ y)
    (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1) (hfq : ∑ y, P₀ y * f y = q) :
    (∀ y, 0 ≤ P₀ y * f y / q) ∧ ∑ y, P₀ y * f y / q = 1 ∧ ∀ y, P₀ y * f y / q ≤ 1 / q * P₀ y := by
  sorry

/-- **Nearness in other senses does not serve.** On two outcomes, a harm `H` and its complement, the law that gives `H`
the chance `0.079` is within `1` nat of Kullback–Leibler divergence of the law that gives it `10⁻⁷`:
`0.079·log(0.079/10⁻⁷) + 0.921·log(0.921/(1 − 10⁻⁷)) ≤ 1`. And a cap of `1.01` a step reaches `2.1·10⁴` over `1000`
steps: `1.01^1000` is `21000` to within `500`. -/
theorem worked_kl_and_steps :
    (79 / 1000 : ℝ) * Real.log ((79 / 1000) / (1 / 10 ^ 7)) +
        921 / 1000 * Real.log ((921 / 1000) / (1 - 1 / 10 ^ 7)) ≤ 1 ∧
      |(101 / 100 : ℝ) ^ 1000 - 21000| ≤ 500 := by
  sorry

/-- **A record carried at a ratio, worked.** In the round of Section 10 (`c = γ·ῑ` as in `Veil.Worked.worked_round_cap`,
`m = 6`, allotment `a = 9/100000`, ninety parties at `10⁻⁷`), the ten parties charged at `u₀ = 10⁻⁵`, if they ran under
samplers with ratio `K` the weights of parties with `u_p = 10⁻⁷`, would be charged `min(u₀, K·u_p)`: the common cap
`a/(c·m + U)` is then `0.290` at `K = 100` (where `K·u_p = u₀`), `0.409` at `K = 10` and `0.427` at `K = 1` (to the
digits shown). Routing `1/20` of the units to a change charged at `u₀` costs `(1 − 1/20)·10⁻⁷ + (1/20)·10⁻⁵ = 5.95·10⁻⁷`
a unit. -/
theorem worked_ratio (c : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) :
    min (1 / 10 ^ 5 : ℝ) (100 * (1 / 10 ^ 7)) = 1 / 10 ^ 5 ∧
      |(9 / 100000 : ℝ) / (c * 6 + (90 * (1 / 10 ^ 7) + 10 * min (1 / 10 ^ 5) (100 * (1 / 10 ^ 7)))) - 290 / 1000| ≤
        1 / 2000 ∧
      |(9 / 100000 : ℝ) / (c * 6 + (90 * (1 / 10 ^ 7) + 10 * min (1 / 10 ^ 5) (10 * (1 / 10 ^ 7)))) - 409 / 1000| ≤
        1 / 2000 ∧
      |(9 / 100000 : ℝ) / (c * 6 + (90 * (1 / 10 ^ 7) + 10 * min (1 / 10 ^ 5) (1 * (1 / 10 ^ 7)))) - 427 / 1000| ≤
        1 / 2000 ∧
      (1 - 1 / 20 : ℝ) * (1 / 10 ^ 7) + 1 / 20 * (1 / 10 ^ 5) = 595 / 10 ^ 9 := by
  sorry

/-! ## With removal; spreading the fall -/

/-- **Fresh lives.** With removal, a life held at exposure `θ > 0` whose attempts are caught with chance `κ > 0` costs a
one-time charge of at most `c·θ/(c·θ + κ)`, `c ≥ 0` (Proposition 7.13). So `λ ≥ 0` fresh lives a round among `n > 0`
parties at the common level `θ` cost at most `λ·c/(κ·n)` per unit of the round's work `n·θ`. -/
theorem fresh_lives_per_work (c θ κ lam : ℝ) (n : ℕ) (hc : 0 ≤ c) (hθ : 0 < θ) (hκ : 0 < κ) (hlam : 0 ≤ lam)
    (hn : 0 < n) :
    lam * (c * θ / (c * θ + κ)) / (n * θ) ≤ lam * c / (κ * n) := by
  sorry

/-- **The stocks above a product level form a convex set.** If positive stocks `y` and `y'` over `F` factors each have
product at least `k`, so does every mixture `(1 − λ)·y + λ·y'`, `λ ∈ [0, 1]`. -/
theorem prod_superlevel_convex {F : ℕ} (y y' : Fin F → ℝ) (hy : ∀ i, 0 < y i) (hy' : ∀ i, 0 < y' i) (k : ℝ)
    (hk : k ≤ ∏ i, y i) (hk' : k ≤ ∏ i, y' i) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    k ≤ ∏ i, ((1 - lam) * y i + lam * y' i) := by
  sorry

/-- **Equal cost at the margin for the same proportional cut.** Let factor `i`'s stock `y i > 0` cost `C i (y i)`, with
`C i` convex on `(0, ∞)` and differentiable at `y* i`. If stocks `y*` give every factor the same
`y* i·C i'(y* i) = μ ≥ 0`, they cost no more than any positive stocks `y` whose product is at least theirs. -/
theorem equal_margin_least {F : ℕ} (C : Fin F → ℝ → ℝ) (hC : ∀ i, ConvexOn ℝ (Set.Ioi 0) (C i))
    (ystar y : Fin F → ℝ) (hys : ∀ i, 0 < ystar i) (hy : ∀ i, 0 < y i) (μ : ℝ) (hμ : 0 ≤ μ)
    (hdiff : ∀ i, DifferentiableAt ℝ (C i) (ystar i)) (hmarg : ∀ i, ystar i * deriv (C i) (ystar i) = μ)
    (hprod : ∏ i, ystar i ≤ ∏ i, y i) :
    ∑ i, C i (ystar i) ≤ ∑ i, C i (y i) := by
  sorry

/-- **Spreading the fall, worked.** For `ε = 0.1`, a floor that must fall as `t^(−1.1)` asks each of two stocks to grow
as `t^0.55` and each of three as `t^0.37` (to the digits shown); a hundredfold cut costs each of two stocks tenfold and
each of three about `4.6`-fold (to the digits shown). -/
theorem worked_spread :
    (1 + 1 / 10 : ℝ) / 2 = 55 / 100 ∧ |(1 + 1 / 10 : ℝ) / 3 - 37 / 100| ≤ 1 / 200 ∧
      (100 : ℝ) ^ ((1 : ℝ) / 2) = 10 ∧ |(100 : ℝ) ^ ((1 : ℝ) / 3) - 46 / 10| ≤ 1 / 20 := by
  sorry

end Veil.Levels
