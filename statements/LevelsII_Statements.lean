/-
veil: the objective, caps and generations, as the paper states them (Sections 3, 6 and 8). STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/LevelsII.lean` repeats every definition and statement word for word.
This module completes the coverage of Sections 3, 6 and 8 left by `Veil.Shares`, `Veil.TopSum`, `Veil.Caps`,
`Veil.Generations`, `Veil.Sustain`, `Veil.Evidence`, `Veil.Levels`, `Veil.Levers` and `Veil.Routing`, whose theorems it
cites and does not repeat. Section 3: the proportional rule's share at `m = n`, the floor on timely completions, the
uniform rule as the common cap at `m = n`, the two ends of the role lottery, and the linear-programming form of
`Top_m` as Ogryczak and Tamir state it (the `m`-th largest exposure a minimizer). Section 6: the conditional equal
division lower bound, the recomputed level, and the prices of a unit of cap and a unit of room. Section 8: the level of
Proposition 8.1(c) against the cap `W*` and its equality case, the charge with unequal exposures, the geometric form of
Proposition 8.2(b), the chain from a total below one to summable floors, the world part of the common cause, the full
statement of Proposition 8.4 with its equality case and the growth `t^((1+ν)/F)`, factors with floors of their own,
Proposition 8.6(c)'s `P_i/i → ∞`, the two samplers' density bounds on any space of traces, and the untaken trace.
The worked numbers of these sections that are exact rationals are certified exactly; those that need `log` or real
powers are pinned by interval bounds. `topSum` is that of `Veil.TopSum`.
-/
import Veil.Levels
import Veil.Sustain
import Veil.Evidence
import Veil.Levers
import Veil.Shares
import Veil.Routing

open scoped BigOperators ENNReal
open MeasureTheory

namespace Veil.LevelsII

open Veil

/-- **The proportional rule at `m = n` (Section 3).** When every party but `p` states the demand `D' ≥ 0`, `p` states
`1`, and every party is counted (`m = n`), the proportional rule gives `p` exactly `K/(1 + (n − 1)·D')`, for
`K ≤ 1 + (n − 1)·D'`. -/
theorem prop_share_all {ι : Type} [Fintype ι] [DecidableEq ι] (K D' : ℝ) (p : ι) (hD : 0 ≤ D')
    (hK : K ≤ 1 + ((Fintype.card ι : ℝ) - 1) * D') :
    Shares.propRule (Fintype.card ι) K (Function.update (fun _ => D') p 1) p =
      K / (1 + ((Fintype.card ι : ℝ) - 1) * D') := by
  sorry

/-- **The proportional share at `m = n` vanishes (Section 3).** With at least two parties, `p`'s allocation under the
proportional rule at `m = n` tends to `0` as the others' stated demand `D'` grows. -/
theorem prop_share_all_tendsto {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℝ) (p : ι)
    (hn : 2 ≤ Fintype.card ι) :
    Filter.Tendsto (fun D' : ℝ => Shares.propRule (Fintype.card ι) K (Function.update (fun _ => D') p 1) p)
      Filter.atTop (nhds 0) := by
  sorry

/-- **The greatest common floor on timely completions (Section 3).** Let parties turn a unit of exposure into `q i > 0`
expected timely completions, and let `K` units of exposure be shared (`Σ_i e i ≤ K`, `e ≥ 0`). The least completions
`min_i q i·e i` is at most `K/Σ_i 1/q i`; and the exposures `e i = (K/Σ_j 1/q j)/q i` use `K` and give every party
exactly that floor. -/
theorem completions_floor {ι : Type} [Fintype ι] [Nonempty ι] (K : ℝ) (q : ι → ℝ) (hq : ∀ i, 0 < q i) :
    (∀ e : ι → ℝ, ∑ i, e i ≤ K →
      Finset.univ.inf' Finset.univ_nonempty (fun i => q i * e i) ≤ K / ∑ i, 1 / q i) ∧
      ∑ i, (K / ∑ j, 1 / q j) / q i = K ∧ ∀ i, q i * ((K / ∑ j, 1 / q j) / q i) = K / ∑ j, 1 / q j := by
  sorry

/-- **The uniform rule is the common cap at `m = n` (Section 3; Sprumont 1991).** Let every party be counted
(`m = n`), with no records, so that the round's bound is `Top_n(min(D, θ)) ≤ K`, and let the demands exceed what the
bound allows, `K < Σ_p D_p`, with `D ≥ 0`. A level `θ` is the round's common cap (it meets the bound and no larger level
does) exactly when `Σ_p min(D_p, θ) = K`: the allocation `min(D_p, θ)` is then the uniform rule, each party served its
demand up to a common level that exhausts `K`. Sprumont's characterization of that rule is cited, not stated. -/
theorem common_cap_uniform {ι : Type} [Fintype ι] [DecidableEq ι] (K θ : ℝ) (D : ι → ℝ)
    (hex : K < ∑ p, D p) :
    (topSum (Fintype.card ι) (fun p => min (D p) θ) ≤ K ∧
        ∀ θ' : ℝ, θ < θ' → K < topSum (Fintype.card ι) (fun p => min (D p) θ')) ↔
      ∑ p, min (D p) θ = K := by
  sorry

/-- **The two ends of the role lottery (Section 3).** The value `(1 − ϖ)·Σ_r π₀ r·v r + ϖ·min_r v r` is the worst
role's value, position 2, at `ϖ = 1`, and the mean over roles, position 3, at `ϖ = 0`. -/
theorem lottery_ends {ι : Type} [Fintype ι] [Nonempty ι] (π₀ v : ι → ℝ) :
    (1 - 1) * ∑ r, π₀ r * v r + 1 * Finset.univ.inf' Finset.univ_nonempty v =
        Finset.univ.inf' Finset.univ_nonempty v ∧
      (1 - 0) * ∑ r, π₀ r * v r + 0 * Finset.univ.inf' Finset.univ_nonempty v = ∑ r, π₀ r * v r := by
  sorry

/-- **The linear-programming form of `Top_m` (Section 6 and the credits; Ogryczak and Tamir 2003, Lemma 1).** For
`0 < m ≤ n`, `Top_m(e)` is the least value of `m·θ + Σ_p (e_p − θ)⁺` over real `θ`, and the `m`-th largest exposure is a
minimizer: some party `q` has fewer than `m` exposures above `e q` and at least `m` at or above it, and `θ = e q`
attains the least value. -/
theorem topSum_lp_min {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (e : ι → ℝ) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) :
    IsLeast (Set.range fun θ : ℝ => m * θ + ∑ p, max (e p - θ) 0) (topSum m e) ∧
      ∃ q : ι, (Finset.univ.filter fun p => e q < e p).card < m ∧
        m ≤ (Finset.univ.filter fun p => e q ≤ e p).card ∧
        topSum m e = m * e q + ∑ p, max (e p - e q) 0 := by
  sorry

/-- The conditional equal division lower bound of a claims problem with estate `E` and claims `c` among `n` claimants:
`min(c_i, E/n)`. -/
noncomputable def cedLower {ι : Type} [Fintype ι] (E : ℝ) (c : ι → ℝ) (i : ι) : ℝ :=
  min (c i) (E / Fintype.card ι)

/-- **At `m = n` the cap's guarantee is the conditional equal division lower bound (Section 6; the related work of Section 1).**
With every party counted, the cap rule gives each party `cedLower K D`, and its allocation is a division of the estate
`K`: its total is at most `K` when `K ≥ 0` and the demands are nonnegative (`Top_n` is the total). -/
theorem cap_guarantee_ced {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℝ) (D : ι → ℝ) (hK : 0 ≤ K)
    (hD : ∀ p, 0 ≤ D p) (hn : 0 < Fintype.card ι) :
    capRule (Fintype.card ι) K D = cedLower K D ∧ ∑ p, capRule (Fintype.card ι) K D p ≤ K := by
  sorry

/-- **A recomputed level serves more where others demand little (Section 6).** With `m = n = 2`, `K = 1` and demands
`D = (1/4, 1)`: the fixed level `K/m = 1/2` serves `(1/4, 1/2)`; the level recomputed on the demands is `3/4`, the
largest that meets the bound, and serves `(1/4, 3/4)`. -/
theorem worked_price_tie :
    (fun i : Fin 2 => capRule 2 1 (![1 / 4, 1] : Fin 2 → ℝ) i) = ![1 / 4, 1 / 2] ∧
      (topSum 2 (fun i : Fin 2 => min ((![1 / 4, 1] : Fin 2 → ℝ) i) (3 / 4)) ≤ 1 ∧
        ∀ θ' : ℝ, 3 / 4 < θ' → 1 < topSum 2 (fun i : Fin 2 => min ((![1 / 4, 1] : Fin 2 → ℝ) i) θ')) ∧
      (fun i : Fin 2 => min ((![1 / 4, 1] : Fin 2 → ℝ) i) (3 / 4)) = ![1 / 4, 3 / 4] := by
  sorry

/-- **What a unit of cap and a unit of room cost and buy (Section 6, "Newcomers").** For `m ≤ n`, raising the common
cap by one raises the worst case `Top_m` by `m` and the work by `n`; the room `R`, which an adversary may fill entirely,
enters the worst case `Top_m(e) + R` and the work `Σ_p e_p + R` at full weight, so a unit of room costs one and buys
one. -/
theorem cap_and_room_prices {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (θ R : ℝ) (e : ι → ℝ) :
    topSum m (fun _ : ι => θ + 1) - topSum m (fun _ : ι => θ) = m ∧
      ∑ _p : ι, (θ + 1) - ∑ _p : ι, θ = Fintype.card ι ∧
      (topSum m e + (R + 1)) - (topSum m e + R) = 1 ∧ (∑ p, e p + (R + 1)) - (∑ p, e p + R) = 1 := by
  sorry

/-- **Proposition 8.1(c), the last sentence.** A charge is at least its floor: if in some round `t` the certified
hazard of work `W > 0` lies between its floor `φ₀·ζ^t·W` and the upper bound `χ₀·ζ^t·W`, with `ζ > 0`, then
`χ₀ ≥ φ₀`. And for `0 < φ₀ ≤ χ₀`, `ζ < 1` (the paper's `0 ≤ ζ` is not needed) and `0 ≤ C ≤ L`, the sustained
level `(L − C)(1 − ζ)/χ₀` is at most `W* = L(1 − ζ)/φ₀`; for `L > 0` the two are equal exactly when `χ₀ = φ₀` and `C = 0`. -/
theorem sustained_level_le_cap (φ₀ χ₀ ζ L C : ℝ) (hφ₀ : 0 < φ₀) (hζ1 : ζ < 1) (hC0 : 0 ≤ C)
    (hCL : C ≤ L) :
    (∀ (W h : ℝ) (t : ℕ), 0 < W → 0 < ζ → φ₀ * ζ ^ t * W ≤ h → h ≤ χ₀ * ζ ^ t * W → φ₀ ≤ χ₀) ∧
      (φ₀ ≤ χ₀ → (L - C) * (1 - ζ) / χ₀ ≤ L * (1 - ζ) / φ₀) ∧
      (φ₀ ≤ χ₀ → 0 < L → ((L - C) * (1 - ζ) / χ₀ = L * (1 - ζ) / φ₀ ↔ χ₀ = φ₀ ∧ C = 0)) := by
  sorry

/-- **The charge with unequal exposures (Section 8, "The charge the ledger debits").** For nonnegative exposures `e`
with work `W = Σ_p e_p`, `m ≤ n` and `c = γ·ῑ ≥ 0`: the deliberate term `c·Top_m(e)` is at least its value
`c·(m/n)·W` under equal exposures with the same work, and the whole charge `c·Top_m(e) + Σ_p u_p·e_p` is at least
`(c·m/n + min_p u_p)·W`. -/
theorem charge_unequal {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (c : ℝ) (hc : 0 ≤ c) (u e : ι → ℝ) (he : ∀ p, 0 ≤ e p) :
    c * topSum m (fun _ : ι => (∑ p, e p) / Fintype.card ι) ≤ c * topSum m e ∧
      (c * ((m : ℝ) / Fintype.card ι) + Finset.univ.inf' Finset.univ_nonempty u) * ∑ p, e p ≤
        c * topSum m e + ∑ p, u p * e p := by
  sorry

/-- **The charge equals the floor only at `ῑ = s` with no own hazard (Section 8).** For nonnegative exposures with
positive work `W = Σ_p e_p`, `1 ≤ m ≤ n`, potency `γ > 0`, a certified escape chance `ῑ ≥ s` and own hazards
`u ≥ 0`: if the charge `γ·ῑ·Top_m(e) + Σ_p u_p·e_p` equals the floor `γ·s·(m/n)·W`, then `ῑ = s` and the parties' own
term `Σ_p u_p·e_p` is zero. -/
theorem charge_eq_floor {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm0 : 1 ≤ m) (hm : m ≤ Fintype.card ι)
    (γ s iota : ℝ) (hγ : 0 < γ) (hs : s ≤ iota) (hs0 : 0 ≤ s) (u e : ι → ℝ) (hu : ∀ p, 0 ≤ u p)
    (he : ∀ p, 0 ≤ e p) (hW : 0 < ∑ p, e p)
    (heq : γ * iota * topSum m e + ∑ p, u p * e p = γ * s * ((m : ℝ) / Fintype.card ι) * ∑ p, e p) :
    iota = s ∧ ∑ p, u p * e p = 0 := by
  sorry

/-- **A fall in `s` alone (Section 8).** With `ῑ = s + (1 − s)·ρ_A^k`, `γ ≥ 0`, `s ≥ 0` and `m/n ≥ 0`, the charge rate
`γ·ῑ·m/n + ū` is at least `γ·(1 − s)·ρ_A^k·m/n + ū`, whatever `s` is. -/
theorem charge_after_s_falls (γ s ρA r ubar : ℝ) (k : ℕ) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    γ * (1 - s) * ρA ^ k * r + ubar ≤ γ * (s + (1 - s) * ρA ^ k) * r + ubar := by
  sorry

/-- **Proposition 8.2(b) for a geometric schedule (Section 8).** If the projections are never revised and are the
charges `χ₀·ζ^s`, `χ₀ > 0`, `0 < ζ < 1`, the rule of Proposition 8.2 serves `L₀(1 − ζ)/χ₀` in every round. -/
theorem share_rule_geometric (L₀ χ₀ ζ : ℝ) (κ : ℕ → ℕ → ℝ) (hχ : 0 < χ₀) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hκ : ∀ t j, κ t (t + j) = χ₀ * ζ ^ (t + j)) (t : ℕ) :
    Levels.allot L₀ κ t / (χ₀ * ζ ^ t) = L₀ * (1 - ζ) / χ₀ := by
  sorry

/-- **A certificate alone gives no time by which harm is likely (Section 8).** Whatever certified hazards `c t ≥ 0`
are debited, the law under which no round harms (`x t = 0 ≤ c t`) meets every certificate, and under it no harm
occurs in any number of rounds: a certificate is an upper bound and bounds the chance of harm from above only.
The lower bound needs an exhibited adversary (`Veil.Levels.intrinsic_floor`). -/
theorem certificate_no_time (c : ℕ → ℝ) (hc : ∀ t, 0 ≤ c t) :
    ∃ x : ℕ → ℝ, (∀ t, 0 ≤ x t ∧ x t ≤ c t) ∧ ∀ T : ℕ, ∏ t ∈ Finset.range T, (1 - x t) = 1 := by
  sorry

/-- **A total below one needs summable charges, and so summable floors (Section 8, "The rule under the regime's
reading").** If every round's certified hazard `h t` is at least its charge `χ t` times its work, the work is at least
`W > 0` in every round, every charge is at least its floor `φ t ≥ 0`, and the hazards of every horizon stay within
`L`, then the charges have a finite sum, and so do the floors. -/
theorem total_needs_summable (χ φ w h : ℕ → ℝ) (W L : ℝ) (hW0 : 0 < W) (hW : ∀ t, W ≤ w t)
    (hφ0 : ∀ t, 0 ≤ φ t) (hφχ : ∀ t, φ t ≤ χ t) (hh : ∀ t, χ t * w t ≤ h t)
    (hL : ∀ T : ℕ, ∑ t ∈ Finset.range T, h t ≤ L) :
    Summable χ ∧ Summable φ := by
  sorry

/-- **The world part of the common cause (Section 8, after Proposition 8.3).** If the part of the floor that lives in
the world is at least `g > 0` times the zero-record bound `a/(N t + a)`, and its draws come from the regime's own rounds,
at most `B` a round after `N₀` (`N t ≤ N₀ + B·t`, `B > 0`), the floors have no finite sum: only evidence from outside
the regime (more draws) or a fall in the other factors (`g` not bounded below) can make the sum finite. -/
theorem world_part_not_summable (φ N : ℕ → ℝ) (g a B N₀ : ℝ) (hg : 0 < g) (ha : 0 < a) (hB : 0 < B)
    (hN₀ : 0 ≤ N₀) (hN0 : ∀ t, 0 ≤ N t) (hN : ∀ t, N t ≤ N₀ + B * t) (hφ : ∀ t, g * (a / (N t + a)) ≤ φ t) :
    ¬ Summable φ := by
  sorry

/-- **Proposition 8.4 (spreading the fall), as stated.** Let a floor be `φ = φ₀·Π_i y_{i,0}/y_i` with `φ₀ > 0` and
`F > 0` factors, each stock `y_i ≥ y_{i,0} > 0` costing `v_i > 0` a unit, and let `φ ≤ φ* ` with `φ* > 0`. The cost
`Σ_i v_i·y_i` is at least `F·((φ₀/φ*)·Π_i v_i·y_{i,0})^(1/F)`, and equals it exactly when every factor gets the same
spending (`v_i·y_i` all equal) and the floor is exactly `φ*`. -/
theorem spread_cost_paper {F : ℕ} (hF : 0 < F) (φ₀ φs : ℝ) (hφ₀ : 0 < φ₀) (hφs : 0 < φs) (v y y0 : Fin F → ℝ)
    (hv : ∀ i, 0 < v i) (hy0 : ∀ i, 0 < y0 i) (hy : ∀ i, y0 i ≤ y i)
    (hφ : φ₀ * ∏ i, (y0 i / y i) ≤ φs) :
    (F : ℝ) * (φ₀ / φs * ∏ i, (v i * y0 i)) ^ ((1 : ℝ) / F) ≤ ∑ i, v i * y i ∧
      ((F : ℝ) * (φ₀ / φs * ∏ i, (v i * y0 i)) ^ ((1 : ℝ) / F) = ∑ i, v i * y i ↔
        (∀ i j, v i * y i = v j * y j) ∧ φ₀ * ∏ i, (y0 i / y i) = φs) := by
  sorry

/-- **Proposition 8.4, the growth of each stock.** With `F > 0` factors, costs `v_i > 0`, starting stocks
`y_{i,0} > 0` and `φ₀ > 0`, let the floor that must be met fall as `φ*(t) = A·t^(−(1+ν))`, `A > 0`. The stocks of
equal spending, `y_i(t) = ((φ₀/φ*(t))·Π_j v_j·y_{j,0})^(1/F)/v_i`, meet it exactly, cost the least that Proposition
8.4 allows, and grow as `t^((1+ν)/F)`: `y_i(t) = y_i(1)·t^((1+ν)/F)` for `t > 0`. For `ν > 0` the floors `A·t^(−(1+ν))`
have a finite sum. -/
theorem spread_growth {F : ℕ} (hF : 0 < F) (φ₀ A ν : ℝ) (hφ₀ : 0 < φ₀) (hA : 0 < A) (v y0 : Fin F → ℝ)
    (hv : ∀ i, 0 < v i) (hy0 : ∀ i, 0 < y0 i) :
    let φs : ℝ → ℝ := fun t => A * t ^ (-(1 + ν))
    let y : ℝ → Fin F → ℝ := fun t i => (φ₀ / φs t * ∏ j, (v j * y0 j)) ^ ((1 : ℝ) / F) / v i
    ∀ t : ℝ, 0 < t →
      φ₀ * ∏ i, (y0 i / y t i) = φs t * ((φ₀ / φs t * ∏ j, (v j * y0 j)) ^ ((1 : ℝ) / F)) ^ (F : ℝ) /
        (φ₀ / φs t * ∏ j, (v j * y0 j)) ∧
      φ₀ * ∏ i, (y0 i / y t i) = φs t ∧
      ∑ i, v i * y t i = (F : ℝ) * (φ₀ / φs t * ∏ j, (v j * y0 j)) ^ ((1 : ℝ) / F) ∧
      (∀ i, y t i = y 1 i * t ^ ((1 + ν) / F)) ∧
      (0 < ν → Summable fun n : ℕ => φs n) := by
  sorry

/-- **A factor with a floor of its own stops helping there (Section 8).** Let a floor be `φ t = φ₀·Π_i f i t` with
`φ₀ > 0` and nonnegative factors, and let the factors in `S` have floors of their own, `f i t ≥ c i > 0`. Then
`φ t ≥ φ₀·(Π_{i∈S} c i)·Π_{i∉S} f i t`, so the floors have a finite sum only if the factors with no floor have a
product with a finite sum; and if every factor has a floor, `φ t ≥ φ₀·Π_i c i > 0` and the floors have no finite
sum. -/
theorem floored_factors {F : ℕ} (φ₀ : ℝ) (hφ₀ : 0 < φ₀) (f : Fin F → ℕ → ℝ) (hf : ∀ i t, 0 ≤ f i t)
    (S : Finset (Fin F)) (c : Fin F → ℝ) (hc : ∀ i ∈ S, 0 < c i) (hcf : ∀ i ∈ S, ∀ t, c i ≤ f i t) :
    (∀ t, φ₀ * (∏ i ∈ S, c i) * ∏ i ∈ Sᶜ, f i t ≤ φ₀ * ∏ i, f i t) ∧
      (Summable (fun t => φ₀ * ∏ i, f i t) → Summable (fun t => ∏ i ∈ Sᶜ, f i t)) ∧
      (S = Finset.univ → (∀ t, 0 < φ₀ * ∏ i, c i ∧ φ₀ * ∏ i, c i ≤ φ₀ * ∏ i, f i t) ∧
        ¬ Summable (fun t => φ₀ * ∏ i, f i t)) := by
  sorry

/-- **Proposition 8.6(c), the last clause.** Under the premises of `Veil.Levels.levels_without_end` (level `i`'s
first-round certified hazard at least `g·β(P_i)`, `g > 0`, `δ ∈ (0, 1)`, the hazards of every finite set of levels paid
from one allowance `L`), if the evidence graded before each level never falls from one level to the next, then
`P_i/i` tends to infinity. -/
theorem levels_ratio_tendsto (δ g L : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hg : 0 < g) (P : ℕ → ℕ) (hP : Monotone P)
    (h : ℕ → ℝ) (hh : ∀ i, g * Levels.zeroBound δ (P i) ≤ h i) (hL : ∀ N, ∑ i ∈ Finset.range N, h i ≤ L) :
    Filter.Tendsto (fun i : ℕ => (P i : ℝ) / i) Filter.atTop Filter.atTop := by
  sorry

/-- **Best of `n` on any space of traces (Section 8, "A change with a certified ratio").** A sampler draws `n` traces
independently from a law `P₀` on any measurable space and keeps one of them by any measurable rule `pick`. The kept
trace lies in a measurable event `A` only if one of the draws does, so it lies there with chance at most `n·P₀(A)`; the
law of the kept trace therefore has a density with respect to `P₀` that is at most `n`. -/
theorem best_of_n_density {Y : Type} [MeasurableSpace Y] (P₀ : Measure Y) [IsProbabilityMeasure P₀] (n : ℕ)
    (pick : (Fin n → Y) → Fin n) (hpick : Measurable pick) :
    (∀ A : Set Y, MeasurableSet A →
      (Measure.pi fun _ : Fin n => P₀) {ω | ω (pick ω) ∈ A} ≤ n * P₀ A) ∧
      ∃ f : Y → ℝ≥0∞, Measurable f ∧ (∀ᵐ y ∂P₀, f y ≤ n) ∧
        (Measure.pi fun _ : Fin n => P₀).map (fun ω => ω (pick ω)) = P₀.withDensity f := by
  sorry

/-- **A draw from the top share `q` on any space of traces (Section 8; Taylor 2016).** A sampler that draws from the
law `P₀` conditioned on a measurable set `S` of chance at least `q > 0` has the density `1_S/P₀(S)` with respect to
`P₀`, which is at most `1/q`. -/
theorem quantilizer_density {Y : Type} [MeasurableSpace Y] (P₀ : Measure Y) (S : Set Y) (hS : MeasurableSet S)
    (q : ℝ≥0∞) (hq : q ≤ P₀ S) :
    (P₀ S)⁻¹ • P₀.restrict S = P₀.withDensity (S.indicator fun _ => (P₀ S)⁻¹) ∧
      ∀ y, S.indicator (fun _ => (P₀ S)⁻¹) y ≤ q⁻¹ := by
  sorry

/-- **No sample shows a ratio (Section 8, after Proposition 8.7).** Let a trace `y₀` be one the old law `P₀` never
takes. For any number `n` of draws and any `η ∈ (0, 1]`, the law `P = (1 − ε)·P₀ + ε·1_{y₀}`, for some `ε > 0`, gives
`y₀` a positive chance, so no ratio `K` bounds it by `P₀` on every trace; yet its `n` draws avoid `y₀` with chance at
least `1 − η`, and on every other trace it is `P₀` scaled, so a sample that avoids `y₀` looks the same under both. -/
theorem untaken_trace {Y : Type} [Fintype Y] [DecidableEq Y] (P₀ : Y → ℝ) (hP₀ : ∀ y, 0 ≤ P₀ y)
    (hP₁ : ∑ y, P₀ y = 1) (y₀ : Y) (hy₀ : P₀ y₀ = 0) (n : ℕ) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∀ y, 0 ≤ (1 - ε) * P₀ y + ε * (if y = y₀ then 1 else 0)) ∧
      ∑ y, ((1 - ε) * P₀ y + ε * (if y = y₀ then 1 else 0)) = 1 ∧
      (∀ K : ℝ, ¬ ∀ y, (1 - ε) * P₀ y + ε * (if y = y₀ then 1 else 0) ≤ K * P₀ y) ∧
      1 - η ≤ (1 - ((1 - ε) * P₀ y₀ + ε * (if y₀ = y₀ then 1 else 0))) ^ n ∧
      ∀ y, y ≠ y₀ → (1 - ε) * P₀ y + ε * (if y = y₀ then 1 else 0) = (1 - ε) * P₀ y := by
  sorry

/-- The sum over `T` rounds of the zero-record bounds `a/(N₀ + B·t + a)`, `a = log 6000`, after `N₀ + B·t` draws. -/
noncomputable def evidSum (N₀ B : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, Real.log 6000 / (N₀ + B * t + Real.log 6000)

/-- The sum over `T` rounds of the least valid bounds `β(N₀ + B·t)` at `δ_s = 1/6000`. -/
noncomputable def betaSum (N₀ B : ℕ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, Levels.zeroBound (1 / 6000) (N₀ + B * t)

/-- **What evidence allows: the caps (Section 8, after Proposition 8.3).** With `γ = 1/1000`, `m/n = 6/100`,
`L = 9/1000` and draws that start at `866` and grow by ten a round, none blind, the most constant work that `T` rounds
allow, `L/(γ·(m/n)·Σ_{t<T} b_t)`, is `36.27` and `18.44` (to `±0.01`) for `T = 10⁴` and `10⁶` when `b_t` is the bound
`a/(N_t + a)`, `a = log 6000`, which the paper's figures `36.3` and `18.4` use; and `36.24` and `18.43` when `b_t` is
the least valid bound itself, `β(N_t) = 1 − δ_s^(1/N_t)`. -/
theorem worked_evidence_caps :
    |(9 / 1000 : ℝ) / (1 / 1000 * (6 / 100) * evidSum 866 10 10000) - 3627 / 100| ≤ 1 / 100 ∧
      |(9 / 1000 : ℝ) / (1 / 1000 * (6 / 100) * evidSum 866 10 1000000) - 1844 / 100| ≤ 1 / 100 ∧
      |(9 / 1000 : ℝ) / (1 / 1000 * (6 / 100) * betaSum 866 10 10000) - 3624 / 100| ≤ 1 / 100 ∧
      |(9 / 1000 : ℝ) / (1 / 1000 * (6 / 100) * betaSum 866 10 1000000) - 1843 / 100| ≤ 1 / 100 := by
  sorry

/-- **How long Section 10's work can last on evidence alone (Section 8).** With the round's work
`W = 100·1125000/3873413` (`29.04`), `γ·(m/n) = 6/100000` and `L = 9/1000`: on the bounds `a/(N_t + a)` after
`N_t = 866 + 10·t` draws, the floors of `32,843` rounds fit `L` and those of `32,845` rounds do not; on the least valid
bounds `β(N_t)` themselves, the floors of `32,681` rounds already exceed `L`. At the constant floor `s = 1/100` the work
fits `516` rounds and not `517`. -/
theorem worked_evidence_rounds :
    (1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * evidSum 866 10 32843 ≤ (9 / 1000 : ℝ) ∧
      (9 / 1000 : ℝ) < 1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * evidSum 866 10 32845) ∧
      (9 / 1000 : ℝ) < 1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * betaSum 866 10 32681 ∧
      (1 / 1000 * (1 / 100) * (6 / 100) * (100 * (1125000 / 3873413)) * 516 ≤ (9 / 1000 : ℝ) ∧
        (9 / 1000 : ℝ) < 1 / 1000 * (1 / 100) * (6 / 100) * (100 * (1125000 / 3873413)) * 517) := by
  sorry

/-- **The work of Section 10 cannot last forever on evidence (Section 8, after Proposition 8.3).** If every round's
floor per unit of work is at least `γ·(m/n)·β(866 + 10·t)` (`γ·(m/n) = 6/100000`, `δ_s = 1/6000`), every round's
certified hazard is at least its floor times its work, and every round's work is at least `W = 100·1125000/3873413`
(`29.04`), then the certified hazards of any `T ≥ 32,681` rounds exceed `L = 9/1000`: such work lasts at most `32,680`
rounds. -/
theorem evidence_rounds_policy (φ w h : ℕ → ℝ)
    (hφ : ∀ t, 1 / 1000 * (6 / 100) * Levels.zeroBound (1 / 6000) (866 + 10 * t) ≤ φ t)
    (hh : ∀ t, φ t * w t ≤ h t) (hW : ∀ t, (100 * (1125000 / 3873413) : ℝ) ≤ w t) (T : ℕ) (hT : 32681 ≤ T) :
    (9 / 1000 : ℝ) < ∑ t ∈ Finset.range T, h t := by
  sorry

/-- **Sums of the bounds at ten draws a round (Section 8).** With `N_t = 10·t` and `a = log 6000`, the sums of
`a/(N_t + a)` from `t = 3` to `10⁴`, `10⁵` and `10⁶` rounds are `6.95`, `8.96` and `10.96` to the digits shown (each
within `0.005`). -/
theorem worked_evidence_sums :
    |∑ t ∈ Finset.Ico (3 : ℕ) 10000, Real.log 6000 / (10 * (t : ℝ) + Real.log 6000) - 695 / 100| ≤ 1 / 200 ∧
      |∑ t ∈ Finset.Ico (3 : ℕ) 100000, Real.log 6000 / (10 * (t : ℝ) + Real.log 6000) - 896 / 100| ≤ 1 / 200 ∧
      |∑ t ∈ Finset.Ico (3 : ℕ) 1000000, Real.log 6000 / (10 * (t : ℝ) + Real.log 6000) - 1096 / 100| ≤ 1 / 200 := by
  sorry

/-- **A level held a hundred rounds (Section 8, after Proposition 8.6).** A level that starts with `866` draws and is
held `100` rounds at nine draws a round, at Section 10's work `W` (`29.04`), `γ = 1/1000` and `m/n = 6/100`, spends at
least `Σ_{t<100} γ·(m/n)·W·β(866 + 9·t)`, which is `1.20·10⁻³` to the digits shown; seven such levels fit
`L = 9/1000` and eight do not. -/
theorem worked_level_held :
    |1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * betaSum 866 9 100 - (12 / 10000 : ℝ)| ≤ 5 / 1000000 ∧
      7 * (1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * betaSum 866 9 100) ≤ (9 / 1000 : ℝ) ∧
      (9 / 1000 : ℝ) < 8 * (1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * betaSum 866 9 100) := by
  sorry

/-- The charge per unit of work of the common cap in the round of Section 10 at `k` authorizers:
`κ_k = γ·ῑ_k·m/n + U/n` with `γ = 1/1000`, `ῑ_k = 1/100 + (99/100)·(77/500)^k`, `m/n = 6/100` and
`U/n = (90·10⁻⁷ + 10·10⁻⁵)/100` (`Veil.Sustain.kappa2` is `k = 2`). -/
noncomputable def kappaGen (k : ℕ) : ℝ :=
  1 / 1000 * (1 / 100 + 99 / 100 * (77 / 500) ^ k) * (6 / 100) + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) / 100

open Filter Topology in
/-- **The worked example of Section 8 at three authorizers and at any number.** With the allowance `L = 9/1000` and
full service `100` a round: at `k = 3` the charge is `1191840301/625000000000000`, full service lasts `47` rounds and
not `48`, and a charge falling by `0.99` or `0.999` a round sustains `47.20` and `4.72` a round. At every `k` the charge
exceeds its limit `169/100000000 = φ + U/n`, so full service never lasts `54` rounds and the sustained work stays below
`53.26` and `5.3255`; the charge tends to that limit, at which full service lasts `53` rounds and the two works are
`53.25` and `5.325` to the digits shown. -/
theorem worked_generations :
    kappaGen 3 = 1191840301 / 625000000000000 ∧
      47 * (100 * kappaGen 3) ≤ (9 / 1000 : ℝ) ∧ (9 / 1000 : ℝ) < 48 * (100 * kappaGen 3) ∧
      |(9 / 1000 : ℝ) * (1 - 99 / 100) / kappaGen 3 - 4720 / 100| ≤ 1 / 200 ∧
      |(9 / 1000 : ℝ) * (1 - 999 / 1000) / kappaGen 3 - 472 / 100| ≤ 1 / 2000 ∧
      (∀ k, (169 / 100000000 : ℝ) < kappaGen k) ∧
      Tendsto kappaGen atTop (𝓝 (169 / 100000000)) ∧
      (∀ k, (9 / 1000 : ℝ) < 54 * (100 * kappaGen k)) ∧
      (∀ k, (9 / 1000 : ℝ) * (1 - 99 / 100) / kappaGen k < 5326 / 100) ∧
      (∀ k, (9 / 1000 : ℝ) * (1 - 999 / 1000) / kappaGen k < 53255 / 10000) ∧
      53 * (100 * (169 / 100000000 : ℝ)) ≤ 9 / 1000 ∧
      |(9 / 1000 : ℝ) * (1 - 99 / 100) / (169 / 100000000) - 5325 / 100| ≤ 1 / 200 ∧
      |(9 / 1000 : ℝ) * (1 - 999 / 1000) / (169 / 100000000) - 5325 / 1000| ≤ 1 / 2000 := by
  sorry

/-- The chance that a flaw passes a panel of `k` seats drawn without replacement from `N` seats of which `S` belong to
the new level, when each seat of the level below misses it with chance `4/5` and the new level's seats always miss
it: `Σ_x [C(S, x)·C(N − S, k − x)/C(N, k)]·(4/5)^(k − x)`. -/
noncomputable def hyperPass (S N k : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (k + 1),
    ((Nat.choose S x * Nat.choose (N - S) (k - x) : ℕ) : ℝ) / (Nat.choose N k : ℕ) * (4 / 5 : ℝ) ^ (k - x)

/-- **The bottleneck's own draw (Section 8, after Proposition 8.5).** Drawn without replacement from `95` seats, of
which `19` (a fifth) or `48` (half) belong to the new level, a panel of ten seats lets the flaw pass with chance
`0.1741` and `0.3507`, and a panel of twenty with `0.0300` and `0.1214`, to the digits shown; with none of them, `0.1074`
and `0.0115`. -/
theorem worked_newlevel_hyper :
    |hyperPass 0 95 10 - 1074 / 10000| ≤ 1 / 20000 ∧ |hyperPass 0 95 20 - 115 / 10000| ≤ 1 / 20000 ∧
      |hyperPass 19 95 10 - 1741 / 10000| ≤ 1 / 20000 ∧ |hyperPass 19 95 20 - 300 / 10000| ≤ 1 / 20000 ∧
      |hyperPass 48 95 10 - 3507 / 10000| ≤ 1 / 20000 ∧ |hyperPass 48 95 20 - 1214 / 10000| ≤ 1 / 20000 := by
  sorry

/-- **Routing part of the work (Section 6, Proposition 6.1 part 4, with `Veil.Routing.routed_independent` and
`routed_any`).** Routing `1/20` of the units to a change with `u_p = 10⁻⁷`, the rest staying at `u₀ = 10⁻⁵`'s
certified policy charged `u_p`: by an independent draw it costs `(19/20)·10⁻⁷ + 10⁻⁵/20 = 5.95·10⁻⁷` a unit, and under
any route `10⁻⁷ + 10⁻⁵/20 = 6.0·10⁻⁷`. -/
theorem worked_routing :
    (19 / 20 : ℝ) * (1 / 10 ^ 7) + 1 / 20 * (1 / 10 ^ 5) = 119 / 200000000 ∧
      (1 / 10 ^ 7 : ℝ) + 1 / 20 * (1 / 10 ^ 5) = 3 / 5000000 := by
  sorry

/-- **Exposure and timely completions (Section 3).** Two units shared by group A (one completion a unit) and group B
(one half): equal exposure gives completions `1` and `1/2`; the greatest common floor on completions,
`K/Σ 1/q_i = 2/3`, gives exposures `2/3` and `4/3` and each group `2/3`; and the deliberate term at `m = 1` is `γ` times
`Top_1`, which is `1` under equal exposure and `4/3` under the floor on completions. -/
theorem worked_completions :
    (2 : ℝ) / ∑ i : Fin 2, 1 / (![1, 1 / 2] : Fin 2 → ℝ) i = 2 / 3 ∧
      (fun i : Fin 2 => (![1, 1 / 2] : Fin 2 → ℝ) i * 1) = ![1, 1 / 2] ∧
      (fun i : Fin 2 => (2 / 3 : ℝ) / (![1, 1 / 2] : Fin 2 → ℝ) i) = ![2 / 3, 4 / 3] ∧
      (fun i : Fin 2 => (![1, 1 / 2] : Fin 2 → ℝ) i * (![2 / 3, 4 / 3] : Fin 2 → ℝ) i) = ![2 / 3, 2 / 3] ∧
      ∑ i : Fin 2, (![2 / 3, 4 / 3] : Fin 2 → ℝ) i = 2 ∧
      topSum 1 (fun _ : Fin 2 => (1 : ℝ)) = 1 ∧ topSum 1 (![2 / 3, 4 / 3] : Fin 2 → ℝ) = 4 / 3 := by
  sorry

/-- **The caption of the `Top_m` figure (Section 6).** On `D = (10, 3, 3)` with `K = 6`, the proportional rule's
exposures `(6/13)·D` have least `18/13` and total `96/13`, which is `7.38` to the digits shown; the common cap `3`
serves `(3, 3, 3)`, whose least is `3`. (`Veil.Worked.worked_proportional` has `Top_2`, `6/13`, `96/13` and `9`.) -/
theorem worked_topm_caption :
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 3 => 6 / 13 * (![10, 3, 3] : Fin 3 → ℝ) i) = 18 / 13 ∧
      ∑ i : Fin 3, 6 / 13 * (![10, 3, 3] : Fin 3 → ℝ) i = 96 / 13 ∧ |(96 / 13 : ℝ) - 738 / 100| ≤ 1 / 200 ∧
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 3 => min ((![10, 3, 3] : Fin 3 → ℝ) i) 3) = 3 := by
  sorry

open Real in
/-- **The first-round costs of all levels (Section 8, after Proposition 8.6).** With `866·i²` draws graded before level
`i`, at Section 10's work `W` (`29.04`), `γ = 1/1000` and `m/n = 6/100`, the first-round costs `γ·(m/n)·W·β(866·i²)`
of all levels `i ≥ 1` have a finite sum, `2.9·10⁻⁵` to the digits shown. -/
theorem worked_levels_sum :
    Summable (fun i : ℕ => 1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) *
      Levels.zeroBound (1 / 6000) (866 * (i + 1) ^ 2)) ∧
    |∑' i : ℕ, 1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) *
      Levels.zeroBound (1 / 6000) (866 * (i + 1) ^ 2) - (29 / 1000000 : ℝ)| ≤ 1 / 2000000 := by
  sorry

end Veil.LevelsII
