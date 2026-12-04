/-
veil: configurations of different potency, ancestry from several lineages, and shared components (Section 6). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Ancestry.lean` repeats every definition and statement word for word.
The package already holds `Top_m` and its facts (`Veil.TopSum`), Propositions 6.1 to 6.3 (`Veil.Caps`, `Veil.TopSum`,
`Veil.Checks`), work fixed to lineages, the weighted budget and the LP form at the `m`-th exposure (`Veil.Draws`), and
the worked caps with one adversarial lineage (`Veil.Worked.worked_lineage`); `Veil.Levers` states the first part of
Proposition 6.5. This module states Proposition 6.4 (the least potent configuration) in full; Proposition 6.6 (ancestry
from several lineages); the form the round's program keeps with lineages; the union bound over several kinds of shared
component; the leximin allocation with a jurisdiction term; the parts of Proposition 6.5 not in `Veil.Levers`; and the
section's worked numbers. `topSum` is that of `Veil.TopSum`.
-/
import Veil.TopSum

open scoped BigOperators

namespace Veil.Ancestry

open Veil

/-! ## Proposition 6.4 (the least potent configuration) -/

/-- **Proposition 6.4, the deliberate term.** Cap every party's exposure at `θ ≥ 0` on the main configuration and at
`θ_F ≥ 0` on a configuration `F`, with certified charges `c, c_F ≥ 0` a unit. Whatever the parties state, an adversary
holding a set `A` of at most `m` parties controls deliberate hazard `Σ_{p∈A} (c·e_p + c_F·e^F_p)` at most
`m·(c·θ + c_F·θ_F)`. -/
theorem least_potent_deliberate {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (c cF θ θF : ℝ) (hc : 0 ≤ c)
    (hcF : 0 ≤ cF) (hθ : 0 ≤ θ) (hθF : 0 ≤ θF) (e eF : ι → ℝ) (he : ∀ p, e p ≤ θ) (heF : ∀ p, eF p ≤ θF)
    (A : Finset ι) (hA : A.card ≤ m) :
    ∑ p ∈ A, (c * e p + cF * eF p) ≤ m * (c * θ + cF * θF) := by
  sorry

/-- **Proposition 6.4, the round within its allotment.** Parties state demands `D_p` on the main configuration and
`D^F_p` on `F` and are served `min(D_p, θ)` and `min(D^F_p, θ_F)`; their records are `u_p` and `u_{F,p}`. If
`m·(c·θ + c_F·θ_F) + Σ_p (u_p·min(D_p, θ) + u_{F,p}·min(D^F_p, θ_F)) ≤ a`, then for every coalition `A` of at most `m`
parties the deliberate hazard it controls plus the parties' own hazard is within the allotment `a`. -/
theorem least_potent_within {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (c cF θ θF a : ℝ) (hc : 0 ≤ c)
    (hcF : 0 ≤ cF) (hθ : 0 ≤ θ) (hθF : 0 ≤ θF) (u uF D DF : ι → ℝ)
    (hbudget : m * (c * θ + cF * θF) + ∑ p, (u p * min (D p) θ + uF p * min (DF p) θF) ≤ a)
    (A : Finset ι) (hA : A.card ≤ m) :
    ∑ p ∈ A, (c * min (D p) θ + cF * min (DF p) θF) + ∑ p, (u p * min (D p) θ + uF p * min (DF p) θF) ≤ a := by
  sorry

/-- **Proposition 6.4, the price of a unit of the common level.** When demand does not bind, `D_p ≥ θ` and `D^F_p ≥ θ_F`
for every party, the left side of the allotment condition is `θ·(c·m + U) + θ_F·(c_F·m + U_F)`, with `U = Σ_p u_p` and
`U_F = Σ_p u_{F,p}`: a unit of the common level costs `c·m + U` on the main configuration and `c_F·m + U_F` on `F`. -/
theorem least_potent_unit_cost {ι : Type} [Fintype ι] (m : ℕ) (c cF θ θF : ℝ) (u uF D DF : ι → ℝ)
    (hD : ∀ p, θ ≤ D p) (hDF : ∀ p, θF ≤ DF p) :
    m * (c * θ + cF * θF) + ∑ p, (u p * min (D p) θ + uF p * min (DF p) θF) =
      θ * (c * m + ∑ p, u p) + θF * (cF * m + ∑ p, uF p) := by
  sorry

/-- **The least potent configuration, worked.** In the round of Section 10 (`m = 6`, allotment `a = 9/100000`, ninety
records at `10⁻⁷` and ten at `10⁻⁵`, demand `1` a party, `c = γ·ῑ` with two authorizers), let `F` have a tenth of the
potency and three authorizers, `c_F = (γ/10)·(s + (1 − s)·ρ_A^3)`: `c_F` is `1.36·10⁻⁶` to the digits shown. With the
same records on `F`, every party is served `a/(c_F·m + U) = 0.768` when `F` can do all of the work; when it can do half
of each party's work, that half is served on `F` at cost `(1/2)·(c_F·m + U)` and the rest at the main configuration's
cap from what is left, `1/2 + min(1/2, (a − (1/2)(c_F·m + U))/(c·m + U)) = 0.601`; with no record on `F`, every party at
`u₀ = 10⁻⁵`, `a/(c_F·m + 100·u₀) = 0.089` (each to the digits shown). -/
theorem worked_configurations (c cF U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hcF : cF = 1 / 1000 / 10 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |cF - 136 / 100000000| ≤ 1 / 200000000 ∧
      |a / (cF * 6 + U) - 768 / 1000| ≤ 1 / 2000 ∧
      1 / 2 * (cF * 6 + U) ≤ a ∧
      |1 / 2 + min (1 / 2) ((a - 1 / 2 * (cF * 6 + U)) / (c * 6 + U)) - 601 / 1000| ≤ 1 / 2000 ∧
      |a / (cF * 6 + 100 * (1 / 10 ^ 5)) - 89 / 1000| ≤ 1 / 2000 := by
  sorry

/-! ## Proposition 6.6 (ancestry from several lineages) -/

/-- `σ_r = 1 − C(n_L − m_L, r)/C(n_L, r)`: the share of the work of configurations with `r` sources among `n_L`
lineages that `m_L` lineages drawn at random reach, on average. -/
noncomputable def sigmaShare (nL mL r : ℕ) : ℝ := 1 - ((nL - mL).choose r : ℝ) / (nL.choose r : ℝ)

/-- **Proposition 6.6(a), some lineages reach the average share.** Configurations `κ` (a finite type) carry work `E κ`
and derive from source sets `src κ` of the `n_L` lineages; an adversary holding a set `M` of lineages controls the work
of every configuration with a source in `M`. Whatever the routing, some set of exactly `m_L ≤ n_L` lineages controls at
least `Σ_κ σ_{r_κ}·E κ`, with `r_κ = |src κ|`. -/
theorem ancestry_lower {K : Type} [Fintype K] (nL mL : ℕ) (hmL : mL ≤ nL) (src : K → Finset (Fin nL))
    (E : K → ℝ) :
    ∃ M : Finset (Fin nL), M.card = mL ∧
      ∑ κ, sigmaShare nL mL (src κ).card * E κ ≤ ∑ κ, (if (src κ ∩ M).Nonempty then E κ else 0) := by
  sorry

/-- **Proposition 6.6(a), even routing.** If work `W` is routed evenly over the sets of `r ≤ n_L` lineages,
`W/C(n_L, r)` on each, every set `M` of exactly `m_L` lineages controls exactly `σ_r·W`. -/
theorem ancestry_even (nL mL r : ℕ) (hr : r ≤ nL) (W : ℝ) (M : Finset (Fin nL)) (hM : M.card = mL) :
    ∑ S ∈ (Finset.univ : Finset (Fin nL)).powersetCard r,
        (if (S ∩ M).Nonempty then W / (nL.choose r : ℝ) else 0) = sigmaShare nL mL r * W := by
  sorry

/-- **Proposition 6.6(b), bounds on the share.** For `m_L ≤ n_L` and `r ≤ n_L`: `1 − (1 − m_L/n_L)^r ≤ σ_r ≤ r·m_L/n_L`.
-/
theorem sigma_bounds (nL mL r : ℕ) (hmL : mL ≤ nL) (hr : r ≤ nL) :
    1 - (1 - (mL : ℝ) / nL) ^ r ≤ sigmaShare nL mL r ∧ sigmaShare nL mL r ≤ r * (mL : ℝ) / nL := by
  sorry

/-- **Proposition 6.6(b), one lineage that may be adversarial.** With `m_L = 1`, `σ_r = r/n_L` for `r ≤ n_L`: a
configuration with `r` sources counts `r` times. -/
theorem sigma_one (nL r : ℕ) (hr : r ≤ nL) : sigmaShare nL 1 r = r / nL := by
  sorry

/-- **Proposition 6.6(c), with parties: the lower bound.** Parties `p` route work `ρ p κ` to configurations `κ`, each
derived from `r` of the `n_L` lineages; `E p = Σ_κ ρ p κ`. An adversary holding a set `A` of parties and a set `M` of
lineages controls the work of its parties and the work of the other parties on configurations with a source in `M`.
Whatever the routing, some `A` of exactly `m ≤ n` parties and `M` of exactly `m_L ≤ n_L` lineages control at least
`(1 − σ_r)·Top_m(E) + σ_r·Σ_p E p`. -/
theorem ancestry_parties_lower {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] (nL mL r m : ℕ)
    (hmL : mL ≤ nL) (hm : m ≤ Fintype.card ι) (src : K → Finset (Fin nL)) (hsrc : ∀ κ, (src κ).card = r)
    (ρ : ι → K → ℝ) :
    ∃ A : Finset ι, A.card = m ∧ ∃ M : Finset (Fin nL), M.card = mL ∧
      (1 - sigmaShare nL mL r) * topSum m (fun p => ∑ κ, ρ p κ) + sigmaShare nL mL r * ∑ p, ∑ κ, ρ p κ ≤
        ∑ p, ∑ κ, (if p ∈ A ∨ (src κ ∩ M).Nonempty then ρ p κ else 0) := by
  sorry

/-- **Proposition 6.6(c), even routing attains it.** If every party's work `E p ≥ 0` is routed evenly over the sets of
`r ≤ n_L` lineages, `E p/C(n_L, r)` on each, the routing carries all of it, and an adversary holding any set `A` of at
most `m ≤ n` parties and any set `M` of at most `m_L` lineages controls at most `(1 − σ_r)·Top_m(E) + σ_r·Σ_p E p`. -/
theorem ancestry_parties_even {ι : Type} [Fintype ι] [DecidableEq ι] (nL mL r m : ℕ) (hr : r ≤ nL)
    (hm : m ≤ Fintype.card ι) (E : ι → ℝ) (hE : ∀ p, 0 ≤ E p) (A : Finset ι) (hA : A.card ≤ m)
    (M : Finset (Fin nL)) (hM : M.card ≤ mL) :
    (∀ p, ∑ _S ∈ (Finset.univ : Finset (Fin nL)).powersetCard r, E p / (nL.choose r : ℝ) = E p) ∧
      ∑ p, ∑ S ∈ (Finset.univ : Finset (Fin nL)).powersetCard r,
          (if p ∈ A ∨ (S ∩ M).Nonempty then E p / (nL.choose r : ℝ) else 0) ≤
        (1 - sigmaShare nL mL r) * topSum m E + sigmaShare nL mL r * ∑ p, E p := by
  sorry

/-- **Ancestry, worked.** In the round of Section 10 (as in `worked_configurations`), with work moving freely and one
lineage that may be adversarial, a share `σ` of everyone's work gives the common cap `a/(c·(1 − σ)·m + U + c·σ·n)`,
`n = 100`, and `σ = r/n_L` for `r` sources (`sigma_one`). With two and three sources the cap is `0.1441` and `0.1151`
among twenty lineages, `0.0574` and `0.0409` among five, and `0.2414` and `0.2226` among a hundred (to the digits shown;
one source is `Veil.Worked.worked_lineage`). Keeping the cap within `10%` of `θ* = a/(c·m + U)` takes `92` lineages with
one source and `183` with two; within `5%`, `193` and `386`. -/
theorem worked_ancestry (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |a / (c * (1 - 2 / 20) * 6 + U + c * (2 / 20) * 100) - 1441 / 10000| ≤ 1 / 20000 ∧
      |a / (c * (1 - 3 / 20) * 6 + U + c * (3 / 20) * 100) - 1151 / 10000| ≤ 1 / 20000 ∧
      |a / (c * (1 - 2 / 5) * 6 + U + c * (2 / 5) * 100) - 574 / 10000| ≤ 1 / 20000 ∧
      |a / (c * (1 - 3 / 5) * 6 + U + c * (3 / 5) * 100) - 409 / 10000| ≤ 1 / 20000 ∧
      |a / (c * (1 - 2 / 100) * 6 + U + c * (2 / 100) * 100) - 2414 / 10000| ≤ 1 / 20000 ∧
      |a / (c * (1 - 3 / 100) * 6 + U + c * (3 / 100) * 100) - 2226 / 10000| ≤ 1 / 20000 ∧
      (∀ L : ℕ, 1 ≤ L →
        (9 / 10 * (a / (c * 6 + U)) ≤ a / (c * (1 - 1 / (L : ℝ)) * 6 + U + c * (1 / (L : ℝ)) * 100) ↔ 92 ≤ L)) ∧
      (∀ L : ℕ, 1 ≤ L →
        (9 / 10 * (a / (c * 6 + U)) ≤ a / (c * (1 - 2 / (L : ℝ)) * 6 + U + c * (2 / (L : ℝ)) * 100) ↔ 183 ≤ L)) ∧
      (∀ L : ℕ, 1 ≤ L →
        (19 / 20 * (a / (c * 6 + U)) ≤ a / (c * (1 - 1 / (L : ℝ)) * 6 + U + c * (1 / (L : ℝ)) * 100) ↔ 193 ≤ L)) ∧
      (∀ L : ℕ, 1 ≤ L →
        (19 / 20 * (a / (c * 6 + U)) ≤ a / (c * (1 - 2 / (L : ℝ)) * 6 + U + c * (2 / (L : ℝ)) * 100) ↔
          386 ≤ L)) := by
  sorry

/-! ## Lineages and shared components, after Proposition 6.3 -/

/-- **The round's program keeps its form.** When work moves freely among `n_L` lineages, `m_L` of them possibly
adversarial, the deliberate term `c(1 − m_L/n_L)·Top_m(e) + (c·m_L/n_L)·Σ_p e_p` plus the parties' own hazard
`Σ_p u_p e_p` is the round's hazard with `c(1 − m_L/n_L)` for `c` and `u_p + c·m_L/n_L` for `u_p`; with `c ≥ 0` and
`m_L ≤ n_L` the new charge is nonnegative; and when every lineage may be adversarial (`m_L = n_L > 0`) the deliberate
term is `c` times all the work. -/
theorem lineage_program_form {ι : Type} [Fintype ι] [DecidableEq ι] (m nL mL : ℕ) (c : ℝ) (u e : ι → ℝ) :
    (c * (1 - (mL : ℝ) / nL) * topSum m e + c * ((mL : ℝ) / nL) * ∑ p, e p + ∑ p, u p * e p =
        c * (1 - (mL : ℝ) / nL) * topSum m e + ∑ p, (u p + c * ((mL : ℝ) / nL)) * e p) ∧
      (0 ≤ c → mL ≤ nL → 0 ≤ c * (1 - (mL : ℝ) / nL)) ∧
      (0 < nL → mL = nL →
        c * (1 - (mL : ℝ) / nL) * topSum m e + c * ((mL : ℝ) / nL) * ∑ p, e p = c * ∑ p, e p) := by
  sorry

/-- **Several kinds of shared component add a term each, by the union bound.** Work items `w` (a finite type) carry work
`x w ≥ 0`; item `w` is run by party `party w` and on unit `unit k w` of each kind `k` of shared component (`K` kinds:
lineages, tools, evaluators, jurisdictions, …; kind `k`'s units form a finite type `U k`). An adversary holding a set
`A` of at most `m ≤ n` parties and, for each kind `k`, a set `S k` of at most `m_k` of its units (`m_k` at most their
number) controls every item run by one of its parties or on one of its units. That work is at most
`Top_m(E) + Σ_k Top_{m_k}(E^k)`, with `E` the parties' totals and `E^k` the totals of kind `k`'s units. -/
theorem shared_kinds_le {ι Wk : Type} [Fintype ι] [DecidableEq ι] [Fintype Wk] {K : ℕ} {U : Fin K → Type}
    [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] (party : Wk → ι) (unit : (k : Fin K) → Wk → U k)
    (x : Wk → ℝ) (hx : ∀ w, 0 ≤ x w) (m : ℕ) (mk : Fin K → ℕ) (hm : m ≤ Fintype.card ι)
    (hmk : ∀ k, mk k ≤ Fintype.card (U k)) (A : Finset ι) (hA : A.card ≤ m) (S : (k : Fin K) → Finset (U k))
    (hS : ∀ k, (S k).card ≤ mk k) :
    ∑ w ∈ Finset.univ.filter (fun w => party w ∈ A ∨ ∃ k, unit k w ∈ S k), x w ≤
      topSum m (fun p => ∑ w ∈ Finset.univ.filter (fun w => party w = p), x w) +
        ∑ k, topSum (mk k) (fun v => ∑ w ∈ Finset.univ.filter (fun w => unit k w = v), x w) := by
  sorry

/-- The round's certified hazard with a term for jurisdictions: `c·(Top_m(e) + Top_{m_J}(e^J)) + Σ_p u_p·e_p`, where
`e^J j = Σ_{p hosted by j} e_p`. -/
noncomputable def hazardJ {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] (host : ι → J)
    (m mJ : ℕ) (c : ℝ) (u e : ι → ℝ) : ℝ :=
  c * (topSum m e + topSum mJ (fun j => ∑ p ∈ Finset.univ.filter (fun p => host p = j), e p)) + ∑ p, u p * e p

/-- **With a jurisdiction term the leximin allocation is still the cap.** Section 6 says that the program with this term
keeps a common cap as its leximin solution, and this statement is that claim. Let `c > 0`, every `u_p ≥ 0`, `0 < m ≤ n`,
and let the cap `θ` be tight: at least every demand, or `hazardJ (min(D, θ)) = a`. Every allocation `e ≠ min(D, θ)` with
`0 ≤ e ≤ D` within the allotment is leximin-worse: its exposures, sorted from the least up, are lexicographically below
those of `min(D, θ)`. -/
theorem jurisdiction_cap_leximin {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (host : ι → J) (m mJ : ℕ) (c a θ : ℝ) (u D e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι)
    (htight : (∀ q, D q ≤ θ) ∨ hazardJ host m mJ c u (fun p => min (D p) θ) = a)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazardJ host m mJ c u e ≤ a)
    (hne : e ≠ fun p => min (D p) θ) :
    List.Lex (· < ·) ((Finset.univ.val.map e).sort (· ≤ ·))
      ((Finset.univ.val.map fun p => min (D p) θ).sort (· ≤ ·)) := by
  sorry

/-- **Jurisdictions, worked.** In the round of Section 10 (as in `worked_configurations`), one state that may compel the
parties it hosts and hosts `h` of the `100` parties adds `c·h·θ` at a common level `θ`, so the cap is
`a/(c·(m + h) + U)`: `0.111` for `h = 15` and `0.032` for `h = 75`, against `θ* = a/(c·m + U) = 0.290`; and a regime
that kept the cap at `θ*` would spend `θ*·(c·(m + h) + U)/a`, `2.6` and `9.1` times its allotment (to the digits shown).
-/
theorem worked_jurisdiction (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |a / (c * 6 + U) - 290 / 1000| ≤ 1 / 2000 ∧
      |a / (c * (6 + 15) + U) - 111 / 1000| ≤ 1 / 2000 ∧
      |a / (c * (6 + 75) + U) - 32 / 1000| ≤ 1 / 2000 ∧
      |a / (c * 6 + U) * (c * (6 + 15) + U) / a - 26 / 10| ≤ 1 / 20 ∧
      |a / (c * 6 + U) * (c * (6 + 75) + U) / a - 91 / 10| ≤ 1 / 20 := by
  sorry

/-- **No discount by depth, worked.** In the round of Section 10, the adversarial lineage among twenty derives twenty
configurations that a rule counts as new lineages: the rule sets the cap for one adversarial lineage among forty,
`θ' = a/(c(1 − 1/40)·m + U + c·(1/40)·n)`, while the lineage holds twenty-one of the forty, so the certified hazard at
`θ'` is `θ'·(c(1 − 21/40)·m + U + c·(21/40)·n)`, `5.05` times the allotment (to the digits shown). A charge `ω^d` of the
origin's term with `ω = 4/5` at `d = 20` understates it by the factor `(5/4)^20`, `87` to the nearest whole number. -/
theorem worked_depth (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |a / (c * (1 - 1 / 40) * 6 + U + c * (1 / 40) * 100) * (c * (1 - 21 / 40) * 6 + U + c * (21 / 40) * 100) / a -
        505 / 100| ≤ 1 / 200 ∧
      |(1 : ℝ) / (4 / 5) ^ 20 - 87| ≤ 1 / 2 := by
  sorry

/-! ## Effects charged at every party; the parts of Proposition 6.5 not in `Veil.Levers` -/

/-- **Proposition 6.5, beyond the lineage term.** For a class with exposures `e ≥ 0` and `c ≥ 0`, the deliberate term
charged with `m = n`, `c·Σ_p e_p`, is at least the deliberate term of Proposition 6.3,
`c(1 − m_L/n_L)·Top_m(e) + (c·m_L/n_L)·Σ_p e_p`, for every `m` and every `m_L ≤ n_L`. (That it is at least
`c·Top_{m'}(e)` is `Veil.Levers.subset_sum_le_total`.) -/
theorem class_term_ge_lineage {ι : Type} [Fintype ι] [DecidableEq ι] (m nL mL : ℕ) (hmL : mL ≤ nL) (c : ℝ)
    (hc : 0 ≤ c) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) :
    c * (1 - (mL : ℝ) / nL) * topSum m e + c * ((mL : ℝ) / nL) * ∑ p, e p ≤ c * ∑ p, e p := by
  sorry

/-- **Proposition 6.5, the class's common cap.** When a class charged at every party is served alone from an allotment
`a` at a common level `θ`, its certified hazard is `c·Top_n(θ) + Σ_p u_p·θ`, `n` the number of parties, and it is within
`a` exactly when `θ ≤ a/(c·n + U)`, `U = Σ_p u_p`, provided `c·n + U > 0`. -/
theorem class_cap {ι : Type} [Fintype ι] [DecidableEq ι] (c a θ : ℝ) (u : ι → ℝ)
    (hpos : 0 < c * Fintype.card ι + ∑ p, u p) :
    c * topSum (Fintype.card ι) (fun _ : ι => θ) + ∑ p, u p * θ ≤ a ↔
      θ ≤ a / (c * Fintype.card ι + ∑ p, u p) := by
  sorry

/-- **Coalitions beyond the count, and a class charged at every party, worked.** In the round of Section 10, at the
common cap `θ* = a/(c·m + U)`, `m = 6`, a true coalition of `m'` parties makes the certified hazard `θ*·(c·m' + U)`:
`1.54` times the allotment for `m' = 11` and `5.86` times for `m' = 51`. A class charged at every party has the common
level `a/(c·n + U) = 0.0260`, work `2.60`, which is `0.090` of the work at `m = 6`; a class that is a share `f` of every
party's demand, served at the common cap, takes `f·θ*·(c·n + U)/a` of the allotment when charged at every party, against
`f·θ*·(c·m + U)/a = f` at `m`: `0.112` instead of `0.010` for `f = 1%`, and `1.116` for `f = 10%` (each to the digits
shown). -/
theorem worked_class (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |a / (c * 6 + U) * (c * 11 + U) / a - 154 / 100| ≤ 1 / 200 ∧
      |a / (c * 6 + U) * (c * 51 + U) / a - 586 / 100| ≤ 1 / 200 ∧
      |a / (c * 100 + U) - 260 / 10000| ≤ 1 / 20000 ∧
      |100 * (a / (c * 100 + U)) - 260 / 100| ≤ 1 / 200 ∧
      |(100 * (a / (c * 100 + U))) / (100 * (a / (c * 6 + U))) - 90 / 1000| ≤ 1 / 2000 ∧
      |1 / 100 * (a / (c * 6 + U)) * (c * 100 + U) / a - 112 / 1000| ≤ 1 / 2000 ∧
      1 / 100 * (a / (c * 6 + U)) * (c * 6 + U) / a = 1 / 100 ∧
      |1 / 10 * (a / (c * 6 + U)) * (c * 100 + U) / a - 1116 / 1000| ≤ 1 / 2000 := by
  sorry

end Veil.Ancestry
