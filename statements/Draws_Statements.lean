/-
veil: drawing authorizers, lineages, and the LP form of Top_m (Sections 6 and 7). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Draws.lean` repeats every definition and statement word for word.
`draw_without_replacement_le` bounds a panel drawn without replacement by independent draws in the case in which every
honest seat passes independently with one common chance; the general case is the paper's Proposition 7.3, a bound in the
chances that distinct seats pass plants, which is in `Veil.Panels` (release 10). Section 7 also gives an example of a drawing rule
that is much worse. Section 6 gives the deliberate term when work cannot move between lineages, and says that with every
lineage possibly adversarial the round is a weighted budget whose leximin allocation is the common cap; and it names the
`m`-th largest exposure as a minimizer of the linear-programming form of `Top_m`. `topSum` is that of `Veil.TopSum`.
-/
import Veil.TopSum

open scoped BigOperators

namespace Veil.Draws

/-- **Drawing without replacement, when honest seats pass independently with a common chance (Section 7, "The draw").**
A pool of `N` seats, `S ≤ N` of them adversarial; a panel of `k ≤ N` seats is drawn uniformly without replacement, so it
holds `j` adversarial seats with chance `C(S, j)·C(N − S, k − j)/C(N, k)`. Adversarial seats pass the attempt; honest
ones pass it independently, each with chance `θ ∈ [0, 1]`, given the round's state. All `k` pass with chance at most
`(S/N + (1 − S/N)·θ)^k`, the chance under `k` independent draws at the adversarial share `S/N`. This covers only the
case in which honest seats pass independently with a common chance `θ`. It is not the paper's Proposition 7.3, which
covers the general case (a bound in the chances `π_j` that `j` distinct seats pass a plant, with
`q̄_k = A/(N' − k + 1)`) and is `Veil.Panels.draws_le`; the paper notes that estimates for distinct seats can break the
bound of Proposition 7.2 for panels that mix honest and adversarial seats. -/
theorem draw_without_replacement_le (N S k : ℕ) (θ : ℝ) (hS : S ≤ N) (hk : k ≤ N) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∑ j ∈ Finset.range (k + 1),
        ((S.choose j : ℝ) * ((N - S).choose (k - j) : ℝ) / (N.choose k : ℝ)) * θ ^ (k - j) ≤
      ((S : ℝ) / N + (1 - (S : ℝ) / N) * θ) ^ k := by
  sorry

/-- **Other drawing rules can do much worse (Section 7, after Proposition 7.3).** A pool of `100` seats held by `20`
captured units of one seat each and `16` honest units of five. A panel of `13` that draws `13` distinct units uniformly
(of the `36`) and one seat from each has a captured majority (at least `7` captured) with chance `0.6934`; independent
draws at the captured share `1/5` give `0.0070`; uniform draws of `13` of the `100` seats give `0.0037` (to four
decimals). -/
theorem draw_example :
    |(∑ j ∈ Finset.Icc 7 13, ((20 : ℕ).choose j : ℝ) * ((16 : ℕ).choose (13 - j) : ℝ) / ((36 : ℕ).choose 13 : ℝ)) -
        6934 / 10000| ≤ 1 / 20000 ∧
      |(∑ j ∈ Finset.Icc 7 13, ((13 : ℕ).choose j : ℝ) * (1 / 5) ^ j * (4 / 5) ^ (13 - j)) - 70 / 10000| ≤
        1 / 20000 ∧
      |(∑ j ∈ Finset.Icc 7 13, ((20 : ℕ).choose j : ℝ) * ((80 : ℕ).choose (13 - j) : ℝ) / ((100 : ℕ).choose 13 : ℝ)) -
        37 / 10000| ≤ 1 / 20000 := by
  sorry

/-- **Work that cannot move between lineages (Section 6, after Proposition 6.3).** Parties `p` route fixed work
`x p l ≥ 0` to lineages `l`; party `p`'s total is `E p = Σ_l x p l` and lineage `l`'s total is `E^L l = Σ_p x p l`. An
adversary that holds a set `A` of at most `m` parties and a set `B` of at most `m_L` lineages controls the work of its
parties and the work of the other parties that runs on its lineages. For `c ≥ 0`, `m` at most the number of parties and
`m_L` at most the number of lineages, `c` times that work is at most `c·(Top_m(E) + Top_{m_L}(E^L))`. -/
theorem lineage_fixed_le {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    (x : ι → Λ → ℝ) (c : ℝ) (m mL : ℕ) (A : Finset ι) (B : Finset Λ) (hx : ∀ p l, 0 ≤ x p l) (hc : 0 ≤ c)
    (hm : m ≤ Fintype.card ι) (hmL : mL ≤ Fintype.card Λ) (hA : A.card ≤ m) (hB : B.card ≤ mL) :
    c * (∑ p ∈ A, ∑ l, x p l + ∑ l ∈ B, ∑ p ∈ Finset.univ \ A, x p l) ≤
      c * (topSum m (fun p => ∑ l, x p l) + topSum mL (fun l => ∑ p, x p l)) := by
  sorry

/-- **Every lineage possibly adversarial: a weighted budget (Section 6, after Proposition 6.3).** With `m_L = L` the
hazard of a round is `Σ_p v p·e p` with `v p = u p + c > 0`. Let `θ` be a tight cap for the allotment `a` (at least
every demand, or using the allotment exactly). Every allocation `e ≠ min(D, θ)` with `0 ≤ e ≤ D` within the allotment is
leximin-worse: its exposures, sorted from the least up, are lexicographically below those of the common cap. -/
theorem weighted_cap_leximin {ι : Type} [Fintype ι] (v D e : ι → ℝ) (a θ : ℝ) (hv : ∀ p, 0 < v p)
    (htight : (∀ q, D q ≤ θ) ∨ ∑ p, v p * min (D p) θ = a)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : ∑ p, v p * e p ≤ a) (hne : e ≠ fun p => min (D p) θ) :
    List.Lex (· < ·) ((Finset.univ.val.map e).sort (· ≤ ·))
      ((Finset.univ.val.map fun p => min (D p) θ).sort (· ≤ ·)) := by
  sorry

/-- **The `m`-th largest exposure is a minimizer of the LP form (Section 6, the linear-programming form of `Top_m`).**
For `0 < m ≤ n`, with `θ_m` the `m`-th largest exposure (the entry at index `n − m` of the exposures sorted from the
least up), `Top_m(e) = m·θ_m + Σ_p max(e p − θ_m, 0)`. (`Veil.topSum_le_lp` gives `≤` the right side at every `θ`, and
`Veil.topSum_eq_lp` that some `θ` attains it; this names the minimizer the text names.) -/
theorem topSum_eq_lp_at_mth {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (e : ι → ℝ) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) :
    topSum m e = m * ((Finset.univ.val.map e).sort (· ≤ ·)).getD (Fintype.card ι - m) 0 +
      ∑ p, max (e p - ((Finset.univ.val.map e).sort (· ≤ ·)).getD (Fintype.card ι - m) 0) 0 := by
  sorry

end Veil.Draws
