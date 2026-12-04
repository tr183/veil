/-
veil: wrongful findings over an honest party's life (Proposition 7.15(b), Section 7; branches, Section 15.4). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Lifetime_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
The model is `Veil.Removal`'s tree: at each history (newest outcome first) a nonnegative `law` on the next round's
outcome, which may depend on everything seen. An outcome records the trials the honest party faces in that round (`nt`,
over whichever identity it holds then) and whether a wrongful finding is made against it (`found`). The cap, exit at the
cap and return as a newcomer are part of the law, so a statement that holds for every law holds whatever the cap.
Proposition 7.15(a) and (c) are in the package (`Veil.tail_antitone`, `expected_charge_le`,
`Veil.binomial_lower_tail_tendsto_zero`).
-/
import Veil.Removal

open scoped BigOperators

namespace Veil.Lifetime

open Veil

variable {α : Type} [Fintype α]

/-- **Proposition 7.15(b).** If in every reachable round the chance of a wrongful finding is at most `w` times the
expected number of trials in that round, given the past (each trial finds against the party wrongly with chance at most
`w` given the past, summed over the round's trials), then over the party's first `t` rounds the chance of a wrongful
finding is at most `w·E[N_t]`, with `N_t` the trials in those rounds over all the identities it holds in turn, whatever
the cap. -/
theorem lifetime_wrongful (law : List α → α → ℝ) (found : List α → α → Bool) (nt : List α → α → ℝ) (w : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x)
    (hround : ∀ h, raceReach law h →
      ∑ x, law h x * (if found h x then 1 else 0) ≤ w * ∑ x, law h x * nt h x) (t : ℕ) :
    firstHarm law found t [] ≤ w * expTotal law nt t [] := by
  have h1 := firstHarm_le_expTotal law found (fun h x => if found h x then 1 else 0) hlaw0
    (fun h x => by split_ifs <;> norm_num) (fun h x hx => by simp [hx]) t []
  have h2 := expTotal_ratio_le law (fun h x => if found h x then 1 else 0) nt w 1 hlaw0
    (fun h hh => by rw [one_mul]; exact hround h hh) t [] trivial
  linarith

/-- (helper) Under a nonnegative law that sums to one, if the expected value of `f` in the round after every reachable
history with `i` rounds behind it is at most `r i`, the expected total of `f` over the next `n` rounds from a
reachable history `h` is at most `r |h| + … + r (|h| + n − 1)`. No sign is asked of `f` or of `r`. -/
theorem expTotal_le_rate (law : List α → α → ℝ) (f : List α → α → ℝ) (r : ℕ → ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1)
    (hrate : ∀ h, raceReach law h → ∑ x, law h x * f h x ≤ r h.length) :
    ∀ n h, raceReach law h → expTotal law f n h ≤ ∑ i ∈ Finset.range n, r (h.length + i) := by
  intro n
  induction n with
  | zero =>
    intro h _
    simp [expTotal]
  | succ n ih =>
    intro h hh
    have e1 : expTotal law f (n + 1) h =
        ∑ x, law h x * f h x + ∑ x, law h x * expTotal law f n (x :: h) := by
      rw [expTotal, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    have e2 : ∑ x, law h x * expTotal law f n (x :: h) ≤ ∑ i ∈ Finset.range n, r (h.length + 1 + i) := by
      calc ∑ x, law h x * expTotal law f n (x :: h)
          ≤ ∑ x, law h x * ∑ i ∈ Finset.range n, r (h.length + 1 + i) := by
            apply Finset.sum_le_sum
            intro x _
            rcases (hlaw0 h x).eq_or_lt with h0 | hpos
            · rw [← h0]; simp
            · have hx := ih (x :: h) ⟨hh, hpos⟩
              simp only [List.length_cons] at hx
              exact mul_le_mul_of_nonneg_left hx (hlaw0 h x)
        _ = ∑ i ∈ Finset.range n, r (h.length + 1 + i) := by rw [← Finset.sum_mul, hlaw1 h, one_mul]
    have e3 : ∑ i ∈ Finset.range n, r (h.length + (i + 1)) = ∑ i ∈ Finset.range n, r (h.length + 1 + i) :=
      Finset.sum_congr rfl (fun i _ => by rw [add_assoc, add_comm 1 i])
    rw [e1, Finset.sum_range_succ', e3, add_zero]
    linarith [hrate h hh]

/-- **The protection is a rate.** Under the premises of `lifetime_wrongful`, with the law summing to one, `w ≥ 0`,
`nt ≥ 0`, and the expected trials of the round after every reachable history with `i` rounds behind it at most `r_i`
(the rate of referral), the chance of a wrongful finding within `t` rounds is at most `w·(r_0 + … + r_{t−1})`; at a
constant rate `r_H` it is at most `w·r_H·t`. A promise over the whole life is kept when `Σ_t w·r_{H,t}` converges. -/
theorem lifetime_rate (law : List α → α → ℝ) (found : List α → α → Bool) (nt : List α → α → ℝ) (w : ℝ)
    (r : ℕ → ℝ) (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hw : 0 ≤ w)
    (hnt : ∀ h x, 0 ≤ nt h x)
    (hround : ∀ h, raceReach law h →
      ∑ x, law h x * (if found h x then 1 else 0) ≤ w * ∑ x, law h x * nt h x)
    (hrate : ∀ h, raceReach law h → ∑ x, law h x * nt h x ≤ r h.length) (t : ℕ) :
    firstHarm law found t [] ≤ w * ∑ i ∈ Finset.range t, r i := by
  clear hnt
  have h1 := lifetime_wrongful law found nt w hlaw0 hround t
  have h2 := expTotal_le_rate law nt r hlaw0 hlaw1 hrate t [] trivial
  simp only [List.length_nil, zero_add] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hw
  linarith

/-- **Branches, worked (Section 15.4).** A charge to a branch is a charge to each member. At a trial's wrongful chance
`w = 1.376 × 10⁻⁴`, a branch of ten is charged wrongly with chance at most `10·w`, which is `1.4 × 10⁻³` (as is the
chance `1 − (1 − w)^10` with independent members), and a branch of fifty with `50·w`, which is `6.9 × 10⁻³` (as is
`1 − (1 − w)^50`); so `ε_W = 1/100` allows the first seven such trials (`7·10·w ≤ ε_W < 8·10·w`) and the second one
(`50·w ≤ ε_W < 2·50·w`). -/
theorem worked_branch_trials (w : ℝ) (hw : w = 1376 / 10 ^ 7) :
    |10 * w - 14 / 10000| ≤ 1 / 20000 ∧ |1 - (1 - w) ^ 10 - 14 / 10000| ≤ 1 / 20000 ∧
      |50 * w - 69 / 10000| ≤ 1 / 20000 ∧ |1 - (1 - w) ^ 50 - 69 / 10000| ≤ 1 / 20000 ∧
      7 * (10 * w) ≤ 1 / 100 ∧ (1 / 100 : ℝ) < 8 * (10 * w) ∧
      50 * w ≤ 1 / 100 ∧ (1 / 100 : ℝ) < 2 * (50 * w) := by
  subst hw
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num

end Veil.Lifetime
