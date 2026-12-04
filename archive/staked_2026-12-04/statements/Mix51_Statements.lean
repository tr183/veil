/-
Staked Responsibility II, §10, after Proposition 51: a rule that mixes actions at random, independently of
everything before. Statements first, 4 December 2026; every proof is open (`sorry`).
The mean recursion `mseq` and `AH` are those of MapA (Proposition 51).
-/
import StakedResponsibility.MapA

open scoped BigOperators

namespace AfS.Map

noncomputable section

/-- The mean count under a fixed mixture w of actions, each action i with averaged rates a i and r i:
m₀ = B₀ and m_{t+1} = Σ_i w_i (N a_i + (1 − a_i − r_i) m_t), the step of Proposition 2 averaged over the draw. -/
def mixSeq {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (N B₀ : ℝ) : ℕ → ℝ
  | 0 => B₀
  | t + 1 => ∑ i ∈ s, w i * (N * a i + (1 - a i - r i) * mixSeq s w a r N B₀ t)

/-- **Mixing, the step:** with weights summing to 1, the averaged step is the step of Proposition 2 with the
averaged rates ā = Σ w_i a_i and r̄ = Σ w_i r_i. -/
theorem mix_step {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (N B : ℝ) (hw1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * (N * a i + (1 - a i - r i) * B) =
      N * (∑ i ∈ s, w i * a i) + (1 - (∑ i ∈ s, w i * a i) - (∑ i ∈ s, w i * r i)) * B := by
  sorry

/-- **Mixing, the mean:** with weights summing to 1, the mixture's mean count is Proposition 51's `mseq` with the
averaged rates, at every t; so Proposition 51 (a) to (c) apply to ā and r̄. -/
theorem mix_mseq {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (N B₀ : ℝ) (hw1 : ∑ i ∈ s, w i = 1) (t : ℕ) :
    mixSeq s w a r N B₀ t = mseq N (∑ i ∈ s, w i * a i) (∑ i ∈ s, w i * r i) B₀ t := by
  sorry

/-- **Mixing, the floor is a mediant:** with weights w_i ≥ 0 summing to 1 and a_i + r_i > 0 for every action with
w_i > 0, the mixture's floor ā/(ā + r̄) is at least the floor a_i/(a_i + r_i) of some action with w_i > 0 and at most
that of some action with w_j > 0. -/
theorem mix_floor_between {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (hpos : ∀ i ∈ s, 0 < w i → 0 < a i + r i) :
    (∃ i ∈ s, 0 < w i ∧
      a i / (a i + r i) ≤ (∑ j ∈ s, w j * a j) / ((∑ j ∈ s, w j * a j) + (∑ j ∈ s, w j * r j))) ∧
    (∃ i ∈ s, 0 < w i ∧
      (∑ j ∈ s, w j * a j) / ((∑ j ∈ s, w j * a j) + (∑ j ∈ s, w j * r j)) ≤ a i / (a i + r i)) := by
  sorry

/-- **Mixing, no lower floor:** under the same premises, no mixture has a floor below the least floor of the
actions it uses with positive weight. -/
theorem mix_floor_ge_best {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (hpos : ∀ i ∈ s, 0 < w i → 0 < a i + r i) (k : ℝ)
    (hk : ∀ i ∈ s, 0 < w i → k ≤ a i / (a i + r i)) :
    k ≤ (∑ j ∈ s, w j * a j) / ((∑ j ∈ s, w j * a j) + (∑ j ∈ s, w j * r j)) := by
  sorry

/-- **Mixing, the averaged rates are rates** (added after the blind read): if every action with w_i > 0 has
0 ≤ a_i, 0 ≤ r_i and a_i + r_i ≤ 1, so do ā and r̄; these are the premises of Proposition 51(b). -/
theorem mix_rates_bounds {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (h : ∀ i ∈ s, 0 < w i → 0 ≤ a i ∧ 0 ≤ r i ∧ a i + r i ≤ 1) :
    0 ≤ ∑ i ∈ s, w i * a i ∧ 0 ≤ ∑ i ∈ s, w i * r i ∧
      (∑ i ∈ s, w i * a i) + (∑ i ∈ s, w i * r i) ≤ 1 := by
  sorry

/-- **Mixing, κ̄ > 0** (added after the blind read): under the premises of `mix_floor_between`, ā + r̄ > 0, as
Proposition 51 (a) and (c) need. -/
theorem mix_kappa_pos {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (hpos : ∀ i ∈ s, 0 < w i → 0 < a i + r i) :
    0 < (∑ i ∈ s, w i * a i) + (∑ i ∈ s, w i * r i) := by
  sorry

end

end AfS.Map
