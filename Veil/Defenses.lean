/-
veil: attacks through the defenses. PROOFS, 4 December 2026.
The definitions and statements are those of statements/Defenses_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs were first written by a blind reader that saw only the statements and
their intended text. It found `wait_le` false as first stated (an admission of −1 empties the backlog without review)
and proved it with admitted work never negative; the statement was amended accordingly before this file was made,
and `wait_le_false` below records the counterexample to the first statement.
Five groups: review under a flood; planted cases for judges; a successor's inputs; outcomes that need several roles;
gambles near the end of a party's work and the rules that remove them. Chances are real numbers; expectations are
written out as finite sums; no probability theory is formalized.
-/
import Mathlib



open scoped BigOperators

namespace Veil

noncomputable section

/-- (helper) The backlog is what was admitted less what was completed, summed from round `0`. -/
theorem backlog_eq_sum (a c Q : ℕ → ℝ) (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (t : ℕ) :
    Q t = ∑ j ∈ Finset.range t, a j - ∑ j ∈ Finset.range t, c j := by
  induction t with
  | zero => simp [hQ0]
  | succ n ih => rw [hQ, ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring

/-- (helper) Over the rounds `s, …, t − 1` the backlog moves by what was admitted less what was completed. -/
theorem backlog_window (a c Q : ℕ → ℝ) (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j)
    (s t : ℕ) (hst : s ≤ t) :
    Q t = Q s + ∑ j ∈ Finset.Ico s t, a j - ∑ j ∈ Finset.Ico s t, c j := by
  rw [backlog_eq_sum a c Q hQ0 hQ t, backlog_eq_sum a c Q hQ0 hQ s,
    ← Finset.sum_range_add_sum_Ico a hst, ← Finset.sum_range_add_sum_Ico c hst]
  ring

/-- (helper) Every round `t` has a last round `s ≤ t` with nothing waiting, after which work waits through `t`. -/
theorem last_zero (Q : ℕ → ℝ) (hQ0 : Q 0 = 0) (hQnn : ∀ j, 0 ≤ Q j) (t : ℕ) :
    ∃ s, s ≤ t ∧ Q s = 0 ∧ ∀ j, s < j → j ≤ t → 0 < Q j := by
  induction t with
  | zero => exact ⟨0, le_refl 0, hQ0, fun j h1 h2 => absurd h2 (by omega)⟩
  | succ n ih =>
    by_cases h : Q (n + 1) = 0
    · exact ⟨n + 1, le_refl _, h, fun j h1 h2 => absurd h2 (by omega)⟩
    · obtain ⟨s, hs, hQs, hpos⟩ := ih
      refine ⟨s, by omega, hQs, fun j h1 h2 => ?_⟩
      rcases Nat.lt_or_ge n j with hj | hj
      · have hj' : j = n + 1 := by omega
        subst hj'
        exact lt_of_le_of_ne (hQnn _) (Ne.symm h)
      · exact hpos j h1 hj

/-- **Review's backlog under a flood (D1).** Rounds `j = 0, 1, …`; `a j` is the work admitted in round `j` and `c j`
what review completes in it; the backlog `Q` starts at `0`, moves by `Q (j + 1) = Q j + a j − c j` and is never
negative. Work admitted over the rounds `s, …, t − 1` is at most `Y0 + Y1·(t − s)` (a burst and a rate: with a quota
per controlling party, `Y0` and `Y1` add the honest parties' work to the adversary's units at their quotas). Review,
over the rounds `s, …, t − 1` of any period that starts with nothing waiting (`Q s = 0`) and throughout which work waits
(`Q j > 0` for `s < j ≤ t`), completes at least `Ω·max(0, t − s − T)`. If `0 ≤ Y1 ≤ Ω` and `T ≥ 0`, the backlog never
exceeds `Y0 + Y1·T`. -/
theorem backlog_le (a c Q : ℕ → ℝ) (Y0 Y1 Ω T : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hY1 : 0 ≤ Y1) (hΩ : Y1 ≤ Ω) (hT : 0 ≤ T) :
    ∀ t, Q t ≤ Y0 + Y1 * T := by
  intro t
  obtain ⟨s, hst, hQs, hpos⟩ := last_zero Q hQ0 hQnn t
  have hw := backlog_window a c Q hQ0 hQ s t hst
  have hA := harr s t hst
  have hC := hserv s t hst hQs hpos
  rcases le_or_gt (((t : ℝ) - s) - T) 0 with h | h
  · rw [max_eq_left h] at hC
    have h1 : Y1 * ((t : ℝ) - s) ≤ Y1 * T := mul_le_mul_of_nonneg_left (by linarith) hY1
    linarith
  · rw [max_eq_right h.le] at hC
    have h1 : Y1 * (((t : ℝ) - s) - T) ≤ Ω * (((t : ℝ) - s) - T) := mul_le_mul_of_nonneg_right hΩ h.le
    linarith

/-- (helper) Admissions of the counterexample to `wait_le`: one unit in round `0`, minus one unit in round `1`. -/
def cexA (j : ℕ) : ℝ := if j = 0 then 1 else if j = 1 then -1 else 0

/-- (helper) Backlog of the counterexample to `wait_le`: one unit waiting at round `1` only. -/
def cexQ (j : ℕ) : ℝ := if j = 1 then 1 else 0

set_option linter.unusedVariables false in
/-- (helper) **`wait_le` is false as stated.** With `Y0 = 1`, `Y1 = 0`, `Ω = T = 1`, admissions `1, −1, 0, 0, …`,
no review and backlog `0, 1, 0, 0, …`, every premise holds, yet for `u = 0`, `t = 3` the one unit admitted in round `0`
exceeds the `0` units completed in rounds `0, 1, 2`. A negative admission (work withdrawn) empties the backlog without
review, which the statement allows because it does not require `0 ≤ a j`. -/
theorem wait_le_false : ¬ (∀ (a c Q : ℕ → ℝ) (Y0 Y1 Ω T : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j) (hc : ∀ j, 0 ≤ c j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hΩ0 : 0 < Ω) (hY1 : 0 ≤ Y1) (hΩ : Y1 ≤ Ω) (hT : 0 ≤ T),
    ∀ u t : ℕ, (u : ℝ) + 1 + T + Y0 / Ω ≤ t →
      ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j) := by
  intro H
  have key := H cexA (fun _ => 0) cexQ 1 0 1 1 (by simp [cexQ]) ?_ ?_ (fun _ => le_refl 0) ?_ ?_
    one_pos le_rfl zero_le_one zero_le_one 0 3 (by norm_num)
  · norm_num [cexA, Finset.sum_range_succ] at key
  · intro j
    simp only [cexQ, cexA]
    split_ifs <;> first | omega | norm_num
  · intro j
    simp only [cexQ]
    split_ifs <;> norm_num
  · intro s t _
    have h1 : ∀ j ∈ Finset.Ico s t, cexA j ≤ if j = 0 then (1 : ℝ) else 0 := by
      intro j _
      simp only [cexA]
      split_ifs <;> norm_num
    calc ∑ j ∈ Finset.Ico s t, cexA j ≤ ∑ j ∈ Finset.Ico s t, (if j = 0 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum h1
      _ = if 0 ∈ Finset.Ico s t then 1 else 0 := Finset.sum_ite_eq' _ _ _
      _ ≤ 1 + 0 * ((t : ℝ) - s) := by split_ifs <;> norm_num
  · intro s t _ _ hpos
    simp only [Finset.sum_const_zero]
    rcases Nat.lt_or_ge (s + 1) t with h | h
    · have h1 := hpos (s + 1) (by omega) (by omega)
      have h2 := hpos (s + 2) (by omega) (by omega)
      simp only [cexQ] at h1 h2
      split_ifs at h1 h2 <;> first | omega | exact absurd h1 (lt_irrefl _) | exact absurd h2 (lt_irrefl _)
    · have ht : (t : ℝ) ≤ s + 1 := by exact_mod_cast h
      rw [max_eq_left (by linarith)]
      norm_num

/-- (helper) **`wait_le` with admissions never negative (`ha`), proved.** This is the corrected statement proposed
in BLIND_READ.md: the premises of `wait_le` with `ha : ∀ j, 0 ≤ a j` added. The proof does not use `hc`, `hY1`
or `hT`. -/
theorem wait_le_fixed (a c Q : ℕ → ℝ) (Y0 Y1 Ω T : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j) (hc : ∀ j, 0 ≤ c j)
    (ha : ∀ j, 0 ≤ a j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hΩ0 : 0 < Ω) (hY1 : 0 ≤ Y1) (hΩ : Y1 ≤ Ω) (hT : 0 ≤ T) :
    ∀ u t : ℕ, (u : ℝ) + 1 + T + Y0 / Ω ≤ t →
      ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro u t hut
  obtain ⟨s, hst, hQs, hpos⟩ := last_zero Q hQ0 hQnn t
  have hC := hserv s t hst hQs hpos
  have hcs : ∑ j ∈ Finset.range s, c j = ∑ j ∈ Finset.range s, a j := by
    have := backlog_eq_sum a c Q hQ0 hQ s
    linarith
  have hsplit : ∑ j ∈ Finset.range s, c j + ∑ j ∈ Finset.Ico s t, c j = ∑ j ∈ Finset.range t, c j :=
    Finset.sum_range_add_sum_Ico c hst
  have hmax : 0 ≤ Ω * max 0 (((t : ℝ) - s) - T) := mul_nonneg hΩ0.le (le_max_left _ _)
  rcases le_or_gt (u + 1) s with hus | hus
  · have hmono : ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range s, a j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hus) (fun j _ _ => ha j)
    linarith
  · have hsu : s ≤ u + 1 := hus.le
    have hsplit2 : ∑ j ∈ Finset.range s, a j + ∑ j ∈ Finset.Ico s (u + 1), a j =
        ∑ j ∈ Finset.range (u + 1), a j := Finset.sum_range_add_sum_Ico a hsu
    have hA := harr s (u + 1) hsu
    push_cast at hA
    have hsr : (s : ℝ) ≤ (u : ℝ) + 1 := by exact_mod_cast hsu
    have hY0 : Ω * (Y0 / Ω) = Y0 := mul_div_cancel₀ Y0 hΩ0.ne'
    have h1 : Ω * (((t : ℝ) - s) - T) ≤ Ω * max 0 (((t : ℝ) - s) - T) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hΩ0.le
    have h2 : Ω * ((u : ℝ) + 1 - s + Y0 / Ω) ≤ Ω * (((t : ℝ) - s) - T) :=
      mul_le_mul_of_nonneg_left (by linarith) hΩ0.le
    have h3 : Y1 * ((u : ℝ) + 1 - s) ≤ Ω * ((u : ℝ) + 1 - s) :=
      mul_le_mul_of_nonneg_right hΩ (by linarith)
    rw [mul_add, hY0] at h2
    linarith

/-- **How long work waits (D1).** Under the premises of `backlog_le`, with admitted work and review never negative and
`Ω > 0`: by every
round `t ≥ u + 1 + T + Y0/Ω`, review has completed at least all the work admitted in rounds `0, …, u`. Taken first in
first out, the work admitted in round `u` is then done. -/
theorem wait_le (a c Q : ℕ → ℝ) (Y0 Y1 Ω T : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j) (ha : ∀ j, 0 ≤ a j)
    (hc : ∀ j, 0 ≤ c j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hΩ0 : 0 < Ω) (hY1 : 0 ≤ Y1) (hΩ : Y1 ≤ Ω) (hT : 0 ≤ T) :
    ∀ u t : ℕ, (u : ℝ) + 1 + T + Y0 / Ω ≤ t →
      ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  exact wait_le_fixed a c Q Y0 Y1 Ω T hQ0 hQ hQnn hc ha harr hserv hΩ0 hY1 hΩ hT

/-- The chance that an occasion a judge does not recognize as planted is planted: a share `p` of occasions are
planted, and the judge recognizes a planted one with chance `r`. -/
def plantPosterior (p r : ℝ) : ℝ := p * (1 - r) / (p * (1 - r) + (1 - p))

/-- **Planted cases make a judge moved by loss decide correctly (D2).** A wrong decision gains the judge `g` unless
the occasion is planted, when it costs it `L`; a correct one costs it `e`. On an occasion it does not recognize, with
`π = plantPosterior p r`, the wrong decision is worth `(1 − π)g − πL` and the correct one `−e`. For `0 < p < 1`,
`0 ≤ r < 1`, `g, e ≥ 0` and `e < L`, the correct decision is strictly better exactly when
`p > (g + e)/((g + e) + (1 − r)(L − e))`. -/
theorem plants_iff (p r g e L : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hg : 0 ≤ g) (he : 0 ≤ e) (heL : e < L) :
    (1 - plantPosterior p r) * g - plantPosterior p r * L < -e ↔
      (g + e) / ((g + e) + (1 - r) * (L - e)) < p := by
  have hD : 0 < p * (1 - r) + (1 - p) := by
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hp1.le)]
  have hK : 0 < (g + e) + (1 - r) * (L - e) := by
    have := mul_pos (sub_pos.mpr hr1) (sub_pos.mpr heL)
    linarith
  have key : (1 - plantPosterior p r) * g - plantPosterior p r * L
      = ((1 - p) * g - p * (1 - r) * L) / (p * (1 - r) + (1 - p)) := by
    unfold plantPosterior
    rw [eq_div_iff hD.ne']
    have e1 : p * (1 - r) / (p * (1 - r) + (1 - p)) * (p * (1 - r) + (1 - p)) = p * (1 - r) :=
      div_mul_cancel₀ _ hD.ne'
    linear_combination (-(g + L)) * e1
  rw [key, div_lt_iff₀ hD, div_lt_iff₀ hK]
  constructor <;> intro h <;> linarith

/-- **And no share of plants works when the judge recognizes every plant or a correct decision costs it at least what
a planted mistake does (D2).** -/
theorem plants_none (p r g e L : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hcase : r = 1 ∨ L ≤ e) (hg : 0 ≤ g) (he : 0 ≤ e) (hL : 0 ≤ L) :
    ¬ ((1 - plantPosterior p r) * g - plantPosterior p r * L < -e) := by
  intro h
  rcases hcase with hr | hLe
  · have h0 : plantPosterior p r = 0 := by
      unfold plantPosterior
      rw [hr]
      simp
    rw [h0] at h
    linarith
  · have hq : 0 ≤ p * (1 - r) := mul_nonneg hp0 (by linarith)
    have hπ0 : 0 ≤ plantPosterior p r := by
      unfold plantPosterior
      exact div_nonneg hq (by linarith)
    have hπ1 : plantPosterior p r ≤ 1 := by
      unfold plantPosterior
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    have h1 : 0 ≤ (1 - plantPosterior p r) * g := mul_nonneg (by linarith) hg
    have h2 : plantPosterior p r * L ≤ plantPosterior p r * e := mul_le_mul_of_nonneg_left hLe hπ0
    have h3 : plantPosterior p r * e ≤ 1 * e := mul_le_mul_of_nonneg_right hπ1 he
    linarith

/-- **A successor's inputs (D3).** Outcomes `ω` of a finite space have chances `P ω ≥ 0`; `X ω` is the number of bad
input units that survive screening and reach the successor, and `K ω` says that it is compromised. If it is
compromised and at most `nε` bad units reach it with chance at most `ε` (a joint chance), it is compromised with chance
at most `ε + E[X]/(nε + 1)`. -/
theorem inputs_compromise {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (X : Ω → ℕ) (K : Ω → Prop) [DecidablePred K]
    (hP : ∀ ω, 0 ≤ P ω) (nε : ℕ) (ε : ℝ)
    (hK : ∑ ω, (if K ω ∧ X ω ≤ nε then P ω else 0) ≤ ε) :
    ∑ ω, (if K ω then P ω else 0) ≤ ε + (∑ ω, P ω * (X ω : ℝ)) / (nε + 1) := by
  have hn : (0 : ℝ) < (nε : ℝ) + 1 := by positivity
  have hpt : ∀ ω, (if K ω then P ω else 0) ≤
      (if K ω ∧ X ω ≤ nε then P ω else 0) + P ω * (X ω : ℝ) / (nε + 1) := by
    intro ω
    have hx : 0 ≤ P ω * (X ω : ℝ) / (nε + 1) :=
      div_nonneg (mul_nonneg (hP ω) (Nat.cast_nonneg _)) hn.le
    by_cases hk : K ω
    · by_cases hX : X ω ≤ nε
      · rw [ite_eq_left hk, ite_eq_left ⟨hk, hX⟩]
        linarith
      · rw [ite_eq_left hk, ite_eq_right (fun h => hX h.2), zero_add, le_div_iff₀ hn]
        have hX' : (nε : ℝ) + 1 ≤ X ω := by
          have : nε + 1 ≤ X ω := by omega
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_left hX' (hP ω)
    · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.1)]
      linarith
  calc ∑ ω, (if K ω then P ω else 0)
      ≤ ∑ ω, ((if K ω ∧ X ω ≤ nε then P ω else 0) + P ω * (X ω : ℝ) / (nε + 1)) :=
        Finset.sum_le_sum (fun ω _ => hpt ω)
    _ = ∑ ω, (if K ω ∧ X ω ≤ nε then P ω else 0) + (∑ ω, P ω * (X ω : ℝ)) / (nε + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ ε + (∑ ω, P ω * (X ω : ℝ)) / (nε + 1) := by linarith

/-- **The share of a successor's inputs (D3).** A successor is built from `M > 0` units of input; the adversary's
units supply at most `m·q·M` of them and newcomers at most `ψ·M`; screening lets a bad unit through with chance at most
`1 − d`, with `d < 1`. If `m·q + ψ ≤ ε₂·n/((1 − d)·M)` (`n > 0` standing for `nε + 1`), the mean number of bad
units that survive, at most `(1 − d)(m·q·M + ψ·M)`, divided by `n` is at most `ε₂`. -/
theorem inputs_share (m q ψ M d n ε₂ : ℝ) (hM : 0 < M) (hd : d < 1) (hn : 0 < n)
    (h : m * q + ψ ≤ ε₂ * n / ((1 - d) * M)) :
    (1 - d) * (m * q * M + ψ * M) / n ≤ ε₂ := by
  have hdM : 0 < (1 - d) * M := mul_pos (by linarith) hM
  rw [div_le_iff₀ hn]
  rw [le_div_iff₀ hdM] at h
  linarith

/-- (helper) `C(S, k)·N^k ≤ C(N, k)·S^k` for `S ≤ N`, in the natural numbers. -/
theorem choose_mul_pow_le (S N : ℕ) (hS : S ≤ N) (k : ℕ) :
    S.choose k * N ^ k ≤ N.choose k * S ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (S - k) * N ≤ (N - k) * S := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm S N]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k hS) _
    have h2 : S.choose k * N ^ k * ((S - k) * N) ≤ N.choose k * S ^ k * ((N - k) * S) :=
      Nat.mul_le_mul ih h1
    have eS := Nat.choose_succ_right_eq S k
    have eN := Nat.choose_succ_right_eq N k
    have h3 : S.choose (k + 1) * N ^ (k + 1) * (k + 1) ≤ N.choose (k + 1) * S ^ (k + 1) * (k + 1) := by
      calc S.choose (k + 1) * N ^ (k + 1) * (k + 1) = (S.choose (k + 1) * (k + 1)) * N ^ (k + 1) := by ring
        _ = S.choose k * (S - k) * N ^ (k + 1) := by rw [eS]
        _ = S.choose k * N ^ k * ((S - k) * N) := by ring
        _ ≤ N.choose k * S ^ k * ((N - k) * S) := h2
        _ = N.choose k * (N - k) * S ^ (k + 1) := by ring
        _ = (N.choose (k + 1) * (k + 1)) * S ^ (k + 1) := by rw [eN]
        _ = N.choose (k + 1) * S ^ (k + 1) * (k + 1) := by ring
    exact le_of_mul_le_mul_right h3 (Nat.succ_pos k)

/-- (helper) `composite_le` without `hN : 0 < N`: when `N = 0`, also `S = 0` and both sides are `1` (for `k = 0`)
or `0`. -/
theorem composite_le_general (S N k : ℕ) (hS : S ≤ N) :
    ((S.choose k : ℝ) / (N.choose k)) ≤ ((S : ℝ) / N) ^ k := by
  rcases Nat.eq_zero_or_pos (N.choose k) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · have hkN : k ≤ N := by
      by_contra hk
      rw [Nat.choose_eq_zero_of_lt (by omega)] at hpos
      exact lt_irrefl 0 hpos
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · have hk0 : k = 0 := by omega
      subst hk0
      simp
    · have hNk : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (by exact_mod_cast hNpos) k
      rw [div_pow, div_le_div_iff₀ (by exact_mod_cast hpos) hNk]
      have h := choose_mul_pow_le S N hS k
      have h' : ((S.choose k * N ^ k : ℕ) : ℝ) ≤ ((N.choose k * S ^ k : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith

/-- **Outcomes that need several roles (D4).** If an outcome needs authorizations from `k` distinct roles drawn
uniformly without replacement among `N > 0`, and a coalition holds `S ≤ N` of them, it completes the outcome alone with
chance `C(S, k)/C(N, k)`, which is at most `(S/N)^k`. -/
theorem composite_le (S N k : ℕ) (hS : S ≤ N) (hN : 0 < N) :
    ((S.choose k : ℝ) / (N.choose k)) ≤ ((S : ℝ) / N) ^ k := by
  exact composite_le_general S N k hS

/-- **When a gamble beats honesty (D5).** Values are measured relative to keeping `Z`, what the party can still lose
(its deposit while forfeitable, and its later service). A rule-breaking route succeeds unseen with chance `pw` and
pays `G`; is caught with chance `pc`, losing `min P Z` (the loss `P` the act deserves, limited to `Z`); otherwise
fails unseen and leaves `F`. The honest route is worth `A`. The route is worth more exactly when
`pc·min P Z < pw·G + (1 − pw − pc)·F − A`. -/
theorem gamble_iff (pw pc G F A Z P : ℝ) :
    A + Z < pw * (G + Z) + (1 - pw - pc) * (F + Z) + pc * (Z - min P Z) ↔
      pc * min P Z < pw * G + (1 - pw - pc) * F - A := by
  constructor <;> intro h <;> linarith

/-- **The gamble wins in the last rounds (D5).** With `Z = b + v·n`, a deposit `b` and `n` later rounds of service
worth `v > 0` each, `pc > 0` and the deserved loss at least `Z`, the route (with `Ψ = pw·G + (1 − pw − pc)·F − A`)
wins exactly when `n < (Ψ/pc − b)/v`. -/
theorem last_rounds_iff (pc v b Ψ : ℝ) (n : ℕ) (hpc : 0 < pc) (hv : 0 < v) :
    pc * (b + v * n) < Ψ ↔ (n : ℝ) < (Ψ / pc - b) / v := by
  rw [lt_div_iff₀ hv]
  constructor
  · intro h
    have h2 : b + v * n < Ψ / pc := by
      rw [lt_div_iff₀ hpc]
      linarith
    linarith
  · intro h
    have h2 : b + v * n < Ψ / pc := by linarith
    rw [lt_div_iff₀ hpc] at h2
    linarith

/-- **The floor removes the region (D5).** Chances are nonnegative with `pw + pc ≤ 1`. Every route open to the party
has `pw ≤ pwbar`, `G ≤ Gbar`, `pcbar ≤ pc` (`pcbar ≥ 0`) and keeps `0 ≤ Gc ≤ Gcbar` when caught; a caught route
loses `L ≥ bmin`, the floor of the deposit locked through the window; the exit pays `X` and stays reachable, so the
honest value is `A ≥ X` and a route that fails unseen leaves `F ≤ A`; and `Gcbar ≤ bmin + X`. If
`pwbar·(Gbar − X) ≤ pcbar·(bmin + X − Gcbar)`, no route is worth more than the honest one. -/
theorem floor_rule (pw pc G Gc F L X A bmin pwbar Gbar pcbar Gcbar : ℝ)
    (hpw : 0 ≤ pw) (hpc : 0 ≤ pc) (hs : pw + pc ≤ 1)
    (hpwb : pw ≤ pwbar) (hG : G ≤ Gbar) (hpcb : pcbar ≤ pc) (hpcb0 : 0 ≤ pcbar)
    (hGc0 : 0 ≤ Gc) (hGc : Gc ≤ Gcbar) (hF : F ≤ A) (hXA : X ≤ A) (hL : bmin ≤ L)
    (hGcb : Gcbar ≤ bmin + X)
    (hrule : pwbar * (Gbar - X) ≤ pcbar * (bmin + X - Gcbar)) :
    pw * G + pc * Gc + (1 - pw - pc) * F - pc * L ≤ A := by
  have h1 : (1 - pw - pc) * F ≤ (1 - pw - pc) * A := mul_le_mul_of_nonneg_left hF (by linarith)
  have h2 : pc * bmin ≤ pc * L := mul_le_mul_of_nonneg_left hL hpc
  have h3 : pc * Gc ≤ pc * Gcbar := mul_le_mul_of_nonneg_left hGc hpc
  have h4 : pw * G ≤ pw * Gbar := mul_le_mul_of_nonneg_left hG hpw
  have h5 : pc * X ≤ pc * A := mul_le_mul_of_nonneg_left hXA hpc
  have h6 : pw * X ≤ pw * A := mul_le_mul_of_nonneg_left hXA hpw
  have h7 : pcbar * (bmin + X - Gcbar) ≤ pc * (bmin + X - Gcbar) :=
    mul_le_mul_of_nonneg_right hpcb (by linarith)
  rcases le_or_gt 0 (Gbar - X) with hg | hg
  · have h8 : pw * (Gbar - X) ≤ pwbar * (Gbar - X) := mul_le_mul_of_nonneg_right hpwb hg
    linarith
  · have h8 : pw * (Gbar - X) ≤ 0 := by nlinarith
    have h9 : 0 ≤ pc * (bmin + X - Gcbar) := mul_nonneg hpc (by linarith)
    linarith

/-- **What the exit may pay (D5).** On a task that honest work completes with chance `ph > 0`, at cost `ch`, paying
`Yh`, with the exit still open after an honest failure, honest work is worth at least an immediate exit paying `X`
exactly when `X ≤ Yh − ch/ph`. -/
theorem exit_pay_le (ph ch Yh X : ℝ) (hph : 0 < ph) :
    X ≤ ph * Yh + (1 - ph) * X - ch ↔ X ≤ Yh - ch / ph := by
  have e : ch / ph * ph = ch := div_mul_cancel₀ ch hph.ne'
  constructor
  · intro h
    have h1 : ph * X ≤ ph * (Yh - ch / ph) := by linarith
    exact le_of_mul_le_mul_left h1 hph
  · intro h
    have h1 : ph * X ≤ ph * (Yh - ch / ph) := mul_le_mul_of_nonneg_left h hph.le
    linarith


/-- (helper) `plants_iff` without `hr0 : 0 ≤ r` (keeping `hp0`): the premise `0 ≤ r` is not needed. (The main proof
above does not use `hp0`; the two cannot be dropped together.) -/
theorem plants_iff_no_hr0 (p r g e L : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hr1 : r < 1)
    (hg : 0 ≤ g) (he : 0 ≤ e) (heL : e < L) :
    (1 - plantPosterior p r) * g - plantPosterior p r * L < -e ↔
      (g + e) / ((g + e) + (1 - r) * (L - e)) < p := by
  have hD : 0 < p * (1 - r) + (1 - p) := by
    nlinarith [mul_pos hp0 (sub_pos.mpr hr1)]
  have hK : 0 < (g + e) + (1 - r) * (L - e) := by
    have := mul_pos (sub_pos.mpr hr1) (sub_pos.mpr heL)
    linarith
  have key : (1 - plantPosterior p r) * g - plantPosterior p r * L
      = ((1 - p) * g - p * (1 - r) * L) / (p * (1 - r) + (1 - p)) := by
    unfold plantPosterior
    rw [eq_div_iff hD.ne']
    have e1 : p * (1 - r) / (p * (1 - r) + (1 - p)) * (p * (1 - r) + (1 - p)) = p * (1 - r) :=
      div_mul_cancel₀ _ hD.ne'
    linear_combination (-(g + L)) * e1
  rw [key, div_lt_iff₀ hD, div_lt_iff₀ hK]
  constructor <;> intro h <;> linarith

/-- (helper) `plants_none` without `hp0 : 0 ≤ p` (keeping `hL`): the premise `0 ≤ p` is not needed. (The main
proof above does not use `hL`; the two cannot be dropped together.) -/
theorem plants_none_no_hp0 (p r g e L : ℝ) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hcase : r = 1 ∨ L ≤ e) (hg : 0 ≤ g) (he : 0 ≤ e) (hL : 0 ≤ L) :
    ¬ ((1 - plantPosterior p r) * g - plantPosterior p r * L < -e) := by
  rcases le_or_gt 0 p with hp0 | hp0
  · exact plants_none p r g e L hp0 hp1 hr0 hr1 hcase hg he hL
  · intro h
    have hD : 0 < p * (1 - r) + (1 - p) := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hp1)]
    have hπ : plantPosterior p r ≤ 0 := by
      unfold plantPosterior
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hD.le
    have h1 : 0 ≤ (1 - plantPosterior p r) * g := mul_nonneg (by linarith) hg
    have h2 : 0 ≤ -(plantPosterior p r * L) := by nlinarith
    linarith

/-- (helper) `floor_rule` without `hpc : 0 ≤ pc`: it follows from `hpcb0` and `hpcb`. (The main proof above uses
`hpc` and uses neither `hpcb0` nor `hGc0`.) -/
theorem floor_rule_no_hpc (pw pc G Gc F L X A bmin pwbar Gbar pcbar Gcbar : ℝ)
    (hpw : 0 ≤ pw) (hs : pw + pc ≤ 1)
    (hpwb : pw ≤ pwbar) (hG : G ≤ Gbar) (hpcb : pcbar ≤ pc) (hpcb0 : 0 ≤ pcbar)
    (hGc0 : 0 ≤ Gc) (hGc : Gc ≤ Gcbar) (hF : F ≤ A) (hXA : X ≤ A) (hL : bmin ≤ L)
    (hGcb : Gcbar ≤ bmin + X)
    (hrule : pwbar * (Gbar - X) ≤ pcbar * (bmin + X - Gcbar)) :
    pw * G + pc * Gc + (1 - pw - pc) * F - pc * L ≤ A :=
  floor_rule pw pc G Gc F L X A bmin pwbar Gbar pcbar Gcbar hpw (le_trans hpcb0 hpcb) hs hpwb hG hpcb hpcb0
    hGc0 hGc hF hXA hL hGcb hrule

end

end Veil
