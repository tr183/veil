/-
veil: negative controls for `Veil.Records`. PROOFS, 4 December 2026.
The statements are those of statements/RecordsControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Records

open scoped BigOperators

namespace Veil.RecordsControls

open Veil Veil.Records

/-- **Control for `foresight_cover`: the single pass chance must be at most one.** The statement has no premise
`s̄ ≤ 1`, so `ρ_A ≤ 1` carries the step "`x + (1 − x)ρ_A^k` increases in `x`". With one party, `m = k = 1`, `γ = 1`,
`e = 1`, no records, `ρ_A = 2` and `s̄ = 2`, the escape chance `ῑ = 2 + (1 − 2)·2 = 0`, while an always-blind round in
which the party attempts, escapes and harms gives `pS = 1`. -/
theorem foresight_needs_rho_le_one :
    ¬ ∀ (ρ sbar pS : ℝ) (blind : Unit → Bool) (att esc hm : Unit → Unit → ℝ) (pass : Unit → Unit → Fin 1 → ℝ),
      0 ≤ ρ → ∑ ω, (1 : ℝ) * (if blind ω then 1 else 0) ≤ sbar →
      (∀ ω p, 0 ≤ att ω p) → (∀ ω p, att ω p ≤ 1) → (∀ ω p, 0 ≤ esc ω p) → (∀ ω p, esc ω p ≤ 1) →
      (∀ ω p i, 0 ≤ pass ω p i) → (∀ ω p i, blind ω = false → pass ω p i ≤ ρ) →
      (∀ ω p, blind ω = false → esc ω p ≤ ∏ i, pass ω p i) →
      (∀ ω p, 0 ≤ hm ω p) → (∀ ω p, hm ω p ≤ 1 * 1) →
      pS ≤ ∑ ω, (1 : ℝ) * ∑ p ∈ (Finset.univ : Finset Unit), att ω p * esc ω p * hm ω p + 0 →
      pS ≤ hazard 1 (1 * (sbar + (1 - sbar) * ρ ^ 1)) (fun _ : Unit => (0 : ℝ)) (fun _ => 1) := by
  intro h
  have h1 := h 2 2 1 (fun _ => true) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ _ => 0)
    (by norm_num) (by norm_num) (by intro ω p; norm_num) (by intro ω p; norm_num) (by intro ω p; norm_num)
    (by intro ω p; norm_num) (by intro ω p i; norm_num) (by intro ω p i hb; simp at hb)
    (by intro ω p hb; simp at hb) (by intro ω p; norm_num) (by intro ω p; norm_num) (by norm_num)
  have e : hazard 1 ((1 : ℝ) * (2 + (1 - 2) * 2 ^ 1)) (fun _ : Unit => (0 : ℝ)) (fun _ => 1) = 0 := by
    unfold hazard
    norm_num
  rw [e] at h1
  norm_num at h1

/-- **Control for `foresight_cover`: `m` must not exceed the number of parties.** `Top_m` is `0` by convention when
`m > n`. With one party, `m = 2`, `k = 1`, `γ = e = 1`, no records and `s̄ = 1`, an adversary holding that party (a set
of at most `2`) that attempts in a blind round escapes and harms with chance `1`, while
`γ·ῑ·Top_2(e) + Σ u·e = 0`. -/
theorem foresight_needs_m_le_card :
    ¬ ∀ (ρ pS : ℝ) (blind : Unit → Bool) (att esc hm : Unit → Unit → ℝ) (pass : Unit → Unit → Fin 1 → ℝ),
      0 ≤ ρ → ρ ≤ 1 → ∑ ω, (1 : ℝ) * (if blind ω then 1 else 0) ≤ 1 →
      (∀ ω p, 0 ≤ att ω p) → (∀ ω p, att ω p ≤ 1) → (∀ ω p, 0 ≤ esc ω p) → (∀ ω p, esc ω p ≤ 1) →
      (∀ ω p i, 0 ≤ pass ω p i) → (∀ ω p i, blind ω = false → pass ω p i ≤ ρ) →
      (∀ ω p, blind ω = false → esc ω p ≤ ∏ i, pass ω p i) →
      (∀ ω p, 0 ≤ hm ω p) → (∀ ω p, hm ω p ≤ 1 * 1) →
      pS ≤ ∑ ω, (1 : ℝ) * ∑ p ∈ (Finset.univ : Finset Unit), att ω p * esc ω p * hm ω p + 0 →
      pS ≤ hazard 2 (1 * (1 + (1 - 1) * ρ ^ 1)) (fun _ : Unit => (0 : ℝ)) (fun _ => 1) := by
  intro h
  have h1 := h 1 1 (fun _ => true) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ _ => 0)
    (by norm_num) (by norm_num) (by norm_num) (by intro ω p; norm_num) (by intro ω p; norm_num)
    (by intro ω p; norm_num) (by intro ω p; norm_num) (by intro ω p i; norm_num)
    (by intro ω p i hb; simp at hb) (by intro ω p hb; simp at hb) (by intro ω p; norm_num)
    (by intro ω p; norm_num) (by norm_num)
  have e : hazard 2 ((1 : ℝ) * (1 + (1 - 1) * 1 ^ 1)) (fun _ : Unit => (0 : ℝ)) (fun _ => 1) = 0 := by
    unfold hazard
    rw [topSum_of_lt (fun _ : Unit => (1 : ℝ)) (by simp)]
    norm_num
  rw [e] at h1
  norm_num at h1

/-- **Control for `removal_without_premise`: the blind term is needed (Proposition 7.13's bound alone fails).** One
step: with chance `1/2` the round is blind and the unit harms (`nb = 1`), with chance `1/2` it is not and nothing
happens; there are no removals (`M = 0`, `η' = 0`). The premises of Proposition D.2 hold with `m_P·γθ = 1` and
`s̄ = 1/2`, and the chance of a harm in one step is `1/2`, more than `M·η'/κ' = 0`. -/
theorem term_needed :
    ¬ ∀ (law : List Bool → Bool → ℝ) (nb nn nc : List Bool → Bool → ℝ),
      (∀ h x, 0 ≤ law h x) → (∀ h, ∑ x, law h x = 1) →
      (∀ h x, 0 ≤ nb h x) → (∀ h x, 0 ≤ nn h x) → (∀ h x, x = true → 1 ≤ nb h x + nn h x) →
      (∀ h, raceReach law h → ∑ x, law h x * (if x then 1 else 0) ≤ 1 / 2) →
      (∀ h, raceReach law h → ∑ x, law h x * nb h x ≤ 1 * (1 * 1) * ∑ x, law h x * (if x then 1 else 0)) →
      (∀ h, raceReach law h → 1 * ∑ x, law h x * nn h x ≤ 0 * ∑ x, law h x * nc h x) →
      (∀ h, raceReach law h → catchesAlong nc h ≤ 0) →
      firstHarm law (fun _ x => x) 1 [] ≤ 0 / 1 * 0 := by
  intro h
  have hc : ∀ l : List Bool, catchesAlong (fun (_ : List Bool) (_ : Bool) => (0 : ℝ)) l = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp [catchesAlong, ih]
  have h1 := h (fun _ _ => 1 / 2) (fun _ x => if x then 1 else 0) (fun _ _ => 0) (fun _ _ => 0)
    (by intro l x; norm_num) (by intro l; norm_num [Fintype.sum_bool])
    (by intro l x; split_ifs <;> norm_num) (by intro l x; norm_num)
    (by intro l x hx; subst hx; norm_num)
    (by intro l _; norm_num [Fintype.sum_bool])
    (by intro l _; norm_num [Fintype.sum_bool])
    (by intro l _; norm_num)
    (by intro l _; rw [hc l])
  norm_num [firstHarm, Fintype.sum_bool] at h1

/-- **Control for `robust_level_ge_iff`: a positive pass chance is needed.** With `ρ_A = 0` and `k = 1` the two levels
are equal whatever `M` is, so the left side holds, while `M ≤ T·m_P·(1 − s̄)·κ'` fails for `M = 2`, `T = m_P = κ' = 1`,
`s̄ = 0` (`L = D_R = γ = 1`). -/
theorem robust_level_needs_rho_pos :
    ¬ ((1 : ℝ) / (1 * (1 + 1 * (0 + (1 - 0) * (0 : ℝ) ^ 1) * 1)) ≤
          1 / (1 * (1 + 1 * 0 * 1) + 2 * 1 * (0 : ℝ) ^ 1 / 1) ↔
        (2 : ℝ) ≤ 1 * 1 * (1 - 0) * 1) := by
  intro h
  have hA : (1 : ℝ) / (1 * (1 + 1 * (0 + (1 - 0) * (0 : ℝ) ^ 1) * 1)) ≤
      1 / (1 * (1 + 1 * 0 * 1) + 2 * 1 * (0 : ℝ) ^ 1 / 1) := by norm_num
  have hB := h.mp hA
  norm_num at hB

/-- **Control for `full_service_needs`: the strict inequality needs `ρ_A > 0`.** With `ρ_A = 0`, `k = 1`, no records,
one party (`m = 1`), `γ = D = 1` and `s = a = 1/100`, serving the demand in full costs exactly `a`, and
`s = a/(γ·m·D)`: not below it. -/
theorem full_service_strict_needs_rho :
    hazard 1 (1 * (1 / 100 + (1 - 1 / 100) * (0 : ℝ) ^ 1)) (fun _ : Unit => (0 : ℝ)) (fun _ => 1) ≤ 1 / 100 ∧
      ¬ ((1 / 100 : ℝ) < 1 / 100 / (1 * 1 * 1)) := by
  constructor
  · rw [hazard_const 1 _ 1 (fun _ : Unit => (0 : ℝ)) (by simp)]
    norm_num
  · norm_num

/-- **Control for `two_exposures_test`: the shape premise is needed.** A harm chance that is `0` at `0`, `1` and `2`
but `1` at `3/2` (neither convex nor concave) passes the test at the two exposures `1` and `2` with `γ = 0` and fails
between them. -/
theorem two_exposures_need_shape :
    ¬ ∀ (Pf : ℝ → ℝ) (γ a b : ℝ), Pf 0 = 0 → 0 < a → a ≤ b → Pf a ≤ γ * a → Pf b ≤ γ * b →
      ∀ e ∈ Set.Icc a b, Pf e ≤ γ * e := by
  intro h
  have h1 := h (fun x => if x = 3 / 2 then 1 else 0) 0 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (3 / 2) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
  norm_num at h1

/-- **Control for `selected_unbiased`: selecting on the answers biases the estimate.** One plant record, one seat,
`k = 1`; the seat passes with chance `1/2`, so the rule's chance is `π = 1/2`. Selecting the plants whose answer is a
pass (a field graded, not recorded before grading) gives the estimate a mean of `1/2` over the outcomes, against
`1/4` for `π` over the same outcomes. -/
theorem selection_on_answers_biases :
    ¬ ∀ (selω : Bool → Bool),
      ∑ ω : Bool, (1 / 2 : ℝ) * (if selω ω then
          (((((Finset.univ : Finset (Fin 1)).filter (fun _ => ω = true)).card.choose 1 : ℕ) : ℝ) /
            (((Finset.univ : Finset (Fin 1)).card.choose 1 : ℕ) : ℝ)) else 0) =
        ∑ ω : Bool, (1 / 2 : ℝ) * (if selω ω then 1 / 2 else 0) := by
  intro h
  have h1 := h (fun ω => ω)
  norm_num [Fintype.sum_bool] at h1

end Veil.RecordsControls
