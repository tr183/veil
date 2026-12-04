/-
veil: negative controls for `Veil.Guarantee`. PROOFS, 4 December 2026.
The statements are those of statements/GuaranteeControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control states, as a negation, that a nearby claim is false: a premise of the matching statement dropped, or its
conclusion strengthened or changed to a form a reader might expect. Each is a true statement (a counterexample exists,
named in its docstring) and must be provable; the nearby claim itself must not be.
-/
import Veil.Guarantee

open scoped BigOperators

namespace Veil.GuaranteeControls

open Veil Veil.Guarantee

/-- (helper) The process on two outcomes with chance `1/2` each, at every history. -/
noncomputable def half : Process (Fin 2) where
  law := fun _ _ => 1 / 2
  nonneg := fun _ _ => by norm_num
  total := fun _ => by norm_num [Fin.sum_univ_two]

/-- (helper) Under `half` every history is reachable. -/
theorem half_reach (h : List (Fin 2)) : Reach half h := by
  induction h with
  | nil => trivial
  | cons x h ih => exact ⟨ih, by norm_num [half]⟩

/-- **Control for `harmWithin_or_le`: the larger of the two is not enough.** Two outcomes of chance `1/2`, the first a
harm of the first kind and the second a harm of the second kind: within one round a harm of either kind comes with
chance `1`, each kind with chance `1/2`. -/
theorem or_not_max :
    ¬ ∀ (P : Process (Fin 2)) (harm₁ harm₂ : List (Fin 2) → Fin 2 → Bool) (n : ℕ) (h : List (Fin 2)),
      harmWithin P (fun h x => harm₁ h x || harm₂ h x) n h ≤
        max (harmWithin P harm₁ n h) (harmWithin P harm₂ n h) := by
  intro h
  have h1 := h half (fun _ x => decide (x = 0)) (fun _ x => decide (x = 1)) 1 []
  simp [harmWithin, half, Fin.sum_univ_two] at h1
  norm_num at h1

/-- **Control for `guarantee_with_removal`: the lives term cannot be dropped.** One round, two outcomes of chance
`1/2`: an attempt that harms, or one that is caught; nothing else harms (`a = 0`, `L₀ = 0`), the certificates always
hold, `nh` and `nc` count the harm and the catch, `η = κ = 1`, `ρ = 1`, `M₀ = 1`, `λ = 0`. The chance of a harm is
`1/2`, above the failure term `0` plus `L₀ = 0`. -/
theorem guarantee_needs_lives_term :
    ¬ ∀ (P : Process (Fin 2)) (harm₁ harm₂ : List (Fin 2) → Fin 2 → Bool) (G : List (Fin 2) → Bool) (L₀ : ℝ)
      (a : List (Fin 2) → ℝ) (nh nc : List (Fin 2) → Fin 2 → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ),
      (∀ h, Reach P h → G h = true → harmNext P harm₂ h ≤ a h) →
      (∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h) →
      G [] = true →
      (∀ h x, 0 ≤ nh h x) → (∀ h x, harm₁ h x = true → 1 ≤ nh h x) → (∀ h x, 0 ≤ nc h x) →
      (∀ t, 0 < κ t) → 0 ≤ ρ → (∀ t, η t / κ t ≤ ρ) →
      (∀ h, Reach P h → κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x) →
      (∀ t, 0 ≤ lam t) →
      (∀ h, Reach P h → h.length ≤ T → catchesAlong nc h ≤ M₀ + ∑ t ∈ Finset.range h.length, lam t) →
      harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤ failWithin P G T [] + L₀ := by
  intro h
  have hrem : ∀ g : List (Fin 2), remaining (0 : ℝ) (fun _ => (0 : ℝ)) g = 0 := by
    intro g
    induction g with
    | nil => rfl
    | cons x g ih => simp [remaining, ih]
  have hcat : ∀ g : List (Fin 2),
      catchesAlong (fun _ x => if x = 1 then (1 : ℝ) else 0) g ≤ g.length := by
    intro g
    induction g with
    | nil => simp [catchesAlong]
    | cons x g ih =>
      simp only [catchesAlong, List.length_cons]
      push_cast
      have : (if x = 1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
  have h1 := h half (fun _ x => decide (x = 0)) (fun _ _ => false) (fun _ => true) 0 (fun _ => 0)
    (fun _ x => if x = 0 then 1 else 0) (fun _ x => if x = 1 then 1 else 0) (fun _ => 1) (fun _ => 1) (fun _ => 0)
    1 1 1
    (fun g _ _ => by simp [harmNext])
    (fun g _ _ => by rw [hrem])
    rfl
    (fun _ x => by split_ifs <;> norm_num)
    (fun _ x hx => by simp at hx; simp [hx])
    (fun _ x => by split_ifs <;> norm_num)
    (fun _ => one_pos) zero_le_one (fun _ => by norm_num)
    (fun g _ => by simp [half, Fin.sum_univ_two])
    (fun _ => le_rfl)
    (fun g _ hg => by
      have := hcat g
      have hl : (g.length : ℝ) ≤ 1 := by exact_mod_cast hg
      simp only [Finset.sum_const_zero, add_zero]
      linarith)
  simp [harmWithin, failWithin, half, Fin.sum_univ_two] at h1
  norm_num at h1

/-- **Control for `harmWithin_const`: the union-bound value `n·a` is not exact.** Two outcomes of chance `1/2`, the
first a harm: over two rounds the chance is `3/4`, not `2·(1/2) = 1`. -/
theorem const_not_union :
    ¬ ∀ (P : Process (Fin 2)) (harm : List (Fin 2) → Fin 2 → Bool) (a : ℝ),
      (∀ h, Reach P h → harmNext P harm h = a) →
      ∀ n h, Reach P h → harmWithin P harm n h = n * a := by
  intro h
  have hnext : ∀ g, Reach half g → harmNext half (fun _ x => decide (x = 0)) g = 1 / 2 := by
    intro g _
    simp [harmNext, half, Fin.sum_univ_two]
  have h1 := h half (fun _ x => decide (x = 0)) (1 / 2) hnext 2 [] trivial
  have h2 := harmWithin_const half (fun _ x => decide (x = 0)) (1 / 2) hnext 2 [] trivial
  rw [h2] at h1
  norm_num at h1

/-- **Control for `harmWithin_le_restart`: `a ≤ 1` is needed.** With nothing ever harming and `a = 3`, two rounds give
`1 − (1 − 3)^2 = −3`, below the chance `0`. -/
theorem restart_needs_a_le_one :
    ¬ ∀ (P : Process (Fin 2)) (harm : List (Fin 2) → Fin 2 → Bool) (a : ℝ),
      (∀ h, Reach P h → harmNext P harm h ≤ a) →
      ∀ n h, Reach P h → harmWithin P harm n h ≤ 1 - (1 - a) ^ n := by
  intro h
  have h1 := h half (fun _ _ => false) 3 (fun g _ => by simp [harmNext]) 2 [] trivial
  have h0 := harmWithin_nonneg half (fun _ _ => false) 2 []
  norm_num at h1
  linarith

/-- **Control for `ville_first_crossing`: the supermartingale premise is needed.** Two outcomes of chance `1/2`;
`Mg [] = 1` and `Mg = 2` after the first round (expected value `2 > 1`); `c = 2`: the crossing chance within one round
is `1`, above `Mg [] / c = 1/2`. -/
theorem ville_needs_super :
    ¬ ∀ (P : Process (Fin 2)) (Mg : List (Fin 2) → ℝ) (c : ℝ), 0 < c → (∀ h, Reach P h → 0 ≤ Mg h) →
      ∀ n h, Reach P h → harmWithin P (fun h x => decide (c ≤ Mg (x :: h))) n h ≤ Mg h / c := by
  intro h
  have h1 := h half (fun g => if g = [] then 1 else 2) 2 two_pos (fun g _ => by split_ifs <;> norm_num) 1 []
    trivial
  simp [harmWithin, half, Fin.sum_univ_two] at h1
  norm_num at h1

/-- **Control for `race_long_run`: `η > 0` is needed.** With `η = 0` and no catches (`K = 0`, `ε = 1/2`) the chance
of a harm is `0` at every horizon, below `1 − K − ε = 1/2`. -/
theorem long_run_needs_eta_pos :
    ¬ ∀ (η K ε : ℝ) (κ : ℕ → ℝ), 0 ≤ η → (∀ i, 0 ≤ κ i) → (∀ i, η + κ i ≤ 1) →
      (∀ T, ∑ i ∈ Finset.range T, κ i ≤ K) → 0 < ε →
      ∃ T₀ : ℕ, ∀ T ≥ T₀, 1 - K - ε ≤ ∑ t ∈ Finset.range T, η * ∏ i ∈ Finset.range t, (1 - η - κ i) := by
  intro h
  obtain ⟨T₀, hT₀⟩ := h 0 0 (1 / 2) (fun _ => 0) le_rfl (fun _ => le_rfl) (fun _ => by norm_num)
    (fun T => by simp) (by norm_num)
  have h1 := hT₀ T₀ le_rfl
  simp at h1
  norm_num at h1

/-- **Control for `cap_rounds_mean`: the mean counts rounds, not quiet rounds.** At `J = 1`, `p = 1/2` the expected
round of the first trial is `2`, not the expected number of rounds without one, `J·(1 − p)/p = 1`. -/
theorem cap_mean_not_failures :
    ¬ HasSum (fun t : ℕ => if 1 ≤ t then (t : ℝ) * ((t - 1).choose (1 - 1) : ℝ) * (1 / 2 : ℝ) ^ 1 *
        (1 - 1 / 2 : ℝ) ^ (t - 1) else 0) (((1 : ℕ) : ℝ) * (1 - 1 / 2) / (1 / 2)) := by
  intro h
  have h2 := (cap_rounds_mean 1 (1 / 2) one_pos (by norm_num) (by norm_num)).2
  have h3 := h.unique h2
  norm_num at h3

/-- **Control for `threshold_panel_errors`: the factor `2` is needed.** With `q = 1/5`, `π = 1`, `w = 1/20`,
`ln(1/w)/(π − q)^2 ≈ 4.68 ≤ 5`, but a panel of five finding against at three or more finds against an honest party
with chance `181/3125 ≈ 0.0579 > 1/20`. -/
theorem threshold_needs_factor_two :
    ¬ ∀ (n : ℕ) (q π w : ℝ), 0 ≤ q → q < π → π ≤ 1 → 0 < w → w ≤ 1 → Real.log (1 / w) / (π - q) ^ 2 ≤ n →
      (∑ x ∈ Finset.range (n + 1),
          if (π + q) / 2 * n ≤ x then (n.choose x : ℝ) * q ^ x * (1 - q) ^ (n - x) else 0) ≤ w ∧
        (∑ x ∈ Finset.range (n + 1),
          if (x : ℝ) < (π + q) / 2 * n then (n.choose x : ℝ) * π ^ x * (1 - π) ^ (n - x) else 0) ≤ w := by
  intro h
  have he := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hc : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
  have h20 : (20 : ℝ) ≤ Real.exp 3 := by
    rw [h3]
    norm_num at hc
    linarith
  have hlog : Real.log 20 ≤ 3 := (Real.log_le_iff_le_exp (by norm_num)).mpr h20
  have hn : Real.log (1 / (1 / 20 : ℝ)) / (1 - 1 / 5 : ℝ) ^ 2 ≤ ((5 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    norm_num
    linarith
  have h1 := (h 5 (1 / 5) 1 (1 / 20) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) hn).1
  have c3 : Nat.choose 5 3 = 10 := by decide
  have c4 : Nat.choose 5 4 = 5 := by decide
  have c5 : Nat.choose 5 5 = 1 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
  norm_num [c3, c4, c5] at h1

/-- **Control for `room_entry_count`: exposure must be nonnegative.** Three newcomers, one round, exposures
`1, 1, −1` (total `1 = R`), `q_E = 1`: two qualify, above `R·T/q_E = 1`. -/
theorem entry_count_needs_nonneg :
    ¬ ∀ (x : Fin 3 → ℕ → ℝ) (R qE : ℝ) (T : ℕ), (∀ t < T, ∑ i, x i t ≤ R) → 0 < qE →
      ((Finset.univ.filter (fun i => qE ≤ ∑ t ∈ Finset.range T, x i t)).card : ℝ) ≤ R * T / qE := by
  intro h
  have h1 := h (fun i _ => if i = 2 then -1 else 1) 1 1 1
    (fun t _ => by simp [Fin.sum_univ_three]) one_pos
  simp only [Finset.sum_range_one] at h1
  rw [Nat.cast_one, mul_one, div_one] at h1
  have hsub : ({0, 1} : Finset (Fin 3)) ⊆
      Finset.univ.filter (fun i : Fin 3 => (1 : ℝ) ≤ if i = 2 then -1 else 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp
  have hc := Finset.card_le_card hsub
  have h2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  rw [h2] at hc
  have hc' : (2 : ℝ) ≤ ((Finset.univ.filter (fun i : Fin 3 => (1 : ℝ) ≤ if i = 2 then -1 else 1)).card : ℝ) := by
    exact_mod_cast hc
  linarith

/-- **Control for `room_entry_time`: the bound is attained, so it cannot be raised by a round.** One newcomer, one
round, exposure `1 = R = q_E`, `K₀ = 0`, `m = 1`: it qualifies in `T = 1 = (m − K₀)·q_E/R` rounds, not in `2`. -/
theorem entry_time_tight :
    ¬ ∀ (x : Fin 1 → ℕ → ℝ) (R qE : ℝ) (T K₀ m : ℕ), (∀ i t, 0 ≤ x i t) → (∀ t < T, ∑ i, x i t ≤ R) → 0 < qE →
      0 < R → m ≤ K₀ + (Finset.univ.filter (fun i => qE ≤ ∑ t ∈ Finset.range T, x i t)).card →
      ((m : ℝ) - K₀) * qE / R + 1 ≤ T := by
  intro h
  have h1 := h (fun _ _ => 1) 1 1 1 0 1 (fun _ _ => zero_le_one) (fun _ _ => by simp) one_pos one_pos (by simp)
  norm_num at h1

/-- **Control for `lives_cap_grows`: more lives than `L` at the larger deposit are needed.** With `B = 2`, `b = 1`,
`b' = 2`, `L = 1`, `κ = c = 1`: `⌊B/b'⌋ = 1 = L`, the formula's denominator is `0` (Lean's `x/0 = 0`), and the cap
at `b` is `1 > 0`. -/
theorem lives_cap_needs_room :
    ¬ ∀ (B b b' L κ c : ℝ), 0 < b → b ≤ b' → 0 < L → 0 ≤ κ → 0 < c →
      L * κ / (c * (((⌊B / b⌋₊ : ℕ) : ℝ) - L)) ≤ L * κ / (c * (((⌊B / b'⌋₊ : ℕ) : ℝ) - L)) := by
  intro h
  have h1 := h 2 1 2 1 1 1 one_pos (by norm_num) one_pos zero_le_one one_pos
  norm_num at h1

end Veil.GuaranteeControls
