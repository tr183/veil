/-
veil: negative controls for `Veil.Boundary`. PROOFS, 4 December 2026.
The statements are those of statements/BoundaryControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Boundary

namespace Veil.BoundaryControls

/-- **`netFree_rises_forever` needs `c ≥ 1`.** At `c = 1/2`, `A = ν β = 1`, the net service at count `0` is positive. -/
theorem rises_needs_c_ge_one : 0 < Veil.netFree 1 (1 / 2) 1 1 0 := by
  norm_num [Veil.netFree]

/-- **`netFree_rises_forever` needs `ν β > 0`.** At `A = ν β = 0`, `c = 2`, the net service is zero and does not rise. -/
theorem rises_needs_nu_beta_pos : ¬ (Veil.netFree 0 2 0 1 0 < Veil.netFree 0 2 0 1 1) := by
  norm_num [Veil.netFree]

/-- **`netFree_rises_forever` needs `A ≤ ν β`.** At `A = 3`, `ν β = 1`, `c = 1`, the net service at count `5` is
positive. -/
theorem rises_needs_A_le : 0 < Veil.netFree 3 1 1 1 5 := by
  norm_num [Veil.netFree]

/-- **`netFree_rises_forever` needs `c > 1` or `A < ν β`.** At `c = 1`, `A = ν β = 1`, it does not rise. -/
theorem rises_needs_strict : ¬ (Veil.netFree 1 1 1 1 0 < Veil.netFree 1 1 1 1 1) := by
  norm_num [Veil.netFree]

/-- **`netAt_sup_not_attained` needs `dem > 0`.** At `dem = −1` the net service stays at or below `−1`, so it does not
come within `1/2` of zero. -/
theorem sup_needs_dem_pos : ∀ j : ℕ, Veil.netAt 1 (-1) 2 1 1 j ≤ -1 := by
  intro j
  unfold Veil.netAt
  have h1 : (0 : ℝ) ≤ 1 * (1 / ((j : ℝ) + 1)) := by positivity
  linarith [min_le_left (-1 : ℝ) (1 / ((j : ℝ) + 2))]

/-- **`netFree_best_count` needs a premise on `c`.** At `c = −5/2`, `A = 1`, `ν β = 0` the net service falls, then
rises: no count has every step before it up and every step from it on not up. -/
theorem best_count_needs_c :
    ¬ ∃ jstar : ℕ, (∀ j : ℕ, j < jstar → Veil.netFree 1 (-5 / 2) 0 1 j < Veil.netFree 1 (-5 / 2) 0 1 (j + 1)) ∧
      ∀ j : ℕ, jstar ≤ j → Veil.netFree 1 (-5 / 2) 0 1 (j + 1) ≤ Veil.netFree 1 (-5 / 2) 0 1 j := by
  rintro ⟨js, h1, h2⟩
  rcases Nat.eq_zero_or_pos js with h0 | h0
  · have := h2 2 (by omega)
    norm_num [Veil.netFree] at this
  · have := h1 0 h0
    norm_num [Veil.netFree] at this

/-- **`netAt_best_count` needs `dem > 0`.** At `dem = 0`, `A = ν β = 1`, `c = 2`, the net service is `−1/(j + 1)`,
rising for ever: no count is best. -/
theorem best_needs_dem_pos :
    ¬ ∃ jstar : ℕ, ∀ j : ℕ, Veil.netAt 1 0 2 1 1 j ≤ Veil.netAt 1 0 2 1 1 jstar := by
  rintro ⟨js, h⟩
  have e : ∀ j : ℕ, Veil.netAt 1 0 2 1 1 j = -(1 / ((j : ℝ) + 1)) := by
    intro j
    unfold Veil.netAt
    rw [min_eq_left (by positivity : (0 : ℝ) ≤ 1 / ((j : ℝ) + 2))]
    ring
  have h1 := h (js + 1)
  rw [e, e] at h1
  push_cast at h1
  have h2 : (1 : ℝ) / ((js : ℝ) + 1 + 1) < 1 / ((js : ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  linarith

/-- **`net_grid_best` needs `ν ≥ 0`.** At `ν = −1` (with `β = 0`, `d₀ = 1`) the value rises with the deposit for ever. -/
theorem grid_needs_nu_nonneg :
    ¬ ∃ kstar : ℕ, ∀ k : ℕ, 1 ≤ k →
      min (1 : ℝ) (1 / (⌊(0 : ℝ) / (k * 1)⌋₊ + 1)) - (-1) * (k * 1) ≤
        min (1 : ℝ) (1 / (⌊(0 : ℝ) / (kstar * 1)⌋₊ + 1)) - (-1) * (kstar * 1) := by
  rintro ⟨ks, h⟩
  have h1 := h (ks + 1) (by omega)
  simp only [zero_div, Nat.floor_zero, Nat.cast_zero, zero_add] at h1
  push_cast at h1
  linarith

/-- **`net_grid_best` needs `d₀ > 0`.** At `d₀ = −1` (with `β = 0`, `ν = 1`) the value rises with `k` for ever. -/
theorem grid_needs_d_pos :
    ¬ ∃ kstar : ℕ, ∀ k : ℕ, 1 ≤ k →
      min (1 : ℝ) (1 / (⌊(0 : ℝ) / (k * (-1))⌋₊ + 1)) - 1 * (k * (-1)) ≤
        min (1 : ℝ) (1 / (⌊(0 : ℝ) / (kstar * (-1))⌋₊ + 1)) - 1 * (kstar * (-1)) := by
  rintro ⟨ks, h⟩
  have h1 := h (ks + 1) (by omega)
  simp only [zero_div, Nat.floor_zero, Nat.cast_zero, zero_add] at h1
  push_cast at h1
  linarith

/-- **`cap_greatest_in_range` needs the demands at most `M`.** One party with demand `2` and `M = 1` (`m = c = 1`,
`u = 0`, `a = 10`): no `θ ≤ 1` serves the party as much as the feasible `θ' = 2` does. -/
theorem cap_needs_D_le_M :
    ¬ ∃ θ : ℝ, θ ≤ 1 ∧ ∀ θ' : ℝ, Veil.hazard 1 1 (fun _ : Unit => (0 : ℝ)) (fun _ => min (2 : ℝ) θ') ≤ 10 →
      min (2 : ℝ) θ' ≤ min 2 θ := by
  rintro ⟨θ, h1, h⟩
  have hz := h 2 (by rw [Veil.hazard_const 1 1 _ _ (by simp)]; norm_num)
  have := min_le_right (2 : ℝ) θ
  norm_num at hz
  linarith

/-- **`cap_greatest_in_range` needs nonnegative demands (its signs of `c`, `u` are free).** One party with demand
`−1`, `u = −1`, `c = 0`, `a = 0`, `M = 1`: no `θ ∈ [0, 1]` is within the allotment, so there is no greatest. -/
theorem cap_needs_D_nonneg :
    ¬ ∃ θ : ℝ, IsGreatest {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
      Veil.hazard 1 0 (fun _ : Unit => (-1 : ℝ)) (fun _ => min (-1 : ℝ) θ) ≤ 0} θ := by
  rintro ⟨θ, ⟨h0, -, h⟩, -⟩
  rw [Veil.hazard_const 1 0 _ _ (by simp), min_eq_left (by linarith)] at h
  norm_num at h

/-- **`floor_greatest_in_range` needs `e ≥ 0`.** With `e = −1` no `φ ∈ [0, 1]` qualifies. -/
theorem floor_needs_e_nonneg :
    ¬ ∃ φ : ℝ, IsGreatest {φ : ℝ | 0 ≤ φ ∧ φ ≤ 1 ∧ ∀ _p : Unit, min (1 : ℝ) φ ≤ -1} φ := by
  rintro ⟨φ, ⟨h0, -, h⟩, -⟩
  have h1 := h ()
  have h2 : 0 ≤ min (1 : ℝ) φ := le_min zero_le_one h0
  linarith

/-- **`threshold_trichotomy` needs `f` monotone.** `f x = |x − 1/2|` is continuous, and against `c = 1/4` none of the
three cases holds. -/
theorem trichotomy_needs_monotone :
    Continuous (fun x : ℝ => |x - 1 / 2|) ∧
      ¬ ((∀ x : ℝ, 0 ≤ x → x ≤ 1 → (1 / 4 : ℝ) ≤ |x - 1 / 2|) ∨ (∀ x : ℝ, 0 ≤ x → x ≤ 1 → |x - 1 / 2| < 1 / 4) ∨
        ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ |t - 1 / 2| = 1 / 4 ∧
          ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (|x - 1 / 2| < 1 / 4 ↔ x < t)) := by
  refine ⟨continuous_abs.comp (continuous_id.sub continuous_const), ?_⟩
  rintro (h | h | ⟨t, ht0, -, -, h⟩)
  · have := h (1 / 2) (by norm_num) (by norm_num)
    norm_num at this
  · have := h 0 le_rfl (by norm_num)
    norm_num [abs_of_neg] at this
  · have := (h 0 le_rfl (by norm_num)).mpr ht0
    norm_num [abs_of_neg] at this

/-- **`threshold_trichotomy` needs `f` continuous.** The step `f x = 0` below `1/2` and `1` from `1/2` on is monotone,
and against `c = 1/2` none of the three cases holds: `f` never equals `1/2`. -/
theorem trichotomy_needs_continuous :
    Monotone (fun x : ℝ => if x < 1 / 2 then (0 : ℝ) else 1) ∧
      ¬ ((∀ x : ℝ, 0 ≤ x → x ≤ 1 → (1 / 2 : ℝ) ≤ (if x < 1 / 2 then (0 : ℝ) else 1)) ∨
        (∀ x : ℝ, 0 ≤ x → x ≤ 1 → (if x < 1 / 2 then (0 : ℝ) else 1) < 1 / 2) ∨
        ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (if t < 1 / 2 then (0 : ℝ) else 1) = 1 / 2 ∧
          ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ((if x < 1 / 2 then (0 : ℝ) else 1) < 1 / 2 ↔ x < t)) := by
  refine ⟨fun a b hab => ?_, ?_⟩
  · simp only
    split_ifs with h1 h2 h2 <;> norm_num
    linarith
  · rintro (h | h | ⟨t, -, -, ht, -⟩)
    · have := h 0 le_rfl (by norm_num)
      norm_num at this
    · have := h 1 (by norm_num) le_rfl
      norm_num at this
    · split_ifs at ht <;> norm_num at ht

/-- **`least_sym_plateau` needs `R > 0`.** At `R = 0`, `A = 1`, `λ = 1/2`: the least hazard `0` is below `A`, while
`λ < A/R = 0` fails. -/
theorem plateau_needs_R_pos : ¬ ((min (1 : ℝ) (0 * (1 / 2)) < 1 ↔ (1 / 2 : ℝ) < 1 / 0)) := by
  norm_num

end Veil.BoundaryControls
