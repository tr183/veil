/-
veil: negative controls for `Veil.Program`. PROOFS, 4 December 2026.
The statements are those of statements/ProgramControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control states, as a negation, that a nearby claim is false: a premise of the matching statement dropped, or its
conclusion strengthened. Each is a true statement (a counterexample exists, named in its docstring) and must be
provable; the nearby claim itself must not be.
-/
import Veil.Program

open scoped BigOperators

namespace Veil.ProgramControls

open Veil Veil.Program

/-- (helper) With one party, `m = 1` and no own hazard, the hazard is `c` times the one exposure. -/
theorem hazard_fin1 (c : ℝ) (f : Fin 1 → ℝ) : hazard 1 c (fun _ => 0) f = c * f 0 := by
  have hf : f = fun _ => f 0 := funext fun q => by rw [Subsingleton.elim q 0]
  unfold hazard
  rw [hf, topSum_const 1 (f 0) (by simp)]
  simp

/-- (helper) With one party the sorted values are that party's value. -/
theorem sortedValues_fin1 (e : Fin 1 → ℝ) : sortedValues e = [e 0] := by
  unfold sortedValues
  rw [Finset.univ_unique]
  simp

/-- (helper) A strict lexicographic comparison of two one-entry lists is the comparison of the entries. -/
theorem lex_single (a b : ℝ) (h : List.Lex (· < ·) [a] [b]) : a < b := by
  cases h with
  | rel h => exact h
  | cons h => cases h

/-- **Control for `hazard_ind`: `m ≤ n` is needed.** With one party and `m = 2` there is no set of two parties, so
`Top_2` is `0` by convention, while `min 2 |T| = 1` for `T` the whole set (`c = 1`, `u = 0`). -/
theorem hazard_ind_needs_m_le_n :
    ¬ ∀ (m : ℕ) (c : ℝ) (u : Fin 1 → ℝ) (T : Finset (Fin 1)),
      hazard m c u (ind T) = c * ((min m T.card : ℕ) : ℝ) + ∑ p ∈ T, u p := by
  intro h
  have h1 := h 2 1 (fun _ => 0) Finset.univ
  unfold hazard at h1
  rw [topSum_of_lt _ (by simp)] at h1
  norm_num at h1

/-- **Control for `best_set_by_record`: equal sizes are needed.** With two parties, `S` both of them (the premise on
records holds vacuously) and `T` empty, `m = 1`, `c = 1`, `u = 0`: `hazard (ind S) = 1 > 0 = hazard (ind T)`. -/
theorem best_set_needs_equal_size :
    ¬ ∀ (m : ℕ) (c : ℝ) (u : Fin 2 → ℝ) (S T : Finset (Fin 2)),
      (∀ p ∈ S, ∀ q ∉ S, u p ≤ u q) → hazard m c u (ind S) ≤ hazard m c u (ind T) := by
  intro h
  have h1 := h 1 1 (fun _ => 0) Finset.univ ∅ (fun p _ q hq => absurd (Finset.mem_univ q) hq)
  rw [hazard_ind 1 1 _ _ (by simp), hazard_ind 1 1 _ _ (by simp)] at h1
  norm_num at h1

/-- **Control for `cap_exists`: `a ≥ 0` is needed.** With one party, `m = 1`, `c = 1`, `u = 0`, `D = 1` and
`a = −1`, no cap `θ ≥ 0` is within the allotment. -/
theorem cap_exists_needs_a_nonneg :
    ¬ ∀ (m : ℕ) (c a : ℝ) (u D : Fin 1 → ℝ), 0 < c → (∀ p, 0 ≤ u p) → 0 < m → m ≤ Fintype.card (Fin 1) → (∀ p, 0 ≤ D p) →
      ∃ θ : ℝ, 0 ≤ θ ∧ hazard m c u (fun p => min (D p) θ) ≤ a ∧
        ((∀ q, D q ≤ θ) ∨ hazard m c u (fun p => min (D p) θ) = a) ∧
        ∀ θ' : ℝ, hazard m c u (fun p => min (D p) θ') ≤ a → ∀ p, min (D p) θ' ≤ min (D p) θ := by
  intro h
  obtain ⟨θ, hθ0, hle, -⟩ := h 1 1 (-1) (fun _ => 0) (fun _ => 1) one_pos (fun _ => le_rfl) one_pos (by simp)
    (fun _ => zero_le_one)
  have h0 := (hazard_nonneg 1 1 (fun _ : Fin 1 => (0 : ℝ)) (fun _ => min 1 θ) zero_le_one (fun _ => le_rfl)
    (fun _ => le_min zero_le_one hθ0)).trans hle
  norm_num at h0

/-- **Control for `cap_leximin`: tightness is needed.** With one party, `m = 1`, `c = 1`, `u = 0`, `D = 1`, `a = 1`
and the cap `θ = 0` (neither at least the demand nor using the allotment), the allocation `e = 1` is within the
allotment and leximin-better than `min D θ = 0`. -/
theorem cap_leximin_needs_tight :
    ¬ ∀ (m : ℕ) (c a θ : ℝ) (u D e : Fin 1 → ℝ), 0 < c → (∀ p, 0 ≤ u p) → 0 < m → m ≤ Fintype.card (Fin 1) →
      (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) → hazard m c u e ≤ a → (e ≠ fun p => min (D p) θ) →
      List.Lex (· < ·) (sortedValues e) (sortedValues (fun p => min (D p) θ)) := by
  intro h
  have hhaz : hazard 1 1 (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 1) ≤ 1 := by
    rw [hazard_fin1]
    norm_num
  have hne : (fun _ : Fin 1 => (1 : ℝ)) ≠ fun p => min ((fun _ : Fin 1 => (1 : ℝ)) p) 0 := by
    intro heq
    have h2 := congrFun heq 0
    norm_num at h2
  have h1 := h 1 1 1 0 (fun _ => 0) (fun _ => 1) (fun _ => 1) one_pos (fun _ => le_rfl) one_pos (by simp)
    (fun _ => zero_le_one) (fun _ => le_rfl) hhaz hne
  rw [sortedValues_fin1, sortedValues_fin1] at h1
  have h2 := lex_single _ _ h1
  norm_num at h2

/-- **Control for `price_of_floor`: `n ≤ R·(c·m + U)` is needed.** At `n = 2`, `c = 1`, `m = 1`, `U = 0`, `R = 1` the
critical weight `1 − n/((c·m + U)·R) = −1` is negative. -/
theorem price_of_floor_needs_R :
    ¬ ∀ (n c m U R : ℝ), 0 < n → 0 < c → 0 < m → 0 ≤ U → 0 ≤ 1 - n / ((c * m + U) * R) := by
  intro h
  have h1 := h 2 1 1 0 1 (by norm_num) one_pos one_pos le_rfl
  norm_num at h1

/-- **Control for `lottery_cap_unique`: the weight must lie strictly above the critical weight.** Two parties,
`m = 1`, `c = 1`, `u = (0, 1)`, so `c·m + U = 2` and `R = 1` bounds every set; at `ϖ = 0` the weight is exactly
critical, `((1 − ϖ)/n)·R = 1/2 = 1/(c·m + U)`. With `a = 1`, the allocation `e = (1, 0)` is within the allotment and
has value `1/2`, the common cap's, yet is not the common cap. -/
theorem lottery_unique_needs_strict :
    ¬ ∀ (m : ℕ) (c a R ϖ φ : ℝ) (u e : Fin 2 → ℝ), 0 < c → (∀ p, 0 ≤ u p) → 0 < m → m ≤ Fintype.card (Fin 2) → 0 ≤ ϖ →
      ϖ ≤ 1 → (∀ T : Finset (Fin 2), T.Nonempty → (T.card : ℝ) ≤ R * hazard m c u (ind T)) →
      (1 - ϖ) / Fintype.card (Fin 2) * R ≤ 1 / (c * m + ∑ p, u p) → (∀ p, 0 ≤ e p) → hazard m c u e ≤ a → (∀ p, φ ≤ e p) →
      a / (c * m + ∑ p, u p) ≤ ϖ * φ + (1 - ϖ) / Fintype.card (Fin 2) * ∑ p, e p →
      e = fun _ => a / (c * m + ∑ p, u p) := by
  intro h
  have hu0 : ∀ p, 0 ≤ (![0, 1] : Fin 2 → ℝ) p := by
    intro p
    fin_cases p <;> simp
  have hT : ∀ T : Finset (Fin 2), T.Nonempty → (T.card : ℝ) ≤ 1 * hazard 1 1 ![0, 1] (ind T) := by
    intro T hT
    rw [hazard_ind 1 1 _ T (by simp), one_mul, one_mul]
    have hs : 0 ≤ ∑ p ∈ T, (![0, 1] : Fin 2 → ℝ) p := Finset.sum_nonneg fun p _ => hu0 p
    have hc1 : 1 ≤ T.card := Finset.card_pos.mpr hT
    have hc2 : T.card ≤ 2 := by simpa using Finset.card_le_univ T
    rcases Nat.lt_or_ge T.card 2 with h1 | h2
    · have h3 : T.card = 1 := by omega
      rw [h3]
      norm_num
      linarith
    · have hTu : T = Finset.univ := Finset.eq_univ_of_card T (by simp; omega)
      subst hTu
      norm_num [Fin.sum_univ_two]
  have hhaz : hazard 1 1 ![0, 1] ![1, 0] ≤ 1 := by
    unfold hazard
    have h1 : topSum 1 (![1, 0] : Fin 2 → ℝ) ≤ (1 : ℕ) * 1 :=
      topSum_le_of_cap 1 _ 1 (by simp) fun p => by fin_cases p <;> simp
    simp [Fin.sum_univ_two] at h1 ⊢
    linarith
  have h1 := h 1 1 1 1 0 0 ![0, 1] ![1, 0] one_pos hu0 one_pos (by simp) le_rfl zero_le_one hT
    (by simp [Fin.sum_univ_two]; norm_num) (fun p => by fin_cases p <;> simp) hhaz
    (fun p => by fin_cases p <;> simp) (by simp [Fin.sum_univ_two]; norm_num)
  have h2 := congrFun h1 0
  norm_num [Fin.sum_univ_two] at h2

/-- **Control for `cap_strategyproof`: it is useful work, not the allocation, that a misreport cannot raise.** One
party, `m = 1`, `c = 1`, `u = 0`, `a = 10`, true demand `d = 1` served under the tight cap `θ = 1`; reporting
`d' = 5` with the tight cap `θ' = 5` raises its allocation from `1` to `5` (of which only `1` is useful). -/
theorem strategyproof_is_about_useful_work :
    ¬ ∀ (m : ℕ) (c a θ θ' d d' : ℝ) (u D : Fin 1 → ℝ) (p : Fin 1), 0 < c → (∀ q, 0 ≤ u q) → 0 < m → m ≤ Fintype.card (Fin 1) →
      hazard m c u (fun q => min (Function.update D p d q) θ) ≤ a →
      ((∀ q, Function.update D p d q ≤ θ) ∨ hazard m c u (fun q => min (Function.update D p d q) θ) = a) →
      hazard m c u (fun q => min (Function.update D p d' q) θ') ≤ a →
      ((∀ q, Function.update D p d' q ≤ θ') ∨
        hazard m c u (fun q => min (Function.update D p d' q) θ') = a) →
      min d' θ' ≤ min d θ := by
  intro h
  have h1 := h 1 1 10 1 5 1 5 (fun _ => 0) (fun _ => 0) 0 one_pos (fun _ => le_rfl) one_pos (by simp)
    (by rw [hazard_fin1]; norm_num)
    (Or.inl fun q => by rw [Subsingleton.elim q 0, Function.update_self])
    (by rw [hazard_fin1]; norm_num)
    (Or.inl fun q => by rw [Subsingleton.elim q 0, Function.update_self])
  norm_num at h1

/-- **Control for `room_move_le`: `u p ≤ u₀` is needed.** One party, `m = 1`, `c = 0`, `u = 2`, `u₀ = 1`, room `1`,
`e = 0`: moving the unit of room to the party raises the hazard from `1` to `2`. -/
theorem room_move_needs_record :
    ¬ ∀ (m : ℕ) (c u₀ R δ : ℝ) (u e : Fin 1 → ℝ) (p : Fin 1), 0 ≤ c → 0 ≤ δ →
      c * (topSum m (Function.update e p (e p + δ)) + (R - δ)) +
          ∑ q, u q * Function.update e p (e p + δ) q + u₀ * (R - δ) ≤
        c * (topSum m e + R) + ∑ q, u q * e q + u₀ * R := by
  intro h
  have h1 := h 1 0 1 1 1 (fun _ => 2) (fun _ => 0) 0 le_rfl zero_le_one
  norm_num at h1

/-- **Control for `room_displacement`: a unit of room costs `c + u₀`, not `u₀` alone.** One party, `m = 1`, `c = 1`,
`u = 0`, `u₀ = 0`, `a = 1`: the level `1` with no room and the level `0` with room `1` both use the allotment, and
the established work falls by `1`, not by `n·u₀/(c·m + U)·1 = 0`. -/
theorem room_displacement_counts_c :
    ¬ ∀ (m : ℕ) (c u₀ a θ₁ θ₂ R₁ R₂ : ℝ) (u : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 < c * m + ∑ p, u p →
      c * (topSum m (fun _ : Fin 1 => θ₁) + R₁) + ∑ p, u p * θ₁ + u₀ * R₁ = a →
      c * (topSum m (fun _ : Fin 1 => θ₂) + R₂) + ∑ p, u p * θ₂ + u₀ * R₂ = a →
      (Fintype.card (Fin 1) : ℝ) * θ₁ - Fintype.card (Fin 1) * θ₂ =
        Fintype.card (Fin 1) * u₀ / (c * m + ∑ p, u p) * (R₂ - R₁) := by
  intro h
  have h1 := h 1 1 0 1 1 0 0 1 (fun _ => 0) (by simp) (by simp)
    (by rw [topSum_const 1 1 (by simp)]; simp) (by rw [topSum_const 1 0 (by simp)]; simp)
  norm_num at h1

/-- **Control for `removal_round_level`: the removal-backed class is not charged per round.** One party, in `B`, and
`Fs` empty, `m = 2`, `c = 1`, `u = 1`, `N = 0`, `a = 1`, `θR = 1`: the level `ℓ = 1` is within the allotment, above
`a/(c·m + U + N·(c + u₀)) = 1/3`, the bound that would charge it `c·m` every round. -/
theorem removal_level_not_per_round :
    ¬ ∀ (m : ℕ) (N c u₀ a ℓ x θR : ℝ) (u e : Fin 1 → ℝ) (B Fs : Finset (Fin 1)), 0 < c → (∀ p, 0 < u p) →
      0 ≤ u₀ → 0 ≤ N → B.Nonempty → (∀ p ∈ B, e p ≤ θR) →
      c * topSum (min m Fs.card) (fun p => if p ∈ Fs then e p else 0) + ∑ p, u p * e p + N * (c + u₀) * x ≤ a →
      (∀ p, ℓ ≤ e p) → ℓ ≤ x → ℓ ≤ a / (c * m + ∑ p, u p + N * (c + u₀)) := by
  intro h
  have h0 : topSum (min 2 (∅ : Finset (Fin 1)).card) (fun p => if p ∈ (∅ : Finset (Fin 1)) then (1 : ℝ) else 0) = 0 := by
    have e : (fun p : Fin 1 => if p ∈ (∅ : Finset (Fin 1)) then (1 : ℝ) else 0) = fun _ => 0 := funext fun p => by simp
    rw [e]
    exact topSum_zero _
  have h1 := h 2 0 1 0 1 1 1 1 (fun _ => 1) (fun _ => 1) Finset.univ ∅ one_pos (fun _ => one_pos) le_rfl le_rfl
    Finset.univ_nonempty (fun _ _ => le_rfl) (by rw [h0]; simp) (fun _ => le_rfl) le_rfl
  norm_num at h1

/-- **Control for `removal_round_attained`: the room must be charged.** One party in `Fs`, `m = 1`, `c = 1`, `u = 1`,
`u₀ = 0`, `N = 1`, `a = 2`, `θR = 10`: the level `min θR (a/(c·min(m, |Fs|) + U)) = 1`, which leaves the room out of the
denominator, puts the round at hazard `3 > 2`. -/
theorem removal_attained_needs_room :
    ¬ ∀ (m : ℕ) (N c u₀ a θR : ℝ) (u : Fin 1 → ℝ) (Fs : Finset (Fin 1)), 0 < c → (∀ p, 0 < u p) → 0 ≤ u₀ →
      0 ≤ N → 0 ≤ θR → 0 ≤ a →
      c * topSum (min m Fs.card) (fun p => if p ∈ Fs then
            min θR (a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ q, u q)) else 0) +
          ∑ p, u p * min θR (a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ q, u q)) +
          N * (c + u₀) * min θR (a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ q, u q)) ≤ a := by
  intro h
  have h1 := h 1 1 1 0 2 10 (fun _ => 1) Finset.univ one_pos (fun _ => one_pos) le_rfl zero_le_one (by norm_num)
    (by norm_num)
  simp only [Finset.mem_univ, ite_true, Finset.card_univ, Fintype.card_fin, min_self, Nat.cast_one] at h1
  rw [topSum_const 1 _ (by simp)] at h1
  norm_num at h1

/-- **Control for `weights_up_closed`: optimality at `ϖ = 1` is needed.** One party; `X = {x, e}` with floors
`F x = 0`, `F e = 1` and work `x = 10`, `e = 0`: `x` is optimal at `ϖ₀ = 0` and not at `ϖ = 1`. -/
theorem weights_up_needs_top :
    ¬ ∀ (X : Set (Fin 1 → ℝ)) (F : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) (ϖ₀ ϖ : ℝ),
      (∀ e ∈ X, ϖ₀ * F e + (1 - ϖ₀) / Fintype.card (Fin 1) * ∑ p, e p ≤ ϖ₀ * F x + (1 - ϖ₀) / Fintype.card (Fin 1) * ∑ p, x p) →
      ϖ₀ ≤ ϖ → ϖ ≤ 1 →
      ∀ e ∈ X, ϖ * F e + (1 - ϖ) / Fintype.card (Fin 1) * ∑ p, e p ≤ ϖ * F x + (1 - ϖ) / Fintype.card (Fin 1) * ∑ p, x p := by
  intro h
  have h0 : ∀ e ∈ ({fun _ => 10, fun _ => 0} : Set (Fin 1 → ℝ)),
      0 * (fun f : Fin 1 → ℝ => 1 - f 0 / 10) e + (1 - 0) / Fintype.card (Fin 1) * ∑ p, e p ≤
        0 * (fun f : Fin 1 → ℝ => 1 - f 0 / 10) (fun _ => 10) + (1 - 0) / Fintype.card (Fin 1) * ∑ p, (fun _ : Fin 1 => (10 : ℝ)) p := by
    intro e he
    rcases he with rfl | he
    · simp
    · rw [Set.mem_singleton_iff] at he
      subst he
      norm_num
  have h1 := h {fun _ => 10, fun _ => 0} (fun f => 1 - f 0 / 10) (fun _ => 10) 0 1 h0 zero_le_one le_rfl
    (fun _ => 0) (by simp)
  norm_num at h1

/-- **Control for `weights_ratio_iff`: the tie premise is needed.** One party; `X = {x, e}` with equal floors `0` and
work `x = 0`, `e = 1`: at `ϖ = 1/2` the ratio condition holds vacuously, yet `e` beats `x`. -/
theorem weights_ratio_needs_tie :
    ¬ ∀ (X : Set (Fin 1 → ℝ)) (F : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) (ϖ : ℝ), 0 ≤ ϖ → ϖ < 1 →
      (∀ e ∈ X, F e ≤ F x) →
      ((∀ e ∈ X, ϖ * F e + (1 - ϖ) / Fintype.card (Fin 1) * ∑ p, e p ≤ ϖ * F x + (1 - ϖ) / Fintype.card (Fin 1) * ∑ p, x p) ↔
        ∀ e ∈ X, F e < F x → (∑ p, e p - ∑ p, x p) / Fintype.card (Fin 1) ≤ ϖ / (1 - ϖ) * (F x - F e)) := by
  intro h
  have h1 := h {fun _ => 0, fun _ => 1} (fun _ => 0) (fun _ => 0) (1 / 2) (by norm_num) (by norm_num)
    (fun _ _ => le_rfl)
  have h2 := h1.mpr fun e _ hlt => absurd hlt (lt_irrefl _)
  have h3 := h2 (fun _ => 1) (by simp)
  norm_num at h3

end Veil.ProgramControls
