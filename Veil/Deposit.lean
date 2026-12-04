/-
veil: the deposit's size (V6). PROOFS, 4 December 2026.
The statements are those of statements/Deposit_Statements.lean, word for word.
Every party past entry posts a deposit `b > 0`, and an actor with budget `β ≥ 0` must fund the deposits of the
parties it controls, so it fields at most `⌊β/b⌋₊` of them. With `ξ` independent parties colluding and
one unit for the unlinked names, the adversary holds `m(b) = ⌊β/b⌋₊ + ξ + 1` units. With every party at the common
cap, the per-round program gives the cap `θ(b) = a/(γῑ·m(b) + U)`, written here `A/(⌊β/b⌋₊ + c)` with
`γῑ > 0`, `A = a/(γῑ) > 0` and `c = ξ + 1 + U/(γῑ) ≥ 1` (`U ≥ 0` the non-deliberate hazard per unit of cap, summed over the
parties). Each party has demand `dem > 0` and is served `min dem (θ b)`; locking a unit of capital for a round costs a
party `ν ≥ 0` units of work.
-/
import Mathlib

namespace Veil

/-- Helper: a deposit just above the infimum `β/(j + 1)`, by a margin `δ > 0` with `δ (j + 1)² ≤ β`, is positive
and lets the actor field exactly `j` fronts. -/
theorem deposit_near_inf (β δ : ℝ) (j : ℕ) (hβ : 0 < β) (hδ : 0 < δ)
    (hδ1 : δ * (((j : ℝ) + 1) * ((j : ℝ) + 1)) ≤ β) :
    0 < β / ((j : ℝ) + 1) + δ ∧ ⌊β / (β / ((j : ℝ) + 1) + δ)⌋₊ = j := by
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hb : 0 < β / ((j : ℝ) + 1) + δ := add_pos (div_pos hβ hj1) hδ
  have hq : β / ((j : ℝ) + 1) * ((j : ℝ) + 1) = β := div_mul_cancel₀ β hj1.ne'
  have hqδ : δ * ((j : ℝ) + 1) ≤ β / ((j : ℝ) + 1) := by
    rw [le_div_iff₀ hj1]
    linarith
  have hjδ : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg j) hδ.le
  refine ⟨hb, ?_⟩
  rw [Nat.floor_eq_iff (div_pos hβ hb).le]
  constructor
  · rw [le_div_iff₀ hb]
    linarith
  · rw [div_lt_iff₀ hb]
    linarith

/-- Helper: the step of `netFree` from `j` to `j + 1`, unfolded, over a common positive denominator. -/
theorem netFree_diff_aux (A c β ν : ℝ) (hc : 0 < c) (j : ℕ) :
    (A / (((j + 1 : ℕ) : ℝ) + c) - ν * (β / (((j + 1 : ℕ) : ℝ) + 1)))
      - (A / ((j : ℝ) + c) - ν * (β / ((j : ℝ) + 1)))
      = (ν * β * (((j : ℝ) + c) * ((j : ℝ) + c + 1)) - A * (((j : ℝ) + 1) * ((j : ℝ) + 2)))
        / ((((j : ℝ) + c) * ((j : ℝ) + c + 1)) * (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : (j : ℝ) + c ≠ 0 := (by linarith : (0 : ℝ) < (j : ℝ) + c).ne'
  have h2 : (j : ℝ) + 1 + c ≠ 0 := (by linarith : (0 : ℝ) < (j : ℝ) + 1 + c).ne'
  have h3 : (j : ℝ) + 1 ≠ 0 := (by linarith : (0 : ℝ) < (j : ℝ) + 1).ne'
  have h4 : (j : ℝ) + 1 + 1 ≠ 0 := (by linarith : (0 : ℝ) < (j : ℝ) + 1 + 1).ne'
  have h5 : (j : ℝ) + c + 1 ≠ 0 := (by linarith : (0 : ℝ) < (j : ℝ) + c + 1).ne'
  have h6 : (j : ℝ) + 2 ≠ 0 := (by linarith : (0 : ℝ) < (j : ℝ) + 2).ne'
  push_cast
  field_simp
  ring

/-- **V6, the count of fronts.** An actor with budget `β ≥ 0` facing a deposit `b > 0`
fields at most `J` fronts, `⌊β/b⌋₊ ≤ J`, exactly when `b > β/(J + 1)`. -/
theorem fronts_le_iff (β b : ℝ) (J : ℕ) (hβ : 0 ≤ β) (hb : 0 < b) :
    ⌊β / b⌋₊ ≤ J ↔ β / (J + 1) < b := by
  have hx : 0 ≤ β / b := div_nonneg hβ hb.le
  have hJ : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  rw [← Nat.lt_add_one_iff, Nat.floor_lt hx, div_lt_iff₀ hb, div_lt_iff₀ hJ]
  push_cast
  constructor <;> intro h <;> linarith

/-- **V6, a deposit lies above the infimum for its count.** For `β ≥ 0` and `b > 0`,
`β/(⌊β/b⌋₊ + 1) < b`: the deposits that allow at most `j` fronts are those above `β/(j + 1)`, and none equals it. -/
theorem least_deposit_lt (β b : ℝ) (hβ : 0 ≤ β) (hb : 0 < b) :
    β / (⌊β / b⌋₊ + 1) < b := by
  exact (fronts_le_iff β b ⌊β / b⌋₊ hβ hb).mp le_rfl

/-- **V6, the deposits that give full service.** Let `A, dem > 0` and `0 < c ≤ A/dem`. Every party is served its
whole demand, `dem ≤ A/(⌊β/b⌋₊ + c)`, exactly when `b > β/(J + 1)`, where `J = ⌊A/dem − c⌋₊` is the most fronts at
which the cap still covers demand. `β/(J + 1)` is an infimum, not a least deposit: at it the actor fields `J + 1`. -/
theorem full_service_iff (A dem c β b : ℝ) (hA : 0 < A) (hdem : 0 < dem) (hc0 : 0 < c) (hc : c ≤ A / dem)
    (hβ : 0 ≤ β) (hb : 0 < b) :
    dem ≤ A / (⌊β / b⌋₊ + c) ↔ β / (⌊A / dem - c⌋₊ + 1) < b := by
  have hpos : (0 : ℝ) < (⌊β / b⌋₊ : ℝ) + c := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hc0
  have hx : 0 ≤ A / dem - c := sub_nonneg.mpr hc
  rw [← fronts_le_iff β b _ hβ hb, Nat.le_floor_iff hx, le_div_iff₀ hpos, le_sub_iff_add_le, le_div_iff₀ hdem]
  constructor <;> intro h <;> linarith

/-- **V6, when no deposit gives full service.** If `A/dem < c` (with `A, dem > 0`), no deposit serves the whole
demand: the independent colluders, the unlinked unit and the non-deliberate hazard already take the cap below it. -/
theorem no_full_service (A dem c β b : ℝ) (hA : 0 < A) (hdem : 0 < dem) (hc : A / dem < c) (hβ : 0 ≤ β)
    (hb : 0 < b) :
    A / (⌊β / b⌋₊ + c) < dem := by
  have hc0 : 0 < c := lt_trans (div_pos hA hdem) hc
  have hn : (0 : ℝ) ≤ (⌊β / b⌋₊ : ℝ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < (⌊β / b⌋₊ : ℝ) + c := by linarith
  rw [div_lt_iff₀ hpos]
  rw [div_lt_iff₀ hdem] at hc
  linarith [mul_nonneg hdem.le hn]

/-- The supremum of a party's net service over the deposits that let the actor field exactly `j` fronts: what it is
served, at most its demand, less the price of capital at the infimum `β/(j + 1)` of those deposits, `ν β/(j + 1)`.
It is approached, and not attained when `ν β > 0`. -/
noncomputable def netAt (A dem c β ν : ℝ) (j : ℕ) : ℝ :=
  min dem (A / (j + c)) - ν * (β / (j + 1))

/-- **V6, the exact net service is bounded by its count.** For `ν ≥ 0`, `β ≥ 0` and every deposit `b > 0`, a
party's net service is at most `netAt` at the count `⌊β/b⌋₊` that the deposit allows. -/
theorem net_le_netAt (A dem c β ν b : ℝ) (hν : 0 ≤ ν) (hβ : 0 ≤ β) (hb : 0 < b) :
    min dem (A / (⌊β / b⌋₊ + c)) - ν * b ≤ netAt A dem c β ν ⌊β / b⌋₊ := by
  unfold netAt
  have h := least_deposit_lt β b hβ hb
  have h2 := mul_le_mul_of_nonneg_left h.le hν
  linarith

/-- **V6, and the bound is approached.** For `β > 0`, `ν ≥ 0`, every count `j` and every `η > 0`, some deposit
`b > 0` lets the actor field exactly `j` fronts and gives a net service above `netAt j − η`. -/
theorem netAt_approached (A dem c β ν : ℝ) (hβ : 0 < β) (hν : 0 ≤ ν) (j : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b, 0 < b ∧ ⌊β / b⌋₊ = j ∧ netAt A dem c β ν j - η < min dem (A / (⌊β / b⌋₊ + c)) - ν * b := by
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hν1 : (0 : ℝ) < ν + 1 := by linarith
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (((j : ℝ) + 1) * ((j : ℝ) + 1)) ≤ β ∧ δ * (ν + 1) ≤ η :=
    ⟨min (β / (((j : ℝ) + 1) * ((j : ℝ) + 1))) (η / (ν + 1)),
      lt_min (div_pos hβ (mul_pos hj1 hj1)) (div_pos hη hν1),
      (le_div_iff₀ (mul_pos hj1 hj1)).mp (min_le_left _ _),
      (le_div_iff₀ hν1).mp (min_le_right _ _)⟩
  obtain ⟨hb, hfl⟩ := deposit_near_inf β δ j hβ hδ hδ1
  refine ⟨β / ((j : ℝ) + 1) + δ, hb, hfl, ?_⟩
  rw [hfl]
  unfold netAt
  linarith

/-- **V6, the counts a capital limit allows.** If every party to be served can lock `w > 0` (the poorest no more),
the counts of fronts that some affordable deposit `b ∈ (0, w]` allows are exactly those at least `⌊β/w⌋₊` (`β > 0`).
A deposit above `w` excludes at least the poorest of them, so the exact rule chooses among the counts `j ≥ ⌊β/w⌋₊`. -/
theorem affordable_counts_iff (β w : ℝ) (hβ : 0 < β) (hw : 0 < w) (j : ℕ) :
    (∃ b, 0 < b ∧ b ≤ w ∧ ⌊β / b⌋₊ = j) ↔ ⌊β / w⌋₊ ≤ j := by
  constructor
  · rintro ⟨b, hb, hbw, hbj⟩
    rw [← hbj]
    exact Nat.floor_mono (div_le_div_of_nonneg_left hβ.le hb hbw)
  · intro hj
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hqw : β / ((j : ℝ) + 1) < w := (fronts_le_iff β w j hβ.le hw).mp hj
    obtain ⟨δ, hδ, hδ1, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (((j : ℝ) + 1) * ((j : ℝ) + 1)) ≤ β ∧
        δ ≤ w - β / ((j : ℝ) + 1) :=
      ⟨min (β / (((j : ℝ) + 1) * ((j : ℝ) + 1))) (w - β / ((j : ℝ) + 1)),
        lt_min (div_pos hβ (mul_pos hj1 hj1)) (sub_pos.mpr hqw),
        (le_div_iff₀ (mul_pos hj1 hj1)).mp (min_le_left _ _), min_le_right _ _⟩
    obtain ⟨hb, hfl⟩ := deposit_near_inf β δ j hβ hδ hδ1
    exact ⟨β / ((j : ℝ) + 1) + δ, hb, by linarith, hfl⟩

/-- **V6, and within the limit the bound is approached.** For `β > 0`, `ν ≥ 0`, `w > 0`, every count `j ≥ ⌊β/w⌋₊`
and every `η > 0`, some affordable deposit `b ∈ (0, w]` lets the actor field exactly `j` fronts and gives a net
service above `netAt j − η`. -/
theorem netAt_approached_capped (A dem c β ν w : ℝ) (hβ : 0 < β) (hν : 0 ≤ ν) (hw : 0 < w) (j : ℕ)
    (hj : ⌊β / w⌋₊ ≤ j) (η : ℝ) (hη : 0 < η) :
    ∃ b, 0 < b ∧ b ≤ w ∧ ⌊β / b⌋₊ = j ∧
      netAt A dem c β ν j - η < min dem (A / (⌊β / b⌋₊ + c)) - ν * b := by
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hν1 : (0 : ℝ) < ν + 1 := by linarith
  have hqw : β / ((j : ℝ) + 1) < w := (fronts_le_iff β w j hβ.le hw).mp hj
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (((j : ℝ) + 1) * ((j : ℝ) + 1)) ≤ β ∧
      δ * (ν + 1) ≤ η ∧ δ ≤ w - β / ((j : ℝ) + 1) :=
    ⟨min (min (β / (((j : ℝ) + 1) * ((j : ℝ) + 1))) (η / (ν + 1))) (w - β / ((j : ℝ) + 1)),
      lt_min (lt_min (div_pos hβ (mul_pos hj1 hj1)) (div_pos hη hν1)) (sub_pos.mpr hqw),
      (le_div_iff₀ (mul_pos hj1 hj1)).mp ((min_le_left _ _).trans (min_le_left _ _)),
      (le_div_iff₀ hν1).mp ((min_le_left _ _).trans (min_le_right _ _)),
      min_le_right _ _⟩
  obtain ⟨hb, hfl⟩ := deposit_near_inf β δ j hβ hδ hδ1
  refine ⟨β / ((j : ℝ) + 1) + δ, hb, by linarith, hfl, ?_⟩
  rw [hfl]
  unfold netAt
  linarith

/-- The net service without the demand bound: `A/(j + c) − ν β/(j + 1)`. -/
noncomputable def netFree (A c β ν : ℝ) (j : ℕ) : ℝ :=
  A / (j + c) - ν * (β / (j + 1))

/-- **V6, one more front.** For `c > 0`, allowing one more front does not lower `netFree` exactly when
`A (j + 1)(j + 2) ≤ ν β (j + c)(j + c + 1)`. -/
theorem netFree_step_iff (A c β ν : ℝ) (hc : 0 < c) (j : ℕ) :
    netFree A c β ν j ≤ netFree A c β ν (j + 1) ↔
      A * ((j + 1) * (j + 2)) ≤ ν * β * ((j + c) * (j + c + 1)) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hD : (0 : ℝ) < (((j : ℝ) + c) * ((j : ℝ) + c + 1)) * (((j : ℝ) + 1) * ((j : ℝ) + 2)) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  have key : netFree A c β ν (j + 1) - netFree A c β ν j = _ := netFree_diff_aux A c β ν hc j
  rw [← sub_nonneg, key, le_div_iff₀ hD, zero_mul, sub_nonneg]

/-- **V6, once `netFree` stops rising it never rises again.** For `A ≥ 0` and `c ≥ 1`, if one more front raises
`netFree` at `j'`, it raises it at every `j ≤ j'`. So a best count of `netFree`, if one exists, is the first at which
one more front stops raising it (`netFree` may also rise at every count and have no best). -/
theorem netFree_steps_up_before (A c β ν : ℝ) (hA : 0 ≤ A) (hc : 1 ≤ c) (j j' : ℕ) (hjj : j ≤ j')
    (hup : netFree A c β ν j' < netFree A c β ν (j' + 1)) :
    netFree A c β ν j < netFree A c β ν (j + 1) := by
  have hc0 : 0 < c := by linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj'0 : (0 : ℝ) ≤ j' := Nat.cast_nonneg j'
  have hjj' : (j : ℝ) ≤ j' := Nat.cast_le.mpr hjj
  have hD1 : (0 : ℝ) < (((j' : ℝ) + c) * ((j' : ℝ) + c + 1)) * (((j' : ℝ) + 1) * ((j' : ℝ) + 2)) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  have hD0 : (0 : ℝ) < (((j : ℝ) + c) * ((j : ℝ) + c + 1)) * (((j : ℝ) + 1) * ((j : ℝ) + 2)) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  have k1 : netFree A c β ν (j' + 1) - netFree A c β ν j' = _ := netFree_diff_aux A c β ν hc0 j'
  have k0 : netFree A c β ν (j + 1) - netFree A c β ν j = _ := netFree_diff_aux A c β ν hc0 j
  rw [← sub_pos, k1, lt_div_iff₀ hD1, zero_mul, sub_pos] at hup
  rw [← sub_pos, k0, lt_div_iff₀ hD0, zero_mul, sub_pos]
  have hcj : 0 ≤ ((j' : ℝ) - j) * (c - 1) := mul_nonneg (sub_nonneg.mpr hjj') (sub_nonneg.mpr hc)
  have m1 : ((j : ℝ) + 1) * ((j' : ℝ) + c) ≤ ((j' : ℝ) + 1) * ((j : ℝ) + c) := by linarith
  have m2 : ((j : ℝ) + 2) * ((j' : ℝ) + c + 1) ≤ ((j' : ℝ) + 2) * ((j : ℝ) + c + 1) := by linarith
  have M := mul_le_mul m1 m2 (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hE : (0 : ℝ) < ((j' : ℝ) + c) * ((j' : ℝ) + c + 1) := mul_pos (by linarith) (by linarith)
  have hF : (0 : ℝ) < ((j : ℝ) + c) * ((j : ℝ) + c + 1) := mul_pos (by linarith) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left M hA
  have h2 := mul_lt_mul_of_pos_right hup hF
  have h3 : A * (((j : ℝ) + 1) * ((j : ℝ) + 2)) * (((j' : ℝ) + c) * ((j' : ℝ) + c + 1))
      < ν * β * (((j : ℝ) + c) * ((j : ℝ) + c + 1)) * (((j' : ℝ) + c) * ((j' : ℝ) + c + 1)) := by
    linarith
  exact lt_of_mul_lt_mul_right h3 hE.le

/-- The net service in the continuous relaxation, which counts `β/b` fronts in place of `⌊β/b⌋₊`:
`g(b) = A·b/(β + c·b) − ν·b`. -/
noncomputable def netRelaxed (A c β ν b : ℝ) : ℝ :=
  A * b / (β + c * b) - ν * b

/-- **V6, the relaxation's served term is pessimistic.** It counts at least as many fronts, so before the demand
bound it never serves more: `A/(β/b + c) ≤ A/(⌊β/b⌋₊ + c)` for `A ≥ 0`, `c > 0`, `β ≥ 0` and `b > 0`. -/
theorem relaxed_le_exact (A c β b : ℝ) (hA : 0 ≤ A) (hc : 0 < c) (hβ : 0 ≤ β) (hb : 0 < b) :
    A / (β / b + c) ≤ A / (⌊β / b⌋₊ + c) := by
  have hfl : (⌊β / b⌋₊ : ℝ) ≤ β / b := Nat.floor_le (div_nonneg hβ hb.le)
  exact div_le_div_of_nonneg_left hA (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hc) (by linarith)

/-- **V6, the relaxed bound.** For `A, β, ν, c > 0` and every `b ≥ 0`, `g(b) ≤ (√A − √(ν β))²/c`. -/
theorem relaxed_le (A c β ν b : ℝ) (hA : 0 < A) (hc : 0 < c) (hβ : 0 < β) (hν : 0 < ν) (hb : 0 ≤ b) :
    netRelaxed A c β ν b ≤ (Real.sqrt A - Real.sqrt (ν * β)) ^ 2 / c := by
  have hx : 0 < β + c * b := by have := mul_nonneg hc.le hb; linarith
  have hxne : β + c * b ≠ 0 := hx.ne'
  have hp : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  have hq : Real.sqrt (ν * β) ^ 2 = ν * β := Real.sq_sqrt (mul_nonneg hν.le hβ.le)
  have hsq : (Real.sqrt A - Real.sqrt (ν * β)) ^ 2 = A - 2 * (Real.sqrt A * Real.sqrt (ν * β)) + ν * β := by
    rw [sub_sq, hp, hq]; ring
  have hpq2 : (Real.sqrt A * Real.sqrt (ν * β)) ^ 2 = A * (ν * β) := by rw [mul_pow, hp, hq]
  have key : 0 ≤ A * β - 2 * (Real.sqrt A * Real.sqrt (ν * β)) * (β + c * b) + ν * (β + c * b) ^ 2 := by
    have h1 : ν * (A * β - 2 * (Real.sqrt A * Real.sqrt (ν * β)) * (β + c * b) + ν * (β + c * b) ^ 2)
        = (Real.sqrt A * Real.sqrt (ν * β) - ν * (β + c * b)) ^ 2 := by
      linear_combination (-1 : ℝ) * hpq2
    have h2 : 0 ≤ ν * (A * β - 2 * (Real.sqrt A * Real.sqrt (ν * β)) * (β + c * b) + ν * (β + c * b) ^ 2) := by
      rw [h1]; exact sq_nonneg _
    exact (mul_nonneg_iff_of_pos_left hν).mp h2
  have h3 : 2 * (Real.sqrt A * Real.sqrt (ν * β)) - ν * (β + c * b) ≤ A * β / (β + c * b) := by
    rw [le_div_iff₀ hx]; linarith
  have h4 : A * b / (β + c * b) * c = A - A * β / (β + c * b) := by
    field_simp; ring
  unfold netRelaxed
  rw [le_div_iff₀ hc, hsq]
  linarith

/-- **V6, the relaxed optimum.** If moreover `ν β ≤ A`, the deposit `b* = (√(A β/ν) − β)/c` is at least `0` and
attains the bound. -/
theorem relaxed_attained (A c β ν : ℝ) (hA : 0 < A) (hc : 0 < c) (hβ : 0 < β) (hν : 0 < ν) (hAν : ν * β ≤ A) :
    0 ≤ (Real.sqrt (A * β / ν) - β) / c ∧
      netRelaxed A c β ν ((Real.sqrt (A * β / ν) - β) / c) = (Real.sqrt A - Real.sqrt (ν * β)) ^ 2 / c := by
  have hp : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  have hq : Real.sqrt (ν * β) ^ 2 = ν * β := Real.sq_sqrt (mul_nonneg hν.le hβ.le)
  have hsq : (Real.sqrt A - Real.sqrt (ν * β)) ^ 2 = A - 2 * (Real.sqrt A * Real.sqrt (ν * β)) + ν * β := by
    rw [sub_sq, hp, hq]; ring
  obtain ⟨s, hs_def⟩ : ∃ s, Real.sqrt (A * β / ν) = s := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [← hs_def]; exact Real.sqrt_nonneg _
  have hs2 : s ^ 2 = A * β / ν := by
    rw [← hs_def]; exact Real.sq_sqrt (div_nonneg (mul_nonneg hA.le hβ.le) hν.le)
  have hνs2 : ν * s ^ 2 = A * β := by rw [hs2]; exact mul_div_cancel₀ (A * β) hν.ne'
  have hβs : β ≤ s := by
    have h1 : β ^ 2 ≤ A * β / ν := by
      rw [le_div_iff₀ hν]; linarith [mul_le_mul_of_nonneg_right hAν hβ.le]
    calc β = Real.sqrt (β ^ 2) := (Real.sqrt_sq hβ.le).symm
      _ ≤ Real.sqrt (A * β / ν) := Real.sqrt_le_sqrt h1
      _ = s := hs_def
  have hs : 0 < s := lt_of_lt_of_le hβ hβs
  have hsne : s ≠ 0 := hs.ne'
  have hcne : c ≠ 0 := hc.ne'
  have hβne : β ≠ 0 := hβ.ne'
  have hνs : ν * s = Real.sqrt A * Real.sqrt (ν * β) := by
    have h2 : (ν * s) ^ 2 = (Real.sqrt A * Real.sqrt (ν * β)) ^ 2 := by
      calc (ν * s) ^ 2 = ν * (ν * s ^ 2) := by ring
        _ = ν * (A * β) := by rw [hνs2]
        _ = (Real.sqrt A * Real.sqrt (ν * β)) ^ 2 := by rw [mul_pow, hp, hq]; ring
    exact (pow_left_inj₀ (mul_nonneg hν.le hs0)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero).mp h2
  have hA' : A = ν * s ^ 2 / β := (eq_div_iff hβne).mpr hνs2.symm
  rw [hs_def]
  refine ⟨div_nonneg (sub_nonneg.mpr hβs) hc.le, ?_⟩
  unfold netRelaxed
  have hden : β + c * ((s - β) / c) = s := by rw [mul_div_cancel₀ (s - β) hcne]; ring
  rw [hden, hsq, ← hνs, hA']
  field_simp
  ring

/-- **V6, when no relaxed deposit pays.** If `A ≤ ν β` (with `A ≥ 0` and `β, ν, c > 0`), then `g(b) ≤ 0` for every
`b ≥ 0`. -/
theorem relaxed_nonpos (A c β ν b : ℝ) (hA : 0 ≤ A) (hc : 0 < c) (hβ : 0 < β) (hν : 0 < ν) (hAν : A ≤ ν * β)
    (hb : 0 ≤ b) :
    netRelaxed A c β ν b ≤ 0 := by
  unfold netRelaxed
  have hx : 0 < β + c * b := by have := mul_nonneg hc.le hb; linarith
  rw [sub_nonpos, div_le_iff₀ hx]
  have h1 := mul_le_mul_of_nonneg_right hAν hb
  have h2 : 0 ≤ ν * c * (b * b) := mul_nonneg (mul_nonneg hν.le hc.le) (mul_nonneg hb hb)
  linarith

/-- **V6, with a capital limit.** If every party to be served can lock `w > 0` (the poorest no more), and `ν β ≤ A`,
then `min b* w`, which lies in `[0, w]` by `relaxed_attained`, is a best relaxed deposit in `[0, w]`. -/
theorem relaxed_capped (A c β ν w b : ℝ) (hA : 0 < A) (hc : 0 < c) (hβ : 0 < β) (hν : 0 < ν) (hAν : ν * β ≤ A)
    (hw : 0 < w) (hb0 : 0 ≤ b) (hbw : b ≤ w) :
    netRelaxed A c β ν b ≤ netRelaxed A c β ν (min ((Real.sqrt (A * β / ν) - β) / c) w) := by
  obtain ⟨_, hval⟩ := relaxed_attained A c β ν hA hc hβ hν hAν
  rcases le_total ((Real.sqrt (A * β / ν) - β) / c) w with h | h
  · rw [min_eq_left h, hval]
    exact relaxed_le A c β ν b hA hc hβ hν hb0
  · rw [min_eq_right h]
    obtain ⟨s, hs_def⟩ : ∃ s, Real.sqrt (A * β / ν) = s := ⟨_, rfl⟩
    rw [hs_def] at h
    have hs0 : 0 ≤ s := by rw [← hs_def]; exact Real.sqrt_nonneg _
    have hs2 : s ^ 2 = A * β / ν := by
      rw [← hs_def]; exact Real.sq_sqrt (div_nonneg (mul_nonneg hA.le hβ.le) hν.le)
    have hνs2 : ν * s ^ 2 = A * β := by rw [hs2]; exact mul_div_cancel₀ (A * β) hν.ne'
    have hcs : c * ((s - β) / c) = s - β := mul_div_cancel₀ (s - β) hc.ne'
    have hcw : c * w ≤ s - β := by have := mul_le_mul_of_nonneg_left h hc.le; linarith
    have hcb : c * b ≤ c * w := mul_le_mul_of_nonneg_left hbw hc.le
    have hX : 0 < β + c * b := by have := mul_nonneg hc.le hb0; linarith
    have hY : 0 < β + c * w := by have := mul_nonneg hc.le hw.le; linarith
    have hXne : β + c * b ≠ 0 := hX.ne'
    have hYne : β + c * w ≠ 0 := hY.ne'
    have hXY : (β + c * b) * (β + c * w) ≤ s * s := mul_le_mul (by linarith) (by linarith) hY.le hs0
    have hνXY : ν * ((β + c * b) * (β + c * w)) ≤ A * β := by
      have := mul_le_mul_of_nonneg_left hXY hν.le
      linarith
    have hdiff : A * w / (β + c * w) - A * b / (β + c * b)
        = A * β * (w - b) / ((β + c * b) * (β + c * w)) := by
      field_simp; ring
    have h5 : ν * (w - b) ≤ A * β * (w - b) / ((β + c * b) * (β + c * w)) := by
      rw [le_div_iff₀ (mul_pos hX hY)]
      have := mul_le_mul_of_nonneg_left hνXY (sub_nonneg.mpr hbw)
      linarith
    unfold netRelaxed
    linarith

end Veil
