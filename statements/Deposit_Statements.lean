/-
veil: the deposit's size (V6). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Deposit.lean` repeats every statement word for word.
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

/-- **V6, the count of fronts.** An actor with budget `β ≥ 0` facing a deposit `b > 0`
fields at most `J` fronts, `⌊β/b⌋₊ ≤ J`, exactly when `b > β/(J + 1)`. -/
theorem fronts_le_iff (β b : ℝ) (J : ℕ) (hβ : 0 ≤ β) (hb : 0 < b) :
    ⌊β / b⌋₊ ≤ J ↔ β / (J + 1) < b := by
  sorry

/-- **V6, a deposit lies above the infimum for its count.** For `β ≥ 0` and `b > 0`,
`β/(⌊β/b⌋₊ + 1) < b`: the deposits that allow at most `j` fronts are those above `β/(j + 1)`, and none equals it. -/
theorem least_deposit_lt (β b : ℝ) (hβ : 0 ≤ β) (hb : 0 < b) :
    β / (⌊β / b⌋₊ + 1) < b := by
  sorry

/-- **V6, the deposits that give full service.** Let `A, dem > 0` and `0 < c ≤ A/dem`. Every party is served its
whole demand, `dem ≤ A/(⌊β/b⌋₊ + c)`, exactly when `b > β/(J + 1)`, where `J = ⌊A/dem − c⌋₊` is the most fronts at
which the cap still covers demand. `β/(J + 1)` is an infimum, not a least deposit: at it the actor fields `J + 1`. -/
theorem full_service_iff (A dem c β b : ℝ) (hA : 0 < A) (hdem : 0 < dem) (hc0 : 0 < c) (hc : c ≤ A / dem)
    (hβ : 0 ≤ β) (hb : 0 < b) :
    dem ≤ A / (⌊β / b⌋₊ + c) ↔ β / (⌊A / dem - c⌋₊ + 1) < b := by
  sorry

/-- **V6, when no deposit gives full service.** If `A/dem < c` (with `A, dem > 0`), no deposit serves the whole
demand: the independent colluders, the unlinked unit and the non-deliberate hazard already take the cap below it. -/
theorem no_full_service (A dem c β b : ℝ) (hA : 0 < A) (hdem : 0 < dem) (hc : A / dem < c) (hβ : 0 ≤ β)
    (hb : 0 < b) :
    A / (⌊β / b⌋₊ + c) < dem := by
  sorry

/-- The supremum of a party's net service over the deposits that let the actor field exactly `j` fronts: what it is
served, at most its demand, less the price of capital at the infimum `β/(j + 1)` of those deposits, `ν β/(j + 1)`.
It is approached, and not attained when `ν β > 0`. -/
noncomputable def netAt (A dem c β ν : ℝ) (j : ℕ) : ℝ :=
  min dem (A / (j + c)) - ν * (β / (j + 1))

/-- **V6, the exact net service is bounded by its count.** For `ν ≥ 0`, `β ≥ 0` and every deposit `b > 0`, a
party's net service is at most `netAt` at the count `⌊β/b⌋₊` that the deposit allows. -/
theorem net_le_netAt (A dem c β ν b : ℝ) (hν : 0 ≤ ν) (hβ : 0 ≤ β) (hb : 0 < b) :
    min dem (A / (⌊β / b⌋₊ + c)) - ν * b ≤ netAt A dem c β ν ⌊β / b⌋₊ := by
  sorry

/-- **V6, and the bound is approached.** For `β > 0`, `ν ≥ 0`, every count `j` and every `η > 0`, some deposit
`b > 0` lets the actor field exactly `j` fronts and gives a net service above `netAt j − η`. -/
theorem netAt_approached (A dem c β ν : ℝ) (hβ : 0 < β) (hν : 0 ≤ ν) (j : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b, 0 < b ∧ ⌊β / b⌋₊ = j ∧ netAt A dem c β ν j - η < min dem (A / (⌊β / b⌋₊ + c)) - ν * b := by
  sorry

/-- **V6, the counts a capital limit allows.** If every party to be served can lock `w > 0` (the poorest no more),
the counts of fronts that some affordable deposit `b ∈ (0, w]` allows are exactly those at least `⌊β/w⌋₊` (`β > 0`).
A deposit above `w` excludes at least the poorest of them, so the exact rule chooses among the counts `j ≥ ⌊β/w⌋₊`. -/
theorem affordable_counts_iff (β w : ℝ) (hβ : 0 < β) (hw : 0 < w) (j : ℕ) :
    (∃ b, 0 < b ∧ b ≤ w ∧ ⌊β / b⌋₊ = j) ↔ ⌊β / w⌋₊ ≤ j := by
  sorry

/-- **V6, and within the limit the bound is approached.** For `β > 0`, `ν ≥ 0`, `w > 0`, every count `j ≥ ⌊β/w⌋₊`
and every `η > 0`, some affordable deposit `b ∈ (0, w]` lets the actor field exactly `j` fronts and gives a net
service above `netAt j − η`. -/
theorem netAt_approached_capped (A dem c β ν w : ℝ) (hβ : 0 < β) (hν : 0 ≤ ν) (hw : 0 < w) (j : ℕ)
    (hj : ⌊β / w⌋₊ ≤ j) (η : ℝ) (hη : 0 < η) :
    ∃ b, 0 < b ∧ b ≤ w ∧ ⌊β / b⌋₊ = j ∧
      netAt A dem c β ν j - η < min dem (A / (⌊β / b⌋₊ + c)) - ν * b := by
  sorry

/-- The net service without the demand bound: `A/(j + c) − ν β/(j + 1)`. -/
noncomputable def netFree (A c β ν : ℝ) (j : ℕ) : ℝ :=
  A / (j + c) - ν * (β / (j + 1))

/-- **V6, one more front.** For `c > 0`, allowing one more front does not lower `netFree` exactly when
`A (j + 1)(j + 2) ≤ ν β (j + c)(j + c + 1)`. -/
theorem netFree_step_iff (A c β ν : ℝ) (hc : 0 < c) (j : ℕ) :
    netFree A c β ν j ≤ netFree A c β ν (j + 1) ↔
      A * ((j + 1) * (j + 2)) ≤ ν * β * ((j + c) * (j + c + 1)) := by
  sorry

/-- **V6, once `netFree` stops rising it never rises again.** For `A ≥ 0` and `c ≥ 1`, if one more front raises
`netFree` at `j'`, it raises it at every `j ≤ j'`. So a best count of `netFree`, if one exists, is the first at which
one more front stops raising it (`netFree` may also rise at every count and have no best). -/
theorem netFree_steps_up_before (A c β ν : ℝ) (hA : 0 ≤ A) (hc : 1 ≤ c) (j j' : ℕ) (hjj : j ≤ j')
    (hup : netFree A c β ν j' < netFree A c β ν (j' + 1)) :
    netFree A c β ν j < netFree A c β ν (j + 1) := by
  sorry

/-- The net service in the continuous relaxation, which counts `β/b` fronts in place of `⌊β/b⌋₊`:
`g(b) = A·b/(β + c·b) − ν·b`. -/
noncomputable def netRelaxed (A c β ν b : ℝ) : ℝ :=
  A * b / (β + c * b) - ν * b

/-- **V6, the relaxation's served term is pessimistic.** It counts at least as many fronts, so before the demand
bound it never serves more: `A/(β/b + c) ≤ A/(⌊β/b⌋₊ + c)` for `A ≥ 0`, `c > 0`, `β ≥ 0` and `b > 0`. -/
theorem relaxed_le_exact (A c β b : ℝ) (hA : 0 ≤ A) (hc : 0 < c) (hβ : 0 ≤ β) (hb : 0 < b) :
    A / (β / b + c) ≤ A / (⌊β / b⌋₊ + c) := by
  sorry

/-- **V6, the relaxed bound.** For `A, β, ν, c > 0` and every `b ≥ 0`, `g(b) ≤ (√A − √(ν β))²/c`. -/
theorem relaxed_le (A c β ν b : ℝ) (hA : 0 < A) (hc : 0 < c) (hβ : 0 < β) (hν : 0 < ν) (hb : 0 ≤ b) :
    netRelaxed A c β ν b ≤ (Real.sqrt A - Real.sqrt (ν * β)) ^ 2 / c := by
  sorry

/-- **V6, the relaxed optimum.** If moreover `ν β ≤ A`, the deposit `b* = (√(A β/ν) − β)/c` is at least `0` and
attains the bound. -/
theorem relaxed_attained (A c β ν : ℝ) (hA : 0 < A) (hc : 0 < c) (hβ : 0 < β) (hν : 0 < ν) (hAν : ν * β ≤ A) :
    0 ≤ (Real.sqrt (A * β / ν) - β) / c ∧
      netRelaxed A c β ν ((Real.sqrt (A * β / ν) - β) / c) = (Real.sqrt A - Real.sqrt (ν * β)) ^ 2 / c := by
  sorry

/-- **V6, when no relaxed deposit pays.** If `A ≤ ν β` (with `A ≥ 0` and `β, ν, c > 0`), then `g(b) ≤ 0` for every
`b ≥ 0`. -/
theorem relaxed_nonpos (A c β ν b : ℝ) (hA : 0 ≤ A) (hc : 0 < c) (hβ : 0 < β) (hν : 0 < ν) (hAν : A ≤ ν * β)
    (hb : 0 ≤ b) :
    netRelaxed A c β ν b ≤ 0 := by
  sorry

/-- **V6, with a capital limit.** If every party to be served can lock `w > 0` (the poorest no more), and `ν β ≤ A`,
then `min b* w`, which lies in `[0, w]` by `relaxed_attained`, is a best relaxed deposit in `[0, w]`. -/
theorem relaxed_capped (A c β ν w b : ℝ) (hA : 0 < A) (hc : 0 < c) (hβ : 0 < β) (hν : 0 < ν) (hAν : ν * β ≤ A)
    (hw : 0 < w) (hb0 : 0 ≤ b) (hbw : b ≤ w) :
    netRelaxed A c β ν b ≤ netRelaxed A c β ν (min ((Real.sqrt (A * β / ν) - β) / c) w) := by
  sorry

end Veil
