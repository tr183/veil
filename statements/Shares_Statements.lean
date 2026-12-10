/-
veil: shares of a stated demand and the uniform rule (Section 3 and the related work of Section 1). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Shares.lean` repeats every definition and statement word for word.
Parties form a finite type `ι` with `n = Fintype.card ι` members; `topSum m e` is the most that `m` of them hold
(`Veil.TopSum`), and a rule is safe for `m` and `K` when it keeps `topSum m` of the allocation within `K`. The cap
rule's guarantee `min(D_p, K/m)` and the bound that no anonymous safe rule guarantees more are in the package
(`Veil.cap_maximin`, `Veil.largest_safe_cap_ge`); this module states the proportional rule's share of Section 3 and the
identity behind "with `m = n` ... the round's common cap is that rule" (Sprumont's uniform rule) of Section 3 and
the related work of Section 1. Sprumont's characterization itself is a cited theorem and is not stated.
-/
import Veil.TopSum

open scoped BigOperators

namespace Veil.Shares

open Veil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The proportional rule.** Every demand is scaled by the same factor, `min(1, K/Top_m(D))`, the largest that keeps
the most any `m` parties hold within `K`. -/
noncomputable def propRule (m : ℕ) (K : ℝ) (D : ι → ℝ) : ι → ℝ :=
  fun p => D p * min 1 (K / topSum m D)

/-- **The proportional rule rewards overstatement (Section 3).** Let `0 < m < n` and `K ≥ 0`. If every party other than
`p` states demand `M ≥ 1` and `p` demands `1`, with `K ≤ m·M`, the proportional rule gives `p` exactly `K/(m·M)`, which
goes to `0` as `M` grows. -/
theorem prop_share (m : ℕ) (K M : ℝ) (p : ι) (hm0 : 0 < m) (hm : m < Fintype.card ι) (hK : 0 ≤ K)
    (hM : 1 ≤ M) (hKM : K ≤ m * M) :
    propRule m K (Function.update (fun _ => M) p 1) p = K / (m * M) := by
  sorry

/-- **The proportional share vanishes (Section 3).** Under the premises of `prop_share` for large `M`, `p`'s allocation
under the proportional rule tends to `0` as the others' stated demand `M` grows. -/
theorem prop_share_tendsto (m : ℕ) (K : ℝ) (p : ι) (hm0 : 0 < m) (hm : m < Fintype.card ι) (hK : 0 ≤ K) :
    Filter.Tendsto (fun M : ℝ => propRule m K (Function.update (fun _ => M) p 1) p) Filter.atTop
      (nhds 0) := by
  sorry

/-- **With `m = n` the most `m` parties hold is the total (Section 3 and the related work of Section 1).** `Top_n(e) = Σ_p e p`,
so with `m = n` and no records the round's constraint `c·Top_m(e) ≤ a` is a budget on the total, and the common cap with
every demand above what the bound allows, `min(D_p, θ)` with `c·Σ_p min(D_p, θ) = a`, is the uniform rule. -/
theorem topSum_card_eq_sum (e : ι → ℝ) : topSum (Fintype.card ι) e = ∑ p, e p := by
  sorry

end Veil.Shares
