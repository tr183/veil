/-
veil: shares of a stated demand and the uniform rule (Sections 3 and 12). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Shares_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Parties form a finite type `ι` with `n = Fintype.card ι` members; `topSum m e` is the most that `m` of them hold
(`Veil.TopSum`), and a rule is safe for `m` and `K` when it keeps `topSum m` of the allocation within `K`. The cap
rule's guarantee `min(D_p, K/m)` and the bound that no anonymous safe rule guarantees more are in the package
(`Veil.cap_maximin`, `Veil.largest_safe_cap_ge`); this module states the proportional rule's share of Section 3 and the
identity behind "with `m = n` ... the round's common cap is that rule" (Sprumont's uniform rule) of Sections 3 and 12.
Sprumont's characterization itself is a cited theorem and is not stated.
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

/-- (helper) When every party but `p` states `M ≥ 1`, `p` states `1`, and `m` is less than the number of parties, the
most that `m` parties hold is `m·M`: no set of `m` holds more, and `m` of the others hold exactly that. -/
theorem topSum_update (m : ℕ) (M : ℝ) (p : ι) (hm : m < Fintype.card ι) (hM : 1 ≤ M) :
    topSum m (Function.update (fun _ => M) p 1) = m * M := by
  apply le_antisymm
  · apply topSum_le_of_cap m _ M hm.le
    intro q
    by_cases hq : q = p
    · rw [hq, Function.update_self]
      exact hM
    · rw [Function.update_of_ne hq]
  · have hc : m ≤ ((Finset.univ : Finset ι).erase p).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
      omega
    obtain ⟨A, hAs, hAc⟩ := Finset.exists_subset_card_eq hc
    have h := le_topSum m (Function.update (fun _ => M) p 1) A hAc
    have h1 : ∀ q ∈ A, Function.update (fun _ => M) p 1 q = M := fun q hq =>
      Function.update_of_ne (Finset.ne_of_mem_erase (hAs hq)) _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hAc, nsmul_eq_mul] at h
    exact h

/-- **The proportional rule rewards overstatement (Section 3).** Let `0 < m < n` and `K ≥ 0`. If every party other than
`p` states demand `M ≥ 1` and `p` demands `1`, with `K ≤ m·M`, the proportional rule gives `p` exactly `K/(m·M)`, which
goes to `0` as `M` grows. -/
theorem prop_share (m : ℕ) (K M : ℝ) (p : ι) (hm0 : 0 < m) (hm : m < Fintype.card ι) (hK : 0 ≤ K)
    (hM : 1 ≤ M) (hKM : K ≤ m * M) :
    propRule m K (Function.update (fun _ => M) p 1) p = K / (m * M) := by
  clear hm0 hK
  have hT := topSum_update m M p hm hM
  have h1 : K / (m * M) ≤ 1 :=
    div_le_one_of_le₀ hKM (mul_nonneg (Nat.cast_nonneg m) (by linarith))
  simp only [propRule, hT, Function.update_self, one_mul]
  exact min_eq_right h1

/-- **The proportional share vanishes (Section 3).** Under the premises of `prop_share` for large `M`, `p`'s allocation
under the proportional rule tends to `0` as the others' stated demand `M` grows. -/
theorem prop_share_tendsto (m : ℕ) (K : ℝ) (p : ι) (hm0 : 0 < m) (hm : m < Fintype.card ι) (hK : 0 ≤ K) :
    Filter.Tendsto (fun M : ℝ => propRule m K (Function.update (fun _ => M) p 1) p) Filter.atTop
      (nhds 0) := by
  clear hm0 hK
  have h1 : Filter.Tendsto (fun M : ℝ => min 1 (K / m / M)) Filter.atTop (nhds (min 1 0)) :=
    tendsto_const_nhds.min (tendsto_const_nhds.div_atTop Filter.tendsto_id)
  have h2 : min (1 : ℝ) 0 = 0 := by norm_num
  rw [h2] at h1
  refine Filter.Tendsto.congr' ?_ h1
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M hM
  have hT := topSum_update m M p hm hM
  simp only [propRule, hT, Function.update_self, one_mul]
  rw [div_mul_eq_div_div]

/-- **With `m = n` the most `m` parties hold is the total (Sections 3 and 12).** `Top_n(e) = Σ_p e p`, so with `m = n`
and no records the round's constraint `c·Top_m(e) ≤ a` is a budget on the total, and the common cap with every demand
above what the bound allows, `min(D_p, θ)` with `c·Σ_p min(D_p, θ) = a`, is the uniform rule. -/
theorem topSum_card_eq_sum (e : ι → ℝ) : topSum (Fintype.card ι) e = ∑ p, e p := by
  apply le_antisymm
  · obtain ⟨A, hA, hAe⟩ := exists_topSum_eq (Fintype.card ι) e le_rfl
    have hA' := (Finset.card_eq_iff_eq_univ A).mp hA
    subst hA'
    exact hAe.ge
  · exact le_topSum (Fintype.card ι) e Finset.univ Finset.card_univ

end Veil.Shares
