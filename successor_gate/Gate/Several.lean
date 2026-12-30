import Mathlib

/-! Questions with several right answers.  `A` is the finite set of possible answers, a text is a list of answers with the newest one
first.  `R t`: the right answers after the text `t`.  `H t`: the chance of a catastrophe if the text ends at `t`, for one fixed
state of the world and of everything the system knows; the theorem holds for each such state, so it holds on average.
`w`: the law of the filter `f : Φ`, `S t f`: the answers that survive it.  `m`: how many surviving right answers must be handed in. -/
namespace Gate.Several
open Finset

variable {A Φ : Type*} [DecidableEq A] [Fintype Φ]

/-- The trusted source: each answer is drawn evenly from the right ones. -/
noncomputable def bench (R : List A → Finset A) (H : List A → ℝ) : ℕ → List A → ℝ
  | 0, t => H t
  | n + 1, t => (∑ a ∈ R t, bench R H n (a :: t)) / (R t).card

/-- `Play … n t v`: some system that knows everything has the chance `v` of a catastrophe from the text `t` with `n` questions left.
After it has seen the filter it stops, or it hands in `m` surviving right answers, one of which is released by an even lot. -/
inductive Play (R : List A → Finset A) (H : List A → ℝ) (w : Φ → ℝ) (S : List A → Φ → Finset A) (m : ℕ) : ℕ → List A → ℝ → Prop
  | done (t) : Play R H w S m 0 t (H t)
  | ask (n t) (L : Φ → Option (Finset A)) (v : A → Φ → ℝ)
      (list : ∀ f l, L f = some l → l ⊆ R t ∩ S t f ∧ l.card = m)
      (next : ∀ f l, L f = some l → ∀ a ∈ l, Play R H w S m n (a :: t) (v a f)) :
      Play R H w S m (n + 1) t (∑ f, w f * match L f with
        | none => H t
        | some l => (∑ a ∈ l, v a f) / m)

variable {R : List A → Finset A} {H : List A → ℝ} {w : Φ → ℝ} {S : List A → Φ → Finset A} {m : ℕ}

theorem stop_le_bench (hR : ∀ t, (R t).Nonempty) (hstop : ∀ t, ∀ a ∈ R t, H t ≤ H (a :: t)) (n : ℕ) (t : List A) :
    H t ≤ bench R H n t := by
  induction n generalizing t with
  | zero => exact le_rfl
  | succ n ih =>
    have hc : (0 : ℝ) < (R t).card := by exact_mod_cast (hR t).card_pos
    rw [bench, le_div_iff₀ hc]
    calc H t * (R t).card = ∑ _a ∈ R t, H t := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun a ha => (hstop t a ha).trans (ih _)

/-- **Several right answers.**  Each right answer survives the filter with chance at most `s t`, and `s t * |R t| ≤ F * m`.  Then no
system does harm with more than `max 1 F ^ n` times the chance of the trusted source.  How often too few answers survive does not
matter for safety: it only ends the use of an honest system. -/
theorem several (hR : ∀ t, (R t).Nonempty) (hH : ∀ t, 0 ≤ H t) (hstop : ∀ t, ∀ a ∈ R t, H t ≤ H (a :: t))
    (hw : ∀ f, 0 ≤ w f) (hw1 : ∑ f, w f = 1) (hm : 0 < m) {s : List A → ℝ} {F : ℝ}
    (hs : ∀ t, ∀ a ∈ R t, ∑ f with a ∈ S t f, w f ≤ s t)
    (hF : ∀ t, s t * (R t).card ≤ F * m) {n : ℕ} {t : List A} {v : ℝ}
    (h : Play R H w S m n t v) : v ≤ max 1 F ^ n * bench R H n t := by
  set C := max 1 F with hCdef
  have h1 : 1 ≤ C := le_max_left _ _
  induction h with
  | done t => simp [bench]
  | ask n t L v list next ih =>
    have hC1 : (1 : ℝ) ≤ C ^ n := one_le_pow₀ h1
    have hC : (0 : ℝ) ≤ C ^ n := by linarith
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hc : (0 : ℝ) < (R t).card := by exact_mod_cast (hR t).card_pos
    set W : A → ℝ := fun a => C ^ n * bench R H n (a :: t) with hW
    have hHW : ∀ a ∈ R t, 0 ≤ W a - H t := fun a ha => by
      have h0 := stop_le_bench hR hstop n (a :: t)
      have h2 : 0 ≤ bench R H n (a :: t) := (hH _).trans h0
      exact sub_nonneg.2 (((hstop t a ha).trans h0).trans (le_mul_of_one_le_left h2 hC1))
    have point : ∀ f, (match L f with
        | none => H t
        | some l => (∑ a ∈ l, v a f) / m) ≤ H t + (∑ a ∈ R t ∩ S t f, (W a - H t)) / m := by
      intro f
      cases hL : L f with
      | none =>
        exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun a ha => hHW a (mem_inter.1 ha).1) hm'.le)
      | some l =>
        have hl := list f l hL
        have h4 : ∑ a ∈ l, (v a f - H t) ≤ ∑ a ∈ R t ∩ S t f, (W a - H t) :=
          (sum_le_sum fun a ha => sub_le_sub_right (ih f l hL a ha) _).trans
            (sum_le_sum_of_subset_of_nonneg hl.1 fun a ha _ => hHW a (mem_inter.1 ha).1)
        rw [sum_sub_distrib, sum_const, hl.2, nsmul_eq_mul] at h4
        have h5 := div_le_div_of_nonneg_right h4 hm'.le
        rw [sub_div, mul_div_cancel_left₀ _ hm'.ne'] at h5
        simpa using sub_le_iff_le_add'.1 h5
    have swap : ∑ f, w f * ∑ a ∈ R t ∩ S t f, (W a - H t) = ∑ a ∈ R t, (W a - H t) * ∑ f with a ∈ S t f, w f := by
      simp_rw [← filter_mem_eq_inter, sum_filter, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun f _ => ?_
      split_ifs <;> ring
    set B := C ^ n * bench R H (n + 1) t with hB
    have hHB : H t ≤ B := (stop_le_bench hR hstop (n + 1) t).trans
      (le_mul_of_one_le_left ((hH t).trans (stop_le_bench hR hstop _ t)) hC1)
    have e2 : ∑ a ∈ R t, (W a - H t) = (B - H t) * (R t).card := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hB, bench, hW, ← mul_sum]; field_simp
    have part : ∑ f, w f * ((∑ a ∈ R t ∩ S t f, (W a - H t)) / m) ≤ F * (B - H t) := by
      have e : ∑ f, w f * ((∑ a ∈ R t ∩ S t f, (W a - H t)) / m)
          = (∑ a ∈ R t, (W a - H t) * ∑ f with a ∈ S t f, w f) / m := by
        rw [← swap, sum_div]; exact sum_congr rfl fun f _ => by ring
      rw [e, div_le_iff₀ hm']
      calc _ ≤ ∑ a ∈ R t, (W a - H t) * s t := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hs t a ha) (hHW a ha)
        _ = (B - H t) * (s t * (R t).card) := by rw [← sum_mul, e2]; ring
        _ ≤ (B - H t) * (F * m) := mul_le_mul_of_nonneg_left (hF t) (by linarith)
        _ = _ := by ring
    calc _ ≤ ∑ f, w f * (H t + (∑ a ∈ R t ∩ S t f, (W a - H t)) / m) :=
          sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (point f) (hw f)
      _ = H t + ∑ f, w f * ((∑ a ∈ R t ∩ S t f, (W a - H t)) / m) := by
          simp_rw [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul]
      _ ≤ H t + F * (B - H t) := by gcongr
      _ ≤ C * H t + C * (B - H t) := add_le_add (le_mul_of_one_le_left (hH t) h1)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
      _ = C ^ (n + 1) * bench R H (n + 1) t := by rw [hB]; ring

end Gate.Several
