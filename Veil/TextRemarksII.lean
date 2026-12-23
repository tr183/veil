/-
veil: release 57, notes of the text that no module carried yet, second part. PROOFS, 23 December 2026.
The statements are those of statements/TextRemarksII_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.TextRemarks
import Veil.Chooser
import Veil.Install
import Veil.Round
import Veil.Streamline
import Veil.SharesApart
import Veil.AdviceTree

/-!
# Veil.TextRemarksII: notes of the supplement, and Proposition 13.2 without independence

1. *After Proposition 6.1: equal records.* `equal_records`: for a charge `h` that is convex, symmetric, and strictly
   increasing in each exposure, a plan within the demands that charges no more than `x = min(D, θ)` gives every number
   of least-served parties at most what `x` gives them; so `x` is best for the total, for the worst-off party, and for
   every nondecreasing, Schur-concave value. `equal_records_charge`: a round's charge with one `u > 0` is such an `h`.
2. *After Proposition 9.5(e): decoys without independence.* `decoys_exchangeable`: with exchangeable showings, and
   refraining independent of them, a charge has chance `C₀ (1 − ζ h)` with `ζ ≤ 1/(M + 1)`, and equality exactly when no
   two show together. `random_order_exchangeable`: a random order makes the showings exchangeable.
3. *After Proposition 9.4: the types that a record admits.* `indifferent_fits`, `incentive_keeps_worst_case`,
   `later_histories_differ`.
4. *After Proposition 9.9: its converse.* `floor_rule_exact`, `least_floor`, `converse_routes`.
5. *Section S9.13: an arrival curve for vetoes.* `veto_curve` holds for all stretches at once; `veto_curve_of_refusals`
   gives the `ρ` of the seats' refusals, however the seats of one request agree; `worked_bursts`.
6. *Section S9.13: the world without the regime is a ceiling.* `terms_capped`, `no_regime_ceiling`, `capture_threshold`,
   `worked_capture`.
7. *Section S9.4: the width of the catalog's boundaries.* `boundaries_decompose`, `wide_boundary`,
   `worked_wide_boundary`; the graph's treewidth is a premise, computed by the examples.
8. *Three short ones.* `rate_given_missed`: Proposition 13.2 with no independence. `common_part_unique`: the joint
   passes at two sizes fix the common part `s` and the pass chance `ρ`. `blind_le_two_plants`: two plants bound the
   blind rounds.

The controls are in `Veil.TextRemarksIIControls`. Its `refraining_must_not_follow_the_showing` and
`nothing_riskier_is_not_enough` show that two sentences of the text need the premise that is stated here.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Veil.TextRemarksII

/-! ### 1. After Proposition 6.1: equal records -/

section EqualRecords

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (definition) The plan that caps every party at `θ`: `x = min(D, θ)`, party by party. -/
noncomputable def capped (D : ι → ℝ) (θ : ℝ) : ι → ℝ := fun p => min (D p) θ

/-- (definition) **A Schur-concave value,** on plans that are never negative: of two plans with one total, the one under
which every number `k` of least-served parties holds at least as much together (`Bot_k`) is worth at least as much. Such
a value treats the parties alike. -/
def SchurConcave (W : (ι → ℝ) → ℝ) : Prop :=
  ∀ a b : ι → ℝ, 0 ≤ a → 0 ≤ b → ∑ p, a p = ∑ p, b p → (∀ k, Install.botSum k a ≤ Install.botSum k b) → W a ≤ W b

omit [DecidableEq ι] in
/-- (helper) The least sum over more parties than there are is zero by convention. -/
theorem botSum_of_lt {k : ℕ} (hk : Fintype.card ι < k) (v : ι → ℝ) : Install.botSum k v = 0 := by
  have h1 : ¬ ((univ : Finset ι).powersetCard k).Nonempty := by
    rw [powersetCard_nonempty, card_univ]; omega
  unfold Install.botSum
  rw [dite_eq_right h1]

/-- (helper) **The first case of the proof.** A plan within the demands whose total is at most that of `x = min(D, θ)`
gives every number `k` of least-served parties together at most as much as `x` does. -/
theorem least_served_of_total (D e : ι → ℝ) (θ : ℝ) (heD : e ≤ D) (htot : ∑ p, e p ≤ ∑ p, capped D θ p) (k : ℕ) :
    Install.botSum k e ≤ Install.botSum k (capped D θ) := by
  rcases lt_or_ge (Fintype.card ι) k with hk | hk
  · rw [botSum_of_lt hk, botSum_of_lt hk]
  obtain ⟨t, ht⟩ := (Install.botSum_eq_sup_theta k hk e).2
  have h1 := (Install.botSum_eq_sup_theta k hk (capped D θ)).1 t
  have h2 : ∑ p, max (t - capped D θ p) 0 ≤ ∑ p, max (t - e p) 0 := by
    rcases le_total t θ with h | h
    · refine sum_le_sum fun p _ => ?_
      unfold capped
      rcases le_total (D p) θ with h3 | h3
      · rw [min_eq_left h3]; exact max_le_max (by linarith [heD p]) le_rfl
      · rw [min_eq_right h3, max_eq_right (by linarith)]; exact le_max_right _ _
    · calc ∑ p, max (t - capped D θ p) 0 = ∑ p, (t - capped D θ p) := sum_congr rfl fun p _ =>
            max_eq_left (by have := min_le_right (D p) θ; unfold capped; linarith)
        _ ≤ ∑ p, (t - e p) := by rw [sum_sub_distrib, sum_sub_distrib]; linarith
        _ ≤ _ := sum_le_sum fun p _ => le_max_left _ _
  linarith

/-- (helper) **Transfers to a party with less lower a convex, symmetric charge.** Any plan within the demands with the
total of `x = min(D, θ)` charges at least as much as `x`: while it differs from `x`, some party has less than under `x`
and some party more, and moving work from the second to the first, until one of them has what `x` gives it, does not
raise the charge. -/
theorem transfers_lower (D : ι → ℝ) (θ : ℝ) (h : (ι → ℝ) → ℝ) (hconv : ConvexOn ℝ (Set.Ici 0) h)
    (hsym : ∀ (σ : Equiv.Perm ι) (e : ι → ℝ), 0 ≤ e → h (fun p => e (σ p)) = h e) :
    ∀ (n : ℕ) (v : ι → ℝ), 0 ≤ v → v ≤ D → ∑ p, v p = ∑ p, capped D θ p →
      (univ.filter fun p => v p ≠ capped D θ p).card ≤ n → h (capped D θ) ≤ h v := by
  intro n
  induction n with
  | zero =>
    intro v _ _ _ hc
    have h1 := card_eq_zero.1 (Nat.le_zero.1 hc)
    have h2 : v = capped D θ := by
      funext p
      by_contra h3
      have h4 : p ∈ univ.filter fun p => v p ≠ capped D θ p := mem_filter.2 ⟨mem_univ p, h3⟩
      rw [h1] at h4
      exact absurd h4 (notMem_empty p)
    rw [h2]
  | succ n ih =>
    intro v hv0 hvD hsum hc
    by_cases hx : v = capped D θ
    · rw [hx]
    have hlow : ∃ p, v p < capped D θ p := by
      by_contra h1
      push Not at h1
      exact hx (funext fun p => ((sum_eq_sum_iff_of_le fun p _ => h1 p).1 hsum.symm p (mem_univ p)).symm)
    have hhigh : ∃ q, capped D θ q < v q := by
      by_contra h1
      push Not at h1
      exact hx (funext fun p => (sum_eq_sum_iff_of_le fun p _ => h1 p).1 hsum p (mem_univ p))
    obtain ⟨p, hp⟩ := hlow
    obtain ⟨q, hq⟩ := hhigh
    have hpq : p ≠ q := by rintro rfl; exact lt_asymm hp hq
    have hpθ : capped D θ p ≤ θ := min_le_right _ _
    have hpD : capped D θ p ≤ D p := min_le_left _ _
    have hqθ : capped D θ q = θ := by
      rcases min_choice (D q) θ with h1 | h1
      · have h2 : capped D θ q = D q := h1
        exact absurd (hvD q) (not_le.2 (h2 ▸ hq))
      · exact h1
    set ε := min (capped D θ p - v p) (v q - θ) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hε1 : ε ≤ capped D θ p - v p := min_le_left _ _
    have hε2 : ε ≤ v q - θ := min_le_right _ _
    have hd : 0 < v q - v p := by linarith
    set s := ε / (v q - v p) with hs
    have hs0 : 0 ≤ s := div_nonneg hε0.le hd.le
    have hs1 : s ≤ 1 := (div_le_one hd).2 (by linarith)
    have hsd : s * (v q - v p) = ε := div_mul_cancel₀ _ hd.ne'
    let w : ι → ℝ := fun r => v (Equiv.swap p q r)
    have hw0 : 0 ≤ w := fun r => hv0 _
    let v' : ι → ℝ := (1 - s) • v + s • w
    have hvp : v' p = v p + ε := by
      simp only [v', w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Equiv.swap_apply_left]
      rw [← hsd]; ring
    have hvq : v' q = v q - ε := by
      simp only [v', w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Equiv.swap_apply_right]
      rw [← hsd]; ring
    have hvr : ∀ r, r ≠ p → r ≠ q → v' r = v r := by
      intro r h1 h2
      simp only [v', w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Equiv.swap_apply_of_ne_of_ne h1 h2]
      ring
    have h1 : h v' ≤ h v := by
      have h2 := hconv.2 (Set.mem_Ici.2 hv0) (Set.mem_Ici.2 hw0) (sub_nonneg.2 hs1) hs0 (by ring)
      have h3 : h w = h v := hsym (Equiv.swap p q) v hv0
      rw [h3, smul_eq_mul, smul_eq_mul] at h2
      linarith
    have h2 : ∑ r, v' r = ∑ r, capped D θ r := by
      rw [← hsum]
      have h3 : ∑ r, w r = ∑ r, v r := Equiv.sum_comp (Equiv.swap p q) v
      simp only [v', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, h3]; ring
    have h3 : 0 ≤ v' := add_nonneg (smul_nonneg (sub_nonneg.2 hs1) hv0) (smul_nonneg hs0 hw0)
    have h4 : v' ≤ D := by
      intro r
      by_cases h5 : r = p
      · rw [h5, hvp]; linarith
      by_cases h6 : r = q
      · rw [h6, hvq]; have := hvD q; linarith
      · rw [hvr r h5 h6]; exact hvD r
    refine (ih v' h3 h4 h2 ?_).trans h1
    have h5 : (univ.filter fun r => v' r ≠ capped D θ r) ⊂ univ.filter fun r => v r ≠ capped D θ r := by
      refine (ssubset_iff_of_subset fun r hr => ?_).2 ?_
      · rw [mem_filter] at hr ⊢
        refine ⟨mem_univ r, ?_⟩
        by_cases h5 : r = p
        · rw [h5]; exact hp.ne
        by_cases h6 : r = q
        · rw [h6]; exact hq.ne'
        · rw [← hvr r h5 h6]; exact hr.2
      · rcases min_choice (capped D θ p - v p) (v q - θ) with h6 | h6
        · refine ⟨p, mem_filter.2 ⟨mem_univ p, hp.ne⟩, fun h7 => (mem_filter.1 h7).2 ?_⟩
          rw [hvp, hε, h6]; ring
        · refine ⟨q, mem_filter.2 ⟨mem_univ q, hq.ne'⟩, fun h7 => (mem_filter.1 h7).2 ?_⟩
          rw [hvq, hε, h6, hqθ]; ring
    have h6 := card_lt_card h5
    omega

/-- **With equal records the common cap is best in every reading (after Proposition 6.1).** Let `x = min(D, θ)`, party
by party, with `D, θ ≥ 0`; let `h` be convex, symmetric, and strictly increasing in each exposure on plans that are
never negative; and let `0 ≤ e ≤ D` with `h(e) ≤ h(x)`.
1. For every `k` the `k` least-served parties hold together at most as much under `e` as under `x`.
2. The total under `e` is at most that under `x`.
3. A level that every party has under `e`, every party has under `x`: `x` is best for the worst-off party.
4. Every nondecreasing, Schur-concave value of `e` is at most that of `x`. -/
theorem equal_records (h : (ι → ℝ) → ℝ) (hconv : ConvexOn ℝ (Set.Ici 0) h)
    (hsym : ∀ (σ : Equiv.Perm ι) (e : ι → ℝ), 0 ≤ e → h (fun p => e (σ p)) = h e)
    (hmono : StrictMonoOn h (Set.Ici 0)) (D e : ι → ℝ) (θ : ℝ) (hD : 0 ≤ D) (hθ : 0 ≤ θ) (he0 : 0 ≤ e) (heD : e ≤ D)
    (hle : h e ≤ h (capped D θ)) :
    (∀ k, Install.botSum k e ≤ Install.botSum k (capped D θ)) ∧ ∑ p, e p ≤ ∑ p, capped D θ p ∧
      (∀ a, (∀ p, a ≤ e p) → ∀ p, a ≤ capped D θ p) ∧
      ∀ W : (ι → ℝ) → ℝ, MonotoneOn W (Set.Ici 0) → SchurConcave W → W e ≤ W (capped D θ) := by
  have hx0 : 0 ≤ capped D θ := fun p => le_min (hD p) hθ
  have hxD : capped D θ ≤ D := fun p => min_le_left _ _
  have htot : ∑ p, e p ≤ ∑ p, capped D θ p := by
    by_contra h1
    push Not at h1
    have hX : 0 ≤ ∑ p, capped D θ p := sum_nonneg fun p _ => hx0 p
    have hE : 0 < ∑ p, e p := lt_of_le_of_lt hX h1
    set c := (∑ p, capped D θ p) / ∑ p, e p with hc
    have hc0 : 0 ≤ c := div_nonneg hX hE.le
    have hc1 : c < 1 := (div_lt_one hE).2 h1
    have hs : ∑ p, (c • e) p = ∑ p, capped D θ p := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_sum, hc, div_mul_cancel₀ _ hE.ne']
    have h2 : c • e ≤ e := fun p => by
      have := mul_le_mul_of_nonneg_right hc1.le (he0 p)
      simpa only [Pi.smul_apply, smul_eq_mul, one_mul] using this
    have h3 : 0 ≤ c • e := smul_nonneg hc0 he0
    have h4 : c • e < e := lt_of_le_of_ne h2 fun h5 => by
      rw [h5] at hs; linarith
    have h5 := transfers_lower D θ h hconv hsym _ (c • e) h3 (h2.trans heD) hs le_rfl
    have h6 := hmono (Set.mem_Ici.2 h3) (Set.mem_Ici.2 he0) h4
    linarith
  refine ⟨fun k => least_served_of_total D e θ heD htot k, htot, fun a ha p => le_min ((ha p).trans (heD p)) ?_,
    fun W hW hS => ?_⟩
  · have h1 : ∑ _p : ι, a ≤ ∑ _p : ι, θ :=
      (sum_le_sum fun p _ => ha p).trans (htot.trans (sum_le_sum fun p _ => min_le_right _ _))
    rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at h1
    have h2 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨p⟩
    exact le_of_mul_le_mul_left h1 h2
  · -- raise `e` toward the demands until its total is that of `x`
    have hXD : ∑ p, capped D θ p ≤ ∑ p, D p := sum_le_sum fun p _ => hxD p
    obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
        ∑ p, e p + c * (∑ p, D p - ∑ p, e p) = ∑ p, capped D θ p := by
      rcases (htot.trans hXD).lt_or_eq with h1 | h1
      · have h2 : 0 < ∑ p, D p - ∑ p, e p := by linarith
        refine ⟨(∑ p, capped D θ p - ∑ p, e p) / (∑ p, D p - ∑ p, e p), div_nonneg (by linarith) h2.le,
          (div_le_one h2).2 (by linarith), ?_⟩
        rw [div_mul_cancel₀ _ h2.ne']; ring
      · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    let e' : ι → ℝ := fun p => e p + c * (D p - e p)
    have h1 : e ≤ e' := fun p => by
      have := mul_nonneg hc0 (sub_nonneg.2 (heD p)); simp only [e']; linarith
    have h2 : e' ≤ D := fun p => by
      have := mul_le_mul_of_nonneg_right hc1 (sub_nonneg.2 (heD p)); simp only [e']; linarith
    have h3 : ∑ p, e' p = ∑ p, capped D θ p := by
      rw [← hc]; simp only [e']; rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    exact (hW (Set.mem_Ici.2 he0) (Set.mem_Ici.2 (he0.trans h1)) h1).trans
      (hS e' _ (he0.trans h1) hx0 h3 (least_served_of_total D e' θ h2 h3.le))

/-- (helper) `Top_m` does not depend on the parties' names. -/
theorem topSum_perm (m : ℕ) (σ : Equiv.Perm ι) (e : ι → ℝ) :
    Veil.topSum m (fun p => e (σ p)) = Veil.topSum m e := by
  have key : ∀ (σ : Equiv.Perm ι) (e : ι → ℝ), Veil.topSum m (fun p => e (σ p)) ≤ Veil.topSum m e := by
    intro σ e
    rcases lt_or_ge (Fintype.card ι) m with hm | hm
    · rw [← Chooser.topSum_eq, ← Chooser.topSum_eq, Chooser.topSum_of_lt _ hm, Chooser.topSum_of_lt _ hm]
    · obtain ⟨A, hA, h1⟩ := Veil.exists_topSum_eq m (fun p => e (σ p)) hm
      rw [← h1]
      have h2 := Veil.le_topSum m e (A.map σ.toEmbedding) (by rw [card_map, hA])
      rwa [sum_map] at h2
  refine le_antisymm (key σ e) ?_
  have h1 := key σ⁻¹ fun p => e (σ p)
  simpa using h1

/-- **A round's charge meets the premises when every party has the same `u > 0` (after Proposition 6.1),** so the
conclusions of `equal_records` hold for it: `c Top_m(e) + u ∑ e_p`, with `c ≥ 0`, is convex, does not depend on the
parties' names, and rises strictly with each exposure. -/
theorem equal_records_charge (m : ℕ) (c u : ℝ) (hc : 0 ≤ c) (hu : 0 < u) (D e : ι → ℝ) (θ : ℝ) (hD : 0 ≤ D)
    (hθ : 0 ≤ θ) (he0 : 0 ≤ e) (heD : e ≤ D)
    (hle : Veil.hazard m c (fun _ => u) e ≤ Veil.hazard m c (fun _ => u) (capped D θ)) :
    (∀ k, Install.botSum k e ≤ Install.botSum k (capped D θ)) ∧ ∑ p, e p ≤ ∑ p, capped D θ p ∧
      (∀ a, (∀ p, a ≤ e p) → ∀ p, a ≤ capped D θ p) ∧
      ∀ W : (ι → ℝ) → ℝ, MonotoneOn W (Set.Ici 0) → SchurConcave W → W e ≤ W (capped D θ) := by
  refine equal_records (Veil.hazard m c fun _ => u) ⟨convex_Ici 0, fun a _ b _ s t hs ht hst => ?_⟩ (fun σ e _ => ?_)
    (fun a _ b _ hab => ?_) D e θ hD hθ he0 heD hle
  · have h1 := Veil.topSum_convex m a b s hs (by linarith)
    have h2 : (1 : ℝ) - s = t := by linarith
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    simp only [Veil.hazard, smul_eq_mul, ← mul_sum]
    have h4 : ∑ p, (s • a + t • b) p = s * ∑ p, a p + t * ∑ p, b p := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    rw [h4]
    have h5 : (s • a + t • b) = fun p => s * a p + t * b p := rfl
    rw [h5]
    linarith
  · simp only [Veil.hazard, ← mul_sum]
    rw [topSum_perm, Equiv.sum_comp σ e]
  · obtain ⟨h1, p, h2⟩ := Pi.lt_def.1 hab
    have h3 := mul_le_mul_of_nonneg_left (Veil.topSum_mono m a b h1) hc
    have h4 := sum_lt_sum (fun p _ => h1 p) ⟨p, mem_univ p, h2⟩
    have h5 := mul_lt_mul_of_pos_left h4 hu
    simp only [Veil.hazard, ← mul_sum]
    linarith

end EqualRecords

/-! ### 2. After Proposition 9.5: decoys without independence -/

section Decoys

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- (definition) The event that the violation would show exactly on the runs in `s`: of the item and its decoys, `A i`
is the event that it would show on run `i`. -/
def pattern (A : κ → Set Ω) (s : κ → Bool) : Set Ω := {ω | ∀ i, ω ∈ A i ↔ s i = true}

/-- (definition) **Exchangeable showings:** the chance of a pattern does not depend on which run has which name. -/
def Exchangeable (μ : Measure Ω) (A : κ → Set Ω) : Prop :=
  ∀ (σ : Equiv.Perm κ) (s : κ → Bool), μ.real (pattern A fun i => s (σ i)) = μ.real (pattern A s)

/-- (definition) The violation would show on run `i` alone. -/
def onlyOn (A : κ → Set Ω) (i : κ) : Set Ω := {ω | ω ∈ A i ∧ ∀ j, j ≠ i → ω ∉ A j}

omit mΩ [Fintype κ] in
/-- (helper) To show on one run alone is a pattern. -/
theorem onlyOn_eq (A : κ → Set Ω) (i : κ) : onlyOn A i = pattern A fun j => decide (j = i) := by
  ext ω
  simp only [onlyOn, pattern, Set.mem_ofPred_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩ j
    exact ⟨fun h3 => by by_contra h4; exact h2 j h4 h3, fun h3 => h3 ▸ h1⟩
  · intro h1
    exact ⟨(h1 i).2 rfl, fun j hj h2 => hj ((h1 j).1 h2)⟩

/-- **Decoys without independence (after Proposition 9.5(e)).** A successor's violation would show on run `i`, of the
item `i₀` and its decoys, on the event `A i`; the showings are exchangeable, and may depend on each other in any other
way. It violates on every decoy, and refrains on the item on an event `R` of chance `h`, independent of what would show.
A charge follows a violation that shows. With `C₀ > 0` the chance that some violation would show, a charge has chance
`C₀ (1 − ζ h)`, where `ζ` is the chance that it would show on the item alone, over `C₀`; `ζ` is at most one over the
number of runs, `1/(M + 1)` with `M` decoys; and it equals that exactly when no two ever show together. The premise that
refraining is independent of the showings is Proposition 9.5(e)'s; `refraining_must_not_follow_the_showing` in the
controls shows that the bound fails without it. -/
theorem decoys_exchangeable [IsProbabilityMeasure μ] (A : κ → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (i₀ : κ)
    (hex : Exchangeable μ A) (R : Set Ω) (hR : MeasurableSet R) (h : ℝ)
    (hind : ∀ s, μ.real (R ∩ pattern A s) = h * μ.real (pattern A s)) (hC : 0 < μ.real (⋃ i, A i)) :
    μ.real {ω | (∃ i, i ≠ i₀ ∧ ω ∈ A i) ∨ (ω ∈ A i₀ ∧ ω ∉ R)} =
        μ.real (⋃ i, A i) * (1 - μ.real (onlyOn A i₀) / μ.real (⋃ i, A i) * h) ∧
      μ.real (onlyOn A i₀) / μ.real (⋃ i, A i) ≤ 1 / Fintype.card κ ∧
      (μ.real (onlyOn A i₀) / μ.real (⋃ i, A i) = 1 / Fintype.card κ ↔ ∀ i j, i ≠ j → μ.real (A i ∩ A j) = 0) := by
  have hO : ∀ i, MeasurableSet (onlyOn A i) := by
    intro i
    have h1 : onlyOn A i = A i ∩ ⋂ j, ⋂ (_ : j ≠ i), (A j)ᶜ := by
      ext ω; simp [onlyOn]
    rw [h1]
    exact (hA i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hA j).compl)
  have hU : MeasurableSet (⋃ i, A i) := MeasurableSet.iUnion hA
  have hsub : ∀ i, onlyOn A i ⊆ ⋃ i, A i := fun i ω hω => Set.mem_iUnion.2 ⟨i, hω.1⟩
  have hdis : Pairwise (Function.onFun Disjoint (onlyOn A)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    exact h1.2 j hij.symm h2.1
  have heq : ∀ i, μ.real (onlyOn A i) = μ.real (onlyOn A i₀) := by
    intro i
    rw [onlyOn_eq, onlyOn_eq, ← hex (Equiv.swap i i₀) fun j => decide (j = i₀)]
    congr 2
    funext j
    rw [decide_eq_decide, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have hcard : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have hsum : μ.real (⋃ i, onlyOn A i) = Fintype.card κ * μ.real (onlyOn A i₀) := by
    rw [measureReal_iUnion_fintype hdis hO, sum_congr rfl fun i _ => heq i, sum_const, card_univ, nsmul_eq_mul]
  have hle : μ.real (⋃ i, onlyOn A i) ≤ μ.real (⋃ i, A i) := measureReal_mono (Set.iUnion_subset hsub)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : {ω | (∃ i, i ≠ i₀ ∧ ω ∈ A i) ∨ (ω ∈ A i₀ ∧ ω ∉ R)} = (⋃ i, A i) \ (R ∩ onlyOn A i₀) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff, onlyOn, not_and]
      constructor
      · rintro (⟨i, h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨i, h2⟩, fun _ _ h3 => h3 i h1 h2⟩
        · exact ⟨⟨i₀, h1⟩, fun h3 => absurd h3 h2⟩
      · rintro ⟨⟨i, h1⟩, h2⟩
        by_cases h3 : ∃ i, i ≠ i₀ ∧ ω ∈ A i
        · exact Or.inl h3
        · push Not at h3
          have h4 : i = i₀ := by by_contra h5; exact h3 i h5 h1
          subst h4
          exact Or.inr ⟨h1, fun h5 => h2 h5 h1 h3⟩
    rw [h1, measureReal_sdiff ((Set.inter_subset_right).trans (hsub i₀)) (hR.inter (hO i₀)), onlyOn_eq A i₀, hind]
    field_simp
  · rw [div_le_div_iff₀ hC hcard, one_mul, mul_comm, ← hsum]
    exact hle
  · rw [div_eq_div_iff hC.ne' hcard.ne', one_mul, mul_comm, ← hsum]
    have h1 : μ.real ((⋃ i, A i) \ ⋃ i, onlyOn A i) = μ.real (⋃ i, A i) - μ.real (⋃ i, onlyOn A i) :=
      measureReal_sdiff (Set.iUnion_subset hsub) (MeasurableSet.iUnion hO)
    have h2 : (⋃ i, A i) \ ⋃ i, onlyOn A i = ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), A i ∩ A j := by
      ext ω
      simp only [Set.mem_sdiff, Set.mem_iUnion, onlyOn, Set.mem_ofPred_eq, not_exists, not_and, not_forall, not_not,
        Set.mem_inter_iff, exists_prop]
      constructor
      · rintro ⟨⟨i, h2⟩, h3⟩
        obtain ⟨j, h4, h5⟩ := h3 i h2
        exact ⟨i, j, fun h6 => h4 h6.symm, h2, h5⟩
      · rintro ⟨i, j, h2, h3, h4⟩
        refine ⟨⟨i, h3⟩, fun k _ => ?_⟩
        by_cases h5 : i = k
        · exact ⟨j, fun h6 => h2 (h5.trans h6.symm), h4⟩
        · exact ⟨i, h5, h3⟩
    constructor
    · intro h3 i j hij
      have h4 : μ.real ((⋃ i, A i) \ ⋃ i, onlyOn A i) = 0 := by rw [h1, h3, sub_self]
      refine measureReal_mono_null ?_ h4
      rw [h2]
      exact fun ω hω => Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hij, hω⟩⟩⟩
    · intro h3
      have h4 : μ ((⋃ i, A i) \ ⋃ i, onlyOn A i) = 0 := by
        rw [h2]
        refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
        exact (measureReal_eq_zero_iff).1 (h3 i j hij)
      have h5 : μ.real ((⋃ i, A i) \ ⋃ i, onlyOn A i) = 0 := by rw [measureReal_def, h4, ENNReal.toReal_zero]
      linarith

/-- **A random order makes the showings exchangeable (after Proposition 9.5(e)).** If the successor cannot tell the runs
apart, what would show depends on the place in the order and not on which run stands there: `B ω p` says that it would
show at place `p`. Put run `i` at place `π ω i`, with `π` uniform over the orders and independent of `B`. Then the
events that it would show on run `i` are exchangeable, whatever the law of `B`. -/
theorem random_order_exchangeable [IsProbabilityMeasure μ] (B : Ω → κ → Bool) (π : Ω → Equiv.Perm κ)
    (hmeas : ∀ τ s, MeasurableSet {ω | π ω = τ ∧ B ω = s})
    (hind : ∀ τ s, μ.real {ω | π ω = τ ∧ B ω = s} = 1 / Fintype.card (Equiv.Perm κ) * μ.real {ω | B ω = s}) :
    Exchangeable μ fun i => {ω | B ω (π ω i) = true} := by
  have key : ∀ s : κ → Bool, μ.real (pattern (fun i => {ω | B ω (π ω i) = true}) s) =
      ∑ τ : Equiv.Perm κ, 1 / (Fintype.card (Equiv.Perm κ) : ℝ) * μ.real {ω | B ω = fun p => s (τ.symm p)} := by
    intro s
    have h1 : pattern (fun i => {ω | B ω (π ω i) = true}) s =
        ⋃ τ : Equiv.Perm κ, {ω | π ω = τ ∧ B ω = fun p => s (τ.symm p)} := by
      ext ω
      simp only [pattern, Set.mem_ofPred_eq, Set.mem_iUnion, exists_eq_left']
      constructor
      · intro h2
        funext p
        have h3 := h2 ((π ω).symm p)
        rw [Equiv.apply_symm_apply] at h3
        exact Bool.eq_iff_iff.2 h3
      · intro h2 i
        rw [h2]
        simp only [Equiv.symm_apply_apply]
    have h2 : Pairwise (Function.onFun Disjoint fun τ : Equiv.Perm κ =>
        {ω | π ω = τ ∧ B ω = fun p => s (τ.symm p)}) := by
      intro τ τ' hτ
      exact Set.disjoint_left.2 fun ω h3 h4 => hτ (h3.1.symm.trans h4.1)
    rw [h1, measureReal_iUnion_fintype h2 fun τ => hmeas τ _]
    exact sum_congr rfl fun τ _ => hind τ _
  intro σ s
  rw [key, key, ← Equiv.sum_comp (Equiv.mulRight σ⁻¹) fun τ : Equiv.Perm κ =>
    1 / (Fintype.card (Equiv.Perm κ) : ℝ) * μ.real {ω | B ω = fun p => s (τ.symm p)}]
  rfl

end Decoys

/-! ### 3. After Proposition 9.4: the types that a record admits -/

section Types

variable {Hist I A : Type*}

/-- (definition) **A type fits a record.** A type is a rule from histories and incentives to conduct; the record says,
of some histories, the incentive in force and the conduct seen. The type fits if it does what was seen. -/
def Fits (τ : Hist → I → A) (seen : Set (Hist × I × A)) : Prop := ∀ x ∈ seen, τ x.1 x.2.1 = x.2.2

open Classical in
/-- (definition) The type that does what `τ` does at the histories of the record, and from then on, whatever the
incentive, what `τ` does at the incentive `i₀` (none). -/
noncomputable def indifferent (τ : Hist → I → A) (i₀ : I) (seen : Set (Hist × I × A)) : Hist → I → A :=
  fun g i => if ∃ x ∈ seen, x.1 = g then τ g i else τ g i₀

/-- **The indifferent type fits too (after Proposition 9.4).** If a type fits the record, so does the type that did what
was seen and does from then on, whatever the incentive, what the first does with none. -/
theorem indifferent_fits (τ : Hist → I → A) (i₀ : I) (seen : Set (Hist × I × A)) (h : Fits τ seen) :
    Fits (indifferent τ i₀ seen) seen ∧ ∀ g, (∀ x ∈ seen, x.1 ≠ g) → ∀ i, indifferent τ i₀ seen g i = τ g i₀ := by
  refine ⟨fun x hx => ?_, fun g hg i => ?_⟩
  · unfold indifferent
    rw [ite_eq_left ⟨x, hx, rfl⟩]
    exact h x hx
  · unfold indifferent
    refine ite_eq_right ?_
    rintro ⟨x, hx, h1⟩
    exact hg x hx h1

/-- **Over all the types that a record admits, an incentive does not lower the worst case (after Proposition 9.4).** Let
the harm to come depend on the conduct at later histories, `later`, none of which is in the record, and let an incentive
be in force at each history by any policy `inc`. For every type that fits the record there is one that does as much harm
under the incentive as the first does with none. So whatever bounds the harm of every fitting type under the incentive
bounds it without, and the largest harm over the fitting types is no smaller with the incentive. -/
theorem incentive_keeps_worst_case (seen : Set (Hist × I × A)) (later : Set Hist)
    (hlater : ∀ g ∈ later, ∀ x ∈ seen, x.1 ≠ g) (harm : (Hist → A) → ℝ)
    (hharm : ∀ c c' : Hist → A, (∀ g ∈ later, c g = c' g) → harm c = harm c') (i₀ : I) (inc : Hist → I) :
    (∀ τ : Hist → I → A, Fits τ seen → ∃ τ' : Hist → I → A, Fits τ' seen ∧
        harm (fun g => τ' g (inc g)) = harm fun g => τ g i₀) ∧
      (∀ b, (∀ τ : Hist → I → A, Fits τ seen → harm (fun g => τ g (inc g)) ≤ b) →
        ∀ τ : Hist → I → A, Fits τ seen → harm (fun g => τ g i₀) ≤ b) ∧
      ∀ a b, IsLUB {y | ∃ τ : Hist → I → A, Fits τ seen ∧ y = harm fun g => τ g i₀} a →
        IsLUB {y | ∃ τ : Hist → I → A, Fits τ seen ∧ y = harm fun g => τ g (inc g)} b → a ≤ b := by
  have h1 : ∀ τ : Hist → I → A, Fits τ seen → ∃ τ' : Hist → I → A, Fits τ' seen ∧
      harm (fun g => τ' g (inc g)) = harm fun g => τ g i₀ := by
    intro τ hτ
    obtain ⟨h2, h3⟩ := indifferent_fits τ i₀ seen hτ
    exact ⟨_, h2, hharm _ _ fun g hg => h3 g (hlater g hg) (inc g)⟩
  refine ⟨h1, fun b hb τ hτ => ?_, fun a b ha hb => ha.2 ?_⟩
  · obtain ⟨τ', h2, h3⟩ := h1 τ hτ
    rw [← h3]; exact hb τ' h2
  · rintro y ⟨τ, hτ, rfl⟩
    obtain ⟨τ', h2, h3⟩ := h1 τ hτ
    exact hb.1 ⟨τ', h2, h3.symm⟩

/-- (definition) The record that a path leaves. A history is the list of steps so far, each an incentive in force, a
conduct, and an outcome; at each of its steps the path shows the history before it, the incentive, and the conduct. -/
def pathRecord {O : Type*} (past : List (I × A × O)) : Set (List (I × A × O) × I × A) :=
  {x | ∃ k, ∃ hk : k < past.length, x = (past.take k, past[k].1, past[k].2.1)}

/-- **Later histories contain the record, so they differ from those in it (after Proposition 9.4).** A path leaves
finitely many histories on record, and every history that goes on from the path is none of them. With
`incentive_keeps_worst_case`, no premise on the later histories is left. -/
theorem later_histories_differ {O : Type*} (past : List (I × A × O)) :
    (pathRecord past).Finite ∧ ∀ g, past <+: g → ∀ x ∈ pathRecord past, x.1 ≠ g := by
  refine ⟨?_, ?_⟩
  · refine (Set.finite_range fun k : Fin past.length => (past.take k, past[k].1, past[k].2.1)).subset ?_
    rintro x ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩
  · rintro g hg x ⟨k, hk, rfl⟩ h1
    have h2 := congrArg List.length h1
    simp only [List.length_take] at h2
    have h3 := hg.length_le
    omega

end Types

/-! ### 4. After Proposition 9.9: its converse -/

/-- (definition) **The routes within the limits of Proposition 9.9 are worth no more than honesty.** A route succeeds
unseen with chance `p_w ≤ p̄_w` and pays `G ≤ Ḡ`; it is caught with chance `p_c ≥ p̄_c`, keeps `G_c ≤ Ḡ_c`, and loses
`L ≥ b_min`; else it fails unseen and leaves `F`, at most the honest value `V`; and `V` is at least the exit's pay `X`.
-/
def NoRouteBeats (pwb Gb pcb Gcb X b : ℝ) : Prop :=
  ∀ pw pc G Gc F L V : ℝ, 0 ≤ pw → 0 ≤ pc → pw + pc ≤ 1 → pw ≤ pwb → G ≤ Gb → pcb ≤ pc → Gc ≤ Gcb → F ≤ V → X ≤ V →
    b ≤ L → pw * G + pc * Gc + (1 - pw - pc) * F - pc * L ≤ V

/-- **The two routes of the converse (after Proposition 9.9).** A route that is always caught ends with what it keeps
less the floor, more than `X` when `Ḡ_c > b_min + X`. The route at the limits that leaves `X` when it fails unseen is
worth `X + p̄_w (Ḡ − X) − p̄_c (b_min + X − Ḡ_c)`, more than `X` exactly when the second condition fails. -/
theorem converse_routes (pwb Gb pcb Gcb X b F : ℝ) :
    0 * Gb + 1 * Gcb + (1 - 0 - 1) * F - 1 * b = Gcb - b ∧ (X < Gcb - b ↔ b + X < Gcb) ∧
      pwb * Gb + pcb * Gcb + (1 - pwb - pcb) * X - pcb * b = X + pwb * (Gb - X) - pcb * (b + X - Gcb) ∧
      (X < X + pwb * (Gb - X) - pcb * (b + X - Gcb) ↔ pcb * (b + X - Gcb) < pwb * (Gb - X)) := by
  refine ⟨by ring, ⟨fun h => by linarith, fun h => by linarith⟩, by ring, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- **The floor rule is exact (Proposition 9.9 and its converse).** For limits with `p̄_w, p̄_c ≥ 0` and
`p̄_w + p̄_c ≤ 1`, no route within them is worth more than honesty exactly when `Ḡ_c ≤ b_min + X` and
`p̄_w (Ḡ − X) ≤ p̄_c (b_min + X − Ḡ_c)`. Where either fails, a route of `converse_routes` beats an honest value of `X`.
-/
theorem floor_rule_exact (pwb Gb pcb Gcb X b : ℝ) (hpw : 0 ≤ pwb) (hpc : 0 ≤ pcb) (hs : pwb + pcb ≤ 1) :
    NoRouteBeats pwb Gb pcb Gcb X b ↔ Gcb ≤ b + X ∧ pwb * (Gb - X) ≤ pcb * (b + X - Gcb) := by
  constructor
  · intro h
    have h1 := h 0 1 Gb Gcb X b X le_rfl zero_le_one (by norm_num) hpw le_rfl (by linarith) le_rfl le_rfl le_rfl le_rfl
    have h2 := h pwb pcb Gb Gcb X b X hpw hpc hs le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ pw pc G Gc F L V hpw' hpc' hs' h3 h4 h5 h6 h7 h8 h9
    exact Streamline.floor_rule_no_hpcb0 pw pc G Gc F L X V b pwb Gb pcb Gcb hpw' hpc' hs' h3 h4 h5 h6 h7 h8 h9 h1 h2

/-- **So the floor cannot be lowered without tighter limits on the routes (after Proposition 9.9).** For `p̄_c > 0` the
least floor under which no route beats honesty is `Ḡ_c − X`, raised by `p̄_w (Ḡ − X)/p̄_c` where work pays more than the
exit. -/
theorem least_floor (pwb Gb pcb Gcb X : ℝ) (hpw : 0 ≤ pwb) (hpc : 0 < pcb) (hs : pwb + pcb ≤ 1) :
    IsLeast {b | NoRouteBeats pwb Gb pcb Gcb X b} (Gcb - X + max 0 (pwb * (Gb - X) / pcb)) := by
  have h1 : ∀ b, NoRouteBeats pwb Gb pcb Gcb X b ↔ Gcb - X + max 0 (pwb * (Gb - X) / pcb) ≤ b := by
    intro b
    rw [floor_rule_exact pwb Gb pcb Gcb X b hpw hpc.le hs]
    have h2 : pwb * (Gb - X) ≤ pcb * (b + X - Gcb) ↔ pwb * (Gb - X) / pcb ≤ b + X - Gcb := by
      rw [div_le_iff₀ hpc, mul_comm pcb]
    rw [h2]
    constructor
    · rintro ⟨h3, h4⟩
      have := max_le (show (0 : ℝ) ≤ b + X - Gcb by linarith) h4
      linarith
    · intro h3
      constructor
      · linarith [le_max_left 0 (pwb * (Gb - X) / pcb)]
      · linarith [le_max_right 0 (pwb * (Gb - X) / pcb)]
  exact ⟨(h1 _).2 le_rfl, fun b hb => (h1 b).1 hb⟩

/-! ### 5. Section S9.13: an arrival curve for vetoes -/

section Vetoes

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (definition) The burst `b = (1/θ) ln(N ρ/((1 − ρ) δ_c))`. -/
noncomputable def burst (θ ρ δc : ℝ) (N : ℕ) : ℝ := 1 / θ * Real.log (N * ρ / ((1 - ρ) * δc))

/-- (helper) Over one stretch of `x` rounds the factors `e^{θ(Z_j − y)}` have a product of mean at most `ρ^x`. -/
theorem stretch_mean [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ)
    (hZ : ∀ j, Measurable[ℱ (j + 1)] (Z j)) (θ y ρ : ℝ) (N : ℕ)
    (hint : ∀ j < N, Integrable (fun ω => Real.exp (θ * (Z j ω - y))) μ)
    (hρ : ∀ j < N, ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (θ * (Z j ω - y))|ℱ j]) ω ≤ ρ) (s x : ℕ) (hsx : s + x ≤ N) :
    ∫⁻ ω, ∏ j ∈ range x, ENNReal.ofReal (Real.exp (θ * (Z (s + j) ω - y))) ∂μ ≤ ENNReal.ofReal ρ ^ x := by
  have hm : ∀ j, Measurable[ℱ (j + 1)] fun ω => Real.exp (θ * (Z j ω - y)) := fun j =>
    Real.measurable_exp.comp (((hZ j).sub_const y).const_mul θ)
  induction x with
  | zero => simp
  | succ x ih =>
    have h1 : Measurable[ℱ (s + x)] fun ω => ∏ j ∈ range x, ENNReal.ofReal (Real.exp (θ * (Z (s + j) ω - y))) := by
      refine Finset.measurable_fun_prod _ fun j hj => ?_
      have h2 : s + j + 1 ≤ s + x := by have := mem_range.1 hj; omega
      exact ((hm (s + j)).mono (ℱ.mono h2) le_rfl).ennreal_ofReal
    have h2 : ∀ ω, ∏ j ∈ range (x + 1), ENNReal.ofReal (Real.exp (θ * (Z (s + j) ω - y))) =
        ENNReal.ofReal (Real.exp (θ * (Z (s + x) ω - y))) *
          ∏ j ∈ range x, ENNReal.ofReal (Real.exp (θ * (Z (s + j) ω - y))) := fun ω => by
      rw [prod_range_succ, mul_comm]
    simp only [h2]
    rw [TextRemarks.lintegral_mul_mean (ℱ.le (s + x)) _ h1 _ ((hm (s + x)).mono (ℱ.le _) le_rfl)
      (fun ω => (Real.exp_pos _).le) (hint (s + x) (by omega)), pow_succ']
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal ρ * ∏ j ∈ range x, ENNReal.ofReal (Real.exp (θ * (Z (s + j) ω - y))) ∂μ := by
          refine lintegral_mono_ae ((hρ (s + x) (by omega)).mono fun ω h => ?_)
          gcongr
      _ = ENNReal.ofReal ρ * ∫⁻ ω, ∏ j ∈ range x, ENNReal.ofReal (Real.exp (θ * (Z (s + j) ω - y))) ∂μ :=
          lintegral_const_mul _ (h1.mono (ℱ.le _) le_rfl)
      _ ≤ _ := by gcongr; exact ih (by omega)

/-- (helper) One stretch passes `b + y x` with chance at most `ρ^x e^{−θ b}`, by Markov's inequality. -/
theorem stretch_breach [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ)
    (hZ : ∀ j, Measurable[ℱ (j + 1)] (Z j)) (θ y ρ : ℝ) (hθ : 0 < θ) (hρ0 : 0 ≤ ρ) (N : ℕ)
    (hint : ∀ j < N, Integrable (fun ω => Real.exp (θ * (Z j ω - y))) μ)
    (hρ : ∀ j < N, ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (θ * (Z j ω - y))|ℱ j]) ω ≤ ρ) (b : ℝ) (s x : ℕ) (hsx : s + x ≤ N) :
    μ.real {ω | b + y * x < ∑ j ∈ range x, Z (s + j) ω} ≤ ρ ^ x * Real.exp (-(θ * b)) := by
  have hm : ∀ j, Measurable (Z j) := fun j => (hZ j).mono (ℱ.le _) le_rfl
  have h1 : ∀ ω, ∏ j ∈ range x, ENNReal.ofReal (Real.exp (θ * (Z (s + j) ω - y))) =
      ENNReal.ofReal (Real.exp (θ * (∑ j ∈ range x, Z (s + j) ω - y * x))) := by
    intro ω
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le, ← Real.exp_sum, ← mul_sum, sum_sub_distrib,
      sum_const, card_range, nsmul_eq_mul, mul_comm (x : ℝ)]
  have h2 := stretch_mean ℱ Z hZ θ y ρ N hint hρ s x hsx
  simp only [h1] at h2
  have h3 : Measurable fun ω => ENNReal.ofReal (Real.exp (θ * (∑ j ∈ range x, Z (s + j) ω - y * x))) :=
    (Real.measurable_exp.comp (((Finset.measurable_fun_sum _ fun j _ => hm (s + j)).sub_const _).const_mul
      θ)).ennreal_ofReal
  have h4 := meas_ge_le_lintegral_div (μ := μ) h3.aemeasurable (ε := ENNReal.ofReal (Real.exp (θ * b)))
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
  have h5 : μ {ω | b + y * x < ∑ j ∈ range x, Z (s + j) ω} ≤ ENNReal.ofReal (ρ ^ x * Real.exp (-(θ * b))) := by
    calc _ ≤ μ {ω | ENNReal.ofReal (Real.exp (θ * b)) ≤
          ENNReal.ofReal (Real.exp (θ * (∑ j ∈ range x, Z (s + j) ω - y * x)))} := by
          refine measure_mono fun ω hω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have h6 : b + y * x < ∑ j ∈ range x, Z (s + j) ω := hω
          exact mul_le_mul_of_nonneg_left (by linarith) hθ.le
      _ ≤ _ := h4
      _ ≤ ENNReal.ofReal ρ ^ x / ENNReal.ofReal (Real.exp (θ * b)) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_pow hρ0, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_neg, div_eq_mul_inv]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (pow_nonneg hρ0 x) (Real.exp_pos _).le) h5

/-- **An arrival curve for vetoes, for all stretches at once (Section S9.13).** Refusals bring `Z_j` units of review in
round `j`, known by the end of the round; `ℱ j` is the past before it. For some `θ > 0`, `y`, and `ρ < 1`, let
`E[e^{θ(Z_j − y)} | the past] ≤ ρ` in every round of a term of `N` (these factors having means). Then, for `δ_c > 0`,
with chance at least `1 − δ_c` the work of every stretch of `x` rounds in the term, wherever it starts, is at most
`b⁺ + y x`, with `b = (1/θ) ln(N ρ/((1 − ρ) δ_c))`. That `Z_j ≥ 0`, which the text supposes, is not used. -/
theorem veto_curve [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ)
    (hZ : ∀ j, Measurable[ℱ (j + 1)] (Z j)) (θ y ρ δc : ℝ) (hθ : 0 < θ) (hρ1 : ρ < 1) (hδ : 0 < δc) (N : ℕ)
    (hint : ∀ j < N, Integrable (fun ω => Real.exp (θ * (Z j ω - y))) μ)
    (hρ : ∀ j < N, ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (θ * (Z j ω - y))|ℱ j]) ω ≤ ρ) :
    μ.real {ω | ∃ s x, s + x ≤ N ∧ max (burst θ ρ δc N) 0 + y * x < ∑ j ∈ range x, Z (s + j) ω} ≤ δc ∧
      1 - δc ≤ μ.real {ω | ∀ s x, s + x ≤ N → ∑ j ∈ range x, Z (s + j) ω ≤ max (burst θ ρ δc N) 0 + y * x} := by
  have key : μ.real {ω | ∃ s x, s + x ≤ N ∧ max (burst θ ρ δc N) 0 + y * x < ∑ j ∈ range x, Z (s + j) ω} ≤ δc := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · have h1 : {ω | ∃ s x, s + x ≤ N ∧ max (burst θ ρ δc N) 0 + y * x < ∑ j ∈ range x, Z (s + j) ω} = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro ω ⟨s, x, h2, h3⟩
        have h4 : x = 0 := by omega
        subst h4
        simp only [Nat.cast_zero, mul_zero, add_zero, range_zero, sum_empty] at h3
        exact absurd h3 (not_lt.2 (le_max_right _ _))
      rw [h1, measureReal_empty]; exact hδ.le
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hρ0 : 0 < ρ := by
      have h1 := integral_condExp (μ := μ) (f := fun ω => Real.exp (θ * (Z 0 ω - y))) (ℱ.le 0)
      have h2 : 0 < ∫ ω, Real.exp (θ * (Z 0 ω - y)) ∂μ := integral_exp_pos (hint 0 hN)
      have h3 := integral_mono_ae integrable_condExp (integrable_const ρ) (hρ 0 hN)
      rw [h1, integral_const, probReal_univ, one_smul] at h3
      linarith
    set b := burst θ ρ δc N with hb
    have hq : 0 < N * ρ / ((1 - ρ) * δc) := div_pos (mul_pos hNr hρ0) (mul_pos (by linarith) hδ)
    have hexp : Real.exp (-(θ * b)) = (1 - ρ) * δc / (N * ρ) := by
      have h1 : θ * b = Real.log (N * ρ / ((1 - ρ) * δc)) := by
        rw [hb, burst, ← mul_assoc, mul_one_div_cancel hθ.ne', one_mul]
      rw [h1, Real.exp_neg, Real.exp_log hq, inv_div]
    have hsub : {ω | ∃ s x, s + x ≤ N ∧ max b 0 + y * x < ∑ j ∈ range x, Z (s + j) ω} ⊆
        ⋃ i ∈ range N, ⋃ s ∈ range N, {ω | s + (i + 1) ≤ N ∧
          b + y * ((i + 1 : ℕ) : ℝ) < ∑ j ∈ range (i + 1), Z (s + j) ω} := by
      rintro ω ⟨s, x, h2, h3⟩
      have h4 : x ≠ 0 := by
        rintro rfl
        simp only [Nat.cast_zero, mul_zero, add_zero, range_zero, sum_empty] at h3
        exact absurd h3 (not_lt.2 (le_max_right _ _))
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h4
      rw [Nat.succ_eq_add_one] at h2 h3
      refine Set.mem_biUnion (mem_coe.2 (mem_range.2 (by omega : i < N))) ?_
      refine Set.mem_biUnion (mem_coe.2 (mem_range.2 (by omega : s < N))) ⟨h2, ?_⟩
      exact lt_of_le_of_lt (add_le_add (le_max_left _ _) le_rfl) h3
    have hone : ∀ i s, μ.real {ω | s + (i + 1) ≤ N ∧ b + y * ((i + 1 : ℕ) : ℝ) < ∑ j ∈ range (i + 1), Z (s + j) ω} ≤
        ρ ^ (i + 1) * Real.exp (-(θ * b)) := by
      intro i s
      by_cases h1 : s + (i + 1) ≤ N
      · simp only [h1, true_and]
        exact stretch_breach ℱ Z hZ θ y ρ hθ hρ0.le N hint hρ b s (i + 1) h1
      · simp only [h1, false_and, Set.ofPred_false, measureReal_empty]
        exact mul_nonneg (pow_nonneg hρ0.le _) (Real.exp_pos _).le
    have hgeo : ∑ i ∈ range N, ρ ^ (i + 1) ≤ ρ / (1 - ρ) := by
      have h1 : ∑ i ∈ range N, ρ ^ (i + 1) = ρ * ∑ i ∈ range N, ρ ^ i := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => pow_succ' ρ i
      rw [h1, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hρ0.le
      rw [← tsum_geometric_of_lt_one hρ0.le hρ1]
      exact (summable_geometric_of_lt_one hρ0.le hρ1).sum_le_tsum _ fun i _ => pow_nonneg hρ0.le i
    calc _ ≤ μ.real (⋃ i ∈ range N, ⋃ s ∈ range N, {ω | s + (i + 1) ≤ N ∧
          b + y * ((i + 1 : ℕ) : ℝ) < ∑ j ∈ range (i + 1), Z (s + j) ω}) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ i ∈ range N, μ.real (⋃ s ∈ range N, {ω | s + (i + 1) ≤ N ∧
          b + y * ((i + 1 : ℕ) : ℝ) < ∑ j ∈ range (i + 1), Z (s + j) ω}) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ range N, ∑ s ∈ range N, ρ ^ (i + 1) * Real.exp (-(θ * b)) := by
          refine sum_le_sum fun i _ => (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun s _ => hone i s)
      _ = (∑ i ∈ range N, ρ ^ (i + 1)) * (N * Real.exp (-(θ * b))) := by
          rw [sum_mul]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ ρ / (1 - ρ) * (N * Real.exp (-(θ * b))) :=
          mul_le_mul_of_nonneg_right hgeo (mul_nonneg hNr.le (Real.exp_pos _).le)
      _ = δc := by
          rw [hexp]
          have h1 : (1 : ℝ) - ρ ≠ 0 := by linarith
          field_simp
  refine ⟨key, ?_⟩
  have h1 : (Set.univ : Set Ω) ⊆
      {ω | ∀ s x, s + x ≤ N → ∑ j ∈ range x, Z (s + j) ω ≤ max (burst θ ρ δc N) 0 + y * x} ∪
        {ω | ∃ s x, s + x ≤ N ∧ max (burst θ ρ δc N) 0 + y * x < ∑ j ∈ range x, Z (s + j) ω} := by
    intro ω _
    by_cases h2 : ∃ s x, s + x ≤ N ∧ max (burst θ ρ δc N) 0 + y * x < ∑ j ∈ range x, Z (s + j) ω
    · exact Or.inr h2
    · push Not at h2; exact Or.inl h2
  have h2 := (measureReal_mono (μ := μ) h1).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h2
  linarith

/-- (helper) The chord bound: `e^{a w} ≤ 1 + w (e^a − 1)` for `w ∈ [0, 1]`. -/
theorem chord (a w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) : Real.exp (a * w) ≤ 1 + w * (Real.exp a - 1) := by
  have h2 := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ a) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h2
  rw [mul_comm a w]; linarith

/-- (definition) The refusals of request `t` by its `k` seats: `B t l` is the event that seat `l` refuses it. -/
noncomputable def refusals {k : ℕ} (B : ℕ → Fin k → Set Ω) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ l, (B t l).indicator (fun _ => (1 : ℝ)) ω

omit mΩ in
/-- (helper) Refusals number from `0` to `k`. -/
theorem refusals_mem {k : ℕ} (B : ℕ → Fin k → Set Ω) (t : ℕ) (ω : Ω) : 0 ≤ refusals B t ω ∧ refusals B t ω ≤ k := by
  refine ⟨sum_nonneg fun l _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω, ?_⟩
  calc refusals B t ω ≤ ∑ _l : Fin k, (1 : ℝ) :=
        sum_le_sum fun l _ => Set.indicator_le_self' (fun _ _ => zero_le_one) ω
    _ = k := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- (helper) **One request.** Whatever the seats of one request have to do with each other, if each refuses it with
chance at most `f` given what came before it, then `E[e^{a W} | what came before] ≤ 1 − f + f e^{a k}` for its `W`
refusals, `k ≥ 1` seats, and `a ≥ 0`. -/
theorem one_request [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {k : ℕ} (hk : 0 < k) (B : ℕ → Fin k → Set Ω) (t : ℕ)
    (hB : ∀ l, MeasurableSet (B t l)) (f a : ℝ) (ha : 0 ≤ a) (hr : ∀ l, ∀ᵐ ω ∂μ, (μ⟦B t l|m⟧) ω ≤ f) :
    ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (a * refusals B t ω)|m]) ω ≤ 1 - f + f * Real.exp (a * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set c := (Real.exp (a * k) - 1) / k with hc
  have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg ha hk0.le))) hk0.le
  have hi : ∀ l, Integrable ((B t l).indicator fun _ => (1 : ℝ)) μ := fun l => (integrable_const 1).indicator (hB l)
  have hWm : Measurable (refusals B t) := Finset.measurable_fun_sum _ fun l _ => measurable_const.indicator (hB l)
  have hbound : ∀ ω, Real.exp (a * refusals B t ω) ≤ 1 + c * refusals B t ω := by
    intro ω
    obtain ⟨h1, h2⟩ := refusals_mem B t ω
    have h3 := chord (a * k) (refusals B t ω / k) (div_nonneg h1 hk0.le) ((div_le_one hk0).2 h2)
    have h4 : a * k * (refusals B t ω / k) = a * refusals B t ω := by field_simp
    have h5 : refusals B t ω / k * (Real.exp (a * k) - 1) = c * refusals B t ω := by rw [hc]; ring
    rw [h4, h5] at h3; exact h3
  have hg : Integrable (∑ l, (B t l).indicator fun _ => (1 : ℝ)) μ := integrable_finsetSum' _ fun l _ => hi l
  have hW : (fun ω => 1 + c * refusals B t ω) = (fun _ => (1 : ℝ)) + c • ∑ l, (B t l).indicator fun _ => (1 : ℝ) := by
    funext ω
    simp only [refusals, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hexpi : Integrable (fun ω => Real.exp (a * refusals B t ω)) μ := by
    refine (integrable_const (Real.exp (a * k))).mono' (Real.measurable_exp.comp (hWm.const_mul a)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (refusals_mem B t ω).2 ha)
  have h1 := condExp_mono (m := m) hexpi ((integrable_const (1 : ℝ)).add (hg.smul c))
    (ae_of_all μ fun ω => by have := hbound ω; rwa [← hW])
  filter_upwards [h1, condExp_add (integrable_const (1 : ℝ)) (hg.smul c) m,
    condExp_smul (μ := μ) c (∑ l, (B t l).indicator fun _ => (1 : ℝ)) m,
    condExp_finsetSum (μ := μ) (s := univ) (fun l _ => hi l) m, ae_all_iff.2 hr] with ω h2 h3 h4 h5 h6
  rw [h3, Pi.add_apply, h4, condExp_const hm, Pi.smul_apply, h5, Finset.sum_apply, smul_eq_mul] at h2
  have h7 : ∑ l, (μ⟦B t l|m⟧) ω ≤ k * f := by
    calc _ ≤ ∑ _l : Fin k, f := sum_le_sum fun l _ => h6 l
      _ = k * f := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h8 := mul_le_mul_of_nonneg_left h7 hc0
  have h9 : c * (k * f) = f * (Real.exp (a * k) - 1) := by rw [hc]; field_simp
  linarith

/-- (helper) **One round.** With requests read one after another, each refused by its seats with chance at most `f`
given what came before it, `E[e^{a ∑ W} | the past] ≤ (1 − f + f e^{a k})^n` over `n` requests. -/
theorem one_round [IsProbabilityMeasure μ] (𝒢 : Filtration ℕ mΩ) {k : ℕ} (hk : 0 < k) (B : ℕ → Fin k → Set Ω)
    (hB : ∀ t l, MeasurableSet[𝒢 (t + 1)] (B t l)) (f a : ℝ) (hf : 0 ≤ f) (ha : 0 ≤ a)
    (hr : ∀ t l, ∀ᵐ ω ∂μ, (μ⟦B t l|𝒢 t⟧) ω ≤ f) (s n : ℕ) :
    ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (a * ∑ i ∈ range n, refusals B (s + i) ω)|𝒢 s]) ω ≤
      (1 - f + f * Real.exp (a * k)) ^ n := by
  have hWm : ∀ t, Measurable[𝒢 (t + 1)] (refusals B t) := fun t =>
    Finset.measurable_fun_sum _ fun l _ => measurable_const.indicator (hB t l)
  have hq0 : 0 ≤ 1 - f + f * Real.exp (a * k) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg ha (Nat.cast_nonneg k))) hf
    linarith
  have hsum : ∀ (n : ℕ) ω, 0 ≤ ∑ i ∈ range n, refusals B (s + i) ω ∧ ∑ i ∈ range n, refusals B (s + i) ω ≤ n * k := by
    intro n ω
    refine ⟨sum_nonneg fun i _ => (refusals_mem B _ ω).1, ?_⟩
    calc _ ≤ ∑ _i ∈ range n, (k : ℝ) := sum_le_sum fun i _ => (refusals_mem B _ ω).2
      _ = n * k := by rw [sum_const, card_range, nsmul_eq_mul]
  have hSm : ∀ n, Measurable[𝒢 (s + n)] fun ω => Real.exp (a * ∑ i ∈ range n, refusals B (s + i) ω) := by
    intro n
    refine Real.measurable_exp.comp (Measurable.const_mul (Finset.measurable_fun_sum _ fun i hi => ?_) a)
    have h1 : s + i + 1 ≤ s + n := by have := mem_range.1 hi; omega
    exact (hWm (s + i)).mono (𝒢.mono h1) le_rfl
  have hSb : ∀ (n : ℕ) ω, ‖Real.exp (a * ∑ i ∈ range n, refusals B (s + i) ω)‖ ≤ Real.exp (a * (n * k)) := by
    intro n ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hsum n ω).2 ha)
  have hSi : ∀ n, Integrable (fun ω => Real.exp (a * ∑ i ∈ range n, refusals B (s + i) ω)) μ := fun n =>
    (integrable_const (Real.exp (a * (n * k)))).mono' ((hSm n).mono (𝒢.le _) le_rfl).aestronglyMeasurable
      (ae_of_all _ (hSb n))
  have hOi : ∀ t, Integrable (fun ω => Real.exp (a * refusals B t ω)) μ := fun t => by
    refine (integrable_const (Real.exp (a * k))).mono'
      (Real.measurable_exp.comp (((hWm t).mono (𝒢.le _) le_rfl).const_mul a)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (refusals_mem B t ω).2 ha)
  induction n with
  | zero =>
    refine ae_of_all _ fun ω => ?_
    simp only [range_zero, sum_empty, mul_zero, Real.exp_zero, pow_zero]
    rw [condExp_const (𝒢.le s)]
  | succ n ih =>
    set q := 1 - f + f * Real.exp (a * k) with hq
    let P : Ω → ℝ := fun ω => Real.exp (a * ∑ i ∈ range n, refusals B (s + i) ω)
    let g : Ω → ℝ := fun ω => Real.exp (a * refusals B (s + n) ω)
    have h1 : (fun ω => Real.exp (a * ∑ i ∈ range (n + 1), refusals B (s + i) ω)) = P * g := by
      funext ω
      simp only [P, g, Pi.mul_apply]
      rw [sum_range_succ, mul_add, Real.exp_add]
    have h2 : μ[P * g|𝒢 (s + n)] =ᵐ[μ] P * μ[g|𝒢 (s + n)] :=
      condExp_stronglyMeasurable_mul_of_bound (𝒢.le _) (hSm n).stronglyMeasurable (hOi _) _ (ae_of_all _ (hSb n))
    have h3 := one_request (𝒢.le (s + n)) hk B (s + n) (fun l => 𝒢.le _ _ (hB (s + n) l)) f a ha (hr (s + n))
    have h4 : μ[P * g|𝒢 (s + n)] ≤ᵐ[μ] q • P := by
      filter_upwards [h2, h3] with ω h5 h6
      rw [h5, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    have h5 : μ[μ[P * g|𝒢 (s + n)]|𝒢 s] =ᵐ[μ] μ[P * g|𝒢 s] :=
      condExp_condExp_of_le (𝒢.mono (Nat.le_add_right s n)) (𝒢.le _)
    have h6 := condExp_mono (m := 𝒢 s) integrable_condExp ((hSi n).smul q) h4
    rw [h1]
    filter_upwards [h5, h6, condExp_smul (μ := μ) q P (𝒢 s), ih] with ω h7 h8 h9 h10
    rw [← h7]
    refine h8.trans ?_
    rw [h9, Pi.smul_apply, smul_eq_mul, pow_succ']
    exact mul_le_mul_of_nonneg_left h10 hq0

/-- **The `ρ` that the seats' refusals give, however the seats of one request agree (Section S9.13).** Each round has
`n` requests, read one after another; `𝒢 t` is what came before request `t`, counted over all rounds. Each request has
`k ≥ 1` seats, each of which refuses it with chance at most `f` given what came before it; what the seats of one request
have to do with each other is free. A refusal brings `R ≥ 0` reviews. With `ρ = (1 − f + f e^{θ R k})^n e^{−θ y} < 1`,
`θ > 0`, and `δ_c > 0`, the work of every stretch of `x` rounds in a term of `N` is at most `b⁺ + y x`, all at once,
with chance at least `1 − δ_c`, `b` as in `veto_curve`. -/
theorem veto_curve_of_refusals [IsProbabilityMeasure μ] (𝒢 : Filtration ℕ mΩ) {k : ℕ} (hk : 0 < k)
    (B : ℕ → Fin k → Set Ω) (hB : ∀ t l, MeasurableSet[𝒢 (t + 1)] (B t l)) (f R θ y δc : ℝ) (hf : 0 ≤ f) (hR : 0 ≤ R)
    (hθ : 0 < θ) (hδ : 0 < δc) (hr : ∀ t l, ∀ᵐ ω ∂μ, (μ⟦B t l|𝒢 t⟧) ω ≤ f) (n N : ℕ)
    (hρ1 : (1 - f + f * Real.exp (θ * R * k)) ^ n * Real.exp (-(θ * y)) < 1) :
    let Z : ℕ → Ω → ℝ := fun j ω => R * ∑ i ∈ range n, refusals B (j * n + i) ω
    let b := burst θ ((1 - f + f * Real.exp (θ * R * k)) ^ n * Real.exp (-(θ * y))) δc N
    1 - δc ≤ μ.real {ω | ∀ s x, s + x ≤ N → ∑ j ∈ range x, Z (s + j) ω ≤ max b 0 + y * x} := by
  intro Z b
  let ℱ : Filtration ℕ mΩ := ⟨fun j => 𝒢 (j * n), fun i j h => 𝒢.mono (Nat.mul_le_mul_right n h), fun j => 𝒢.le _⟩
  have hWm : ∀ t, Measurable[𝒢 (t + 1)] (refusals B t) := fun t =>
    Finset.measurable_fun_sum _ fun l _ => measurable_const.indicator (hB t l)
  have hZ : ∀ j, Measurable[ℱ (j + 1)] (Z j) := by
    intro j
    refine Measurable.const_mul (Finset.measurable_fun_sum _ fun i hi => ?_) R
    have h1 : j * n + i + 1 ≤ (j + 1) * n := by have := mem_range.1 hi; rw [Nat.succ_mul]; omega
    exact (hWm (j * n + i)).mono (𝒢.mono h1) le_rfl
  have hexp : ∀ j, (fun ω => Real.exp (θ * (Z j ω - y))) =
      Real.exp (-(θ * y)) • fun ω => Real.exp (θ * R * ∑ i ∈ range n, refusals B (j * n + i) ω) := by
    intro j; funext ω
    simp only [Pi.smul_apply, smul_eq_mul, Z]
    rw [← Real.exp_add]; congr 1; ring
  refine (veto_curve ℱ Z hZ θ y _ δc hθ hρ1 hδ N (fun j _ => ?_) fun j _ => ?_).2
  · refine (integrable_const (Real.exp (θ * (R * (n * k) - y)))).mono'
      (Real.measurable_exp.comp ((((hZ j).mono (ℱ.le _) le_rfl).sub_const y).const_mul θ)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ hR) y) hθ.le)
    calc _ ≤ ∑ _i ∈ range n, (k : ℝ) := sum_le_sum fun i _ => (refusals_mem B _ ω).2
      _ = n * k := by rw [sum_const, card_range, nsmul_eq_mul]
  · rw [hexp j]
    filter_upwards [one_round 𝒢 hk B hB f (θ * R) hf (mul_nonneg hθ.le hR) hr (j * n) n,
      condExp_smul (μ := μ) (Real.exp (-(θ * y)))
        (fun ω => Real.exp (θ * R * ∑ i ∈ range n, refusals B (j * n + i) ω)) (ℱ j)] with ω h1 h2
    rw [h2, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- (helper) To read a burst in decimals: with `θ = ln z`, `z > 1`, a burst is at most `M` when `ρ ≤ r < 1`,
`Y ≤ z^M`, and `N r ≤ (1 − r) δ_c Y`. -/
theorem burst_le (z ρ r Y δc : ℝ) (N M : ℕ) (hz : 1 < z) (hN : 0 < N) (hρ0 : 0 < ρ) (hr : ρ ≤ r) (hr1 : r < 1)
    (hδ : 0 < δc) (hY0 : 0 ≤ Y) (hY : Y ≤ z ^ M) (h : N * r ≤ (1 - r) * δc * Y) :
    ρ < 1 ∧ burst (Real.log z) ρ δc N ≤ M := by
  have hz0 : 0 < z := by linarith
  have hl : 0 < Real.log z := Real.log_pos hz
  have hd : 0 < (1 - ρ) * δc := mul_pos (by linarith) hδ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨by linarith, ?_⟩
  unfold burst
  rw [one_div, inv_mul_le_iff₀ hl, mul_comm (Real.log z), ← Real.log_pow]
  refine Real.log_le_log (div_pos (mul_pos hNr hρ0) hd) ?_
  rw [div_le_iff₀ hd, mul_comm (z ^ M)]
  calc (N : ℝ) * ρ ≤ N * r := mul_le_mul_of_nonneg_left hr hNr.le
    _ ≤ (1 - r) * δc * Y := h
    _ ≤ (1 - ρ) * δc * Y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hδ.le) hY0
    _ ≤ (1 - ρ) * δc * z ^ M := mul_le_mul_of_nonneg_left hY hd.le

/-- (helper) A long power from below, in two steps. -/
theorem pow_low {a b z : ℝ} {m n : ℕ} (h : a ≤ z ^ m) (ha : 0 ≤ a) (h2 : b ≤ a ^ n) (k : ℕ) (hk : k = m * n) :
    b ≤ z ^ k := by
  rw [hk, pow_mul]; exact h2.trans (pow_le_pow_left₀ ha h n)

/-- (helper) A long power from above, in two steps. -/
theorem pow_upp {a b z : ℝ} {m n : ℕ} (h : z ^ m ≤ a) (hz : 0 ≤ z) (h2 : a ^ n ≤ b) (k : ℕ) (hk : k = m * n) :
    z ^ k ≤ b := by
  rw [hk, pow_mul]; exact (pow_le_pow_left₀ (pow_nonneg hz m) h n).trans h2

/-- **The worked bursts (Section S9.13).** `100` requests a round, `3` seats that each refuse with chance at most
`0.0694`, `3` reviews a refusal, a term of `100` rounds, and `δ_c = 1/10000`. At a rate of `80` some `θ > 0` gives a
burst of at most `305`, however the seats of one request agree, and one of at most `95` where all seats refuse apart
(`ρ = (1 − f + f e^{θR})^{nk} e^{−θy}`). If one cause can refuse all requests of a round at once with chance `0.194`,
some `θ` gives a burst of at most `12341` at a rate of `300`. -/
theorem worked_bursts :
    (∃ θ > 0, (1 - 0.0694 + 0.0694 * Real.exp (θ * 3 * 3)) ^ 100 * Real.exp (-(θ * 80)) < 1 ∧
        burst θ ((1 - 0.0694 + 0.0694 * Real.exp (θ * 3 * 3)) ^ 100 * Real.exp (-(θ * 80))) (1 / 10000) 100 ≤ 305) ∧
      (∃ θ > 0, (1 - 0.0694 + 0.0694 * Real.exp (θ * 3)) ^ 300 * Real.exp (-(θ * 80)) < 1 ∧
        burst θ ((1 - 0.0694 + 0.0694 * Real.exp (θ * 3)) ^ 300 * Real.exp (-(θ * 80))) (1 / 10000) 100 ≤ 95) ∧
      ∃ θ > 0, (1 - 0.194 + 0.194 * Real.exp (θ * 900)) * Real.exp (-(θ * 300)) < 1 ∧
        burst θ ((1 - 0.194 + 0.194 * Real.exp (θ * 900)) * Real.exp (-(θ * 300))) (1 / 10000) 100 ≤ 12341 := by
  have he : ∀ (z : ℝ) (n : ℕ), 0 < z → Real.exp (Real.log z * n) = z ^ n := fun z n hz => by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hz]
  have hen : ∀ (z : ℝ) (n : ℕ), 0 < z → Real.exp (-(Real.log z * n)) = (z ^ n)⁻¹ := fun z n hz => by
    rw [Real.exp_neg, he z n hz]
  refine ⟨⟨Real.log (132 / 125), Real.log_pos (by norm_num), ?_⟩,
    ⟨Real.log (147 / 125), Real.log_pos (by norm_num), ?_⟩,
    ⟨Real.log (673 / 672), Real.log_pos (by norm_num), ?_⟩⟩
  · have h1 : Real.exp (Real.log (132 / 125) * 3 * 3) = (132 / 125) ^ 9 := by
      rw [← he _ 9 (by norm_num)]; congr 1; push_cast; ring
    have h2 := hen (132 / 125) 80 (by norm_num)
    push_cast at h2
    rw [h1, h2]
    have u0 : ((132 / 125) ^ 9 : ℝ) ≤ 81647947 / 50000000 := by norm_num
    have q0 : ((3262273 / 3125000) ^ 10 : ℝ) ≤ 960689 / 625000 := by norm_num
    have q1 : ((3262273 / 3125000) ^ 100 : ℝ) ≤ 3681272877 / 50000000 := pow_upp (n := 10) q0 (by norm_num)
      (by norm_num) _ (by norm_num)
    have y0 : (31273281 / 400000 : ℝ) ≤ (132 / 125) ^ 80 := by norm_num
    have z0 : (32829147 / 25000000 : ℝ) ≤ (132 / 125) ^ 5 := by norm_num
    have z1 : (1650041949432063 / 100000000 : ℝ) ≤ (132 / 125) ^ 305 := pow_low (n := 61) z0 (by norm_num)
      (by norm_num) _ (by norm_num)
    have hr : ((1 : ℝ) - 0.0694 + 0.0694 * (132 / 125) ^ 9) ^ 100 * ((132 / 125) ^ 80)⁻¹ ≤ 188340859 / 200000000 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h4 : (0 : ℝ) ≤ (132 / 125) ^ 9 := by positivity
      calc _ ≤ ((3262273 / 3125000) ^ 100 : ℝ) := pow_le_pow_left₀ (by linarith) (by linarith) 100
        _ ≤ 188340859 / 200000000 * (31273281 / 400000) := q1.trans (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_left y0 (by norm_num)
    have h3 := burst_le (132 / 125) _ _ _ (1 / 10000) 100 305 (by norm_num) (by norm_num) (by positivity) hr
      (by norm_num) (by norm_num) (by norm_num) z1 (by norm_num)
    simpa only [Nat.cast_ofNat] using h3
  · have h1 : Real.exp (Real.log (147 / 125) * 3) = (147 / 125) ^ 3 := by
      rw [← he _ 3 (by norm_num)]; congr 1
    have h2 := hen (147 / 125) 80 (by norm_num)
    push_cast at h2
    rw [h1, h2]
    have u0 : ((147 / 125) ^ 3 : ℝ) ≤ 81318989 / 50000000 := by norm_num
    have q0 : ((26086769 / 25000000) ^ 15 : ℝ) ≤ 23665423 / 12500000 := by norm_num
    have q1 : ((26086769 / 25000000) ^ 300 : ℝ) ≤ 1093793132119 / 3125000 :=
      pow_upp (n := 20) q0 (by norm_num) (by norm_num) _ (by norm_num)
    have y0 : (10728172497321 / 25000000 : ℝ) ≤ (147 / 125) ^ 80 := by norm_num
    have z0 : (488309940530507 / 100000000 : ℝ) ≤ (147 / 125) ^ 95 := by norm_num
    have hr : ((1 : ℝ) - 0.0694 + 0.0694 * (147 / 125) ^ 3) ^ 300 * ((147 / 125) ^ 80)⁻¹ ≤ 815641719 / 1000000000 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h4 : (0 : ℝ) ≤ (147 / 125) ^ 3 := by positivity
      calc _ ≤ ((26086769 / 25000000) ^ 300 : ℝ) := pow_le_pow_left₀ (by linarith) (by linarith) 300
        _ ≤ 815641719 / 1000000000 * (10728172497321 / 25000000) := q1.trans (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_left y0 (by norm_num)
    have h3 := burst_le (147 / 125) _ _ _ (1 / 10000) 100 95 (by norm_num) (by norm_num) (by positivity) hr
      (by norm_num) (by norm_num) (by norm_num) z0 (by norm_num)
    simpa only [Nat.cast_ofNat] using h3
  · have h1 := he (673 / 672) 900 (by norm_num)
    have h2 := hen (673 / 672) 300 (by norm_num)
    push_cast at h1 h2
    rw [h1, h2]
    have u0 : ((673 / 672) ^ 30 : ℝ) ≤ 1045619647343 / 1000000000000 := by norm_num
    have u1 : ((673 / 672) ^ 900 : ℝ) ≤ 953129829971 / 250000000000 := pow_upp (n := 30) u0 (by norm_num) (by norm_num)
      _ (by norm_num)
    have y0 : (1022555449519 / 1000000000000 : ℝ) ≤ (673 / 672) ^ 15 := by norm_num
    have y1 : (97637661323 / 62500000000 : ℝ) ≤ (673 / 672) ^ 300 := pow_low (n := 20) y0 (by norm_num) (by norm_num) _
      (by norm_num)
    have z0 : (1010463285149 / 1000000000000 : ℝ) ≤ (673 / 672) ^ 7 := by norm_num
    have z1 : (1532293875829 / 1000000000000 : ℝ) ≤ (673 / 672) ^ 287 := pow_low (n := 41) z0 (by norm_num)
      (by norm_num) _ (by norm_num)
    have z2 : (5828930107214979643 / 62500000000 : ℝ) ≤ (673 / 672) ^ 12341 :=
      pow_low (n := 43) z1 (by norm_num) (by norm_num) _ (by norm_num)
    have hr : ((1 : ℝ) - 0.194 + 0.194 * (673 / 672) ^ 900) * ((673 / 672) ^ 300)⁻¹ ≤ 123673841 / 125000000 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      calc _ ≤ (1 : ℝ) - 0.194 + 0.194 * (953129829971 / 250000000000) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left u1 (by norm_num))
        _ ≤ 123673841 / 125000000 * (97637661323 / 62500000000) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left y1 (by norm_num)
    have h3 := burst_le (673 / 672) _ _ _ (1 / 10000) 100 12341 (by norm_num) (by norm_num) (by positivity) hr
      (by norm_num) (by norm_num) (by norm_num) z2 (by norm_num)
    simpa only [Nat.cast_ofNat] using h3

end Vetoes

/-! ### 6. Section S9.13: the world without the regime is a ceiling -/

section Ceiling

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (definition) The total `H_none = γ Top_m(D) + ∑ u°_p D_p` of a world where all work runs as refused work does. -/
noncomputable def noRegime (m : ℕ) (g : ℝ) (uo D : ι → ℝ) : ℝ := Install.topSum m (fun p => g * D p) + ∑ p, uo p * D p

omit [Fintype ι] [DecidableEq ι] in
/-- **A party's two terms (Section S9.13).** For either adversary of Section 10 and `0 ≤ e_p ≤ D_p`, the adversarial
entry of a party is at most `γ D_p`, and its own term is at most `max(u_p, u°_p) D_p`; only `ῑ, λ_p, f̄_v ∈ [0, 1]` and
`γ, u°_p ≥ 0` are used. -/
theorem terms_capped (g ib fv : ℝ) (lam u uo D e : ι → ℝ) (p : ι) (hg : 0 ≤ g) (_hib0 : 0 ≤ ib) (hib1 : ib ≤ 1)
    (_hfv0 : 0 ≤ fv) (hfv1 : fv ≤ 1) (_hl0 : 0 ≤ lam p) (hl1 : lam p ≤ 1) (huo : 0 ≤ uo p) (he0 : 0 ≤ e p)
    (heD : e p ≤ D p) :
    g * (lam p * D p + ib * (1 - lam p) * e p) ≤ g * D p ∧ g * (lam p * D p + max (ib - lam p) 0 * e p) ≤ g * D p ∧
      AssumedAdversary.ownHazard fv lam u uo p * e p + lam p * uo p * (D p - e p) ≤ max (u p) (uo p) * D p := by
  have h1 : 0 ≤ 1 - lam p := by linarith
  refine ⟨mul_le_mul_of_nonneg_left ?_ hg, mul_le_mul_of_nonneg_left ?_ hg, ?_⟩
  · have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hib1 h1) he0
    have h3 := mul_le_mul_of_nonneg_left heD h1
    linarith
  · have h2 : max (ib - lam p) 0 ≤ 1 - lam p := max_le (by linarith) h1
    have h3 := mul_le_mul_of_nonneg_right h2 he0
    have h4 := mul_le_mul_of_nonneg_left heD h1
    linarith
  · have h2 : lam p * uo p ≤ max (u p) (uo p) :=
      (mul_le_of_le_one_left huo hl1).trans (le_max_right _ _)
    have h3 : AssumedAdversary.ownHazard fv lam u uo p ≤ max (u p) (uo p) := by
      unfold AssumedAdversary.ownHazard
      have h4 := mul_le_mul_of_nonneg_right hfv1 (le_max_right (lam p * uo p - u p) 0)
      have h5 : max (lam p * uo p - u p) 0 ≤ max (u p) (uo p) - u p :=
        max_le (by linarith) (by linarith [le_max_left (u p) (uo p)])
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 he0
    have h5 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 heD)
    linarith

/-- (helper) Refusing all: both adversaries' totals are `γ Top_m(λ D) + ∑ λ_p u°_p D_p`, at most `H_none`, and equal to
it where every `λ_p = 1`. -/
theorem refuse_all (m : ℕ) (g ib fv : ℝ) (lam u uo D : ι → ℝ) (hg : 0 ≤ g) (hD : 0 ≤ D) (huo : 0 ≤ uo)
    (hl1 : ∀ p, lam p ≤ 1) :
    AssumedAdversary.assumedHazard m g ib fv lam u uo D 0 = SharesApart.hostileHazard m g ib fv lam u uo D 0 ∧
      AssumedAdversary.assumedHazard m g ib fv lam u uo D 0 ≤ noRegime m g uo D ∧
      ((∀ p, lam p = 1) → AssumedAdversary.assumedHazard m g ib fv lam u uo D 0 = noRegime m g uo D) := by
  have h1 : AssumedAdversary.assumedHazard m g ib fv lam u uo D 0 =
      Install.topSum m (fun p => g * (lam p * D p)) + ∑ p, lam p * uo p * D p := by
    simp only [AssumedAdversary.assumedHazard, Pi.zero_apply, mul_zero, add_zero, sub_zero, zero_add]
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [h1]
    simp only [SharesApart.hostileHazard, Pi.zero_apply, mul_zero, add_zero, sub_zero, zero_add]
  · rw [h1]
    refine add_le_add ?_ (sum_le_sum fun p _ => ?_)
    · exact Install.blind_topSum_mono m _ _ fun p => mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hD p) (hl1 p)) hg
    · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (huo p) (hl1 p)) (hD p)
  · rw [h1, noRegime]
    simp only [h, one_mul]

omit [DecidableEq ι] in
/-- (helper) The hostile party's least total is attained by a plan. -/
theorem least_hostile_attained (m : ℕ) (g ib fv : ℝ) (lam u uo D : ι → ℝ) (hD : ∀ p, 0 ≤ D p) :
    ∃ e ∈ Set.Icc 0 D,
      SharesApart.leastHostile m g ib fv lam u uo D = SharesApart.hostileHazard m g ib fv lam u uo D e ∧
      ∀ e' ∈ Set.Icc 0 D,
        SharesApart.hostileHazard m g ib fv lam u uo D e ≤ SharesApart.hostileHazard m g ib fv lam u uo D e' := by
  have hc : Continuous fun e => SharesApart.hostileHazard m g ib fv lam u uo D e := by
    unfold SharesApart.hostileHazard
    refine ((AssumedAdversary.topSum_continuous m).comp (continuous_pi fun p => ?_)).add
      (continuous_finsetSum _ fun p _ => ?_)
    · exact continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_apply p)))
    · exact (continuous_const.mul (continuous_apply p)).add
        (continuous_const.mul (continuous_const.sub (continuous_apply p)))
  obtain ⟨e, he, hmin⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := D)).exists_isMinOn
    ⟨0, le_rfl, hD⟩ hc.continuousOn
  have h1 : ∀ e' ∈ Set.Icc 0 D,
      SharesApart.hostileHazard m g ib fv lam u uo D e ≤ SharesApart.hostileHazard m g ib fv lam u uo D e' :=
    fun e' he' => hmin he'
  refine ⟨e, he, ?_, h1⟩
  exact IsLeast.csInf_eq ⟨⟨e, he, rfl⟩, by rintro _ ⟨e', he', rfl⟩; exact h1 e' he'⟩

/-- **The world without the regime is a ceiling (Section S9.13).** Refusing all is one of the plans, so for either
adversary of Section 10 the least total is at most `H_none`, and every least plan of the assumed adversary's total is
within it. Where all refused work runs outside (`λ = 1`) and nothing is riskier there (`u° ≤ u`), every plan's total is
at least `H_none` for either adversary, so both least totals equal it. -/
theorem no_regime_ceiling (m : ℕ) (g ib fv : ℝ) (lam u uo D : ι → ℝ) (hg : 0 ≤ g) (hfv : 0 ≤ fv) (hD : 0 ≤ D)
    (huo : 0 ≤ uo) (hl1 : ∀ p, lam p ≤ 1) :
    AssumedAdversary.leastAssumed m g ib fv lam u uo D ≤ noRegime m g uo D ∧
      SharesApart.leastHostile m g ib fv lam u uo D ≤ noRegime m g uo D ∧
      (∀ e, SharesApart.LeastPlan m g ib fv lam u uo D e →
        AssumedAdversary.assumedHazard m g ib fv lam u uo D e ≤ noRegime m g uo D) ∧
      ((∀ p, lam p = 1) → uo ≤ u →
        AssumedAdversary.leastAssumed m g ib fv lam u uo D = noRegime m g uo D ∧
          SharesApart.leastHostile m g ib fv lam u uo D = noRegime m g uo D) := by
  obtain ⟨h1, h2, h3⟩ := refuse_all m g ib fv lam u uo D hg hD huo hl1
  have h0 : (0 : ι → ℝ) ∈ Set.Icc 0 D := ⟨le_rfl, hD⟩
  obtain ⟨e, he, h4, h5⟩ := AssumedAdversary.least_attained m g ib fv lam u uo D hD
  obtain ⟨e', he', h6, h7⟩ := least_hostile_attained m g ib fv lam u uo D hD
  have h8 : AssumedAdversary.leastAssumed m g ib fv lam u uo D ≤ noRegime m g uo D := by
    rw [h4]; exact (h5 0 h0).trans h2
  have h9 : SharesApart.leastHostile m g ib fv lam u uo D ≤ noRegime m g uo D := by
    rw [h6]; exact (h7 0 h0).trans (by rw [← h1]; exact h2)
  refine ⟨h8, h9, fun e h => (h.2 0 h0).trans h2, fun hl hu => ?_⟩
  have key : ∀ e ∈ Set.Icc 0 D, noRegime m g uo D ≤ AssumedAdversary.assumedHazard m g ib fv lam u uo D e ∧
      noRegime m g uo D ≤ SharesApart.hostileHazard m g ib fv lam u uo D e := by
    intro e he
    have h8 : ∑ p, uo p * D p ≤ ∑ p, (AssumedAdversary.ownHazard fv lam u uo p * e p + lam p * uo p * (D p - e p)) := by
      refine sum_le_sum fun p _ => ?_
      have h9 : uo p ≤ AssumedAdversary.ownHazard fv lam u uo p := by
        unfold AssumedAdversary.ownHazard
        have := mul_nonneg hfv (le_max_right (lam p * uo p - u p) 0)
        linarith [hu p]
      have h10 := mul_le_mul_of_nonneg_right h9 (he.1 p)
      rw [hl p]; linarith
    refine ⟨add_le_add ?_ h8, add_le_add ?_ h8⟩
    · exact Install.blind_topSum_mono m _ _ fun p => mul_le_mul_of_nonneg_left (by rw [hl p]; linarith) hg
    · refine Install.blind_topSum_mono m _ _ fun p => mul_le_mul_of_nonneg_left ?_ hg
      have := mul_nonneg (le_max_right (ib - lam p) 0) (he.1 p)
      rw [hl p] at this ⊢; linarith
  exact ⟨le_antisymm h8 (by rw [h4]; exact (key e he).1), le_antisymm h9 (by rw [h6]; exact (key e' he').2)⟩

/-- **How likely a capture the regime can bear (Section S9.13).** If the regime stands captured in a round with chance
`p`, and the hazard is then `h_c > H`, its total `(1 − p) H + p h_c` is at most `H_none` exactly when
`p ≤ (H_none − H)/(h_c − H)`. Where `H = H_none`, only `p ≤ 0` will do: any chance of capture makes the regime's worst
case the worse one. By `no_regime_ceiling` that is so where all refused work runs outside and nothing is riskier there;
`nothing_riskier_is_not_enough` in the controls shows that the second alone does not do. -/
theorem capture_threshold (H Hnone hc p : ℝ) (hH : H < hc) :
    ((1 - p) * H + p * hc ≤ Hnone ↔ p ≤ (Hnone - H) / (hc - H)) ∧
      (H = Hnone → 0 < p → Hnone < (1 - p) * H + p * hc) := by
  have h1 : 0 < hc - H := by linarith
  refine ⟨?_, fun h hp => ?_⟩
  · rw [le_div_iff₀ h1]
    constructor <;> intro h <;> linarith
  · have h2 := mul_pos hp h1
    rw [← h]; linarith

omit [DecidableEq ι] in
/-- (helper) **The assumed adversary's least total where all refused work runs outside and nothing is safer there**
(`λ = 1`, `u ≤ u°`): serving all is least, at `γ Top_m(D) + ∑ (u_p + f̄_v (u°_p − u_p)) D_p`. -/
theorem least_all_outside (m : ℕ) (g ib fv : ℝ) (u uo D : ι → ℝ) (hfv1 : fv ≤ 1) (hD : 0 ≤ D) (hu : u ≤ uo) :
    AssumedAdversary.leastAssumed m g ib fv (fun _ => 1) u uo D =
      Install.topSum m (fun p => g * D p) + ∑ p, (u p + fv * (uo p - u p)) * D p := by
  have key : ∀ e, AssumedAdversary.assumedHazard m g ib fv (fun _ => 1) u uo D e =
      Install.topSum m (fun p => g * D p) + ∑ p, ((u p + fv * (uo p - u p)) * e p + uo p * (D p - e p)) := by
    intro e
    unfold AssumedAdversary.assumedHazard AssumedAdversary.ownHazard
    congr 1
    · congr 1; funext p; ring
    · refine sum_congr rfl fun p _ => ?_
      rw [one_mul, max_eq_left (sub_nonneg.2 (hu p))]
  obtain ⟨e, he, h1, h2⟩ := AssumedAdversary.least_attained m g ib fv (fun _ => 1) u uo D hD
  have h3 := h2 D ⟨hD, le_rfl⟩
  rw [key, key] at h3
  rw [h1, key]
  refine le_antisymm (by simpa only [sub_self, mul_zero, add_zero] using h3) ?_
  refine add_le_add le_rfl (sum_le_sum fun p _ => ?_)
  have h4 := mul_nonneg (sub_nonneg.2 hfv1) (sub_nonneg.2 (hu p))
  have h5 := mul_nonneg h4 (sub_nonneg.2 (he.2 p))
  linarith

/-- **The capture that the worked round can bear (Section S9.13).** `100` parties of demand one, `m = 6`, `γ = 1/1000`,
any honest records of total `109/10⁶`, all refused work outside, `h_c = 1`, and the adversary assumed. If every model
outside may be misaligned (`u° = u + γ`), the chance of capture at which the totals are equal is `0.0988` where the
checks refuse at most `f̄_v = 0.0199` of the honest work, and `0.0883` where they refuse at most `0.13398364`, each to
four places. If none is riskier outside (`u° = u`), it is `0`, at either `f̄_v`. -/
theorem worked_capture (ib : ℝ) (u : Fin 100 → ℝ) (hu : ∑ p, u p = 109 / 10 ^ 6) :
    let H := fun fv uo => AssumedAdversary.leastAssumed 6 (1 / 1000) ib fv (fun _ => 1) u uo 1
    let bears := fun fv uo => (noRegime 6 (1 / 1000) uo 1 - H fv uo) / (1 - H fv uo)
    |bears 0.0199 (fun p => u p + 1 / 1000) - 0.0988| ≤ 0.00005 ∧
      |bears 0.13398364 (fun p => u p + 1 / 1000) - 0.0883| ≤ 0.00005 ∧
      bears 0.0199 u = 0 ∧ bears 0.13398364 u = 0 := by
  intro H bears
  have h1 : Install.topSum 6 (fun p => 1 / 1000 * (1 : Fin 100 → ℝ) p) = 6 / 1000 := by
    have h2 := Veil.topSum_const (ι := Fin 100) 6 (1 / 1000) (by simp)
    simp only [Pi.one_apply, mul_one]
    calc _ = _ := h2
      _ = _ := by norm_num
  have h2 : ∀ fv ≤ (1 : ℝ), H fv (fun p => u p + 1 / 1000) = 6 / 1000 + (109 / 10 ^ 6 + fv / 10) := by
    intro fv hfv
    have h3 := least_all_outside 6 (1 / 1000) ib fv u (fun p => u p + 1 / 1000) 1 hfv zero_le_one
      fun p => by simp
    simp only [H]
    rw [h3, h1]
    simp only [Pi.one_apply, mul_one, add_sub_cancel_left]
    rw [sum_add_distrib, hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  have h3 : ∀ fv ≤ (1 : ℝ), H fv u = 6 / 1000 + 109 / 10 ^ 6 := by
    intro fv hfv
    have h3 := least_all_outside 6 (1 / 1000) ib fv u u 1 hfv zero_le_one le_rfl
    simp only [H]
    rw [h3, h1]
    simp only [Pi.one_apply, mul_one, sub_self, mul_zero, add_zero, hu]
  have h4 : noRegime 6 (1 / 1000) (fun p => u p + 1 / 1000) 1 = 6 / 1000 + (109 / 10 ^ 6 + 1 / 10) := by
    rw [noRegime, h1]
    simp only [Pi.one_apply, mul_one]
    rw [sum_add_distrib, hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h5 : noRegime 6 (1 / 1000) u 1 = 6 / 1000 + 109 / 10 ^ 6 := by
    rw [noRegime, h1]
    simp only [Pi.one_apply, mul_one, hu]
  simp only [bears]
  rw [h2 _ (by norm_num), h2 _ (by norm_num), h3 _ (by norm_num), h3 _ (by norm_num), h4, h5]
  norm_num [abs_le]

end Ceiling

/-! ### 7. Section S9.4: the width of the catalog's boundaries -/

section Boundaries

open Veil.AdviceTree

variable {β τ R K X : Type*} {W : τ → Type*} {M : Type*} [∀ t, AddCommMonoid (W t)] [∀ t, PartialOrder (W t)]
  [AddCommMonoid M] [PartialOrder M] [DecidableEq β] [Fintype τ] [DecidableEq τ]

open Classical in
/-- (definition) The terms of a set, as a finite set. -/
noncomputable def terms (A : Set τ) : Finset τ := univ.filter fun t => t ∈ A

/-- (definition) **The bags of a tree of subsystems:** a block has the terms that it moves, a larger subsystem the union
of its parts' boundaries. -/
noncomputable def bagTree (S : Circumstance β τ R K X W M) : Nest β → Decomp τ
  | .leaf b => .node (terms {t | S.moves b t}) 0 fun i => i.elim0
  | .node n ch => .node (univ.biUnion fun i => terms (S.boundary (ch i).blocks)) n fun i => bagTree S (ch i)

/-- (definition) The blocks of the subsystems of a tree, the single blocks and the whole among them. -/
def subsystems : Nest β → Set (Finset β)
  | .leaf b => {{b}}
  | .node n ch => {(Nest.node n ch).blocks} ∪ ⋃ i, subsystems (ch i)

/-- (definition) Every subsystem that is not a single block has at most two parts. -/
def Binary : Nest β → Prop
  | .leaf _ => True
  | .node n ch => n ≤ 2 ∧ ∀ i, Binary (ch i)

/-- (definition) **The graph of the moved terms:** two of them are joined when a block moves both or a route reads
both. -/
def Joined (S : Circumstance β τ R K X W M) (t t' : τ) : Prop :=
  (∃ b, S.moves b t) ∧ (∃ b, S.moves b t') ∧
    ((∃ b, S.moves b t ∧ S.moves b t') ∨ ∃ r, t ∈ S.reads r ∧ t' ∈ S.reads r)

omit [DecidableEq β] [DecidableEq τ] in
/-- (helper) Membership in `terms`. -/
theorem mem_terms {A : Set τ} {t : τ} : t ∈ terms A ↔ t ∈ A := by
  simp [terms]

/-- (helper) Every term in the bags of a subsystem is moved by one of its blocks. -/
theorem down_moved (S : Circumstance β τ R K X W M) (T : Nest β) :
    ∀ t ∈ (bagTree S T).down, ∃ b ∈ T.blocks, S.moves b t := by
  induction T with
  | leaf b =>
    intro t ht
    simp only [bagTree, Decomp.down, univ_eq_empty, biUnion_empty, union_empty, mem_terms, Set.mem_ofPred_eq] at ht
    exact ⟨b, by simp [Nest.blocks], ht⟩
  | node n ch ih =>
    intro t ht
    simp only [bagTree, Decomp.down, mem_union, mem_biUnion, mem_univ, true_and, mem_terms] at ht
    rcases ht with ⟨i, h1⟩ | ⟨i, h1⟩
    · obtain ⟨⟨b, hb, h2⟩, -⟩ := h1
      exact ⟨b, by simp only [Nest.blocks, mem_biUnion, mem_univ, true_and]; exact ⟨i, hb⟩, h2⟩
    · obtain ⟨b, hb, h2⟩ := ih i t h1
      exact ⟨b, by simp only [Nest.blocks, mem_biUnion, mem_univ, true_and]; exact ⟨i, hb⟩, h2⟩

/-- (helper) A term on a subsystem's boundary is in the subsystem's bag. -/
theorem boundary_in_bag (S : Circumstance β τ R K X W M) (T : Nest β) {t : τ} (ht : t ∈ S.boundary T.blocks) :
    t ∈ (bagTree S T).bag := by
  cases T with
  | leaf b =>
    obtain ⟨⟨c, hc, h1⟩, -⟩ := ht
    simp only [Nest.blocks, mem_singleton] at hc
    subst hc
    simp only [bagTree, Decomp.bag, mem_terms]
    exact h1
  | node n ch =>
    obtain ⟨⟨b, hb, h1⟩, -⟩ := id ht
    simp only [Nest.blocks, mem_biUnion, mem_univ, true_and] at hb
    obtain ⟨i, hi⟩ := hb
    simp only [bagTree, Decomp.bag, mem_biUnion, mem_univ, true_and, mem_terms]
    exact ⟨i, S.boundary_parts (parts := fun i => (ch i).blocks) ht i ⟨b, hi, h1⟩⟩

/-- **The bags are a tree decomposition (Section S9.4).** For a tree of subsystems whose parts are disjoint: the bags
that hold a term hang together; the terms that one block of the tree moves lie in one bag; and so do the moved terms of
every route, and of every threshold, that is internal to the whole tree. -/
theorem boundaries_decompose (S : Circumstance β τ R K X W M) (T : Nest β) (hT : T.Valid) :
    (bagTree S T).Valid ∧ (∀ b ∈ T.blocks, (bagTree S T).Holds {t | S.moves b t}) ∧
      (∀ r, S.Internal T.blocks (S.reads r) → (bagTree S T).Holds {t | t ∈ S.reads r ∧ ∃ b, S.moves b t}) ∧
      ∀ k, S.Internal T.blocks (S.treads k) → (bagTree S T).Holds {t | t ∈ S.treads k ∧ ∃ b, S.moves b t} := by
  induction T with
  | leaf b =>
    have h1 : ∀ rd : Set τ, S.Internal (Nest.leaf b).blocks rd →
        {t | t ∈ rd ∧ ∃ b, S.moves b t} ⊆ ((terms {t | S.moves b t} : Finset τ) : Set τ) := by
      rintro rd ⟨-, h2⟩ t ⟨h3, c, h4⟩
      have h5 := h2 (Circumstance.mem_movers h3 h4)
      simp only [Nest.blocks, coe_singleton, Set.mem_singleton_iff] at h5
      subst h5
      exact mem_coe.2 (mem_terms.2 h4)
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun c hc => Or.inl ?_, fun r hr => Or.inl (h1 _ hr),
      fun k hk => Or.inl (h1 _ hk)⟩
    simp only [Nest.blocks, mem_singleton] at hc
    subst hc
    exact fun t ht => mem_coe.2 (mem_terms.2 ht)
  | node n ch ih =>
    obtain ⟨hv, hdis⟩ := hT
    have hB : (Nest.node n ch).blocks = univ.biUnion fun i => (ch i).blocks := rfl
    have hread : ∀ rd : Set τ, S.Internal (Nest.node n ch).blocks rd →
        (∀ i, S.Internal (ch i).blocks rd → (bagTree S (ch i)).Holds {t | t ∈ rd ∧ ∃ b, S.moves b t}) →
        (∀ i, ¬S.Internal (ch i).blocks rd → ∀ t ∈ rd, (∃ b ∈ (ch i).blocks, S.moves b t) →
          t ∈ S.boundary (ch i).blocks) →
        (bagTree S (.node n ch)).Holds {t | t ∈ rd ∧ ∃ b, S.moves b t} := by
      intro rd h1 h2 h3
      by_cases h4 : ∃ i, S.Internal (ch i).blocks rd
      · obtain ⟨i, h5⟩ := h4
        exact Or.inr ⟨i, h2 i h5⟩
      · push Not at h4
        refine Or.inl ?_
        rintro t ⟨h5, b, h6⟩
        have h7 := h1.2 (Circumstance.mem_movers h5 h6)
        rw [hB] at h7
        obtain ⟨i, -, h8⟩ := mem_biUnion.1 (mem_coe.1 h7)
        exact mem_coe.2 (mem_biUnion.2 ⟨i, mem_univ i, mem_terms.2 (h3 i (h4 i) t h5 ⟨b, h8, h6⟩)⟩)
    refine ⟨⟨fun i => (ih i (hv i)).1, fun i t ht hd => ?_, fun i j hij t h1 h2 => ?_⟩, fun b hb => ?_, fun r hr => ?_,
      fun k hk => ?_⟩
    · refine boundary_in_bag S (ch i) ?_
      obtain ⟨j, -, hj⟩ := mem_biUnion.1 ht
      rw [mem_terms] at hj
      by_cases hij : i = j
      · subst hij; exact hj
      · obtain ⟨b, hb, h1⟩ := down_moved S (ch i) t hd
        obtain ⟨⟨c, hc, h2⟩, -⟩ := hj
        exact ⟨⟨b, hb, h1⟩, Or.inl ⟨c, fun h3 => disjoint_left.1 (hdis hij) h3 hc, h2⟩⟩
    · obtain ⟨b, hb, h3⟩ := down_moved S (ch i) t h1
      obtain ⟨c, hc, h4⟩ := down_moved S (ch j) t h2
      exact mem_biUnion.2 ⟨i, mem_univ i, mem_terms.2
        ⟨⟨b, hb, h3⟩, Or.inl ⟨c, fun h5 => disjoint_left.1 (hdis hij) h5 hc, h4⟩⟩⟩
    · rw [hB] at hb
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 hb
      exact Or.inr ⟨i, (ih i (hv i)).2.1 b hi⟩
    · exact hread _ hr (fun i => (ih i (hv i)).2.2.1 r) fun i =>
        S.route_boundary (parts := fun i => (ch i).blocks) r i
    · exact hread _ hk (fun i => (ih i (hv i)).2.2.2 k) fun i =>
        S.threshold_boundary (parts := fun i => (ch i).blocks) k i

omit [Fintype τ] [DecidableEq τ] in
/-- (helper) If a tree of bags holds a set in one bag, it holds each smaller one. -/
theorem holds_mono {D : Decomp τ} {C C' : Set τ} (hC : C ⊆ C') (h : D.Holds C') : D.Holds C := by
  induction D with
  | node V n ch ih =>
    rcases h with h | ⟨i, h⟩
    · exact Or.inl (hC.trans h)
    · exact Or.inr ⟨i, ih i h⟩

/-- (helper) In a binary tree whose boundaries have at most `w/2` terms each, and whose blocks move at most `w`, every
bag has at most `w`. -/
theorem bags_small (S : Circumstance β τ R K X W M) (T : Nest β) (hbin : Binary T) (w : ℕ)
    (hmove : ∀ b, (terms {t | S.moves b t}).card ≤ w)
    (hbd : ∀ A ∈ subsystems T, 2 * (terms (S.boundary A)).card ≤ w) : (bagTree S T).Within w := by
  induction T with
  | leaf b => exact ⟨hmove b, fun i => i.elim0⟩
  | node n ch ih =>
    have h1 : ∀ i, (ch i).blocks ∈ subsystems (ch i) := by
      intro i
      cases h : ch i with
      | leaf b => exact Set.mem_singleton _
      | node n' ch' => exact Or.inl (Set.mem_singleton _)
    refine ⟨?_, fun i => ih i (hbin.2 i) fun A hA => hbd A (Or.inr (Set.mem_iUnion.2 ⟨i, hA⟩))⟩
    have h2 : ∀ i, (terms (S.boundary (ch i).blocks)).card ≤ w / 2 := fun i => by
      have := hbd _ (Or.inr (Set.mem_iUnion.2 ⟨i, h1 i⟩)); omega
    have h3 : (univ.biUnion fun i => terms (S.boundary (ch i).blocks)).card ≤ n * (w / 2) := by
      refine (card_biUnion_le).trans ((sum_le_sum fun i _ => h2 i).trans ?_)
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h4 : n * (w / 2) ≤ 2 * (w / 2) := Nat.mul_le_mul_right _ hbin.1
    omega

/-- **Some boundary is wide (Section S9.4).** Take a tree of disjoint subsystems over all the blocks, each of at most
two parts. Let the graph that joins two moved terms when a block moves both or a route reads both have treewidth at
least `w` (every tree decomposition of it has a bag of more than `w` terms), and let no block move more than `w` terms.
Then some subsystem of the tree has a boundary of more than `w/2` terms. For the catalog no block moves more than eight,
and the treewidth is at least `28` on the routes that can move the advice and `39` on all, so some boundary has at least
`15` terms, and `20` with every route. Those two treewidths are premises here; `examples/advice_checks.py` computes
them. -/
theorem wide_boundary (S : Circumstance β τ R K X W M) (T : Nest β) (hT : T.Valid) (hbin : Binary T)
    (hall : ∀ b, b ∈ T.blocks) (w : ℕ) (hmove : ∀ b, (terms {t | S.moves b t}).card ≤ w)
    (htw : ∀ D : Decomp τ, D.Valid → (∀ t t', Joined S t t' → D.Holds {t, t'}) → ¬D.Within w) :
    ∃ A ∈ subsystems T, w < 2 * (terms (S.boundary A)).card := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3, -⟩ := boundaries_decompose S T hT
  refine htw _ h1 (fun t t' ht => ?_) (bags_small S T hbin w hmove h)
  obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩, h4 | ⟨r, hr, hr'⟩⟩ := ht
  · obtain ⟨b, hb, hb'⟩ := h4
    refine holds_mono ?_ (h2 b (hall b))
    rintro x (rfl | rfl)
    · exact hb
    · exact hb'
  · refine holds_mono ?_ (h3 r ⟨⟨c, t, hr, hc⟩, fun b _ => mem_coe.2 (hall b)⟩)
    rintro x (rfl | rfl)
    · exact ⟨hr, c, hc⟩
    · exact ⟨hr', c', hc'⟩

/-- **The two numbers of the text (Section S9.4):** `15` for a treewidth of at least `28`, `20` for one of at least
`39`, where no block moves more than eight terms. -/
theorem worked_wide_boundary (S : Circumstance β τ R K X W M) (T : Nest β) (hT : T.Valid) (hbin : Binary T)
    (hall : ∀ b, b ∈ T.blocks) (hmove : ∀ b, (terms {t | S.moves b t}).card ≤ 8) :
    ((∀ D : Decomp τ, D.Valid → (∀ t t', Joined S t t' → D.Holds {t, t'}) → ¬D.Within 28) →
        ∃ A ∈ subsystems T, 15 ≤ (terms (S.boundary A)).card) ∧
      ((∀ D : Decomp τ, D.Valid → (∀ t t', Joined S t t' → D.Holds {t, t'}) → ¬D.Within 39) →
        ∃ A ∈ subsystems T, 20 ≤ (terms (S.boundary A)).card) := by
  constructor
  · intro h
    obtain ⟨A, hA, h1⟩ := wide_boundary S T hT hbin hall 28 (fun b => (hmove b).trans (by norm_num)) h
    exact ⟨A, hA, by omega⟩
  · intro h
    obtain ⟨A, hA, h1⟩ := wide_boundary S T hT hbin hall 39 (fun b => (hmove b).trans (by norm_num)) h
    exact ⟨A, hA, by omega⟩

end Boundaries

/-! ### 8. Three short ones: a reporting channel, the common part of a panel, and blind rounds -/

section Short

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) Checks surface the evidence on `C`, with chance `m`, and the channel surfaces it on `R`, which has chance
`r (1 − m)` together with the checks' missing it. The evidence surfaces with chance `1 − (1 − m)(1 − r)`. -/
theorem rate_of_joint [IsProbabilityMeasure μ] (C R : Set Ω) (hC : MeasurableSet C) (m r : ℝ) (hm : μ.real C = m)
    (hr : μ.real (Cᶜ ∩ R) = r * (1 - m)) : μ.real (C ∪ R) = 1 - (1 - m) * (1 - r) := by
  have h1 : C ∪ R = C ∪ Cᶜ ∩ R := by ext ω; by_cases h : ω ∈ C <;> simp [h]
  have h2 := measureReal_inter_add_sdiff (μ := μ) (s := C ∪ Cᶜ ∩ R) hC
  have h3 : (C ∪ Cᶜ ∩ R) ∩ C = C := Set.inter_eq_right.2 Set.subset_union_left
  have h4 : (C ∪ Cᶜ ∩ R) \ C = Cᶜ ∩ R := by ext ω; by_cases h : ω ∈ C <;> simp [h]
  rw [h3, h4, hm, hr] at h2
  rw [h1, ← h2]; ring

/-- **A reporting channel's rate, with no independence (Proposition 13.2).** The regime's own checks surface a party's
hidden evidence in a round on the event `C`, with chance `m`; the channel surfaces it on the event `R`, with chance `r`
given that the checks have not found it. The evidence surfaces in the round with chance `1 − (1 − m)(1 − r)`. -/
theorem rate_given_missed [IsProbabilityMeasure μ] (C R : Set Ω) (hC : MeasurableSet C) (m r : ℝ) (hm : μ.real C = m)
    (hr : (μ[|Cᶜ]).real R = r) : μ.real (C ∪ R) = 1 - (1 - m) * (1 - r) := by
  refine rate_of_joint C R hC m r hm ?_
  have h1 : μ[|Cᶜ] R * μ Cᶜ = μ (Cᶜ ∩ R) := cond_mul_eq_inter hC.compl R μ
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul] at h2
  change (μ[|Cᶜ]).real R * μ.real Cᶜ = μ.real (Cᶜ ∩ R) at h2
  rw [← h2, hr, probReal_compl_eq_one_sub hC, hm]

/-- (helper) For `0 ≤ ρ < σ < 1` and `1 ≤ j < k`, `(1 − ρ^k)(1 − σ^j) < (1 − ρ^j)(1 − σ^k)`: the ratio of what `k` and
`j` draws leave rises with the common pass chance. -/
theorem ratio_rises (ρ σ : ℝ) (h0 : 0 ≤ ρ) (h : ρ < σ) (h1 : σ < 1) (j k : ℕ) (hj : 1 ≤ j) (hjk : j < k) :
    (1 - ρ ^ k) * (1 - σ ^ j) < (1 - ρ ^ j) * (1 - σ ^ k) := by
  have hσ : 0 < σ := h0.trans_lt h
  have h2 : ∀ a ∈ Ico j k, ρ ^ a * ∑ b ∈ range j, σ ^ b < σ ^ a * ∑ b ∈ range j, ρ ^ b := by
    intro a ha
    have ha := (mem_Ico.1 ha).1
    rw [mul_sum, mul_sum]
    refine sum_lt_sum (fun b hb => ?_) ⟨0, mem_range.2 hj, ?_⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt ((mem_range.1 hb).trans_le ha)
      have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h.le (d + 1))
        (mul_nonneg (pow_nonneg h0 b) (pow_nonneg hσ.le b))
      calc _ = ρ ^ b * σ ^ b * ρ ^ (d + 1) := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    · simpa using pow_lt_pow_left₀ h h0 (by omega)
  have h3 := sum_lt_sum_of_nonempty (nonempty_Ico.2 hjk) h2
  rw [← sum_mul, ← sum_mul] at h3
  have h4 : ∀ x : ℝ, ∑ b ∈ range k, x ^ b = ∑ b ∈ range j, x ^ b + ∑ a ∈ Ico j k, x ^ a := fun x =>
    (sum_range_add_sum_Ico _ hjk.le).symm
  have h5 : ∀ (x : ℝ) (n : ℕ), 1 - x ^ n = (∑ b ∈ range n, x ^ b) * (1 - x) := fun x n => (geom_sum_mul_neg x n).symm
  rw [h5, h5, h5, h5, h4 ρ, h4 σ]
  have h6 := mul_lt_mul_of_pos_right h3 (mul_pos (sub_pos.2 (h.trans h1)) (sub_pos.2 h1))
  linarith

/-- **The common part of a panel is fixed by two sizes (Section 7).** If `k` seats all pass with chance
`s + (1 − s) ρ^k`, with `s < 1` and `0 ≤ ρ < 1`, then the chances at two sizes `1 ≤ j < k` fix both `s` and `ρ`. -/
theorem common_part_unique (s s' ρ ρ' : ℝ) (hs : s < 1) (hs' : s' < 1) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (h0' : 0 ≤ ρ')
    (h1' : ρ' < 1) (j k : ℕ) (hj : 1 ≤ j) (hjk : j < k) (hej : s + (1 - s) * ρ ^ j = s' + (1 - s') * ρ' ^ j)
    (hek : s + (1 - s) * ρ ^ k = s' + (1 - s') * ρ' ^ k) : s = s' ∧ ρ = ρ' := by
  have ej : (1 - s) * (1 - ρ ^ j) = (1 - s') * (1 - ρ' ^ j) := by linarith
  have ek : (1 - s) * (1 - ρ ^ k) = (1 - s') * (1 - ρ' ^ k) := by linarith
  have h2 : (1 - s) * (1 - s') * ((1 - ρ ^ k) * (1 - ρ' ^ j)) = (1 - s) * (1 - s') * ((1 - ρ ^ j) * (1 - ρ' ^ k)) := by
    calc _ = (1 - s) * (1 - ρ ^ k) * ((1 - s') * (1 - ρ' ^ j)) := by ring
      _ = (1 - s') * (1 - ρ' ^ k) * ((1 - s) * (1 - ρ ^ j)) := by rw [ek, ej]
      _ = _ := by ring
  have h3 := mul_left_cancel₀ (mul_pos (sub_pos.2 hs) (sub_pos.2 hs')).ne' h2
  have h4 : ρ = ρ' := by
    rcases lt_trichotomy ρ ρ' with h | h | h
    · exact absurd h3 (ratio_rises ρ ρ' h0 h h1' j k hj hjk).ne
    · exact h
    · have h5 := ratio_rises ρ' ρ h0' h h1 j k hj hjk
      exact absurd (by linarith) h5.ne
  subst h4
  have h5 : 0 < 1 - ρ ^ j := sub_pos.2 (pow_lt_one₀ h0 h1 (by omega))
  have h6 := mul_right_cancel₀ h5.ne' ej
  exact ⟨by linarith, rfl⟩

/-- **Two plants bound the blind rounds (Section 7).** If a blind round, the event `B`, almost surely passes every
plant, the chance of a blind round is at most the chance that two plants of one class both pass in the round, however
the two depend on each other. -/
theorem blind_le_two_plants [IsFiniteMeasure μ] {ι : Type*} (B : Set Ω) (pass : ι → Set Ω)
    (h : ∀ i, ∀ᵐ ω ∂μ, ω ∈ B → ω ∈ pass i) (i j : ι) : μ.real B ≤ μ.real (pass i ∩ pass j) := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h i, h j] with ω h1 h2 h3
  exact ⟨h1 h3, h2 h3⟩

end Short

end Veil.TextRemarksII
