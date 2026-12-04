/-
veil: the round's program with finite demand (Appendix C). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Tiers_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
The model is `Veil.Round`'s: parties form a finite type `ι` with `n = Fintype.card ι` members, `e p` is party `p`'s
exposure in one round, `D p` its demand, and the certified hazard `hazard m c u e = c·Top_m(e) + Σ_p u p·e p` must be
within the allotment `a`. The objective is the role lottery of Appendix C, `ϖ·F(e) + α·Σ_p e p` with `α = (1 − ϖ)/n`,
where the floor `F(e)` is the largest `φ` with `min (D p) φ ≤ e p` for every party. Proposition C.1 says that an optimal
allocation serves the parties in three tiers set by thresholds on their records. The common level of the middle tier is
stated as `ℓ = max φ v`, with `v` the `m`-th largest exposure, which is what the proof's subgradient argument uses: `ℓ`
is not always the `m`-th largest exposure (the control `mth_below_floor`). The proof in the paper uses
linear-programming duality, which mathlib does not provide. The module also states the marginal costs that the text
after the proof gives: a unit above the common level costs `c + u p`, a unit up to it costs `u p`.
-/
import Veil.Round

open scoped BigOperators

namespace Veil.Tiers

open Veil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The `m`-th largest exposure.** `v` is the `m`-th largest value of `e`: fewer than `m` parties hold more than
`v`, and at least `m` hold at least `v`. (Exactly one `v` has this property when `0 < m ≤ n`, and none otherwise.) -/
def IsMth (m : ℕ) (e : ι → ℝ) (v : ℝ) : Prop :=
  (Finset.univ.filter (fun p => v < e p)).card < m ∧ m ≤ (Finset.univ.filter (fun p => v ≤ e p)).card

/-- (helper) A sum of a function on a set, written over all parties. -/
theorem sum_ite (G : Finset ι) (f : ι → ℝ) : ∑ q, (if q ∈ G then f q else 0) = ∑ q ∈ G, f q := by
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext q; simp) (fun _ _ => rfl)

/-- (helper) An `m`-th largest value exists only for `m ≤ n`. -/
theorem mth_le_card (m : ℕ) (e : ι → ℝ) (v : ℝ) (hv : IsMth m e v) : m ≤ Fintype.card ι :=
  hv.2.trans (Finset.card_le_univ _)

/-- (helper) Around the `m`-th largest value `v` there is a set of `m` parties, all at least `v`, holding everyone
above `v` and any chosen party at least `v`. -/
theorem mth_set (m : ℕ) (e : ι → ℝ) (v : ℝ) (p : ι) (hv : IsMth m e v) (hp : v ≤ e p) :
    ∃ A : Finset ι, A.card = m ∧ p ∈ A ∧ (∀ q ∈ A, v ≤ e q) ∧ ∀ q, v < e q → q ∈ A := by
  have hst : insert p (Finset.univ.filter (fun q => v < e q)) ⊆ Finset.univ.filter (fun q => v ≤ e q) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with h | h
    · rw [h]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.le⟩
  have hs : (insert p (Finset.univ.filter (fun q => v < e q))).card ≤ m :=
    (Finset.card_insert_le _ _).trans hv.1
  obtain ⟨A, hsA, hAt, hA⟩ := Finset.exists_subsuperset_card_eq hst hs hv.2
  exact ⟨A, hA, hsA (Finset.mem_insert_self _ _), fun q hq => (Finset.mem_filter.mp (hAt hq)).2,
    fun q hq => hsA (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩))⟩

/-- (helper) Such a set holds `m·v + Σ_p max (e p − v) 0`. -/
theorem set_sum (m : ℕ) (e : ι → ℝ) (v : ℝ) (A : Finset ι) (hA : A.card = m) (h1 : ∀ q ∈ A, v ≤ e q)
    (h2 : ∀ q, v < e q → q ∈ A) : ∑ q ∈ A, e q = m * v + ∑ q, max (e q - v) 0 := by
  have e1 : ∑ q ∈ A, max (e q - v) 0 = ∑ q, max (e q - v) 0 :=
    Finset.sum_subset (Finset.subset_univ A) fun q _ hq => by
      have : e q ≤ v := not_lt.mp fun h => hq (h2 q h)
      exact max_eq_right (by linarith)
  have e2 : ∑ q ∈ A, e q = ∑ q ∈ A, (v + max (e q - v) 0) :=
    Finset.sum_congr rfl fun q hq => by
      rw [max_eq_left (by linarith [h1 q hq])]
      ring
  rw [e2, Finset.sum_add_distrib, Finset.sum_const, hA, nsmul_eq_mul, e1]

/-- (helper) `Top_m` through the `m`-th largest value `v`: `m·v + Σ_p max (e p − v) 0`. -/
theorem topSum_mth (m : ℕ) (e : ι → ℝ) (v : ℝ) (hv : IsMth m e v) :
    topSum m e = m * v + ∑ q, max (e q - v) 0 := by
  refine le_antisymm (topSum_le_lp m e v (mth_le_card m e v hv)) ?_
  have hpos : 0 < (Finset.univ.filter (fun q => v ≤ e q)).card := lt_of_lt_of_le (Nat.zero_lt_of_lt hv.1) hv.2
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  obtain ⟨A, hA, -, h1, h2⟩ := mth_set m e v p hv (Finset.mem_filter.mp hp).2
  rw [← set_sum m e v A hA h1 h2]
  exact le_topSum m e A hA

/-- (helper) A sum after one party's value is replaced. -/
theorem sum_update (g : ι → ℝ → ℝ) (e : ι → ℝ) (p : ι) (b : ℝ) :
    ∑ q, g q (Function.update e p b q) = ∑ q, g q (e q) + (g p b - g p (e p)) := by
  have h : ∀ q, g q (Function.update e p b q) = g q (e q) + (if q = p then g p b - g p (e p) else 0) := by
    intro q
    by_cases hq : q = p
    · subst hq
      simp
    · simp [hq]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- (helper) An `m`-th largest value exists for `0 < m ≤ n`. -/
theorem exists_mth (m : ℕ) (e : ι → ℝ) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) : ∃ v, IsMth m e v := by
  obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m e hm
  have htop := topSum_set_top m e A hA hAe
  have hne : A.Nonempty := Finset.card_pos.mp (by rw [hA]; exact hm0)
  obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image A e hne
  refine ⟨e p0, show _ ∧ _ from ⟨?_, ?_⟩⟩
  · have hsub : Finset.univ.filter (fun p => e p0 < e p) ⊆ A.erase p0 := by
      intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      refine Finset.mem_erase.mpr ⟨fun h => by rw [h] at hq'; exact lt_irrefl _ hq', ?_⟩
      by_contra hqA
      linarith [htop p0 hp0 q hqA]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp0, hA] at h1
    omega
  · have hsub : A ⊆ Finset.univ.filter (fun p => e p0 ≤ e p) :=
      fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin q hq⟩
    have h1 := Finset.card_le_card hsub
    rw [hA] at h1
    exact h1

/-- (helper) The hazard of any allocation `e'` against that of `e`, party by party, through the `m`-th largest value
of `e`. -/
theorem hazard_le (m : ℕ) (c : ℝ) (u e e' : ι → ℝ) (v : ℝ) (hc : 0 ≤ c) (hv : IsMth m e v) :
    hazard m c u e' ≤
      hazard m c u e + ∑ q, (c * (max (e' q - v) 0 - max (e q - v) 0) + u q * (e' q - e q)) := by
  have h1 := topSum_le_lp m e' v (mth_le_card m e v hv)
  have h2 := topSum_mth m e v hv
  have h3 := mul_le_mul_of_nonneg_left h1 hc
  have e1 : ∑ q, (c * (max (e' q - v) 0 - max (e q - v) 0) + u q * (e' q - e q)) =
      c * (∑ q, max (e' q - v) 0) - c * (∑ q, max (e q - v) 0) + (∑ q, u q * e' q - ∑ q, u q * e q) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  unfold hazard
  rw [e1, h2]
  linarith

/-- (helper) Raising a party by `y ≥ 0` costs at most `(u + c)·y`. -/
theorem cost_raise (c u a v y : ℝ) (hc : 0 ≤ c) (hy : 0 ≤ y) :
    c * (max (a + y - v) 0 - max (a - v) 0) + u * y ≤ (u + c) * y := by
  have h : max (a + y - v) 0 ≤ max (a - v) 0 + y :=
    max_le (by linarith [le_max_left (a - v) 0]) (by linarith [le_max_right (a - v) 0])
  nlinarith [mul_le_mul_of_nonneg_left h hc]

/-- (helper) Raising a party that stays at or below `v` costs `u·y`. -/
theorem cost_raise_below (c u a v y : ℝ) (hy : 0 ≤ y) (hav : a + y ≤ v) :
    c * (max (a + y - v) 0 - max (a - v) 0) + u * y ≤ u * y := by
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  simp

/-- (helper) Lowering a party by `x ≥ 0` frees at least `u·x`. -/
theorem cost_lower (c u a v x : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    c * (max (a - x - v) 0 - max (a - v) 0) - u * x ≤ -(u * x) := by
  have h : max (a - x - v) 0 ≤ max (a - v) 0 := max_le_max (by linarith) le_rfl
  nlinarith [mul_le_mul_of_nonneg_left h hc]

/-- (helper) Lowering a party that stays at or above `v` frees `(u + c)·x`. -/
theorem cost_lower_above (c u a v x : ℝ) (hav : v ≤ a - x) (hx : 0 ≤ x) :
    c * (max (a - x - v) 0 - max (a - v) 0) - u * x ≤ -((u + c) * x) := by
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  exact le_of_eq (by ring)

/-- (helper) A positive number below three positive numbers. -/
theorem eps3 (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) : ∃ ε, 0 < ε ∧ ε ≤ a ∧ ε ≤ b ∧ ε ≤ d :=
  ⟨min (min a b) d, lt_min (lt_min ha hb) hd, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩

/-- (helper) A positive number below finitely many positive numbers. -/
theorem gap (g : ι → ℝ) (hg : ∀ q, 0 < g q) : ∃ ε, 0 < ε ∧ ∀ q, ε ≤ g q := by
  by_cases h : Nonempty ι
  · obtain ⟨q0, -, hq0⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
    exact ⟨g q0, hg q0, fun q => hq0 q (Finset.mem_univ q)⟩
  · exact ⟨1, one_pos, fun q => (h ⟨q⟩).elim⟩

/-- (helper) The level `φ` survives a move that keeps the lowered parties at their floor entitlement. -/
theorem lev0 (φ ε : ℝ) (D e : ι → ℝ) (Gp Gm : Finset ι) (hlv : ∀ q, min (D q) φ ≤ e q)
    (hGm : ∀ q ∈ Gm, min (D q) φ ≤ e q - ε) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ ε → 0 ≤ y → y ≤ ε → ∀ q,
      min (D q) (φ + 0 * y - 0 * x) ≤ e q + (if q ∈ Gp then y else 0) - (if q ∈ Gm then x else 0) := by
  intro x y hx0 hxε hy0 hyε q
  have e1 : φ + 0 * y - 0 * x = φ := by ring
  rw [e1]
  by_cases h1 : q ∈ Gp
  · by_cases h2 : q ∈ Gm
    · simp only [h1, h2, ↓reduceIte]
      linarith [hGm q h2]
    · simp only [h1, h2, ↓reduceIte]
      linarith [hlv q]
  · by_cases h2 : q ∈ Gm
    · simp only [h1, h2, ↓reduceIte]
      linarith [hGm q h2]
    · simp only [h1, h2, ↓reduceIte]
      linarith [hlv q]

/-- (helper) The level `φ − x` survives lowering by `x` parties that were at least `φ`. -/
theorem levm (φ ε : ℝ) (D e : ι → ℝ) (Gp Gm : Finset ι) (hlv : ∀ q, min (D q) φ ≤ e q)
    (hGm : ∀ q ∈ Gm, φ ≤ e q) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ ε → 0 ≤ y → y ≤ ε → ∀ q,
      min (D q) (φ + 0 * y - 1 * x) ≤ e q + (if q ∈ Gp then y else 0) - (if q ∈ Gm then x else 0) := by
  intro x y hx0 hxε hy0 hyε q
  have e1 : φ + 0 * y - 1 * x = φ - x := by ring
  rw [e1]
  have hmn : min (D q) (φ - x) ≤ min (D q) φ := min_le_min le_rfl (by linarith)
  have hmr : min (D q) (φ - x) ≤ φ - x := min_le_right _ _
  by_cases h1 : q ∈ Gp
  · by_cases h2 : q ∈ Gm
    · simp only [h1, h2, ↓reduceIte]
      linarith [hGm q h2]
    · simp only [h1, h2, ↓reduceIte]
      linarith [hlv q]
  · by_cases h2 : q ∈ Gm
    · simp only [h1, h2, ↓reduceIte]
      linarith [hGm q h2]
    · simp only [h1, h2, ↓reduceIte]
      linarith [hlv q]

/-- (helper) The level `φ + y` survives raising by `y` the parties at `φ`, when every other party has room. -/
theorem levp (φ ε : ℝ) (D e : ι → ℝ) (Gp Gm : Finset ι) (hGp : ∀ q ∈ Gp, φ ≤ e q)
    (hdj : ∀ q ∈ Gp, q ∉ Gm)
    (hoth : ∀ q, q ∉ Gp → min (D q) (φ + ε) ≤ e q - (if q ∈ Gm then ε else 0)) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ ε → 0 ≤ y → y ≤ ε → ∀ q,
      min (D q) (φ + 1 * y - 0 * x) ≤ e q + (if q ∈ Gp then y else 0) - (if q ∈ Gm then x else 0) := by
  intro x y hx0 hxε hy0 hyε q
  have e1 : φ + 1 * y - 0 * x = φ + y := by ring
  rw [e1]
  by_cases h1 : q ∈ Gp
  · have hmr : min (D q) (φ + y) ≤ φ + y := min_le_right _ _
    simp only [h1, hdj q h1, ↓reduceIte]
    linarith [hGp q h1]
  · have hmn : min (D q) (φ + y) ≤ min (D q) (φ + ε) := min_le_min le_rfl (by linarith)
    have h3 := hoth q h1
    by_cases h2 : q ∈ Gm
    · simp only [h1, h2, ↓reduceIte] at h3 ⊢
      linarith
    · simp only [h1, h2, ↓reduceIte] at h3 ⊢
      linarith

/-- (helper) The exchange at an optimum: raise the parties of `Gp` by `y` and lower those of `Gm` by `x`. If the
hazard this uses is within the hazard it frees, the objective gained is within the objective given up. -/
theorem move_core (m : ℕ) (c a ϖ α φ v : ℝ) (u D e : ι → ℝ) (hc : 0 ≤ c) (hv : IsMth m e v)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a)
    (hopt : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard m c u e' ≤ a →
      ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p)
    (Gp Gm : Finset ι) (hdisj : Disjoint Gp Gm) (kp km : ι → ℝ) (sp sm ε : ℝ)
    (hbox_p : ∀ q ∈ Gp, e q + ε ≤ D q) (hbox_m : ∀ q ∈ Gm, 0 ≤ e q - ε)
    (hcost_p : ∀ q ∈ Gp, ∀ y, 0 ≤ y → y ≤ ε →
      c * (max (e q + y - v) 0 - max (e q - v) 0) + u q * y ≤ kp q * y)
    (hcost_m : ∀ q ∈ Gm, ∀ x, 0 ≤ x → x ≤ ε →
      c * (max (e q - x - v) 0 - max (e q - v) 0) - u q * x ≤ -(km q * x))
    (hlev : ∀ x y : ℝ, 0 ≤ x → x ≤ ε → 0 ≤ y → y ≤ ε → ∀ q,
      min (D q) (φ + sp * y - sm * x) ≤ e q + (if q ∈ Gp then y else 0) - (if q ∈ Gm then x else 0))
    (x y : ℝ) (hx0 : 0 ≤ x) (hxε : x ≤ ε) (hy0 : 0 ≤ y) (hyε : y ≤ ε)
    (hneutral : (∑ q ∈ Gp, kp q) * y ≤ (∑ q ∈ Gm, km q) * x) :
    (ϖ * sp + α * Gp.card) * y ≤ (ϖ * sm + α * Gm.card) * x := by
  have hnot : ∀ q, q ∈ Gp → q ∉ Gm := fun q h1 h2 => Finset.disjoint_left.mp hdisj h1 h2
  have hb0 : ∀ q, 0 ≤ e q + (if q ∈ Gp then y else 0) - (if q ∈ Gm then x else 0) := by
    intro q
    by_cases h1 : q ∈ Gp
    · simp only [h1, hnot q h1, ↓reduceIte]
      linarith [he0 q]
    · by_cases h2 : q ∈ Gm
      · simp only [h1, h2, ↓reduceIte]
        linarith [hbox_m q h2]
      · simp only [h1, h2, ↓reduceIte]
        linarith [he0 q]
  have hbD : ∀ q, e q + (if q ∈ Gp then y else 0) - (if q ∈ Gm then x else 0) ≤ D q := by
    intro q
    by_cases h1 : q ∈ Gp
    · simp only [h1, hnot q h1, ↓reduceIte]
      linarith [hbox_p q h1]
    · by_cases h2 : q ∈ Gm
      · simp only [h1, h2, ↓reduceIte]
        linarith [heD q]
      · simp only [h1, h2, ↓reduceIte]
        linarith [heD q]
  have hpt : ∀ q, c * (max (e q + (if q ∈ Gp then y else 0) - (if q ∈ Gm then x else 0) - v) 0 - max (e q - v) 0) +
      u q * (e q + (if q ∈ Gp then y else 0) - (if q ∈ Gm then x else 0) - e q) ≤
      (if q ∈ Gp then kp q * y else 0) - (if q ∈ Gm then km q * x else 0) := by
    intro q
    by_cases h1 : q ∈ Gp
    · simp only [h1, hnot q h1, ↓reduceIte, sub_zero]
      have h3 := hcost_p q h1 y hy0 hyε
      linarith
    · by_cases h2 : q ∈ Gm
      · simp only [h1, h2, ↓reduceIte, add_zero, zero_sub]
        have h3 := hcost_m q h2 x hx0 hxε
        linarith
      · simp only [h1, h2, ↓reduceIte]
        simp
  have hz := hazard_le m c u e
    (fun q => e q + (if q ∈ Gp then y else 0) - (if q ∈ Gm then x else 0)) v hc hv
  have hsum : ∑ q, ((if q ∈ Gp then kp q * y else 0) - (if q ∈ Gm then km q * x else 0)) =
      (∑ q ∈ Gp, kp q) * y - (∑ q ∈ Gm, km q) * x := by
    rw [Finset.sum_sub_distrib, sum_ite Gp (fun q => kp q * y), sum_ite Gm (fun q => km q * x),
      Finset.sum_mul, Finset.sum_mul]
  have hle := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hpt q
  rw [hsum] at hle
  have hhaz : hazard m c u (fun q => e q + (if q ∈ Gp then y else 0) - (if q ∈ Gm then x else 0)) ≤ a := by
    linarith
  have htot : ∑ q, (e q + (if q ∈ Gp then y else 0) - (if q ∈ Gm then x else 0)) =
      ∑ q, e q + Gp.card * y - Gm.card * x := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite Gp (fun _ => y),
      sum_ite Gm (fun _ => x), Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have ho : ϖ * (φ + sp * y - sm * x) +
      α * ∑ q, (e q + (if q ∈ Gp then y else 0) - (if q ∈ Gm then x else 0)) ≤ ϖ * φ + α * ∑ p, e p :=
    hopt (fun q => e q + (if q ∈ Gp then y else 0) - (if q ∈ Gm then x else 0)) hb0 hbD hhaz
      (φ + sp * y - sm * x) (hlev x y hx0 hxε hy0 hyε)
  rw [htot] at ho
  linarith

/-- (helper) The exchange as a comparison of rates: objective per unit of hazard, received against given up. -/
theorem blind_move (m : ℕ) (c a ϖ α φ v : ℝ) (u D e : ι → ℝ) (hc : 0 ≤ c) (hv : IsMth m e v)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a)
    (hopt : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard m c u e' ≤ a →
      ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p)
    (Gp Gm : Finset ι) (hdisj : Disjoint Gp Gm) (kp km : ι → ℝ) (sp sm ε : ℝ) (hε : 0 < ε)
    (hbox_p : ∀ q ∈ Gp, e q + ε ≤ D q) (hbox_m : ∀ q ∈ Gm, 0 ≤ e q - ε)
    (hcost_p : ∀ q ∈ Gp, ∀ y, 0 ≤ y → y ≤ ε →
      c * (max (e q + y - v) 0 - max (e q - v) 0) + u q * y ≤ kp q * y)
    (hcost_m : ∀ q ∈ Gm, ∀ x, 0 ≤ x → x ≤ ε →
      c * (max (e q - x - v) 0 - max (e q - v) 0) - u q * x ≤ -(km q * x))
    (hlev : ∀ x y : ℝ, 0 ≤ x → x ≤ ε → 0 ≤ y → y ≤ ε → ∀ q,
      min (D q) (φ + sp * y - sm * x) ≤ e q + (if q ∈ Gp then y else 0) - (if q ∈ Gm then x else 0))
    (hKp : 0 ≤ ∑ q ∈ Gp, kp q) (hKm : 0 ≤ ∑ q ∈ Gm, km q) :
    (ϖ * sp + α * Gp.card) * (∑ q ∈ Gm, km q) ≤ (ϖ * sm + α * Gm.card) * (∑ q ∈ Gp, kp q) := by
  have core := move_core m c a ϖ α φ v u D e hc hv he0 heD he hopt Gp Gm hdisj kp km sp sm ε hbox_p hbox_m
    hcost_p hcost_m hlev
  generalize ∑ q ∈ Gp, kp q = Kp at hKp core ⊢
  generalize ∑ q ∈ Gm, km q = Km at hKm core ⊢
  rcases (add_nonneg hKp hKm).eq_or_lt with h0 | hS
  · have h1 : Kp = 0 := by linarith
    have h2 : Km = 0 := by linarith
    rw [h1, h2, mul_zero, mul_zero]
  · have hx0 : 0 ≤ ε * Kp / (Kp + Km) := div_nonneg (mul_nonneg hε.le hKp) hS.le
    have hy0 : 0 ≤ ε * Km / (Kp + Km) := div_nonneg (mul_nonneg hε.le hKm) hS.le
    have hxε : ε * Kp / (Kp + Km) ≤ ε := by
      rw [div_le_iff₀ hS]
      nlinarith [mul_nonneg hε.le hKm]
    have hyε : ε * Km / (Kp + Km) ≤ ε := by
      rw [div_le_iff₀ hS]
      nlinarith [mul_nonneg hε.le hKp]
    have h := core (ε * Kp / (Kp + Km)) (ε * Km / (Kp + Km)) hx0 hxε hy0 hyε (le_of_eq (by ring))
    have e1 : (ϖ * sp + α * Gp.card) * (ε * Km / (Kp + Km)) =
        (ϖ * sp + α * Gp.card) * Km * (ε / (Kp + Km)) := by ring
    have e2 : (ϖ * sm + α * Gm.card) * (ε * Kp / (Kp + Km)) =
        (ϖ * sm + α * Gm.card) * Kp * (ε / (Kp + Km)) := by ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h (div_pos hε hS)

/-- (helper) One party against another: what lowering `p` frees per unit is at most what raising `r` costs. -/
theorem pair (m : ℕ) (c a ϖ α φ v : ℝ) (u D e : ι → ℝ) (hc : 0 ≤ c) (hv : IsMth m e v)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a)
    (hopt : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard m c u e' ≤ a →
      ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p)
    (hα : 0 < α) (hlv : ∀ q, min (D q) φ ≤ e q) (p r : ι) (hpr : p ≠ r) (κp κr ε : ℝ) (hε : 0 < ε)
    (hκp : 0 ≤ κp) (hκr : 0 ≤ κr) (hr : e r + ε ≤ D r) (hp : min (D p) φ ≤ e p - ε) (hp0 : 0 ≤ e p - ε)
    (hcr : ∀ y, 0 ≤ y → y ≤ ε → c * (max (e r + y - v) 0 - max (e r - v) 0) + u r * y ≤ κr * y)
    (hcp : ∀ x, 0 ≤ x → x ≤ ε → c * (max (e p - x - v) 0 - max (e p - v) 0) - u p * x ≤ -(κp * x)) :
    κp ≤ κr := by
  have h := blind_move m c a ϖ α φ v u D e hc hv he0 heD he hopt {r} {p}
    (Finset.disjoint_singleton.mpr (Ne.symm hpr)) (fun _ => κr) (fun _ => κp) 0 0 ε hε
    (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hr)
    (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hp0)
    (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hcr)
    (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hcp)
    (lev0 φ ε D e {r} {p} hlv (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hp))
    (by simpa using hκr) (by simpa using hκp)
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_zero, zero_add, mul_one] at h
  exact le_of_mul_le_mul_left h hα

/-- (helper) A party below the `m`-th largest value and not fully served has a positive record: otherwise raising
it would cost no hazard. -/
theorem free (m : ℕ) (c a ϖ α φ v : ℝ) (u D e : ι → ℝ) (hc : 0 ≤ c) (hu : ∀ p, 0 ≤ u p) (hv : IsMth m e v)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a)
    (hopt : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard m c u e' ≤ a →
      ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p)
    (hα : 0 < α) (hlv : ∀ q, min (D q) φ ≤ e q) (r : ι) (hr : e r < D r) (hrv : e r < v) : 0 < u r := by
  by_contra hneg
  have hur : u r = 0 := le_antisymm (not_lt.mp hneg) (hu r)
  obtain ⟨ε, hε, h1, h2, -⟩ := eps3 (D r - e r) (v - e r) 1 (by linarith) (by linarith) one_pos
  have h := move_core m c a ϖ α φ v u D e hc hv he0 heD he hopt {r} ∅ (Finset.disjoint_empty_right _)
    (fun _ => 0) (fun _ => 0) 0 0 ε
    (fun q hq => by rw [Finset.mem_singleton.mp hq]; linarith)
    (fun q hq => absurd hq (Finset.notMem_empty q))
    (fun q hq y hy0 hyε => by
      rw [Finset.mem_singleton.mp hq]
      have h3 := cost_raise_below c (u r) (e r) v y hy0 (by linarith)
      rw [hur] at h3 ⊢
      exact h3)
    (fun q hq => absurd hq (Finset.notMem_empty q))
    (lev0 φ ε D e {r} ∅ hlv (fun q hq => absurd hq (Finset.notMem_empty q)))
    0 ε le_rfl hε.le hε.le le_rfl (by simp)
  simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero, mul_zero, zero_add,
    mul_one] at h
  nlinarith [mul_pos hα hε]

/-- (helper) The thresholds when the floor equation is not asked: `t₂` is the least cost of a further unit among the
parties not fully served. -/
theorem caseA (m : ℕ) (c a ϖ α φ v : ℝ) (u D e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p)
    (hv : IsMth m e v) (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a)
    (hopt : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard m c u e' ≤ a →
      ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p)
    (hα : 0 < α) (hlv : ∀ q, min (D q) φ ≤ e q) (hφ0 : 0 ≤ φ) (hne : ∃ q, e q < D q) :
    ∃ t : ℝ, 0 < t ∧ (∀ p, min (D p) φ < e p → u p ≤ t) ∧ (∀ p, max φ v < e p → u p + c ≤ t) ∧
      (∀ p, e p < D p → t ≤ u p + c) ∧ (∀ p, e p < D p → e p < v → t ≤ u p) := by
  obtain ⟨q1, hq1⟩ := hne
  have hNe : (Finset.univ.filter (fun q => e q < D q)).Nonempty :=
    ⟨q1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1⟩⟩
  obtain ⟨r0, hr0, hmin⟩ := Finset.exists_min_image _ (fun r => if e r < v then u r else u r + c) hNe
  have hr0D : e r0 < D r0 := (Finset.mem_filter.mp hr0).2
  have hminr : ∀ r, e r < D r →
      (if e r0 < v then u r0 else u r0 + c) ≤ (if e r < v then u r else u r + c) :=
    fun r hr => hmin r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
  have hD0 : ∀ q, 0 ≤ D q := fun q => (he0 q).trans (heD q)
  have hmn : ∀ q, 0 ≤ min (D q) φ := fun q => le_min (hD0 q) hφ0
  have hP3 : ∀ t : ℝ, t = (if e r0 < v then u r0 else u r0 + c) → ∀ r, e r < D r → t ≤ u r + c := by
    intro t ht r hr
    have h := hminr r hr
    rw [← ht] at h
    by_cases hrv : e r < v
    · simp only [hrv, ↓reduceIte] at h
      linarith
    · simp only [hrv, ↓reduceIte] at h
      exact h
  have hP4 : ∀ t : ℝ, t = (if e r0 < v then u r0 else u r0 + c) → ∀ r, e r < D r → e r < v → t ≤ u r := by
    intro t ht r hr hrv
    have h := hminr r hr
    rw [← ht] at h
    simp only [hrv, ↓reduceIte] at h
    exact h
  by_cases hlow : e r0 < v
  · have hur0 : 0 < u r0 := free m c a ϖ α φ v u D e hc.le hu hv he0 heD he hopt hα hlv r0 hr0D hlow
    refine ⟨u r0, hur0, ?_, ?_, hP3 (u r0) (by simp only [hlow, ↓reduceIte]),
      hP4 (u r0) (by simp only [hlow, ↓reduceIte])⟩
    · intro p hp
      by_cases hpr : p = r0
      · rw [hpr]
      · obtain ⟨ε, hε, h1, h2, h3⟩ := eps3 (D r0 - e r0) (v - e r0) (e p - min (D p) φ) (by linarith)
          (by linarith) (by linarith)
        exact pair m c a ϖ α φ v u D e hc.le hv he0 heD he hopt hα hlv p r0 hpr (u p) (u r0) ε hε (hu p)
          hur0.le (by linarith) (by linarith) (by linarith [hmn p])
          (fun y hy0 hyε => cost_raise_below c (u r0) (e r0) v y hy0 (by linarith))
          (fun x hx0 _ => cost_lower c (u p) (e p) v x hc.le hx0)
    · intro p hp
      have hpr : p ≠ r0 := fun h => by
        rw [h] at hp
        linarith [le_max_right φ v]
      obtain ⟨ε, hε, h1, h2, h3⟩ := eps3 (D r0 - e r0) (v - e r0) (e p - max φ v) (by linarith)
        (by linarith) (by linarith)
      exact pair m c a ϖ α φ v u D e hc.le hv he0 heD he hopt hα hlv p r0 hpr (u p + c) (u r0) ε hε
        (add_nonneg (hu p) hc.le) hur0.le (by linarith)
        (by linarith [min_le_right (D p) φ, le_max_left φ v]) (by linarith [le_max_left φ v])
        (fun y hy0 hyε => cost_raise_below c (u r0) (e r0) v y hy0 (by linarith))
        (fun x hx0 hxε => cost_lower_above c (u p) (e p) v x (by linarith [le_max_right φ v]) hx0)
  · refine ⟨u r0 + c, by linarith [hu r0], ?_, ?_, hP3 (u r0 + c) (by simp only [hlow, ↓reduceIte]),
      hP4 (u r0 + c) (by simp only [hlow, ↓reduceIte])⟩
    · intro p hp
      by_cases hpr : p = r0
      · rw [hpr]
        linarith
      · obtain ⟨ε, hε, h1, -, h3⟩ := eps3 (D r0 - e r0) 1 (e p - min (D p) φ) (by linarith) one_pos
          (by linarith)
        exact pair m c a ϖ α φ v u D e hc.le hv he0 heD he hopt hα hlv p r0 hpr (u p) (u r0 + c) ε hε
          (hu p) (add_nonneg (hu r0) hc.le) (by linarith) (by linarith) (by linarith [hmn p])
          (fun y hy0 _ => cost_raise c (u r0) (e r0) v y hc.le hy0)
          (fun x hx0 _ => cost_lower c (u p) (e p) v x hc.le hx0)
    · intro p hp
      by_cases hpr : p = r0
      · rw [hpr]
      · obtain ⟨ε, hε, h1, -, h3⟩ := eps3 (D r0 - e r0) 1 (e p - max φ v) (by linarith) one_pos
          (by linarith)
        exact pair m c a ϖ α φ v u D e hc.le hv he0 heD he hopt hα hlv p r0 hpr (u p + c) (u r0 + c) ε hε
          (add_nonneg (hu p) hc.le) (add_nonneg (hu r0) hc.le) (by linarith)
          (by linarith [min_le_right (D p) φ, le_max_left φ v]) (by linarith [le_max_left φ v])
          (fun y hy0 _ => cost_raise c (u r0) (e r0) v y hc.le hy0)
          (fun x hx0 hxε => cost_lower_above c (u p) (e p) v x (by linarith [le_max_right φ v]) hx0)

/-- (helper) The thresholds when `0 < φ < v`: the floor equation fixes `t₂ = α·U_Z/(ϖ + α·|Z|)` over the parties `Z`
at the floor with larger demand, and moving all of `Z` together against one other party gives every bound. -/
theorem caseB (m : ℕ) (c a ϖ α φ v : ℝ) (u D e : ι → ℝ) (hc : 0 ≤ c) (hu : ∀ p, 0 ≤ u p)
    (hv : IsMth m e v) (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a)
    (hopt : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard m c u e' ≤ a →
      ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p)
    (hα : 0 < α) (hϖ0 : 0 ≤ ϖ) (hlv : ∀ q, min (D q) φ ≤ e q) (hφ0 : 0 < φ) (hφv : φ < v)
    (hatt : ∃ q, e q = φ ∧ φ < D q) :
    ∃ t : ℝ, 0 < t ∧ (∀ p, min (D p) φ < e p → u p ≤ t) ∧ (∀ p, max φ v < e p → u p + c ≤ t) ∧
      (∀ p, e p < D p → t ≤ u p + c) ∧ (∀ p, e p < D p → e p < v → t ≤ u p) ∧
      ϖ + α * ((Finset.univ.filter (fun p => t < u p ∧ φ < D p)).card : ℝ) =
        α / t * ∑ p ∈ Finset.univ.filter (fun p => t < u p ∧ φ < D p), u p := by
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset ι, ∀ q, q ∈ Z ↔ (e q = φ ∧ φ < D q) :=
    ⟨Finset.univ.filter (fun q => e q = φ ∧ φ < D q), fun q => by simp⟩
  have hZne : Z.Nonempty := by
    obtain ⟨q, hq⟩ := hatt
    exact ⟨q, (hZ q).mpr hq⟩
  have hZe : ∀ q ∈ Z, e q = φ := fun q hq => ((hZ q).mp hq).1
  have hZD : ∀ q ∈ Z, φ < D q := fun q hq => ((hZ q).mp hq).2
  have hZu : ∀ q ∈ Z, 0 < u q := fun q hq =>
    free m c a ϖ α φ v u D e hc hu hv he0 heD he hopt hα hlv q (by linarith [hZe q hq, hZD q hq])
      (by linarith [hZe q hq])
  have hU : 0 < ∑ q ∈ Z, u q := Finset.sum_pos hZu hZne
  have hN : (1 : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_pos.mpr hZne
  have hden : 0 < ϖ + α * Z.card := by nlinarith
  obtain ⟨ε0, hε0, hg⟩ := gap
    (fun q => if q ∈ Z then min (D q - φ) (v - φ) else if φ < D q then (e q - φ) / 2 else 1) (by
      intro q
      by_cases h1 : q ∈ Z
      · simp only [h1, ↓reduceIte]
        exact lt_min (by linarith [hZD q h1]) (by linarith)
      · by_cases h2 : φ < D q
        · simp only [h1, h2, ↓reduceIte]
          have h3 : φ ≤ e q := by
            have h4 := hlv q
            rwa [min_eq_right h2.le] at h4
          have h5 : φ < e q := lt_of_le_of_ne h3 fun h => h1 ((hZ q).mpr ⟨h.symm, h2⟩)
          linarith
        · simp only [h1, h2, ↓reduceIte]
          exact one_pos)
  have hgZ : ∀ q ∈ Z, e q + ε0 ≤ D q ∧ e q + ε0 ≤ v := by
    intro q hq
    have h := hg q
    simp only [hq, ↓reduceIte] at h
    have h1 := hZe q hq
    exact ⟨by linarith [min_le_left (D q - φ) (v - φ)], by linarith [min_le_right (D q - φ) (v - φ)]⟩
  have hgO : ∀ q, q ∉ Z → φ < D q → φ + ε0 ≤ e q - ε0 := by
    intro q hq h2
    have h := hg q
    simp only [hq, h2, ↓reduceIte] at h
    linarith
  have hmove_up : ∀ p, min (D p) φ < e p → ∀ κ : ℝ, 0 ≤ κ → ∀ ε, 0 < ε → ε ≤ ε0 →
      (∀ x, 0 ≤ x → x ≤ ε → c * (max (e p - x - v) 0 - max (e p - v) 0) - u p * x ≤ -(κ * x)) →
      (ϖ + α * Z.card) * κ ≤ α * ∑ q ∈ Z, u q := by
    intro p hp κ hκ ε hε hεε hcost
    have hpD : φ < D p := by
      by_contra h
      rw [min_eq_left (not_lt.mp h)] at hp
      linarith [heD p]
    rw [min_eq_right hpD.le] at hp
    have hpZ : p ∉ Z := fun h => by linarith [hZe p h]
    have hgp := hgO p hpZ hpD
    have h := blind_move m c a ϖ α φ v u D e hc hv he0 heD he hopt Z {p}
      (Finset.disjoint_singleton_right.mpr hpZ) u (fun _ => κ) 1 0 ε hε
      (fun q hq => by linarith [(hgZ q hq).1])
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; linarith)
      (fun q hq y hy0 hyε => cost_raise_below c (u q) (e q) v y hy0 (by linarith [(hgZ q hq).2]))
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hcost)
      (levp φ ε D e Z {p} (fun q hq => (hZe q hq).ge)
        (fun q hq h => hpZ (by rw [← Finset.mem_singleton.mp h]; exact hq))
        (fun q hq => by
          by_cases h2 : φ < D q
          · have h3 := hgO q hq h2
            have h5 : min (D q) (φ + ε) ≤ φ + ε := min_le_right _ _
            split_ifs <;> linarith
          · have hqp : q ∉ ({p} : Finset ι) := fun h => h2 (by rw [Finset.mem_singleton.mp h]; exact hpD)
            simp only [hqp, ↓reduceIte, sub_zero]
            have h4 := hlv q
            rw [min_eq_left (not_lt.mp h2)] at h4
            exact (min_le_left _ _).trans h4))
      hU.le (by simpa using hκ)
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one, mul_zero, zero_add] at h
    linarith
  obtain ⟨t, ht⟩ : ∃ t, t = α * (∑ q ∈ Z, u q) / (ϖ + α * Z.card) := ⟨_, rfl⟩
  have htpos : 0 < t := by
    rw [ht]
    exact div_pos (mul_pos hα hU) hden
  have hP1 : ∀ p, min (D p) φ < e p → u p ≤ t := by
    intro p hp
    have h := hmove_up p hp (u p) (hu p) ε0 hε0 le_rfl (fun x hx0 _ => cost_lower c (u p) (e p) v x hc hx0)
    rw [ht, le_div_iff₀ hden]
    linarith
  have hP2 : ∀ p, max φ v < e p → u p + c ≤ t := by
    intro p hp
    have hp' : min (D p) φ < e p := by linarith [min_le_right (D p) φ, le_max_left φ v]
    obtain ⟨ε, hε, h1, h2, -⟩ := eps3 ε0 (e p - v) 1 hε0 (by linarith [le_max_right φ v]) one_pos
    have h := hmove_up p hp' (u p + c) (add_nonneg (hu p) hc) ε hε h1
      (fun x hx0 hxε => cost_lower_above c (u p) (e p) v x (by linarith) hx0)
    rw [ht, le_div_iff₀ hden]
    linarith
  have hP4 : ∀ r, e r < D r → e r < v → t ≤ u r := by
    intro r hr hrv
    obtain ⟨ε, hε, h1, h2, h3⟩ := eps3 (D r - e r) (v - e r) φ (by linarith) (by linarith) hφ0
    have h := blind_move m c a ϖ α φ v u D e hc hv he0 heD he hopt {r} (Z.erase r)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase r Z)) (fun _ => u r) u 0 1 ε hε
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; linarith)
      (fun q hq => by linarith [hZe q (Finset.mem_of_mem_erase hq)])
      (fun q hq y hy0 hyε => by
        rw [Finset.mem_singleton.mp hq]
        exact cost_raise_below c (u r) (e r) v y hy0 (by linarith))
      (fun q hq x hx0 _ => cost_lower c (u q) (e q) v x hc hx0)
      (levm φ ε D e {r} (Z.erase r) hlv (fun q hq => (hZe q (Finset.mem_of_mem_erase hq)).ge))
      (by simpa using hu r) (Finset.sum_nonneg fun q _ => hu q)
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one, mul_zero, zero_add] at h
    rw [ht, div_le_iff₀ hden]
    by_cases hrZ : r ∈ Z
    · have s1 := Finset.sum_erase_add Z u hrZ
      have s2 : ((Z.erase r).card : ℝ) + 1 = Z.card := by exact_mod_cast Finset.card_erase_add_one hrZ
      rw [← s1, ← s2]
      linarith
    · rw [Finset.erase_eq_of_notMem hrZ] at h
      linarith
  have hP3 : ∀ r, e r < D r → t ≤ u r + c := by
    intro r hr
    by_cases hrZ : r ∈ Z
    · have h := hP4 r hr (by linarith [hZe r hrZ])
      linarith
    · obtain ⟨ε, hε, h1, h2, -⟩ := eps3 (D r - e r) φ 1 (by linarith) hφ0 one_pos
      have h := blind_move m c a ϖ α φ v u D e hc hv he0 heD he hopt {r} Z
        (Finset.disjoint_singleton_left.mpr hrZ) (fun _ => u r + c) u 0 1 ε hε
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; linarith)
        (fun q hq => by linarith [hZe q hq])
        (fun q hq y hy0 _ => by
          rw [Finset.mem_singleton.mp hq]
          exact cost_raise c (u r) (e r) v y hc hy0)
        (fun q hq x hx0 _ => cost_lower c (u q) (e q) v x hc hx0)
        (levm φ ε D e {r} Z hlv (fun q hq => (hZe q hq).ge))
        (by simpa using add_nonneg (hu r) hc) hU.le
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one, mul_zero, zero_add] at h
      rw [ht, div_le_iff₀ hden]
      linarith
  refine ⟨t, htpos, hP1, hP2, hP3, hP4, ?_⟩
  have hFZ : Finset.univ.filter (fun p => t < u p ∧ φ < D p) ⊆ Z := by
    intro q hq
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hq).2
    by_contra hqZ
    have h3 : φ ≤ e q := by
      have h4 := hlv q
      rwa [min_eq_right h2.le] at h4
    have h5 : min (D q) φ < e q := by
      rw [min_eq_right h2.le]
      exact lt_of_le_of_ne h3 fun h => hqZ ((hZ q).mpr ⟨h.symm, h2⟩)
    linarith [hP1 q h5]
  have hzero : ∀ q ∈ Z, q ∉ Finset.univ.filter (fun p => t < u p ∧ φ < D p) → α / t * u q - α = 0 := by
    intro q hq hqF
    have h1 : u q ≤ t := not_lt.mp fun h => hqF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hZD q hq⟩)
    have h2 : t ≤ u q := hP4 q (by linarith [hZe q hq, hZD q hq]) (by linarith [hZe q hq])
    rw [le_antisymm h1 h2, div_mul_cancel₀ α htpos.ne', sub_self]
  have hs := Finset.sum_subset hFZ hzero
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hs
  have hat : α / t * ∑ q ∈ Z, u q = ϖ + α * Z.card := by
    rw [ht]
    field_simp
  linarith

/-- **Proposition C.1 (three tiers by record).** Let `c > 0`, every `u p ≥ 0`, `0 < m ≤ n`, demands `D p ≥ 0`, a
weight `ϖ ∈ [0, 1)` and `α = (1 − ϖ)/n`, and let the allotment bind: serving every demand in full exceeds it,
`a < hazard (D)`. Let `e` be feasible (`0 ≤ e ≤ D`, `hazard e ≤ a`), let `φ` be its floor (the largest level with
`min (D p) φ ≤ e p` for every `p`), and let `e` maximize `ϖ·ψ + α·Σ_p e' p` over every feasible `e'` and every level
`ψ` of `e'`. Then there are a hazard price `λ > 0` and, with `t₂ = α/λ` and `t₁ = t₂ − c`, the `m`-th largest
exposure `v` of `e`, such that, with the common level `ℓ = max φ v`, every party with `u p > t₂` is served
`min (D p) φ` (floor tier), every party with `t₁ < u p < t₂` is served `min (D p) ℓ` (cap tier), and every party with
`u p < t₁` is served `D p` (full tier); parties with `u p = t₁` or `u p = t₂` are not constrained. When `0 < φ < v`
(so `φ < ℓ`), the floor satisfies `ϖ + α·n_F = λ·U_F`, with `n_F` and `U_F` the number and the sum of `u p` of the
floor-tier parties whose demand exceeds `φ`. -/
theorem three_tiers (m : ℕ) (c a ϖ α φ : ℝ) (u D e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hD : ∀ p, 0 ≤ D p) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ < 1)
    (hα : α = (1 - ϖ) / Fintype.card ι) (hbind : a < hazard m c u D)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a)
    (hφ : IsGreatest {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} φ)
    (hopt : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard m c u e' ≤ a →
      ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p) :
    ∃ lam t₂ v : ℝ, 0 < lam ∧ t₂ = α / lam ∧ IsMth m e v ∧
      (∀ p, t₂ < u p → e p = min (D p) φ) ∧
      (∀ p, t₂ - c < u p → u p < t₂ → e p = min (D p) (max φ v)) ∧
      (∀ p, u p < t₂ - c → e p = D p) ∧
      (0 < φ → φ < v →
        ϖ + α * ((Finset.univ.filter (fun p => t₂ < u p ∧ φ < D p)).card : ℝ) =
          lam * ∑ p ∈ Finset.univ.filter (fun p => t₂ < u p ∧ φ < D p), u p) := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast lt_of_lt_of_le hm0 hm
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos (by linarith) hn
  have hlv : ∀ p, min (D p) φ ≤ e p := hφ.1
  have hφ0 : 0 ≤ φ :=
    hφ.2 (show (0 : ℝ) ∈ {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} from fun p => (min_le_right _ _).trans (he0 p))
  have hne : ∃ q, e q < D q := by
    by_contra h
    push Not at h
    have h1 : φ + 1 ≤ φ :=
      hφ.2 (show φ + 1 ∈ {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} from fun p => (min_le_left _ _).trans (h p))
    linarith
  have hfl : ∀ q, e q < D q → φ ≤ e q := by
    intro q hq
    rcases min_le_iff.mp (hlv q) with h1 | h1
    · linarith
    · exact h1
  have hatt : ∃ q, e q = φ ∧ φ < D q := by
    by_contra h
    push Not at h
    obtain ⟨q1, hq1⟩ := hne
    have hNe : (Finset.univ.filter (fun q => e q < D q)).Nonempty :=
      ⟨q1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1⟩⟩
    obtain ⟨q0, hq0, hmin⟩ := Finset.exists_min_image _ e hNe
    have hq0D : e q0 < D q0 := (Finset.mem_filter.mp hq0).2
    have hq0φ : φ < e q0 := lt_of_le_of_ne (hfl q0 hq0D) fun heq => by
      have h2 := h q0 heq.symm
      linarith
    have h3 : e q0 ≤ φ :=
      hφ.2 (show e q0 ∈ {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} from fun p => by
        by_cases hp : e p < D p
        · exact (min_le_right _ _).trans (hmin p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
        · exact (min_le_left _ _).trans (not_lt.mp hp))
    linarith
  obtain ⟨v, hv⟩ := exists_mth m e hm0 hm
  have hP : ∃ t : ℝ, 0 < t ∧ (∀ p, min (D p) φ < e p → u p ≤ t) ∧ (∀ p, max φ v < e p → u p + c ≤ t) ∧
      (∀ p, e p < D p → t ≤ u p + c) ∧ (∀ p, e p < D p → e p < v → t ≤ u p) ∧
      (0 < φ → φ < v →
        ϖ + α * ((Finset.univ.filter (fun p => t < u p ∧ φ < D p)).card : ℝ) =
          α / t * ∑ p ∈ Finset.univ.filter (fun p => t < u p ∧ φ < D p), u p) := by
    by_cases hB : 0 < φ ∧ φ < v
    · obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ :=
        caseB m c a ϖ α φ v u D e hc.le hu hv he0 heD he hopt hα0 hϖ0 hlv hB.1 hB.2 hatt
      exact ⟨t, ht, h1, h2, h3, h4, fun _ _ => h5⟩
    · obtain ⟨t, ht, h1, h2, h3, h4⟩ :=
        caseA m c a ϖ α φ v u D e hc hu hv he0 heD he hopt hα0 hlv hφ0 hne
      exact ⟨t, ht, h1, h2, h3, h4, fun h1' h2' => absurd ⟨h1', h2'⟩ hB⟩
  obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ := hP
  refine ⟨α / t, t, v, div_pos hα0 ht, ?_, hv, ?_, ?_, ?_, h5⟩
  · field_simp
  · intro p hp
    by_contra hne'
    have h6 : min (D p) φ < e p := lt_of_le_of_ne (hlv p) (Ne.symm hne')
    linarith [h1 p h6]
  · intro p hp1 hp2
    rcases lt_trichotomy (e p) (min (D p) (max φ v)) with h | h | h
    · have hpD : e p < D p := lt_of_lt_of_le h (min_le_left _ _)
      have hmx : e p < max φ v := lt_of_lt_of_le h (min_le_right _ _)
      have hev : e p < v := by
        rcases lt_max_iff.mp hmx with h' | h'
        · linarith [hfl p hpD]
        · exact h'
      linarith [h4 p hpD hev]
    · exact h
    · have hmx : max φ v < e p := by
        rcases min_lt_iff.mp h with h' | h'
        · linarith [heD p]
        · exact h'
      linarith [h2 p hmx]
  · intro p hp
    by_contra hne'
    have h6 : e p < D p := lt_of_le_of_ne (heD p) hne'
    linarith [h3 p h6]

/-- **A unit above the common level costs `c + u p` (Appendix C, after Proposition C.1).** If party `p` holds at
least the `m`-th largest exposure `v`, raising its exposure by `δ ≥ 0` raises `Top_m` by `δ`, so the certified
hazard rises by `(c + u p)·δ`: the added units enter the adversary's `m` largest. -/
theorem hazard_raise_top (m : ℕ) (c : ℝ) (u e : ι → ℝ) (v δ : ℝ) (p : ι) (hv : IsMth m e v) (hp : v ≤ e p)
    (hδ : 0 ≤ δ) :
    hazard m c u (Function.update e p (e p + δ)) = hazard m c u e + (c + u p) * δ := by
  have hm := mth_le_card m e v hv
  obtain ⟨A, hA, hpA, h1, h2⟩ := mth_set m e v p hv hp
  have hT := topSum_mth m e v hv
  have hAsum := set_sum m e v A hA h1 h2
  have hup : topSum m (Function.update e p (e p + δ)) ≤ topSum m e + δ := by
    have h := topSum_le_lp m (Function.update e p (e p + δ)) v hm
    have hs := sum_update (fun _ x => max (x - v) 0) e p (e p + δ)
    beta_reduce at hs
    rw [max_eq_left (by linarith : 0 ≤ e p + δ - v), max_eq_left (by linarith : 0 ≤ e p - v)] at hs
    linarith
  have hlo : topSum m e + δ ≤ topSum m (Function.update e p (e p + δ)) := by
    have h := le_topSum m (Function.update e p (e p + δ)) A hA
    have hs : ∑ q ∈ A, Function.update e p (e p + δ) q = ∑ q ∈ A, e q + δ := by
      have h' : ∀ q ∈ A, Function.update e p (e p + δ) q = e q + (if q = p then δ else 0) := by
        intro q _
        by_cases hq : q = p
        · subst hq
          simp
        · simp [hq]
      rw [Finset.sum_congr rfl h', Finset.sum_add_distrib, Finset.sum_ite_eq' A p (fun _ => δ)]
      simp [hpA]
    linarith
  have hu := sum_update (fun q x => u q * x) e p (e p + δ)
  beta_reduce at hu
  unfold hazard
  rw [le_antisymm hup hlo, hu]
  ring

/-- **A unit up to the common level costs `u p` (Appendix C, after Proposition C.1).** If party `p` holds less than
the `m`-th largest exposure `v`, raising its exposure by `δ ≥ 0` to at most `v` leaves `Top_m` unchanged, so the
certified hazard rises by `u p·δ` only. -/
theorem hazard_raise_below (m : ℕ) (c : ℝ) (u e : ι → ℝ) (v δ : ℝ) (p : ι) (hv : IsMth m e v) (hp : e p < v)
    (hδ : 0 ≤ δ) (hpv : e p + δ ≤ v) :
    hazard m c u (Function.update e p (e p + δ)) = hazard m c u e + u p * δ := by
  have hm := mth_le_card m e v hv
  have hT := topSum_mth m e v hv
  have hup : topSum m (Function.update e p (e p + δ)) ≤ topSum m e := by
    have h := topSum_le_lp m (Function.update e p (e p + δ)) v hm
    have hs := sum_update (fun _ x => max (x - v) 0) e p (e p + δ)
    beta_reduce at hs
    rw [max_eq_right (by linarith : e p + δ - v ≤ 0), max_eq_right (by linarith : e p - v ≤ 0)] at hs
    linarith
  have hlo : topSum m e ≤ topSum m (Function.update e p (e p + δ)) := by
    have hpos : 0 < (Finset.univ.filter (fun q => v ≤ e q)).card := lt_of_lt_of_le (Nat.zero_lt_of_lt hv.1) hv.2
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hpos
    obtain ⟨A, hA, -, h1, h2⟩ := mth_set m e v p0 hv (Finset.mem_filter.mp hp0).2
    have h := le_topSum m (Function.update e p (e p + δ)) A hA
    have hs : ∑ q ∈ A, Function.update e p (e p + δ) q = ∑ q ∈ A, e q := Finset.sum_congr rfl fun q hq => by
      have hqp : q ≠ p := fun h' => by
        rw [h'] at hq
        linarith [h1 p hq]
      simp [hqp]
    have hAsum := set_sum m e v A hA h1 h2
    linarith
  have hu := sum_update (fun q x => u q * x) e p (e p + δ)
  beta_reduce at hu
  unfold hazard
  rw [le_antisymm hup hlo, hu]
  ring

end Veil.Tiers
