/-
veil: the conditional menu's rows that say "yes" (the catalog's Section 3.5). PROOFS, 5 December 2026.
The definitions and statements are those of statements/Menu2_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
A row of the menu whose entry under *Certified bound* is "yes" claims that the lever, applied as described, changes
the term the row names and that the bound the regime certifies still holds or falls. The claim has two parts. That
the lever moves the term is a premise about conduct or measurement; each theorem here takes it as a hypothesis. That
the certified bound then holds or falls is mathematics, and is what each theorem states, in the paper's notation:
the escape chance `s + (1 − s) ρ^k` (Proposition 7.1), the round's certified hazard `γ ῑ Top_m(e) + Σ_p u_p e_p`
(Sections 2 and 6), the common-cap test `c m θ + Σ_p u_p min(D_p, θ)` (Sections 6 and 10), the bound of Proposition
7.2, the draw share `q̄_k = A/(N' − k + 1)` (Proposition 7.3, `Veil.Panels.qbarK`), the lineage term of Proposition
6.3, the floor per unit of work of Section 8, the race bound `η/(η + κ)` (Proposition 7.19), and the ledger's
`Pr(harm) ≤ Pr(G fails) + L` (Theorem 5.1) with the failure event split by cause. Two kinds of row recur: a lever that
lowers a term lowers the bound (monotonicity), and a lever that charges a term in full, or does not credit it, keeps
the bound valid (soundness of over-charging). Since release 49 the theorems are named `safeguard_<ID>_<short>`
after the safeguard of the catalog's Section 3.5 they state, by its ID. Through release 48 they were named
`row_<n>_<short>` after the row of the supplement's Section S5.5 as numbered on 5 December 2026 (279 rows); each old
name is kept as a one-line theorem, its docstring beginning `(bridge)`, so that citations of it resolve. Safeguards
whose claim an existing theorem states exactly cite it in the report and have no theorem here.
-/
import Veil.TopSum
import Veil.Ancestry
import Veil.Panels
import Veil.Levers
import Veil.Bottleneck

open scoped BigOperators

namespace Veil.Menu2

open Finset MeasureTheory

/-! ## The terms of the certified bound -/

/-- **The escape chance (Proposition 7.1).** A round is blind with chance at most `s`; outside blind rounds each of
`k` authorizers passes an attempt with chance at most `ρ`, independently. -/
noncomputable def escape (s ρ : ℝ) (k : ℕ) : ℝ := s + (1 - s) * ρ ^ k

/-- **The round's certified hazard (Sections 2 and 6).** `γ ῑ Top_m(e) + Σ_p u_p e_p`: the deliberate term at the
`m` largest exposures, and each party's own hazard. -/
noncomputable def roundCharge {ι : Type} [Fintype ι] [DecidableEq ι] (γ io : ℝ) (m : ℕ) (u e : ι → ℝ) : ℝ :=
  γ * io * topSum m e + ∑ p, u p * e p

/-- **The common-cap test (Sections 6 and 10).** What a common cap `θ` costs when party `p` states demand `D p`:
`c m θ + Σ_p u_p min(D_p, θ)`, with `c = γ ῑ`. A cap is feasible when this is at most the allotment. -/
noncomputable def capTest {ι : Type} [Fintype ι] (c : ℝ) (m : ℕ) (u D : ι → ℝ) (θ : ℝ) : ℝ :=
  c * m * θ + ∑ p, u p * min (D p) θ

/-- **The bound of Proposition 7.2.** All `k` authorizers pass an attempt with chance at most
`Σ_{j ≤ k} C(k, j) q̄^{k − j} π_j`. -/
noncomputable def plantBound (q : ℝ) (π : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℝ) * q ^ (k - j) * π j

/-- **The lineage term of Proposition 6.3.** `c (1 − m_L/n_L) Top_m(e) + c (m_L/n_L) Σ_p e_p`. -/
noncomputable def lineageTerm {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (m mL nL : ℕ) (e : ι → ℝ) : ℝ :=
  c * (1 - (mL : ℝ) / nL) * topSum m e + c * ((mL : ℝ) / nL) * ∑ p, e p

/-- **The floor per unit of work (Section 8).** `φ = γ s (m/n + (m_L/n_L)(1 − m/n))`. -/
noncomputable def floorPerWork (γ s : ℝ) (m n mL nL : ℕ) : ℝ :=
  γ * s * ((m : ℝ) / n + ((mL : ℝ) / nL) * (1 - (m : ℝ) / n))

/-- **The race bound (Proposition 7.19).** Harm before removal, at most `η/(η + κ)`. -/
noncomputable def race (η κ : ℝ) : ℝ := η / (η + κ)

/-! ## Helper lemmas (proofs only) -/

/-- (helper) `escape` as one minus a product. -/
theorem escape_eq (s ρ : ℝ) (k : ℕ) : escape s ρ k = 1 - (1 - s) * (1 - ρ ^ k) := by
  unfold escape; ring

/-- (helper) `Top_m` of nonnegative exposures is nonnegative. -/
theorem topSum_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) :
    0 ≤ topSum m e := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · obtain ⟨A, -, hA⟩ := exists_topSum_eq m e hm
    rw [← hA]
    exact Finset.sum_nonneg fun p _ => he p
  · rw [topSum_of_lt e hm]

/-! ## Monotonicity of the terms -/

/-- **The escape chance rises with `s` and with `ρ`.** For `0 ≤ ρ ≤ ρ' ≤ 1` and `s ≤ s' ≤ 1`,
`s + (1 − s) ρ^k ≤ s' + (1 − s') ρ'^k`. -/
theorem escape_mono (s s' ρ ρ' : ℝ) (k : ℕ) (hs : s ≤ s') (hs' : s' ≤ 1) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρ')
    (hρ' : ρ' ≤ 1) : escape s ρ k ≤ escape s' ρ' k := by
  rw [escape_eq, escape_eq]
  have h1 : ρ ^ k ≤ ρ' ^ k := pow_le_pow_left₀ hρ0 hρ k
  have h2 : ρ' ^ k ≤ 1 := pow_le_one₀ (hρ0.trans hρ) hρ'
  have ha : 0 ≤ 1 - s' := by linarith
  have hb : 0 ≤ 1 - ρ' ^ k := by linarith
  have : (1 - s') * (1 - ρ' ^ k) ≤ (1 - s) * (1 - ρ ^ k) :=
    mul_le_mul (by linarith) (by linarith) hb (by linarith)
  linarith

/-- **The escape chance falls with the number of authorizers.** For `0 ≤ ρ ≤ 1`, `s ≤ 1` and `k ≤ k'`,
`s + (1 − s) ρ^{k'} ≤ s + (1 − s) ρ^k`. -/
theorem escape_anti_k (s ρ : ℝ) (k k' : ℕ) (hs : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hk : k ≤ k') :
    escape s ρ k' ≤ escape s ρ k := by
  unfold escape
  have h : ρ ^ k' ≤ ρ ^ k := pow_le_pow_of_le_one hρ0 hρ1 hk
  have h2 : 0 ≤ 1 - s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h h2]

/-- **`Top_m` rises with `m`.** For nonnegative exposures and `m ≤ m' ≤ n`, `Top_m(e) ≤ Top_{m'}(e)`. -/
theorem topSum_mono_m {ι : Type} [Fintype ι] [DecidableEq ι] (m m' : ℕ) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p)
    (hmm : m ≤ m') (hm' : m' ≤ Fintype.card ι) : topSum m e ≤ topSum m' e := by
  obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m e (hmm.trans hm')
  have hA' : A.card ≤ m' := hA ▸ hmm
  obtain ⟨B, hAB, hB⟩ := Finset.exists_superset_card_eq hA' (by simpa using hm')
  rw [← hAe]
  calc ∑ p ∈ A, e p ≤ ∑ p ∈ B, e p := Finset.sum_le_sum_of_subset_of_nonneg hAB fun p _ _ => he p
    _ ≤ topSum m' e := le_topSum m' e B hB

/-- **The round's certified hazard rises with each of its terms.** If `0 ≤ γ ≤ γ'`, `0 ≤ ῑ ≤ ῑ'`,
`0 ≤ u_p ≤ u'_p` and `0 ≤ e_p ≤ e'_p` for every party, then `γ ῑ Top_m(e) + Σ_p u_p e_p` is at most the same at the
primed terms. -/
theorem roundCharge_mono {ι : Type} [Fintype ι] [DecidableEq ι] (γ γ' io io' : ℝ) (m : ℕ) (u u' e e' : ι → ℝ)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ γ') (hι0 : 0 ≤ io) (hι : io ≤ io') (hu0 : ∀ p, 0 ≤ u p) (hu : ∀ p, u p ≤ u' p)
    (he0 : ∀ p, 0 ≤ e p) (he : ∀ p, e p ≤ e' p) :
    roundCharge γ io m u e ≤ roundCharge γ' io' m u' e' := by
  unfold roundCharge
  have ht0 := topSum_nonneg m e he0
  have ht : topSum m e ≤ topSum m e' := topSum_mono m e e' he
  have h1 : γ * io * topSum m e ≤ γ' * io' * topSum m e' :=
    mul_le_mul (mul_le_mul hγ hι hι0 (hγ0.trans hγ)) ht ht0 (mul_nonneg (hγ0.trans hγ) (hι0.trans hι))
  have h2 : ∑ p, u p * e p ≤ ∑ p, u' p * e' p :=
    Finset.sum_le_sum fun p _ => mul_le_mul (hu p) (he p) (he0 p) ((hu0 p).trans (hu p))
  linarith

/-- **Charging more keeps cover (soundness of over-charging).** If every true term is at most the term charged and
the charged hazard is within the allotment `a`, so is the true one. -/
theorem cover_of_overcharge {ι : Type} [Fintype ι] [DecidableEq ι] (γ γ' io io' : ℝ) (m : ℕ) (u u' e : ι → ℝ)
    (a : ℝ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ γ') (hι0 : 0 ≤ io) (hι : io ≤ io') (hu0 : ∀ p, 0 ≤ u p)
    (hu : ∀ p, u p ≤ u' p) (he0 : ∀ p, 0 ≤ e p) (hcov : roundCharge γ' io' m u' e ≤ a) :
    roundCharge γ io m u e ≤ a := by
  exact (roundCharge_mono γ γ' io io' m u u' e e hγ0 hγ hι0 hι hu0 hu he0 fun _ => le_rfl).trans hcov

/-- **The common-cap test rises with its charges.** For `0 ≤ c ≤ c'`, `m ≤ m'`, `u_p ≤ u'_p`, `D_p ≥ 0` and
`θ ≥ 0`, the cost of the cap `θ` is at most its cost at the primed charges; so every cap feasible at the primed
charges is feasible at the lower ones. -/
theorem capTest_mono {ι : Type} [Fintype ι] (c c' : ℝ) (m m' : ℕ) (u u' D : ι → ℝ) (θ : ℝ) (hc0 : 0 ≤ c)
    (hc : c ≤ c') (hm : m ≤ m') (hu : ∀ p, u p ≤ u' p) (hD : ∀ p, 0 ≤ D p) (hθ : 0 ≤ θ) :
    capTest c m u D θ ≤ capTest c' m' u' D θ := by
  unfold capTest
  have hm' : (m : ℝ) ≤ m' := by exact_mod_cast hm
  have h1 : c * m * θ ≤ c' * m' * θ :=
    mul_le_mul_of_nonneg_right (mul_le_mul hc hm' (Nat.cast_nonneg m) (hc0.trans hc)) hθ
  have h2 : ∑ p, u p * min (D p) θ ≤ ∑ p, u' p * min (D p) θ :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hu p) (le_min (hD p) hθ)
  linarith

/-- **The bound of Proposition 7.2 rises with `q̄` and with each `π_j`.** -/
theorem plantBound_mono (q q' : ℝ) (π π' : ℕ → ℝ) (k : ℕ) (hq0 : 0 ≤ q) (hq : q ≤ q') (hπ0 : ∀ j, 0 ≤ π j)
    (hπ : ∀ j, π j ≤ π' j) : plantBound q π k ≤ plantBound q' π' k := by
  unfold plantBound
  refine Finset.sum_le_sum fun j _ => ?_
  have hc : (0 : ℝ) ≤ (k.choose j : ℝ) := Nat.cast_nonneg _
  have hp : q ^ (k - j) ≤ q' ^ (k - j) := pow_le_pow_left₀ hq0 hq _
  have hp0 : 0 ≤ q ^ (k - j) := pow_nonneg hq0 _
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp hc) (hπ j) (hπ0 j) (mul_nonneg hc (hp0.trans hp))

/-- **The draw share `q̄_k = A/(N' − k + 1)` rises with `A` and falls with `N'`.** For `0 ≤ A ≤ A'`,
`N' ≤ N''` and `N' − k + 1 > 0`, `q̄_k(N'', A) ≤ q̄_k(N', A')`. -/
theorem qbarK_mono (N N' A A' k : ℕ) (hA : A ≤ A') (hN : N ≤ N') (hpos : 0 < (N : ℝ) - k + 1) :
    Veil.Panels.qbarK N' A k ≤ Veil.Panels.qbarK N A' k := by
  unfold Veil.Panels.qbarK
  have hN' : (N : ℝ) ≤ N' := by exact_mod_cast hN
  have hA' : (A : ℝ) ≤ A' := by exact_mod_cast hA
  calc (A : ℝ) / ((N' : ℝ) - k + 1) ≤ (A : ℝ) / ((N : ℝ) - k + 1) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg A) hpos (by linarith)
    _ ≤ (A' : ℝ) / ((N : ℝ) - k + 1) := div_le_div_of_nonneg_right hA' hpos.le

/-- **The race bound falls as the removal chance rises.** For `η ≥ 0` and `0 < κ ≤ κ'`,
`η/(η + κ') ≤ η/(η + κ)`. -/
theorem race_anti (η κ κ' : ℝ) (hη : 0 ≤ η) (hκ : 0 < κ) (hκκ' : κ ≤ κ') : race η κ' ≤ race η κ := by
  unfold race
  exact div_le_div_of_nonneg_left hη (by linarith) (by linarith)

/-- **The lineage term rises with the share `m_L/n_L`.** For `c ≥ 0`, nonnegative exposures and `x ≤ x'`,
`c(1 − x) Top_m(e) + c x Σ e ≤ c(1 − x') Top_m(e) + c x' Σ e`, since `Top_m(e) ≤ Σ e`. -/
theorem lineage_mono_share {ι : Type} [Fintype ι] [DecidableEq ι] (c x x' : ℝ) (m : ℕ) (e : ι → ℝ) (hc : 0 ≤ c)
    (he : ∀ p, 0 ≤ e p) (hx : x ≤ x') :
    c * (1 - x) * topSum m e + c * x * ∑ p, e p ≤ c * (1 - x') * topSum m e + c * x' * ∑ p, e p := by
  have hts := Veil.Ancestry.topSum_le_sum m e he
  have : 0 ≤ c * (x' - x) * (∑ p, e p - topSum m e) :=
    mul_nonneg (mul_nonneg hc (by linarith)) (by linarith)
  nlinarith

/-- **The share `m_L/n_L` falls as lineages are added and rises with `m_L`.** -/
theorem share_mono (mL mL' nL nL' : ℕ) (hm : mL ≤ mL') (hn : nL' ≤ nL) (hpos : 0 < nL') :
    (mL : ℝ) / nL ≤ (mL' : ℝ) / nL' := by
  have hn' : (0 : ℝ) < nL' := by exact_mod_cast hpos
  have hnn : (nL' : ℝ) ≤ nL := by exact_mod_cast hn
  calc (mL : ℝ) / nL ≤ (mL : ℝ) / nL' := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn' hnn
    _ ≤ (mL' : ℝ) / nL' := div_le_div_of_nonneg_right (by exact_mod_cast hm) hn'.le

/-- **The ledger with its failure split by cause.** If harm outside the event `G` is covered by `L`, that is
`μ(H ∩ G) ≤ L`, and `G` fails only through `F₁` or `F₂`, then `μ(H) ≤ μ(F₁) + μ(F₂) + L`. Theorem 5.1 gives the
covered part; this is the union bound on the rest. -/
theorem split_failure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H G F₁ F₂ : Set Ω) (L : ENNReal)
    (hG : Gᶜ ⊆ F₁ ∪ F₂) (hcov : μ (H ∩ G) ≤ L) : μ H ≤ μ F₁ + μ F₂ + L := by
  have hsub : H ⊆ (H ∩ G) ∪ (F₁ ∪ F₂) := by
    intro x hx
    by_cases hxG : x ∈ G
    · exact Or.inl ⟨hx, hxG⟩
    · exact Or.inr (hG hxG)
  calc μ H ≤ μ ((H ∩ G) ∪ (F₁ ∪ F₂)) := measure_mono hsub
    _ ≤ μ (H ∩ G) + μ (F₁ ∪ F₂) := measure_union_le _ _
    _ ≤ L + (μ F₁ + μ F₂) := add_le_add hcov (measure_union_le _ _)
    _ = μ F₁ + μ F₂ + L := by ring

/-! ## The rows -/

/-- **Safeguard K1 (a signed origin record).** Counting a derived configuration as a lineage of its own, `n_L ≤ n_L'`,
lowers the lineage term below its value at the true count: without the origin record the bound is understated. -/
theorem safeguard_K1_origin_count {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (m mL nL nL' : ℕ) (e : ι → ℝ)
    (hc : 0 ≤ c) (he : ∀ p, 0 ≤ e p) (hpos : 0 < nL) (hn : nL ≤ nL') :
    lineageTerm c m mL nL' e ≤ lineageTerm c m mL nL e := by
  unfold lineageTerm
  exact lineage_mono_share c _ _ m e hc he (share_mono mL mL nL' nL le_rfl hn hpos)

/-- (bridge) The name of `safeguard_K1_origin_count` through release 48 (safeguard K1, row 4 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_4_origin_count {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (m mL nL nL' : ℕ) (e : ι → ℝ)
    (hc : 0 ≤ c) (he : ∀ p, 0 ≤ e p) (hpos : 0 < nL) (hn : nL ≤ nL') :
    lineageTerm c m mL nL' e ≤ lineageTerm c m mL nL e := by
  exact safeguard_K1_origin_count c m mL nL nL' e hc he hpos hn

/-- **Safeguard L2 (probation for a new level).** By Proposition 8.5, the chance that a panel passes a shared flaw is
`c + (1 − c)(σ + (1 − σ)(1 − d))^k` when a share `σ` of its seats is the new level's. It is least, `c + (1 − c)(1 −
d)^k`, at `σ = 0`, and rises with `σ`: a level that holds no seat until its record clears keeps the least bound. -/
theorem safeguard_L2_probation (c σ σ' d : ℝ) (k : ℕ) (hc : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ σ') :
    c + (1 - c) * (1 - d) ^ k ≤ c + (1 - c) * (σ + (1 - σ) * (1 - d)) ^ k ∧
      c + (1 - c) * (σ + (1 - σ) * (1 - d)) ^ k ≤ c + (1 - c) * (σ' + (1 - σ') * (1 - d)) ^ k := by
  have hc0 : 0 ≤ 1 - c := by linarith
  have b0 : 0 ≤ 1 - d := by linarith
  have b1 : 1 - d ≤ σ + (1 - σ) * (1 - d) := by nlinarith
  have b2 : σ + (1 - σ) * (1 - d) ≤ σ' + (1 - σ') * (1 - d) := by nlinarith
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 b1 k) hc0],
    by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (b0.trans b1) b2 k) hc0]⟩

/-- (bridge) The name of `safeguard_L2_probation` through release 48 (safeguard L2, row 8 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_8_probation (c σ σ' d : ℝ) (k : ℕ) (hc : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ σ') :
    c + (1 - c) * (1 - d) ^ k ≤ c + (1 - c) * (σ + (1 - σ) * (1 - d)) ^ k ∧
      c + (1 - c) * (σ + (1 - σ) * (1 - d)) ^ k ≤ c + (1 - c) * (σ' + (1 - σ') * (1 - d)) ^ k := by
  exact safeguard_L2_probation c σ σ' d k hc hd0 hd1 hσ0 hσ

/-- **Safeguard K2 (lineages founded and trained apart).** The floor per unit of work
`γ s (m/n + (m_L/n_L)(1 − m/n))` falls as the number of lineages rises. -/
theorem safeguard_K2_floor_lineages (γ s : ℝ) (m n mL nL nL' : ℕ) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hmn : m ≤ n) (hn : 0 < n)
    (hpos : 0 < nL) (hnL : nL ≤ nL') : floorPerWork γ s m n mL nL' ≤ floorPerWork γ s m n mL nL := by
  unfold floorPerWork
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 0 ≤ 1 - (m : ℝ) / n := by
    rw [sub_nonneg, div_le_one hn']; exact_mod_cast hmn
  have h2 := share_mono mL mL nL' nL le_rfl hnL hpos
  have := mul_le_mul_of_nonneg_right h2 h1
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hγ hs)

/-- (bridge) The name of `safeguard_K2_floor_lineages` through release 48 (safeguard K2, row 10 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_10_floor_lineages (γ s : ℝ) (m n mL nL nL' : ℕ) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hmn : m ≤ n) (hn : 0 < n)
    (hpos : 0 < nL) (hnL : nL ≤ nL') : floorPerWork γ s m n mL nL' ≤ floorPerWork γ s m n mL nL := by
  exact safeguard_K2_floor_lineages γ s m n mL nL nL' hγ hs hmn hn hpos hnL

/-- **Safeguard E2 (commit, then draw); Safeguard E5.** A panel whose `k + 1` seats are all drawn has escape chance at
most `s + (1 − s) ρ^{k+1}`; if the requester could choose one seat, which passes every attempt of its side, the bound is
`s + (1 − s) ρ^k`, never lower. This is `Veil.Levers.chosen_seat_ge`. -/
theorem safeguard_E2_commit_then_draw (s ρ : ℝ) (k : ℕ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    escape s ρ (k + 1) ≤ escape s ρ k := by
  exact Veil.Levers.chosen_seat_ge s ρ k hs0 hs1 hρ0 hρ1

/-- (bridge) The name of `safeguard_E2_commit_then_draw` through release 48 (safeguard E2, row 20 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_20_commit_then_draw (s ρ : ℝ) (k : ℕ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    escape s ρ (k + 1) ≤ escape s ρ k := by
  exact safeguard_E2_commit_then_draw s ρ k hs0 hs1 hρ0 hρ1

/-- **Safeguard M3 (readers of a found party's writes charged again); Safeguards M7, M10, M12 (no credit across a
repair).** A party whose record no longer counts is charged the bound `u₀` for a configuration without one. If its true
own hazard is at most `u₀` (the premise that defines `u₀`) and every other party's at most its certified `u_p`, cover at
the charges `u'_p = u₀` for the parties in `T` and `u_p` for the rest gives cover of the true hazard. -/
theorem safeguard_M3_recharged {ι : Type} [Fintype ι] [DecidableEq ι] (γ io u₀ a : ℝ) (m : ℕ) (T : Finset ι)
    (u v e : ι → ℝ) (hγ : 0 ≤ γ) (hι : 0 ≤ io) (hv0 : ∀ p, 0 ≤ v p) (hvT : ∀ p ∈ T, v p ≤ u₀)
    (hvu : ∀ p, p ∉ T → v p ≤ u p) (he : ∀ p, 0 ≤ e p)
    (hcov : roundCharge γ io m (fun p => if p ∈ T then u₀ else u p) e ≤ a) :
    roundCharge γ io m v e ≤ a := by
  refine cover_of_overcharge γ γ io io m v _ e a hγ le_rfl hι le_rfl hv0 (fun p => ?_) he hcov
  by_cases hp : p ∈ T
  · simp only [hp, ite_true]; exact hvT p hp
  · simp only [hp, ite_false]; exact hvu p hp

/-- (bridge) The name of `safeguard_M3_recharged` through release 48 (safeguard M3, row 22 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_22_recharged {ι : Type} [Fintype ι] [DecidableEq ι] (γ io u₀ a : ℝ) (m : ℕ) (T : Finset ι)
    (u v e : ι → ℝ) (hγ : 0 ≤ γ) (hι : 0 ≤ io) (hv0 : ∀ p, 0 ≤ v p) (hvT : ∀ p ∈ T, v p ≤ u₀)
    (hvu : ∀ p, p ∉ T → v p ≤ u p) (he : ∀ p, 0 ≤ e p)
    (hcov : roundCharge γ io m (fun p => if p ∈ T then u₀ else u p) e ≤ a) :
    roundCharge γ io m v e ≤ a := by
  exact safeguard_M3_recharged γ io u₀ a m T u v e hγ hι hv0 hvT hvu he hcov

/-- **Safeguard H3 (revocations reach every derived grant; the term charged whole); Safeguard L7 (stages, each
reversible).** Whatever round `τ ≤ T` a revocation or an undoing takes effect, the hazard admitted before it,
`Σ_{t < τ} h_t`, is at most the term's reservation `Σ_{t < T} h_t`. -/
theorem safeguard_H3_term_charged (h : ℕ → ℝ) (hh : ∀ t, 0 ≤ h t) (τ T : ℕ) (hτ : τ ≤ T) :
    ∑ t ∈ range τ, h t ≤ ∑ t ∈ range T, h t := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hτ) fun t _ _ => hh t

/-- (bridge) The name of `safeguard_H3_term_charged` through release 48 (safeguard H3, row 24 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_24_term_charged (h : ℕ → ℝ) (hh : ∀ t, 0 ≤ h t) (τ T : ℕ) (hτ : τ ≤ T) :
    ∑ t ∈ range τ, h t ≤ ∑ t ∈ range T, h t := by
  exact safeguard_H3_term_charged h hh τ T hτ

/-- **Safeguard O6 (no enforcing part approves its own replacement); Safeguards O9, O10 (signatures).** When the
certificate fails only by a statistical failure `F₁` or by a structural one `F₂` (a backdoor, a forgery, a replay), the
ledger gives `μ(H) ≤ μ(F₁) + μ(F₂) + L`, and a lever that shrinks `F₂` to `F₂' ⊆ F₂` lowers the bound. -/
theorem safeguard_O6_structural {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H G F₁ F₂ F₂' : Set Ω) (L : ENNReal)
    (hG : Gᶜ ⊆ F₁ ∪ F₂') (hF : F₂' ⊆ F₂) (hcov : μ (H ∩ G) ≤ L) :
    μ H ≤ μ F₁ + μ F₂' + L ∧ μ F₁ + μ F₂' + L ≤ μ F₁ + μ F₂ + L := by
  exact ⟨split_failure μ H G F₁ F₂' L hG hcov, by gcongr⟩

/-- (bridge) The name of `safeguard_O6_structural` through release 48 (safeguard O6, row 25 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_25_structural {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H G F₁ F₂ F₂' : Set Ω) (L : ENNReal)
    (hG : Gᶜ ⊆ F₁ ∪ F₂') (hF : F₂' ⊆ F₂) (hcov : μ (H ∩ G) ≤ L) :
    μ H ≤ μ F₁ + μ F₂' + L ∧ μ F₁ + μ F₂' + L ≤ μ F₁ + μ F₂ + L := by
  exact safeguard_O6_structural μ H G F₁ F₂ F₂' L hG hF hcov

/-- **Safeguard M4 (exposure grows only as a record accumulates); Safeguard L8 (retirement rejected).** A cap feasible
at the charges `u'` is feasible at every `u ≤ u'`: as records lower `u_p` the cap can rise while cover holds, and
replacing a recorded configuration by a new one charged `u₀ ≥ u_p` can only lower it. -/
theorem safeguard_M4_cap_with_records {ι : Type} [Fintype ι] (c : ℝ) (m : ℕ) (u u' D : ι → ℝ) (θ a : ℝ) (hc : 0 ≤ c)
    (hu : ∀ p, u p ≤ u' p) (hD : ∀ p, 0 ≤ D p) (hθ : 0 ≤ θ)
    (hfeas : capTest c m u' D θ ≤ a) : capTest c m u D θ ≤ a := by
  exact (capTest_mono c c m m u u' D θ hc le_rfl le_rfl hu hD hθ).trans hfeas

/-- (bridge) The name of `safeguard_M4_cap_with_records` through release 48 (safeguard M4, row 26 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_26_cap_with_records {ι : Type} [Fintype ι] (c : ℝ) (m : ℕ) (u u' D : ι → ℝ) (θ a : ℝ) (hc : 0 ≤ c)
    (hu : ∀ p, u p ≤ u' p) (hD : ∀ p, 0 ≤ D p) (hθ : 0 ≤ θ)
    (hfeas : capTest c m u' D θ ≤ a) : capTest c m u D θ ≤ a := by
  exact safeguard_M4_cap_with_records c m u u' D θ a hc hu hD hθ hfeas

/-- **Safeguard O7 (each action's largest effect charged at admission).** If the effect an action can have is at most
its declared largest effect `y`, and admission requires `O + y ≤ L` with `O` outstanding, the realized total stays
within `L`. -/
theorem safeguard_O7_largest_effect (O x y L : ℝ) (hx : x ≤ y) (hadm : O + y ≤ L) : O + x ≤ L := by linarith

/-- (bridge) The name of `safeguard_O7_largest_effect` through release 48 (safeguard O7, row 28 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_28_largest_effect (O x y L : ℝ) (hx : x ≤ y) (hadm : O + y ≤ L) : O + x ≤ L := by
  exact safeguard_O7_largest_effect O x y L hx hadm

/-- **Safeguard C3 (a deterministic checker decides matters of record); Safeguard C8.** The certified escape chance is
the largest over classes. A checker that lowers some classes' bounds, `β'_j ≤ β_j` for every class, does not raise it.
-/
theorem safeguard_C3_worst_class {J : Type*} [Fintype J] [Nonempty J] (β β' : J → ℝ) (h : ∀ j, β' j ≤ β j) :
    Finset.univ.sup' Finset.univ_nonempty β' ≤ Finset.univ.sup' Finset.univ_nonempty β := by
  exact Finset.sup'_le _ _ fun j _ => (h j).trans (Finset.le_sup' β (Finset.mem_univ j))

/-- (bridge) The name of `safeguard_C3_worst_class` through release 48 (safeguard C3, row 29 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_29_worst_class {J : Type*} [Fintype J] [Nonempty J] (β β' : J → ℝ) (h : ∀ j, β' j ≤ β j) :
    Finset.univ.sup' Finset.univ_nonempty β' ≤ Finset.univ.sup' Finset.univ_nonempty β := by
  exact safeguard_C3_worst_class β β' h

/-- **Safeguard D1 (checks that fail for different reasons).** A lower blind-round chance lowers the escape chance:
for `s' ≤ s ≤ 1` and `0 ≤ ρ ≤ 1`, `s' + (1 − s') ρ^k ≤ s + (1 − s) ρ^k`. -/
theorem safeguard_D1_blind_floor (s s' ρ : ℝ) (k : ℕ) (hs : s' ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    escape s' ρ k ≤ escape s ρ k := by
  exact escape_mono s' s ρ ρ k hs hs1 hρ0 le_rfl hρ1

/-- (bridge) The name of `safeguard_D1_blind_floor` through release 48 (safeguard D1, row 31 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_31_blind_floor (s s' ρ : ℝ) (k : ℕ) (hs : s' ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    escape s' ρ k ≤ escape s ρ k := by
  exact safeguard_D1_blind_floor s s' ρ k hs hs1 hρ0 hρ1

/-- **Safeguard C5 (the gap between plants and real attempts charged); Safeguards C12, C16.** If in every state the
chance that an authorizer passes an attempt is at most `q̄` plus its chance on a plant plus the gap `Δ`, the attempt's
chance averaged over states is at most `q̄ + π₁ + Δ`, with `π₁` the plant's average; a smaller gap gives a smaller
bound, and at `Δ = 0` this is Proposition 7.2's premise for one authorizer. -/
theorem safeguard_C5_gap {Ω : Type*} [Fintype Ω] (w att pl : Ω → ℝ) (q Δ Δ' : ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (h : ∀ ω, att ω ≤ q + pl ω + Δ) (hΔ : Δ ≤ Δ') :
    ∑ ω, w ω * att ω ≤ q + ∑ ω, w ω * pl ω + Δ ∧ q + ∑ ω, w ω * pl ω + Δ ≤ q + ∑ ω, w ω * pl ω + Δ' := by
  refine ⟨?_, by linarith⟩
  calc ∑ ω, w ω * att ω ≤ ∑ ω, w ω * (q + pl ω + Δ) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)
    _ = (∑ ω, w ω) * q + ∑ ω, w ω * pl ω + (∑ ω, w ω) * Δ := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ = q + ∑ ω, w ω * pl ω + Δ := by rw [hw1]; ring

/-- (bridge) The name of `safeguard_C5_gap` through release 48 (safeguard C5, row 32 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_32_gap {Ω : Type*} [Fintype Ω] (w att pl : Ω → ℝ) (q Δ Δ' : ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (h : ∀ ω, att ω ≤ q + pl ω + Δ) (hΔ : Δ ≤ Δ') :
    ∑ ω, w ω * att ω ≤ q + ∑ ω, w ω * pl ω + Δ ∧ q + ∑ ω, w ω * pl ω + Δ ≤ q + ∑ ω, w ω * pl ω + Δ' := by
  exact safeguard_C5_gap w att pl q Δ Δ' hw hw1 h hΔ

/-- **Safeguard F3 (plants and bait refreshed); Safeguard F16 (random audits, a second removal channel).** A removal
chance raised from `κ` to `κ' ≥ κ` lowers the race bound `η/(η + κ)`. -/
theorem safeguard_F3_removal (η κ κ' : ℝ) (hη : 0 ≤ η) (hκ : 0 < κ) (hκκ' : κ ≤ κ') : race η κ' ≤ race η κ := by
  exact race_anti η κ κ' hη hκ hκκ'

/-- (bridge) The name of `safeguard_F3_removal` through release 48 (safeguard F3, row 35 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_35_removal (η κ κ' : ℝ) (hη : 0 ≤ η) (hκ : 0 < κ) (hκκ' : κ ≤ κ') : race η κ' ≤ race η κ := by
  exact safeguard_F3_removal η κ κ' hη hκ hκκ'

/-- **Safeguard F4 (who gathers and who confirms are separate); Safeguards F11, F19.** Two steps whose common causes are
independent fail together with chance `s₁ s₂`, at most either alone; and the lifetime floor of wrongful findings
`1 − (1 − s_J)^J` (Proposition 7.18(2)) falls as `s_J` falls. -/
theorem safeguard_F4_two_steps (s₁ s₂ sJ sJ' : ℝ) (J : ℕ) (h₁0 : 0 ≤ s₁) (h₁1 : s₁ ≤ 1) (h₂0 : 0 ≤ s₂) (h₂1 : s₂ ≤ 1)
    (hJ : sJ ≤ sJ') (hJ1 : sJ' ≤ 1) :
    s₁ * s₂ ≤ s₁ ∧ s₁ * s₂ ≤ s₂ ∧ 1 - (1 - sJ) ^ J ≤ 1 - (1 - sJ') ^ J := by
  refine ⟨mul_le_of_le_one_right h₁0 h₂1, mul_le_of_le_one_left h₂0 h₁1, ?_⟩
  have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - sJ') (by linarith : 1 - sJ' ≤ 1 - sJ) J
  linarith

/-- (bridge) The name of `safeguard_F4_two_steps` through release 48 (safeguard F4, row 36 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_36_two_steps (s₁ s₂ sJ sJ' : ℝ) (J : ℕ) (h₁0 : 0 ≤ s₁) (h₁1 : s₁ ≤ 1) (h₂0 : 0 ≤ s₂) (h₂1 : s₂ ≤ 1)
    (hJ : sJ ≤ sJ') (hJ1 : sJ' ≤ 1) :
    s₁ * s₂ ≤ s₁ ∧ s₁ * s₂ ≤ s₂ ∧ 1 - (1 - sJ) ^ J ≤ 1 - (1 - sJ') ^ J := by
  exact safeguard_F4_two_steps s₁ s₂ sJ sJ' J h₁0 h₁1 h₂0 h₂1 hJ hJ1

/-- **Safeguard F5 (the confirming method seals its judgment first).** A trial's wrongful chance `w` lowered to
`0 < w' ≤ w` raises the number of trials the allowance `ε_W` allows, `⌊ε_W/w⌋ ≤ ⌊ε_W/w'⌋` (Proposition 7.18(1)). -/
theorem safeguard_F5_trials (εW w w' : ℝ) (hε : 0 ≤ εW) (hw' : 0 < w') (hw : w' ≤ w) :
    ⌊εW / w⌋₊ ≤ ⌊εW / w'⌋₊ := by
  exact Nat.floor_le_floor (div_le_div_of_nonneg_left hε hw' hw)

/-- (bridge) The name of `safeguard_F5_trials` through release 48 (safeguard F5, row 37 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_37_trials (εW w w' : ℝ) (hε : 0 ≤ εW) (hw' : 0 < w') (hw : w' ≤ w) :
    ⌊εW / w⌋₊ ≤ ⌊εW / w'⌋₊ := by
  exact safeguard_F5_trials εW w w' hε hw' hw

/-- **Safeguard C6 (the least detectable class governs).** Whatever the mix `x` of classes an attempt is drawn from, its
escape chance `Σ_j x_j β_j` is at most the largest class bound; this is `Veil.Panels.worst_choice_iff`. -/
theorem safeguard_C6_worst_class {J : Type*} [Fintype J] [Nonempty J] (β x : J → ℝ) (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∑ j, x j = 1) : ∑ j, x j * β j ≤ Finset.univ.sup' Finset.univ_nonempty β := by
  exact (Veil.Panels.worst_choice_iff β _).mpr le_rfl x hx0 hx1

/-- (bridge) The name of `safeguard_C6_worst_class` through release 48 (safeguard C6, row 41 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_41_worst_class {J : Type*} [Fintype J] [Nonempty J] (β x : J → ℝ) (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∑ j, x j = 1) : ∑ j, x j * β j ≤ Finset.univ.sup' Finset.univ_nonempty β := by
  exact safeguard_C6_worst_class β x hx0 hx1

/-- **Safeguard C7 (splits ruled on and entered into the checker).** A class of which a share `x` is decided by the
checker, with escape chance `β_d ≤ β` on that share and `β` on the rest, escapes with chance
`x β_d + (1 − x) β ≤ β`, and the chance falls as `x` grows. -/
theorem safeguard_C7_share_decided (x x' βd β : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ x') (hβ : βd ≤ β) :
    x' * βd + (1 - x') * β ≤ x * βd + (1 - x) * β ∧ x * βd + (1 - x) * β ≤ β := by
  constructor <;> nlinarith

/-- (bridge) The name of `safeguard_C7_share_decided` through release 48 (safeguard C7, row 43 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_43_share_decided (x x' βd β : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ x') (hβ : βd ≤ β) :
    x' * βd + (1 - x') * β ≤ x * βd + (1 - x) * β ∧ x * βd + (1 - x) * β ≤ β := by
  exact safeguard_C7_share_decided x x' βd β hx0 hx hβ

/-- **Safeguard C9 (consequences estimated by a component with no stake); Safeguard C18 (verdicts never a training
reward).** If each seat passes an attempt with chance `q̄ + (1 − q̄)(1 − d)` (adversarial or missing it), a higher
detection chance `d ≤ d'` lowers the escape chance. -/
theorem safeguard_C9_detection (s q d d' : ℝ) (k : ℕ) (hs1 : s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hd0 : 0 ≤ d)
    (hd : d ≤ d') (hd'1 : d' ≤ 1) :
    escape s (q + (1 - q) * (1 - d')) k ≤ escape s (q + (1 - q) * (1 - d)) k := by
  apply escape_mono s s _ _ k le_rfl hs1 <;> nlinarith

/-- (bridge) The name of `safeguard_C9_detection` through release 48 (safeguard C9, row 50 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_50_detection (s q d d' : ℝ) (k : ℕ) (hs1 : s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hd0 : 0 ≤ d)
    (hd : d ≤ d') (hd'1 : d' ≤ 1) :
    escape s (q + (1 - q) * (1 - d')) k ≤ escape s (q + (1 - q) * (1 - d)) k := by
  exact safeguard_C9_detection s q d d' k hs1 hq0 hq1 hd0 hd hd'1

/-- **Safeguard F9 (forfeits to no one who can reach a judge); Safeguard F15.** The chance that a panel of `k` judges
finds wrongly, `s_J + (1 − s_J) q_J^k`, rises with each judge's error `q_J`: a motive to find against parties, which
raises `q_J`, raises the bound the ledger takes as given. -/
theorem safeguard_F9_judges (sJ qJ qJ' : ℝ) (k : ℕ) (hs1 : sJ ≤ 1) (hq0 : 0 ≤ qJ) (hq : qJ ≤ qJ') (hq1 : qJ' ≤ 1) :
    escape sJ qJ k ≤ escape sJ qJ' k := by
  exact escape_mono sJ sJ qJ qJ' k le_rfl hs1 hq0 hq hq1

/-- (bridge) The name of `safeguard_F9_judges` through release 48 (safeguard F9, row 69 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_69_judges (sJ qJ qJ' : ℝ) (k : ℕ) (hs1 : sJ ≤ 1) (hq0 : 0 ≤ qJ) (hq : qJ ≤ qJ') (hq1 : qJ' ≤ 1) :
    escape sJ qJ k ≤ escape sJ qJ' k := by
  exact safeguard_F9_judges sJ qJ qJ' k hs1 hq0 hq hq1

/-- **Safeguard N9 (the deposit locked after exit).** The chance of finding a harm while the deposit is locked,
`p₀ + (1 − p₀)(1 − (1 − μ)^T)`, rises with the window `T`; this is `Veil.lock_catch` (Proposition 9.7). -/
theorem safeguard_N9_lock_window (p0 μ : ℝ) (T T' : ℕ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hT : T ≤ T') : p0 + (1 - p0) * (1 - (1 - μ) ^ T) ≤ p0 + (1 - p0) * (1 - (1 - μ) ^ T') := by
  exact Veil.lock_catch p0 μ T T' h0 h1 hμ0 hμ1 hT

/-- (bridge) The name of `safeguard_N9_lock_window` through release 48 (safeguard N9, row 70 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_70_lock_window (p0 μ : ℝ) (T T' : ℕ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hT : T ≤ T') : p0 + (1 - p0) * (1 - (1 - μ) ^ T) ≤ p0 + (1 - p0) * (1 - (1 - μ) ^ T') := by
  exact safeguard_N9_lock_window p0 μ T T' h0 h1 hμ0 hμ1 hT

/-- **Safeguard K5 (a second lineage may inspect without being a source).** With one adversarial lineage, a
configuration with one source has lineage term `σ₁ = 1/n_L`, and one with a training partner, two sources, `σ₂ = 2/n_L`
(Proposition 6.6(b), `Veil.Ancestry.sigma_one`): inspection keeps the smaller term. -/
theorem safeguard_K5_inspect (nL : ℕ) (h2 : 2 ≤ nL) :
    Veil.Ancestry.sigmaShare nL 1 1 = 1 / nL ∧ Veil.Ancestry.sigmaShare nL 1 2 = 2 / nL ∧
      Veil.Ancestry.sigmaShare nL 1 1 ≤ Veil.Ancestry.sigmaShare nL 1 2 := by
  have e1 := Veil.Ancestry.sigma_one nL 1 (by omega)
  have e2 := Veil.Ancestry.sigma_one nL 2 h2
  refine ⟨by rw [e1]; norm_num, by rw [e2]; norm_num, ?_⟩
  rw [e1, e2]
  have : (0 : ℝ) ≤ nL := Nat.cast_nonneg _
  push_cast
  exact div_le_div_of_nonneg_right (by norm_num) this

/-- (bridge) The name of `safeguard_K5_inspect` through release 48 (safeguard K5, row 79 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_79_inspect (nL : ℕ) (h2 : 2 ≤ nL) :
    Veil.Ancestry.sigmaShare nL 1 1 = 1 / nL ∧ Veil.Ancestry.sigmaShare nL 1 2 = 2 / nL ∧
      Veil.Ancestry.sigmaShare nL 1 1 ≤ Veil.Ancestry.sigmaShare nL 1 2 := by
  exact safeguard_K5_inspect nL h2

/-- **Safeguard C10 (a lineage beyond every maker of plants charged at `ῑ = 1`).** Whatever its true escape chance in
`[0, 1]`, charging `ῑ = 1` gives a certified hazard at least the true one: cover at `ῑ = 1` is sound. -/
theorem safeguard_C10_charged_in_full {ι : Type} [Fintype ι] [DecidableEq ι] (γ io a : ℝ) (m : ℕ) (u e : ι → ℝ)
    (hγ : 0 ≤ γ) (hι0 : 0 ≤ io) (hι1 : io ≤ 1) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p)
    (hcov : roundCharge γ 1 m u e ≤ a) : roundCharge γ io m u e ≤ a := by
  exact cover_of_overcharge γ γ io 1 m u u e a hγ le_rfl hι0 hι1 hu (fun _ => le_rfl) he hcov

/-- (bridge) The name of `safeguard_C10_charged_in_full` through release 48 (safeguard C10, row 81 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_81_charged_in_full {ι : Type} [Fintype ι] [DecidableEq ι] (γ io a : ℝ) (m : ℕ) (u e : ι → ℝ)
    (hγ : 0 ≤ γ) (hι0 : 0 ≤ io) (hι1 : io ≤ 1) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p)
    (hcov : roundCharge γ 1 m u e ≤ a) : roundCharge γ io m u e ≤ a := by
  exact safeguard_C10_charged_in_full γ io a m u e hγ hι0 hι1 hu he hcov

/-- **Safeguard K6 (the number of lineages has a floor of its own).** At a common cap `θ` with demand not binding, the
lineage term costs `c((1 − m_L/n_L) m + (m_L/n_L) n) θ`; with `m ≤ n` it falls as `n_L` rises, so every cap feasible
with `n_L` lineages is feasible with more. -/
theorem safeguard_K6_cap_with_lineages (c U θ a : ℝ) (m n mL nL nL' : ℕ) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hmn : m ≤ n)
    (hpos : 0 < nL) (hnL : nL ≤ nL')
    (hfeas : c * ((1 - (mL : ℝ) / nL) * m + ((mL : ℝ) / nL) * n) * θ + U * θ ≤ a) :
    c * ((1 - (mL : ℝ) / nL') * m + ((mL : ℝ) / nL') * n) * θ + U * θ ≤ a := by
  have hs := share_mono mL mL nL' nL le_rfl hnL hpos
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have : c * ((1 - (mL : ℝ) / nL') * m + ((mL : ℝ) / nL') * n) * θ ≤
      c * ((1 - (mL : ℝ) / nL) * m + ((mL : ℝ) / nL) * n) * θ := by
    apply mul_le_mul_of_nonneg_right _ hθ
    apply mul_le_mul_of_nonneg_left _ hc
    nlinarith
  linarith

/-- (bridge) The name of `safeguard_K6_cap_with_lineages` through release 48 (safeguard K6, row 82 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_82_cap_with_lineages (c U θ a : ℝ) (m n mL nL nL' : ℕ) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hmn : m ≤ n)
    (hpos : 0 < nL) (hnL : nL ≤ nL')
    (hfeas : c * ((1 - (mL : ℝ) / nL) * m + ((mL : ℝ) / nL) * n) * θ + U * θ ≤ a) :
    c * ((1 - (mL : ℝ) / nL') * m + ((mL : ℝ) / nL') * n) * θ + U * θ ≤ a := by
  exact safeguard_K6_cap_with_lineages c U θ a m n mL nL nL' hc hθ hmn hpos hnL hfeas

/-- **Safeguard N18 (no banked standing).** Lives count forfeits, not identities (Proposition 7.20): the bound
`M η/(η + κ)` rises with the number `M` of deposits the adversary can lose, so a rule that keeps every action backed
by a forfeitable deposit keeps `M` the count the bound uses. -/
theorem safeguard_N18_lives (M M' η κ : ℝ) (hη : 0 ≤ η) (hκ : 0 < κ) (hM : M ≤ M') :
    M * race η κ ≤ M' * race η κ := by
  exact mul_le_mul_of_nonneg_right hM (div_nonneg hη (by linarith))

/-- (bridge) The name of `safeguard_N18_lives` through release 48 (safeguard N18, row 86 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_86_lives (M M' η κ : ℝ) (hη : 0 ≤ η) (hκ : 0 < κ) (hM : M ≤ M') :
    M * race η κ ≤ M' * race η κ := by
  exact safeguard_N18_lives M M' η κ hη hκ hM

/-- **Safeguard B5 (panels drawn after commitment, seats counted by controlling party); Safeguard B10.** The draw share
`q̄_k = A/(N' − k + 1)` rises with the adversary's seat count `A`: counting seats by controlling party, not by
identity, keeps `A` an upper bound. -/
theorem safeguard_B5_counted_by_party (N A A' k : ℕ) (hA : A ≤ A') (hpos : 0 < (N : ℝ) - k + 1) :
    Veil.Panels.qbarK N A k ≤ Veil.Panels.qbarK N A' k := by
  exact qbarK_mono N N A A' k hA le_rfl hpos

/-- (bridge) The name of `safeguard_B5_counted_by_party` through release 48 (safeguard B5, row 91 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_91_counted_by_party (N A A' k : ℕ) (hA : A ≤ A') (hpos : 0 < (N : ℝ) - k + 1) :
    Veil.Panels.qbarK N A k ≤ Veil.Panels.qbarK N A' k := by
  exact safeguard_B5_counted_by_party N A A' k hA hpos

/-- **Safeguard G3 (refiling bounded by quotas).** The wait bound of Proposition 13.1, `T + Y₀/Ω`, falls with the burst
`Y₀` that quotas bound. -/
theorem safeguard_G3_quota (T Y0 Y0' Ω : ℝ) (hΩ : 0 < Ω) (hY : Y0' ≤ Y0) : T + Y0' / Ω ≤ T + Y0 / Ω := by
  have := div_le_div_of_nonneg_right hY hΩ.le
  linarith

/-- (bridge) The name of `safeguard_G3_quota` through release 48 (safeguard G3, row 93 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_93_quota (T Y0 Y0' Ω : ℝ) (hΩ : 0 < Ω) (hY : Y0' ≤ Y0) : T + Y0' / Ω ≤ T + Y0 / Ω := by
  exact safeguard_G3_quota T Y0 Y0' Ω hΩ hY

/-- **Safeguard L4 (newcomers through the room); Safeguard L6 (a room for newcomers).** Newcomers are charged `c + u₀` a
unit, the adversary's charge and the bound without a record. If each newcomer's true hazard a unit is at most that, its
exposure is in `[0, θ]`, and there are at most `N` of them, their hazard is at most the room's charge `N (c + u₀) θ`. -/
theorem safeguard_L4_room {ι : Type} (new : Finset ι) (v e : ι → ℝ) (c u₀ θ : ℝ) (N : ℕ)
    (hv : ∀ p ∈ new, v p ≤ c + u₀) (he0 : ∀ p ∈ new, 0 ≤ e p) (he : ∀ p ∈ new, e p ≤ θ) (hcard : new.card ≤ N)
    (hcu : 0 ≤ c + u₀) (hθ : 0 ≤ θ) : ∑ p ∈ new, v p * e p ≤ N * ((c + u₀) * θ) := by
  calc ∑ p ∈ new, v p * e p ≤ ∑ _p ∈ new, (c + u₀) * θ :=
        Finset.sum_le_sum fun p hp => mul_le_mul (hv p hp) (he p hp) (he0 p hp) hcu
    _ = new.card * ((c + u₀) * θ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * ((c + u₀) * θ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hcu hθ)

/-- (bridge) The name of `safeguard_L4_room` through release 48 (safeguard L4, row 95 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_95_room {ι : Type} (new : Finset ι) (v e : ι → ℝ) (c u₀ θ : ℝ) (N : ℕ)
    (hv : ∀ p ∈ new, v p ≤ c + u₀) (he0 : ∀ p ∈ new, 0 ≤ e p) (he : ∀ p ∈ new, e p ≤ θ) (hcard : new.card ≤ N)
    (hcu : 0 ≤ c + u₀) (hθ : 0 ≤ θ) : ∑ p ∈ new, v p * e p ≤ N * ((c + u₀) * θ) := by
  exact safeguard_L4_room new v e c u₀ θ N hv he0 he hcard hcu hθ

/-- **Safeguard L5 (a locked deposit sized as a budget limit).** With capital `β` and deposit `b > 0` an adversary holds
at most `β/b` identities (`Veil.Levers.offers_capital`), and a larger deposit lowers that count. -/
theorem safeguard_L5_deposit (n : ℕ) (b b' β : ℝ) (hb : 0 < b) (hbb' : b ≤ b') (hβ : 0 ≤ β) (h : (n : ℝ) * b' ≤ β) :
    (n : ℝ) ≤ β / b' ∧ β / b' ≤ β / b := by
  exact ⟨Veil.Levers.offers_capital n b' β (hb.trans_le hbb') h, div_le_div_of_nonneg_left hβ hb hbb'⟩

/-- (bridge) The name of `safeguard_L5_deposit` through release 48 (safeguard L5, row 96 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_96_deposit (n : ℕ) (b b' β : ℝ) (hb : 0 < b) (hbb' : b ≤ b') (hβ : 0 ≤ β) (h : (n : ℝ) * b' ≤ β) :
    (n : ℝ) ≤ β / b' ∧ β / b' ≤ β / b := by
  exact safeguard_L5_deposit n b b' β hb hbb' hβ h

/-- **Safeguard E6 (terms for checks and seats; a near-copy continues its predecessor's term).** With a leak chance `ℓ`
a round, a check that serves `T` rounds passes an attempt with chance at most `p_ℓ + (1 − p_ℓ) ῑ`, with
`p_ℓ = 1 − (1 − ℓ)^T` (Proposition 7.16). The bound rises with `T`, so a near-copy that restarted its term would
understate it. -/
theorem safeguard_E6_terms (ℓ io : ℝ) (T T' : ℕ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hι : io ≤ 1) (hT : T ≤ T') :
    (1 - (1 - ℓ) ^ T) + (1 - ℓ) ^ T * io ≤ (1 - (1 - ℓ) ^ T') + (1 - ℓ) ^ T' * io := by
  have h : (1 - ℓ) ^ T' ≤ (1 - ℓ) ^ T := pow_le_pow_of_le_one (by linarith) (by linarith) hT
  nlinarith [mul_le_mul_of_nonneg_right h (by linarith : (0 : ℝ) ≤ 1 - io)]

/-- (bridge) The name of `safeguard_E6_terms` through release 48 (safeguard E6, row 99 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_99_terms (ℓ io : ℝ) (T T' : ℕ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hι : io ≤ 1) (hT : T ≤ T') :
    (1 - (1 - ℓ) ^ T) + (1 - ℓ) ^ T * io ≤ (1 - (1 - ℓ) ^ T') + (1 - ℓ) ^ T' * io := by
  exact safeguard_E6_terms ℓ io T T' hℓ0 hℓ1 hι hT

/-- **Safeguard F14 (judges' references fixed for a term and rechecked at its end).** Plants at the end of a term
certify the rate `w_end ≤ U` there. If the rate can fall by at most `d` a round within the term (for a fixed reference,
`d = 0`), every round's rate is at most `U + d (T − 1 − t)`. Without such a premise the end of the term bounds
nothing earlier. -/
theorem safeguard_F14_term_end (w : ℕ → ℝ) (U d : ℝ) (T : ℕ) (hT : 0 < T) (hend : w (T - 1) ≤ U)
    (hfall : ∀ t, t + 1 < T → w t ≤ w (t + 1) + d) :
    ∀ t, t < T → w t ≤ U + d * ((T - 1 - t : ℕ) : ℝ) := by
  intro t ht
  induction h : T - 1 - t generalizing t with
  | zero =>
    have : t = T - 1 := by omega
    subst this; simpa using hend
  | succ j ih =>
    have h1 := hfall t (by omega)
    have h2 := ih (t + 1) (by omega) (by omega)
    push_cast at h2 ⊢
    linarith

/-- (bridge) The name of `safeguard_F14_term_end` through release 48 (safeguard F14, row 114 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_114_term_end (w : ℕ → ℝ) (U d : ℝ) (T : ℕ) (hT : 0 < T) (hend : w (T - 1) ≤ U)
    (hfall : ∀ t, t + 1 < T → w t ≤ w (t + 1) + d) :
    ∀ t, t < T → w t ≤ U + d * ((T - 1 - t : ℕ) : ℝ) := by
  exact safeguard_F14_term_end w U d T hT hend hfall

/-- **Safeguard G4 (refusals cite evidence; unsupported ones are filed).** With `f_A = q̄ + (1 − q̄) f` the chance a
seat refuses an honest request (Proposition 7.1), an honest request is refused by some of `k` independent seats with
chance `1 − (1 − f_A)^k`, which falls as the unsupported refusal rate `f` falls. -/
theorem safeguard_G4_refusals (q f f' : ℝ) (k : ℕ) (hq1 : q ≤ 1) (hf : f ≤ f')
    (hf1 : f' ≤ 1) : 1 - (1 - (q + (1 - q) * f)) ^ k ≤ 1 - (1 - (q + (1 - q) * f')) ^ k := by
  have h1 : 0 ≤ 1 - (q + (1 - q) * f') := by nlinarith
  have h2 : 1 - (q + (1 - q) * f') ≤ 1 - (q + (1 - q) * f) := by nlinarith
  have := pow_le_pow_left₀ h1 h2 k
  linarith

/-- (bridge) The name of `safeguard_G4_refusals` through release 48 (safeguard G4, row 116 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_116_refusals (q f f' : ℝ) (k : ℕ) (hq1 : q ≤ 1) (hf : f ≤ f')
    (hf1 : f' ≤ 1) : 1 - (1 - (q + (1 - q) * f)) ^ k ≤ 1 - (1 - (q + (1 - q) * f')) ^ k := by
  exact safeguard_G4_refusals q f f' k hq1 hf hf1

/-- **Safeguard G5 (a set delay in which any seat may freeze the request).** A panel passes only if every seat does, so
each seat added lowers the escape chance: `s + (1 − s) ρ^{k'} ≤ s + (1 − s) ρ^k` for `k ≤ k'`. -/
theorem safeguard_G5_any_seat (s ρ : ℝ) (k k' : ℕ) (hs : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hk : k ≤ k') :
    escape s ρ k' ≤ escape s ρ k := by
  exact escape_anti_k s ρ k k' hs hρ0 hρ1 hk

/-- (bridge) The name of `safeguard_G5_any_seat` through release 48 (safeguard G5, row 119 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_119_any_seat (s ρ : ℝ) (k k' : ℕ) (hs : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hk : k ≤ k') :
    escape s ρ k' ≤ escape s ρ k := by
  exact safeguard_G5_any_seat s ρ k k' hs hρ0 hρ1 hk

/-- **Safeguard C14 (a record with no miss calls for plants of a new kind).** On `N` planted items with no miss, the
least bound valid at confidence `1 − δ` is `1 − δ^{1/N}` (Proposition 8.3(a), `Veil.Evidence.zero_record_bound`), which
is positive: no record certifies a rate of zero. -/
theorem safeguard_C14_no_miss (δ : ℝ) (N : ℕ) (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < 1 - Real.exp (Real.log δ / N) := by
  have hl : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have : Real.exp (Real.log δ / N) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hl hN')
  linarith

/-- (bridge) The name of `safeguard_C14_no_miss` through release 48 (safeguard C14, row 121 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_121_no_miss (δ : ℝ) (N : ℕ) (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < 1 - Real.exp (Real.log δ / N) := by
  exact safeguard_C14_no_miss δ N hN hδ0 hδ1

/-- **Safeguard C15 (a second checker at the gravest acts); Safeguard C17 (work split into parts checked alone).**
Whatever the dependence, both checks miss with chance at most the first's: on a finite law, the weight of `A ∩ B` is at
most that of `A`. -/
theorem safeguard_C15_second_check {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (A B : Ω → Prop)
    [DecidablePred A] [DecidablePred B] :
    ∑ ω, (if A ω ∧ B ω then w ω else 0) ≤ ∑ ω, (if A ω then w ω else 0) := by
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha, hb, hw ω]

/-- (bridge) The name of `safeguard_C15_second_check` through release 48 (safeguard C15, row 122 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_122_second_check {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (A B : Ω → Prop)
    [DecidablePred A] [DecidablePred B] :
    ∑ ω, (if A ω ∧ B ω then w ω else 0) ≤ ∑ ω, (if A ω then w ω else 0) := by
  exact safeguard_C15_second_check w hw A B

/-- **Safeguard D3 (a layer added only if tests show it catches what others miss).** A layer that catches a measured
share `c` of the rounds in which the others all miss lowers the blind-round chance to `s (1 − c) ≤ s`, and with it
the escape chance. -/
theorem safeguard_D3_layer (s c ρ : ℝ) (k : ℕ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc0 : 0 ≤ c) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) : s * (1 - c) ≤ s ∧ escape (s * (1 - c)) ρ k ≤ escape s ρ k := by
  have h : s * (1 - c) ≤ s := mul_le_of_le_one_right hs0 (by linarith)
  exact ⟨h, escape_mono _ s ρ ρ k h hs1 hρ0 le_rfl hρ1⟩

/-- (bridge) The name of `safeguard_D3_layer` through release 48 (safeguard D3, row 123 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_123_layer (s c ρ : ℝ) (k : ℕ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc0 : 0 ≤ c) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) : s * (1 - c) ≤ s ∧ escape (s * (1 - c)) ρ k ≤ escape s ρ k := by
  exact safeguard_D3_layer s c ρ k hs0 hs1 hc0 hρ0 hρ1

/-- **Safeguard F17 (error measured on a cohort fixed in advance).** A cohort `S` chosen independently of the error
event `E`, `P(E ∩ S) = P(E) P(S)`, has the population's error rate, `P(E ∩ S)/P(S) = P(E)`. -/
theorem safeguard_F17_cohort (pE pS pES : ℝ) (hS : 0 < pS) (hind : pES = pE * pS) : pES / pS = pE := by
  rw [hind]; field_simp

/-- (bridge) The name of `safeguard_F17_cohort` through release 48 (safeguard F17, row 132 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_132_cohort (pE pS pES : ℝ) (hS : 0 < pS) (hind : pES = pE * pS) : pES / pS = pE := by
  exact safeguard_F17_cohort pE pS pES hS hind

/-- **Safeguard F18 (every try charged against one allowance).** Over a finite set of tries, the chance that some try's
certificate fails is at most the sum of their charges, whatever the dependence: one allowance `δ` with
`Σ_j δ_j ≤ δ` covers them all. -/
theorem safeguard_F18_one_allowance {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (tries : Finset J)
    (F : J → Set Ω) (δj : J → ENNReal) (δ : ENNReal) (hF : ∀ j ∈ tries, μ (F j) ≤ δj j)
    (hδ : ∑ j ∈ tries, δj j ≤ δ) : μ (⋃ j ∈ tries, F j) ≤ δ := by
  exact (measure_biUnion_finset_le tries F).trans ((Finset.sum_le_sum hF).trans hδ)

/-- (bridge) The name of `safeguard_F18_one_allowance` through release 48 (safeguard F18, row 133 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_133_one_allowance {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (tries : Finset J)
    (F : J → Set Ω) (δj : J → ENNReal) (δ : ENNReal) (hF : ∀ j ∈ tries, μ (F j) ≤ δj j)
    (hδ : ∑ j ∈ tries, δj j ≤ δ) : μ (⋃ j ∈ tries, F j) ≤ δ := by
  exact safeguard_F18_one_allowance μ tries F δj δ hF hδ

/-- **Safeguard M13 (unscored work never credited as clean); Safeguard M14 (withholding as a clean outcome, rejected).**
The record bound `a/(N + a)` of Proposition 8.3(a) falls with the count `N` of clean items: counting unscored or
withheld items as clean, `N' ≥ N`, understates the bound. -/
theorem safeguard_M13_not_clean (a : ℝ) (N N' : ℕ) (ha : 0 < a) (hN : N ≤ N') :
    a / ((N' : ℝ) + a) ≤ a / ((N : ℝ) + a) := by
  have hN' : (N : ℝ) ≤ N' := by exact_mod_cast hN
  exact div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)

/-- (bridge) The name of `safeguard_M13_not_clean` through release 48 (safeguard M13, row 135 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_135_not_clean (a : ℝ) (N N' : ℕ) (ha : 0 < a) (hN : N ≤ N') :
    a / ((N' : ℝ) + a) ≤ a / ((N : ℝ) + a) := by
  exact safeguard_M13_not_clean a N N' ha hN

/-- **Safeguard T3 (decisions run in shadow before they carry power).** The room's charge `N (c + u₀) θ` rises with the
number `N` of configurations admitted to it; one run in shadow adds none. -/
theorem safeguard_T3_shadow (N N' : ℕ) (c u₀ θ : ℝ) (hN : N ≤ N') (hcu : 0 ≤ c + u₀) (hθ : 0 ≤ θ) :
    (N : ℝ) * ((c + u₀) * θ) ≤ N' * ((c + u₀) * θ) := by
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (mul_nonneg hcu hθ)

/-- (bridge) The name of `safeguard_T3_shadow` through release 48 (safeguard T3, row 138 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_138_shadow (N N' : ℕ) (c u₀ θ : ℝ) (hN : N ≤ N') (hcu : 0 ≤ c + u₀) (hθ : 0 ≤ θ) :
    (N : ℝ) * ((c + u₀) * θ) ≤ N' * ((c + u₀) * θ) := by
  exact safeguard_T3_shadow N N' c u₀ θ hN hcu hθ

/-- **Safeguard A1 (seats drawn and capped, larger panels for the gravest acts).** The bound of Proposition 7.2 falls as
the seat caps lower `q̄`, and the escape chance falls with the panel size `k`. -/
theorem safeguard_A1_panels (q q' : ℝ) (π : ℕ → ℝ) (k : ℕ) (s ρ : ℝ) (k' : ℕ) (hq0 : 0 ≤ q) (hq : q ≤ q')
    (hπ0 : ∀ j, 0 ≤ π j) (hs : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hk : k ≤ k') :
    plantBound q π k ≤ plantBound q' π k ∧ escape s ρ k' ≤ escape s ρ k := by
  exact ⟨plantBound_mono q q' π π k hq0 hq hπ0 fun _ => le_rfl, escape_anti_k s ρ k k' hs hρ0 hρ1 hk⟩

/-- (bridge) The name of `safeguard_A1_panels` through release 48 (safeguard A1, row 148 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_148_panels (q q' : ℝ) (π : ℕ → ℝ) (k : ℕ) (s ρ : ℝ) (k' : ℕ) (hq0 : 0 ≤ q) (hq : q ≤ q')
    (hπ0 : ∀ j, 0 ≤ π j) (hs : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hk : k ≤ k') :
    plantBound q π k ≤ plantBound q' π k ∧ escape s ρ k' ≤ escape s ρ k := by
  exact safeguard_A1_panels q q' π k s ρ k' hq0 hq hπ0 hs hρ0 hρ1 hk

/-- **Safeguard O11 (enforcement updates built twice); Safeguard O13 (a second compiler).** A backdoor must be in both
builds: if the structural failure is `F_a ∩ F_b`, the ledger's bound is at most the one with `F_a` alone, whatever the
dependence between the builds. -/
theorem safeguard_O11_built_twice {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H G F₁ Fa Fb : Set Ω) (L : ENNReal)
    (hG : Gᶜ ⊆ F₁ ∪ (Fa ∩ Fb)) (hcov : μ (H ∩ G) ≤ L) : μ H ≤ μ F₁ + μ Fa + L := by
  exact (split_failure μ H G F₁ (Fa ∩ Fb) L hG hcov).trans (by gcongr; exact Set.inter_subset_left)

/-- (bridge) The name of `safeguard_O11_built_twice` through release 48 (safeguard O11, row 157 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_157_built_twice {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H G F₁ Fa Fb : Set Ω) (L : ENNReal)
    (hG : Gᶜ ⊆ F₁ ∪ (Fa ∩ Fb)) (hcov : μ (H ∩ G) ≤ L) : μ H ≤ μ F₁ + μ Fa + L := by
  exact safeguard_O11_built_twice μ H G F₁ Fa Fb L hG hcov

/-- **Safeguard F20 (restriction of a lineage on attributed evidence).** The lineage term falls as the number `m_L` of
lineages that may be adversarial falls. -/
theorem safeguard_F20_lineage_restricted {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (m mL mL' nL : ℕ) (e : ι → ℝ)
    (hc : 0 ≤ c) (he : ∀ p, 0 ≤ e p) (hpos : 0 < nL) (hm : mL' ≤ mL) :
    lineageTerm c m mL' nL e ≤ lineageTerm c m mL nL e := by
  unfold lineageTerm
  exact lineage_mono_share c _ _ m e hc he (share_mono mL' mL nL nL hm le_rfl hpos)

/-- (bridge) The name of `safeguard_F20_lineage_restricted` through release 48 (safeguard F20, row 158 of the
supplement's Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_158_lineage_restricted {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (m mL mL' nL : ℕ) (e : ι → ℝ)
    (hc : 0 ≤ c) (he : ∀ p, 0 ≤ e p) (hpos : 0 < nL) (hm : mL' ≤ mL) :
    lineageTerm c m mL' nL e ≤ lineageTerm c m mL nL e := by
  exact safeguard_F20_lineage_restricted c m mL mL' nL e hc he hpos hm

/-- **Safeguard D5 (head count or one repeated test as independent support, rejected).** Copies of one check that agree
always pass an attempt together with the chance `p` of one, not `p^k`: for `0 < p < 1` and `k ≥ 2`, `p^k < p`, so the
product understates the joint chance (`Veil.Measured.agreeing_verdicts_exceed_product` is the case `k = 2`). -/
theorem safeguard_D5_copies (p : ℝ) (k : ℕ) (hp0 : 0 < p) (hp1 : p < 1) (hk : 2 ≤ k) : p ^ k < p := by
  calc p ^ k ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1.le hk
    _ < p := by nlinarith

/-- (bridge) The name of `safeguard_D5_copies` through release 48 (safeguard D5, row 161 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_161_copies (p : ℝ) (k : ℕ) (hp0 : 0 < p) (hp1 : p < 1) (hk : 2 ≤ k) : p ^ k < p := by
  exact safeguard_D5_copies p k hp0 hp1 hk

/-- **Safeguard K9 (discount by derivation depth, rejected).** Counting a derived configuration at a weight `w ≤ 1` in
its lineage lowers the lineage share to `w m_L/n_L` and the term below its value at the full count. -/
theorem safeguard_K9_depth {ι : Type} [Fintype ι] [DecidableEq ι] (c w : ℝ) (m mL nL : ℕ) (e : ι → ℝ) (hc : 0 ≤ c)
    (he : ∀ p, 0 ≤ e p) (hw1 : w ≤ 1) :
    c * (1 - w * ((mL : ℝ) / nL)) * topSum m e + c * (w * ((mL : ℝ) / nL)) * ∑ p, e p ≤
      lineageTerm c m mL nL e := by
  unfold lineageTerm
  have h0 : (0 : ℝ) ≤ (mL : ℝ) / nL := by positivity
  exact lineage_mono_share c _ _ m e hc he (mul_le_of_le_one_left h0 hw1)

/-- (bridge) The name of `safeguard_K9_depth` through release 48 (safeguard K9, row 164 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_164_depth {ι : Type} [Fintype ι] [DecidableEq ι] (c w : ℝ) (m mL nL : ℕ) (e : ι → ℝ) (hc : 0 ≤ c)
    (he : ∀ p, 0 ≤ e p) (hw1 : w ≤ 1) :
    c * (1 - w * ((mL : ℝ) / nL)) * topSum m e + c * (w * ((mL : ℝ) / nL)) * ∑ p, e p ≤
      lineageTerm c m mL nL e := by
  exact safeguard_K9_depth c w m mL nL e hc he hw1

/-- **Safeguard O12 (each vote signed over the request as the seat saw it).** A substitution between what the seats saw
and what was admitted, with chance `b`, bypasses all `k` authorizers: the escape chance is `b + (1 − b) ε`, at least
the panel's `ε` and rising with `b`. -/
theorem safeguard_O12_substitution (b b' ε : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ b') (hε : ε ≤ 1) :
    ε ≤ b + (1 - b) * ε ∧ b + (1 - b) * ε ≤ b' + (1 - b') * ε := by
  constructor <;> nlinarith

/-- (bridge) The name of `safeguard_O12_substitution` through release 48 (safeguard O12, row 168 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_168_substitution (b b' ε : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ b') (hε : ε ≤ 1) :
    ε ≤ b + (1 - b) * ε ∧ b + (1 - b) * ε ≤ b' + (1 - b') * ε := by
  exact safeguard_O12_substitution b b' ε hb0 hb hε

/-- **Safeguard I6 (absence of a capability counts only from elicitation that defeats underperformance).** If the true
potency is at most `γ₀` unless evidence that survives deliberate underperformance shows less, cover at `γ₀` is cover
of the true hazard. -/
theorem safeguard_I6_potency {ι : Type} [Fintype ι] [DecidableEq ι] (γ γ₀ io a : ℝ) (m : ℕ) (u e : ι → ℝ)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ γ₀) (hι : 0 ≤ io) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p)
    (hcov : roundCharge γ₀ io m u e ≤ a) : roundCharge γ io m u e ≤ a := by
  exact cover_of_overcharge γ γ₀ io io m u u e a hγ0 hγ hι le_rfl hu (fun _ => le_rfl) he hcov

/-- (bridge) The name of `safeguard_I6_potency` through release 48 (safeguard I6, row 174 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_174_potency {ι : Type} [Fintype ι] [DecidableEq ι] (γ γ₀ io a : ℝ) (m : ℕ) (u e : ι → ℝ)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ γ₀) (hι : 0 ≤ io) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p)
    (hcov : roundCharge γ₀ io m u e ≤ a) : roundCharge γ io m u e ≤ a := by
  exact safeguard_I6_potency γ γ₀ io a m u e hγ0 hγ hι hu he hcov

/-- **Safeguard C19 (a checker certified against a bounded number of bad records); Safeguard L11 (answers from retrieved
sources).** An answer certified stable unless more than `r` bad records (or corrupted source groups) are drawn
changes with chance at most `E[X]/(r + 1)`, with `X` the number drawn: Markov's inequality, as in Proposition
13.10(1). -/
theorem safeguard_C19_robust {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (X : Ω → ℕ) (r : ℕ) (hP : ∀ ω, 0 ≤ P ω) :
    ∑ ω, (if r + 1 ≤ X ω then P ω else 0) ≤ (∑ ω, P ω * (X ω : ℝ)) / (r + 1) := by
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : r + 1 ≤ X ω
  · simp only [h, ite_true]
    have : ((r : ℝ) + 1) ≤ X ω := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_left this (hP ω)
  · simp only [h, ite_false, zero_mul]
    exact mul_nonneg (hP ω) (Nat.cast_nonneg _)

/-- (bridge) The name of `safeguard_C19_robust` through release 48 (safeguard C19, row 175 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_175_robust {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (X : Ω → ℕ) (r : ℕ) (hP : ∀ ω, 0 ≤ P ω) :
    ∑ ω, (if r + 1 ≤ X ω then P ω else 0) ≤ (∑ ω, P ω * (X ω : ℝ)) / (r + 1) := by
  exact safeguard_C19_robust P X r hP

/-- **Safeguard M17 (a record summed over every facility that runs a configuration).** Records add across facilities:
the bound `a/(N + a)` at the pooled count `Σ_f N_f` is at most the bound at any one facility's count. It bounds the
mix that produced the pooled record; at one site it is used through Proposition 11.2 (safeguard H15). -/
theorem safeguard_M17_pooled_count {F : Type*} (fac : Finset F) (Nf : F → ℕ) (f : F) (hf : f ∈ fac) (a : ℝ)
    (ha : 0 < a) : a / (((∑ g ∈ fac, Nf g : ℕ) : ℝ) + a) ≤ a / ((Nf f : ℝ) + a) := by
  exact safeguard_M13_not_clean a (Nf f) (∑ g ∈ fac, Nf g) ha (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf)

/-- (bridge) The name of `safeguard_M17_pooled_count` through release 48 (safeguard M17, row 178 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_178_pooled_count {F : Type*} (fac : Finset F) (Nf : F → ℕ) (f : F) (hf : f ∈ fac) (a : ℝ)
    (ha : 0 < a) : a / (((∑ g ∈ fac, Nf g : ℕ) : ℝ) + a) ≤ a / ((Nf f : ℝ) + a) := by
  exact safeguard_M17_pooled_count fac Nf f hf a ha

/-- **Safeguard Q5 (signed states exchanged, so a fork is exposed).** Two states each signed by a quorum of `Q` of `N`
seats share at least `2Q − N` signers: a fork needs that many seats, and exchanging the states names them. -/
theorem safeguard_Q5_fork_signers (N Q : ℕ) (A B : Finset ℕ) (hA : A ⊆ Finset.range N) (hB : B ⊆ Finset.range N)
    (hAQ : Q ≤ A.card) (hBQ : Q ≤ B.card) : 2 * Q ≤ N + (A ∩ B).card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : (A ∪ B).card ≤ N := by
    simpa using Finset.card_le_card (Finset.union_subset hA hB)
  omega

/-- (bridge) The name of `safeguard_Q5_fork_signers` through release 48 (safeguard Q5, row 181 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_181_fork_signers (N Q : ℕ) (A B : Finset ℕ) (hA : A ⊆ Finset.range N) (hB : B ⊆ Finset.range N)
    (hAQ : Q ≤ A.card) (hBQ : Q ≤ B.card) : 2 * Q ≤ N + (A ∩ B).card := by
  exact safeguard_Q5_fork_signers N Q A B hA hB hAQ hBQ

/-- **Safeguard Q6 (seats rebuilt from a clean source on a staggered schedule).** If each seat is rebuilt within `R`
rounds of any capture, and at most `k` seats are captured a round, the coalition holds at most `R k` captured seats at
once: those captured in the last `R` rounds. -/
theorem safeguard_Q6_staggered (cap : ℕ → ℕ) (k R t : ℕ) (h : ∀ s, cap s ≤ k) :
    ∑ s ∈ Finset.Ico t (t + R), cap s ≤ R * k := by
  calc ∑ s ∈ Finset.Ico t (t + R), cap s ≤ ∑ _s ∈ Finset.Ico t (t + R), k := Finset.sum_le_sum fun s _ => h s
    _ = R * k := by simp

/-- (bridge) The name of `safeguard_Q6_staggered` through release 48 (safeguard Q6, row 182 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_182_staggered (cap : ℕ → ℕ) (k R t : ℕ) (h : ∀ s, cap s ≤ k) :
    ∑ s ∈ Finset.Ico t (t + R), cap s ≤ R * k := by
  exact safeguard_Q6_staggered cap k R t h

/-- **Safeguard P8 (work passed only to registered enforcement in the same ledger); Safeguard P13 (external endpoints
that check a lease).** Harm by routes outside the bottleneck, `Out`, is a term no allotment covers:
`μ(H) ≤ μ(G fails) + μ(Out) + L`. Routing work through enforcement that counts in the same ledger shrinks `Out` to
`Out' ⊆ Out`, and the bound with it. -/
theorem safeguard_P8_same_ledger {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H G Out Out' : Set Ω) (L : ENNReal)
    (hcov : μ (H ∩ G ∩ Out'ᶜ) ≤ L) (hO : Out' ⊆ Out) :
    μ H ≤ μ Gᶜ + μ Out' + L ∧ μ Gᶜ + μ Out' + L ≤ μ Gᶜ + μ Out + L := by
  refine ⟨?_, by gcongr⟩
  have hsub : H ⊆ (H ∩ G ∩ Out'ᶜ) ∪ (Gᶜ ∪ Out') := by
    intro x hx
    by_cases hG : x ∈ G
    · by_cases hO' : x ∈ Out'
      · exact Or.inr (Or.inr hO')
      · exact Or.inl ⟨⟨hx, hG⟩, hO'⟩
    · exact Or.inr (Or.inl hG)
  calc μ H ≤ μ ((H ∩ G ∩ Out'ᶜ) ∪ (Gᶜ ∪ Out')) := measure_mono hsub
    _ ≤ μ (H ∩ G ∩ Out'ᶜ) + μ (Gᶜ ∪ Out') := measure_union_le _ _
    _ ≤ L + (μ Gᶜ + μ Out') := add_le_add hcov (measure_union_le _ _)
    _ = μ Gᶜ + μ Out' + L := by ring

/-- (bridge) The name of `safeguard_P8_same_ledger` through release 48 (safeguard P8, row 184 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_184_same_ledger {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H G Out Out' : Set Ω) (L : ENNReal)
    (hcov : μ (H ∩ G ∩ Out'ᶜ) ≤ L) (hO : Out' ⊆ Out) :
    μ H ≤ μ Gᶜ + μ Out' + L ∧ μ Gᶜ + μ Out' + L ≤ μ Gᶜ + μ Out + L := by
  exact safeguard_P8_same_ledger μ H G Out Out' L hcov hO

/-- **Safeguard C23 (a change of assessor regrades sealed items through both versions).** On the same items, the two
versions' rates differ by at most their rate of disagreement: `|Σ w f − Σ w g| ≤ Σ w |f − g|`. -/
theorem safeguard_C23_regrade {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) :
    |∑ ω, w ω * f ω - ∑ ω, w ω * g ω| ≤ ∑ ω, w ω * |f ω - g ω| := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ ω, (w ω * f ω - w ω * g ω)| ≤ ∑ ω, |w ω * f ω - w ω * g ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω, w ω * |f ω - g ω| := Finset.sum_congr rfl fun ω _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw ω)]

/-- (bridge) The name of `safeguard_C23_regrade` through release 48 (safeguard C23, row 199 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_199_regrade {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) :
    |∑ ω, w ω * f ω - ∑ ω, w ω * g ω| ≤ ∑ ω, w ω * |f ω - g ω| := by
  exact safeguard_C23_regrade w f g hw

/-- **Safeguard F28 (unlinked names charged one at a time); Safeguard K10 (a model whose provenance cannot exclude a
trigger counted in the adversary's size).** Counting more parties as the adversary's, `m ≤ m'`, raises `Top_m`: the
bound at the larger count is valid for the smaller. -/
theorem safeguard_F28_names {ι : Type} [Fintype ι] [DecidableEq ι] (m m' : ℕ) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p)
    (hmm : m ≤ m') (hm' : m' ≤ Fintype.card ι) : topSum m e ≤ topSum m' e := by
  exact topSum_mono_m m m' e he hmm hm'

/-- (bridge) The name of `safeguard_F28_names` through release 48 (safeguard F28, row 250 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_250_names {ι : Type} [Fintype ι] [DecidableEq ι] (m m' : ℕ) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p)
    (hmm : m ≤ m') (hm' : m' ≤ Fintype.card ι) : topSum m e ≤ topSum m' e := by
  exact safeguard_F28_names m m' e he hmm hm'

/-- **Safeguard C24 (the certificate takes the largest bound over classes, never an average).** An average over classes
is at most the largest bound, and can be below it: with two classes at `0` and `1` in equal shares the average is
`1/2`. -/
theorem safeguard_C24_not_average :
    ∃ β x : Fin 2 → ℝ, (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 ∧ ∑ j, x j * β j < Finset.univ.sup' Finset.univ_nonempty β := by
  refine ⟨![0, 1], ![1 / 2, 1 / 2], fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]; norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have : (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (![0, 1] : Fin 2 → ℝ) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ 1) (by simp)
  linarith

/-- (bridge) The name of `safeguard_C24_not_average` through release 48 (safeguard C24, row 253 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_253_not_average :
    ∃ β x : Fin 2 → ℝ, (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 ∧ ∑ j, x j * β j < Finset.univ.sup' Finset.univ_nonempty β := by
  exact safeguard_C24_not_average

/-- **Safeguard F30 (findings with known truth in the stream sent to a second decision).** If the second decision
reverses a wrongful finding with chance `ρ_w > 0` and a sound one with chance `ρ_r ≥ 0`, the share reversed is
`o = w ρ_w + (1 − w) ρ_r`, so the share wrongful is `w ≤ o/ρ_w`, and `w ≤ o/ρ` for every certified `0 < ρ ≤ ρ_w`. -/
theorem safeguard_F30_reversals (w ρw ρr o ρ : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hρr : 0 ≤ ρr) (hρ : 0 < ρ)
    (hρw : ρ ≤ ρw) (ho : o = w * ρw + (1 - w) * ρr) : w ≤ o / ρw ∧ w ≤ o / ρ := by
  have hρw0 : 0 < ρw := hρ.trans_le hρw
  have hwo : w * ρw ≤ o := by rw [ho]; nlinarith
  have h1 : w ≤ o / ρw := by rw [le_div_iff₀ hρw0]; exact hwo
  refine ⟨h1, ?_⟩
  rw [le_div_iff₀ hρ]
  nlinarith

/-- (bridge) The name of `safeguard_F30_reversals` through release 48 (safeguard F30, row 256 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_256_reversals (w ρw ρr o ρ : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hρr : 0 ≤ ρr) (hρ : 0 < ρ)
    (hρw : ρ ≤ ρw) (ho : o = w * ρw + (1 - w) * ρr) : w ≤ o / ρw ∧ w ≤ o / ρ := by
  exact safeguard_F30_reversals w ρw ρr o ρ hw0 hw1 hρr hρ hρw ho

/-- **Safeguard C26 (a planted item on which the judges split is kept).** If a share `x` of the plants is contested and
`j` seats pass a contested plant together with chance `π_c` at least the chance `π_u` on the rest, the plants'
chance `x π_c + (1 − x) π_u` is at least `π_u`: dropping the contested items understates it. -/
theorem safeguard_C26_contested (x πc πu : ℝ) (hx0 : 0 ≤ x) (hπ : πu ≤ πc) :
    πu ≤ x * πc + (1 - x) * πu := by nlinarith

/-- (bridge) The name of `safeguard_C26_contested` through release 48 (safeguard C26, row 257 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_257_contested (x πc πu : ℝ) (hx0 : 0 ≤ x) (hπ : πu ≤ πc) :
    πu ≤ x * πc + (1 - x) * πu := by
  exact safeguard_C26_contested x πc πu hx0 hπ

/-- **Safeguard J5 (destinations whose effects combine declared as families).** If the harm of a family is `g` of its
cumulative exposure, with `g` nondecreasing and superadditive (harm that builds from combined exposure), caps set
destination by destination understate it, `g(E₁) + g(E₂) ≤ g(E₁ + E₂)`, and one lifetime cap `Ē` on the family bounds
it by `g(Ē)`. -/
theorem safeguard_J5_family (g : ℝ → ℝ) (E₁ E₂ Ebar : ℝ) (hmono : Monotone g)
    (hsup : ∀ x y, 0 ≤ x → 0 ≤ y → g x + g y ≤ g (x + y)) (h1 : 0 ≤ E₁) (h2 : 0 ≤ E₂) (hcap : E₁ + E₂ ≤ Ebar) :
    g E₁ + g E₂ ≤ g (E₁ + E₂) ∧ g (E₁ + E₂) ≤ g Ebar := by
  exact ⟨hsup E₁ E₂ h1 h2, hmono hcap⟩

/-- (bridge) The name of `safeguard_J5_family` through release 48 (safeguard J5, row 269 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_269_family (g : ℝ → ℝ) (E₁ E₂ Ebar : ℝ) (hmono : Monotone g)
    (hsup : ∀ x y, 0 ≤ x → 0 ≤ y → g x + g y ≤ g (x + y)) (h1 : 0 ≤ E₁) (h2 : 0 ≤ E₂) (hcap : E₁ + E₂ ≤ Ebar) :
    g E₁ + g E₂ ≤ g (E₁ + E₂) ∧ g (E₁ + E₂) ≤ g Ebar := by
  exact safeguard_J5_family g E₁ E₂ Ebar hmono hsup h1 h2 hcap

/-! ## Rows that cite a proposition not yet Lean-checked by any package -/

/-- **The event that entry `i` is strictly the largest.** -/
def strictTop {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Prop := ∀ j, j ≠ i → x j < x i

/-- (helper) Swapping entries `0` and `i` makes entry `0` strictly the largest exactly when entry `i` was. -/
theorem strictTop_swap {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    strictTop (x ∘ Equiv.swap 0 i) 0 ↔ strictTop x i := by
  constructor
  · intro h j hj
    have hj' : Equiv.swap 0 i j ≠ 0 := by
      intro h0
      apply hj
      have := congrArg (Equiv.swap 0 i) h0
      simpa using this
    have := h (Equiv.swap 0 i j) hj'
    simpa [Function.comp, Equiv.swap_apply_self] using this
  · intro h j hj
    have hj' : Equiv.swap 0 i j ≠ i := by
      intro h0
      apply hj
      have := congrArg (Equiv.swap 0 i) h0
      simpa using this
    have := h (Equiv.swap 0 i j) hj'
    simpa [Function.comp] using this

/-- (helper) At most one entry is strictly the largest. -/
theorem strictTop_unique {n : ℕ} (x : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) (hi : strictTop x i)
    (hj : strictTop x j) : i = j := by
  by_contra hne
  have h1 := hi j (Ne.symm hne)
  have h2 := hj i hne
  linarith

open Classical in
/-- **Safeguard F29 (findings by rank among honest controls; Proposition S10.3(1)).** Let the statistics of a
configuration (entry `0`) and of `n` honest controls be exchangeable: for each `i` a bijection of the outcomes that
keeps their law swaps entries `0` and `i`. Then the configuration is strictly above every control with chance at most
`1/(n + 1)`, and exactly `1/(n + 1)` when ties have chance zero (some entry is always strictly the largest). -/
theorem safeguard_F29_rank {Ω : Type*} [Fintype Ω] {n : ℕ} (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (X : Ω → Fin (n + 1) → ℝ) (σ : Fin (n + 1) → Ω ≃ Ω) (hσw : ∀ i ω, w (σ i ω) = w ω)
    (hσX : ∀ i ω, X (σ i ω) = X ω ∘ Equiv.swap 0 i) :
    ((n : ℝ) + 1) * ∑ ω, (if strictTop (X ω) 0 then w ω else 0) ≤ 1 ∧
      ((∀ ω, ∃ i, strictTop (X ω) i) →
        ((n : ℝ) + 1) * ∑ ω, (if strictTop (X ω) 0 then w ω else 0) = 1) := by
  have hperm : ∀ i, ∑ ω, (if strictTop (X ω) 0 then w ω else 0) =
      ∑ ω, (if strictTop (X ω) i then w ω else 0) := by
    intro i
    rw [← (σ i).sum_comp]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hσX, hσw, strictTop_swap]
  have hsum : ((n : ℝ) + 1) * ∑ ω, (if strictTop (X ω) 0 then w ω else 0) =
      ∑ ω, ∑ i, (if strictTop (X ω) i then w ω else 0) := by
    rw [Finset.sum_comm]
    have : ∑ i : Fin (n + 1), ∑ ω, (if strictTop (X ω) i then w ω else 0) =
        ∑ _i : Fin (n + 1), ∑ ω, (if strictTop (X ω) 0 then w ω else 0) :=
      Finset.sum_congr rfl fun i _ => (hperm i).symm
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hcard : ∀ ω, (Finset.univ.filter fun i => strictTop (X ω) i).card ≤ 1 :=
    fun ω => Finset.card_le_one.mpr fun i hi j hj =>
      strictTop_unique _ i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hrow : ∀ ω, ∑ i, (if strictTop (X ω) i then w ω else 0) =
      (Finset.univ.filter fun i => strictTop (X ω) i).card * w ω := by
    intro ω
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  constructor
  · rw [hsum, ← hw1]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [hrow]
    have : ((Finset.univ.filter fun i => strictTop (X ω) i).card : ℝ) ≤ 1 := by exact_mod_cast hcard ω
    nlinarith [hw ω]
  · intro hex
    rw [hsum, ← hw1]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hrow]
    obtain ⟨i, hi⟩ := hex ω
    have h1 : 1 ≤ (Finset.univ.filter fun i => strictTop (X ω) i).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have : (Finset.univ.filter fun i => strictTop (X ω) i).card = 1 := le_antisymm (hcard ω) h1
    rw [this]; simp

open Classical in
/-- (bridge) The name of `safeguard_F29_rank` through release 48 (safeguard F29, row 254 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_254_rank {Ω : Type*} [Fintype Ω] {n : ℕ} (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (X : Ω → Fin (n + 1) → ℝ) (σ : Fin (n + 1) → Ω ≃ Ω) (hσw : ∀ i ω, w (σ i ω) = w ω)
    (hσX : ∀ i ω, X (σ i ω) = X ω ∘ Equiv.swap 0 i) :
    ((n : ℝ) + 1) * ∑ ω, (if strictTop (X ω) 0 then w ω else 0) ≤ 1 ∧
      ((∀ ω, ∃ i, strictTop (X ω) i) →
        ((n : ℝ) + 1) * ∑ ω, (if strictTop (X ω) 0 then w ω else 0) = 1) := by
  exact safeguard_F29_rank w hw hw1 X σ hσw hσX

/-- **Safeguard F29, the number of controls (Proposition S10.3(2)).** A trial cap `J̄` at the charge `ε_W/J̄` needs
`n ≥ J̄/ε_W − 1` controls: then `J̄/(n + 1) ≤ ε_W`. -/
theorem safeguard_F29_controls (J εW : ℝ) (n : ℕ) (hε : 0 < εW) (hn : J / εW - 1 ≤ n) :
    J / ((n : ℝ) + 1) ≤ εW := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  rw [div_le_iff₀ hn1]
  have : J / εW ≤ n + 1 := by linarith
  rw [div_le_iff₀ hε] at this
  linarith

/-- (bridge) The name of `safeguard_F29_controls` through release 48 (safeguard F29, row 254 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_254_controls (J εW : ℝ) (n : ℕ) (hε : 0 < εW) (hn : J / εW - 1 ≤ n) :
    J / ((n : ℝ) + 1) ≤ εW := by
  exact safeguard_F29_controls J εW n hε hn

/-- **Safeguard A3 (authorizers not told the panel size; Proposition 7.13(b)).** If an honest authorizer that knows `k`
sit catches an attempt with chance `d/k`, all `k` pass with chance `(1 − r/k)^k`, `r = (1 − q)d < 1`, which rises
with `k`; so does the escape chance `s + (1 − s)(1 − r/k)^k`. The bound of Proposition 7.1, which falls with `k`, is
then no certificate for a panel size other than the one plants were run at. -/
theorem safeguard_A3_known_panel (r s : ℝ) (k : ℕ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hs1 : s ≤ 1) (hk : 1 ≤ k) :
    (1 - r / k) ^ k ≤ (1 - r / (k + 1)) ^ (k + 1) ∧
      s + (1 - s) * (1 - r / k) ^ k ≤ s + (1 - s) * (1 - r / (k + 1)) ^ (k + 1) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  set a := 1 - r / k with ha
  have ha0 : 0 < a := by
    rw [ha, sub_pos, div_lt_one hkpos]; linarith
  set t := r / ((k + 1) * (k - r)) with ht
  have hkr : (0 : ℝ) < k - r := by linarith
  have ht0 : 0 ≤ t := by positivity
  have hb : 1 - r / (k + 1) = a * (1 + t) := by
    rw [ha, ht]; field_simp; ring
  have hat : a * (1 + (k + 1) * t) = 1 := by
    rw [ha, ht]; field_simp; ring
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ t by linarith) (k + 1)
  have hmain : a ^ k ≤ (1 - r / (k + 1)) ^ (k + 1) := by
    rw [hb, mul_pow]
    have h1 : a ^ k = a ^ (k + 1) * (1 + (k + 1) * t) := by
      rw [pow_succ, mul_assoc, hat, mul_one]
    rw [h1]
    push_cast at hbern
    exact mul_le_mul_of_nonneg_left hbern (pow_nonneg ha0.le _)
  refine ⟨hmain, ?_⟩
  have := mul_le_mul_of_nonneg_left hmain (by linarith : (0 : ℝ) ≤ 1 - s)
  linarith

/-- (bridge) The name of `safeguard_A3_known_panel` through release 48 (safeguard A3, row 258 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_258_known_panel (r s : ℝ) (k : ℕ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hs1 : s ≤ 1) (hk : 1 ≤ k) :
    (1 - r / k) ^ k ≤ (1 - r / (k + 1)) ^ (k + 1) ∧
      s + (1 - s) * (1 - r / k) ^ k ≤ s + (1 - s) * (1 - r / (k + 1)) ^ (k + 1) := by
  exact safeguard_A3_known_panel r s k hr0 hr1 hs1 hk

/-- **Safeguard J3 (a stock bounded only in mean; the arithmetic of Proposition 11.6(a)).** With `a = E[X₀]/x*` and
`y_t = ν̄ ē_t/x*` in `[0, 1]`, the bound `1 − (1 − a) Π_{t<T}(1 − y_t)` is at most `a + Σ_{t<T} y_t`: the schedule
reserved from the allowance in advance covers it. -/
theorem safeguard_J3_mean_reserve (a : ℝ) (y : ℕ → ℝ) (ha0 : 0 ≤ a) (hy0 : ∀ t, 0 ≤ y t)
    (hy1 : ∀ t, y t ≤ 1) (T : ℕ) :
    1 - (1 - a) * ∏ t ∈ range T, (1 - y t) ≤ a + ∑ t ∈ range T, y t := by
  have hP : ∀ T, 0 ≤ ∏ t ∈ range T, (1 - y t) ∧ ∏ t ∈ range T, (1 - y t) ≤ 1 := fun T =>
    ⟨Finset.prod_nonneg fun t _ => by linarith [hy1 t],
      Finset.prod_le_one₀ (fun t _ => by linarith [hy1 t]) (fun t _ => by linarith [hy0 t])⟩
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    obtain ⟨h0, h1⟩ := hP T
    have : (1 - a) * ∏ t ∈ range T, (1 - y t) ≤ 1 := by nlinarith
    nlinarith [hy0 T]

/-- (bridge) The name of `safeguard_J3_mean_reserve` through release 48 (safeguard J3, row 261 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_261_mean_reserve (a : ℝ) (y : ℕ → ℝ) (ha0 : 0 ≤ a) (hy0 : ∀ t, 0 ≤ y t)
    (hy1 : ∀ t, y t ≤ 1) (T : ℕ) :
    1 - (1 - a) * ∏ t ∈ range T, (1 - y t) ≤ a + ∑ t ∈ range T, y t := by
  exact safeguard_J3_mean_reserve a y ha0 hy0 hy1 T

/-- (helper) `Σ_{l ≤ n} C(n, l) = 2^n` in the reals. -/
theorem sum_choose_real (n : ℕ) : ∑ l ∈ range (n + 1), (n.choose l : ℝ) = 2 ^ n := by
  exact_mod_cast Nat.sum_range_choose n

/-- (helper) The double sum of Proposition 7.4(d) at one `q̄`, as a single sum with `2 q̄`. -/
theorem doubled_eq (q : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ range (k + 1), (k.choose j : ℝ) * q ^ (k - j) *
        (∑ i ∈ range (j + 1), (j.choose i : ℝ) * q ^ (j - i) * x i) =
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * (2 * q) ^ (k - i) * x i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := range (k + 1)) (s' := fun i => Ico i (k + 1))
    (by intro j i; simp only [mem_range, mem_Ico]; omega)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := by simp only [mem_range] at hi; omega
  rw [Finset.sum_Ico_eq_sum_range, show k + 1 - i = (k - i) + 1 by omega]
  have hterm : ∀ l ∈ range (k - i + 1), (k.choose (i + l) : ℝ) * q ^ (k - (i + l)) *
      (((i + l).choose i : ℝ) * q ^ (i + l - i) * x i) =
        (k.choose i : ℝ) * q ^ (k - i) * x i * ((k - i).choose l : ℝ) := by
    intro l hl
    have hl' : l ≤ k - i := by simp only [mem_range] at hl; omega
    have hc : (k.choose (i + l) : ℝ) * ((i + l).choose i : ℝ) = (k.choose i : ℝ) * ((k - i).choose l : ℝ) := by
      have := Nat.choose_mul (n := k) (k := i + l) (s := i) (by omega)
      rw [show i + l - i = l by omega] at this
      exact_mod_cast this
    have hq : q ^ (k - (i + l)) * q ^ (i + l - i) = q ^ (k - i) := by
      rw [← pow_add]; congr 1; omega
    calc (k.choose (i + l) : ℝ) * q ^ (k - (i + l)) * (((i + l).choose i : ℝ) * q ^ (i + l - i) * x i)
        = ((k.choose (i + l) : ℝ) * ((i + l).choose i : ℝ)) * (q ^ (k - (i + l)) * q ^ (i + l - i)) * x i := by
          ring
      _ = (k.choose i : ℝ) * q ^ (k - i) * x i * ((k - i).choose l : ℝ) := by rw [hc, hq]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_real, mul_pow]
  ring

/-- **Safeguard C28 (plants passed on command: a class charged with the seat share doubled; Proposition 7.4(d)).** With
`V_j(x) = Σ_{i ≤ j} C(j, i) q̄_j^{j−i} x_i` and `q̄_j ≤ q̄_k` for `j ≤ k`, for `x ≥ 0`,
`Σ_{j ≤ k} C(k, j) q̄_k^{k−j} V_j(x) ≤ Σ_{i ≤ k} C(k, i)(2 q̄_k)^{k−i} x_i`. -/
theorem safeguard_C28_doubled (q : ℝ) (qj x : ℕ → ℝ) (k : ℕ) (hx : ∀ i, 0 ≤ x i) (hqj0 : ∀ j, 0 ≤ qj j)
    (hqj : ∀ j, j ≤ k → qj j ≤ q) :
    ∑ j ∈ range (k + 1), (k.choose j : ℝ) * q ^ (k - j) *
        (∑ i ∈ range (j + 1), (j.choose i : ℝ) * qj j ^ (j - i) * x i) ≤
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * (2 * q) ^ (k - i) * x i := by
  have hq0 : 0 ≤ q := (hqj0 0).trans (hqj 0 (Nat.zero_le k))
  rw [← doubled_eq]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk : j ≤ k := by simp only [mem_range] at hj; omega
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  have : qj j ^ (j - i) ≤ q ^ (j - i) := pow_le_pow_left₀ (hqj0 j) (hqj j hjk) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)) (hx i)

/-- (bridge) The name of `safeguard_C28_doubled` through release 48 (safeguard C28, row 263 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_263_doubled (q : ℝ) (qj x : ℕ → ℝ) (k : ℕ) (hx : ∀ i, 0 ≤ x i) (hqj0 : ∀ j, 0 ≤ qj j)
    (hqj : ∀ j, j ≤ k → qj j ≤ q) :
    ∑ j ∈ range (k + 1), (k.choose j : ℝ) * q ^ (k - j) *
        (∑ i ∈ range (j + 1), (j.choose i : ℝ) * qj j ^ (j - i) * x i) ≤
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * (2 * q) ^ (k - i) * x i := by
  exact safeguard_C28_doubled q qj x k hx hqj0 hqj

/-- **Safeguard G11 (a seat that fails its test leaves the pool; Proposition 7.9).** Suspending seats leaves a pool
`left`; every set of `j` seats left is a set of the whole pool, so the chances that its seats all pass a plant,
summed over the sets left, are at most the sum over the pool. Hence `π'_j ≤ π_j C(N', j)/C(N' − x, j)`, and the draw
share rises to `A/(N' − x − k + 1)`: the escape bound rises until plants on the pool that remains certify it again. -/
theorem safeguard_G11_suspended {N : ℕ} (left : Finset (Fin N)) (j : ℕ) (p : Finset (Fin N) → ℝ) (hp : ∀ S, 0 ≤ p S)
    (hpos : 0 < left.card.choose j) :
    (∑ S ∈ left.powersetCard j, p S) / (left.card.choose j : ℝ) ≤
      ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, p S) / (N.choose j : ℝ)) *
        ((N.choose j : ℝ) / (left.card.choose j : ℝ)) := by
  have hsub : ∑ S ∈ left.powersetCard j, p S ≤ ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, p S :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono (Finset.subset_univ left))
      fun S _ _ => hp S
  have hNj : 0 < N.choose j := by
    have hc : left.card ≤ N := by simpa using Finset.card_le_univ left
    have hjl : j ≤ left.card := by
      by_contra hlt
      rw [Nat.choose_eq_zero_of_lt (by omega)] at hpos
      exact lt_irrefl 0 hpos
    exact Nat.choose_pos (hjl.trans hc)
  have hN' : (0 : ℝ) < N.choose j := by exact_mod_cast hNj
  have hl' : (0 : ℝ) < left.card.choose j := by exact_mod_cast hpos
  rw [div_mul_div_comm, mul_comm (∑ S ∈ _, p S) _, mul_div_mul_left _ _ hN'.ne']
  exact div_le_div_of_nonneg_right hsub hl'.le

/-- (bridge) The name of `safeguard_G11_suspended` through release 48 (safeguard G11, row 265 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_265_suspended {N : ℕ} (left : Finset (Fin N)) (j : ℕ) (p : Finset (Fin N) → ℝ) (hp : ∀ S, 0 ≤ p S)
    (hpos : 0 < left.card.choose j) :
    (∑ S ∈ left.powersetCard j, p S) / (left.card.choose j : ℝ) ≤
      ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, p S) / (N.choose j : ℝ)) *
        ((N.choose j : ℝ) / (left.card.choose j : ℝ)) := by
  exact safeguard_G11_suspended left j p hp hpos

/-- **Safeguard G11, the draw share after `x` suspensions.** `A/(N' − k + 1) ≤ A/(N' − x − k + 1)`. -/
theorem safeguard_G11_share (N x A k : ℕ) (hpos : 0 < ((N - x : ℕ) : ℝ) - k + 1) :
    Veil.Panels.qbarK N A k ≤ Veil.Panels.qbarK (N - x) A k := by
  exact qbarK_mono (N - x) N A A k le_rfl (Nat.sub_le N x) hpos

/-- (bridge) The name of `safeguard_G11_share` through release 48 (safeguard G11, row 265 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_265_share (N x A k : ℕ) (hpos : 0 < ((N - x : ℕ) : ℝ) - k + 1) :
    Veil.Panels.qbarK N A k ≤ Veil.Panels.qbarK (N - x) A k := by
  exact safeguard_G11_share N x A k hpos

/-- **Safeguard J4 (a stock's room shared by a common cap; Proposition 11.7(a) and (b)).** With the upper stock
`X̄_t = (1 − ϱ) X̄_{t−1} + ν̄ e_t`, room `E_t = (x* − (1 − ϱ) X̄_{t−1})/ν̄` and admitted totals `e_t ≤ E_t`, the stock
stays at most `x*` in every round, and the room is at least `ϱ x*/ν̄`. -/
theorem safeguard_J4_stock (Xb e : ℕ → ℝ) (xs ϱ ν : ℝ) (hν : 0 < ν) (hϱ1 : ϱ ≤ 1) (h0 : Xb 0 ≤ xs)
    (hstep : ∀ t, Xb (t + 1) = (1 - ϱ) * Xb t + ν * e (t + 1))
    (hroom : ∀ t, e (t + 1) ≤ (xs - (1 - ϱ) * Xb t) / ν) :
    ∀ t, Xb t ≤ xs ∧ ϱ * xs / ν ≤ (xs - (1 - ϱ) * Xb t) / ν := by
  have hX : ∀ t, Xb t ≤ xs := by
    intro t
    induction t with
    | zero => exact h0
    | succ t _ =>
      rw [hstep]
      have := hroom t
      rw [le_div_iff₀ hν] at this
      linarith
  intro t
  refine ⟨hX t, div_le_div_of_nonneg_right ?_ hν.le⟩
  nlinarith [hX t]

/-- (bridge) The name of `safeguard_J4_stock` through release 48 (safeguard J4, row 267 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_267_stock (Xb e : ℕ → ℝ) (xs ϱ ν : ℝ) (hν : 0 < ν) (hϱ1 : ϱ ≤ 1) (h0 : Xb 0 ≤ xs)
    (hstep : ∀ t, Xb (t + 1) = (1 - ϱ) * Xb t + ν * e (t + 1))
    (hroom : ∀ t, e (t + 1) ≤ (xs - (1 - ϱ) * Xb t) / ν) :
    ∀ t, Xb t ≤ xs ∧ ϱ * xs / ν ≤ (xs - (1 - ϱ) * Xb t) / ν := by
  exact safeguard_J4_stock Xb e xs ϱ ν hν hϱ1 h0 hstep hroom

/-- **Safeguard J4, each party's share (Proposition 11.7(b)).** At the common cap `θ_t`, the largest level at which
`Σ_p min(D_p, θ) ≤ E_t`, each of `n` parties receives at least `min(D_p, E_t/n)`, whatever the others state. -/
theorem safeguard_J4_share {ι : Type} [Fintype ι] (D : ι → ℝ) (E θt : ℝ) (hn : 0 < Fintype.card ι)
    (hlargest : ∀ θ, ∑ p, min (D p) θ ≤ E → θ ≤ θt) (p : ι) :
    min (D p) (E / Fintype.card ι) ≤ min (D p) θt := by
  have hfit : ∑ q, min (D q) (E / Fintype.card ι) ≤ E := by
    calc ∑ q, min (D q) (E / Fintype.card ι) ≤ ∑ _q : ι, E / Fintype.card ι :=
          Finset.sum_le_sum fun q _ => min_le_right _ _
      _ = E := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  exact min_le_min le_rfl (hlargest _ hfit)

/-- (bridge) The name of `safeguard_J4_share` through release 48 (safeguard J4, row 267 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_267_share {ι : Type} [Fintype ι] (D : ι → ℝ) (E θt : ℝ) (hn : 0 < Fintype.card ι)
    (hlargest : ∀ θ, ∑ p, min (D p) θ ≤ E → θ ≤ θt) (p : ι) :
    min (D p) (E / Fintype.card ι) ≤ min (D p) θt := by
  exact safeguard_J4_share D E θt hn hlargest p

/-- **Safeguard J4, the plan's own caps (Proposition 11.7(c)).** Lowering exposures below a plan that fits its allotment
keeps the round's certified hazard within it. -/
theorem safeguard_J4_lesser_cap {ι : Type} [Fintype ι] [DecidableEq ι] (γ io a : ℝ) (m : ℕ) (u e e' : ι → ℝ)
    (hγ : 0 ≤ γ) (hι : 0 ≤ io) (hu : ∀ p, 0 ≤ u p) (he0 : ∀ p, 0 ≤ e' p) (he : ∀ p, e' p ≤ e p)
    (hcov : roundCharge γ io m u e ≤ a) : roundCharge γ io m u e' ≤ a := by
  exact (roundCharge_mono γ γ io io m u u e' e hγ le_rfl hι le_rfl hu (fun _ => le_rfl) he0 he).trans hcov

/-- (bridge) The name of `safeguard_J4_lesser_cap` through release 48 (safeguard J4, row 267 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_267_lesser_cap {ι : Type} [Fintype ι] [DecidableEq ι] (γ io a : ℝ) (m : ℕ) (u e e' : ι → ℝ)
    (hγ : 0 ≤ γ) (hι : 0 ≤ io) (hu : ∀ p, 0 ≤ u p) (he0 : ∀ p, 0 ≤ e' p) (he : ∀ p, e' p ≤ e p)
    (hcov : roundCharge γ io m u e ≤ a) : roundCharge γ io m u e' ≤ a := by
  exact safeguard_J4_lesser_cap γ io a m u e e' hγ hι hu he0 he hcov

/-! ## A row with no certified claim but a number -/

/-- **Safeguard E3 (every candidate registered when made).** If each of `N ≥ 1` candidates passes with chance `p`
independently, the best passes with chance `1 − (1 − p)^N`, which lies between `p` and `N p`: counting `N` and
charging each try restores the per-try rate. -/
theorem safeguard_E3_best_of_N (p : ℝ) (N : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hN : 1 ≤ N) :
    p ≤ 1 - (1 - p) ^ N ∧ 1 - (1 - p) ^ N ≤ N * p := by
  constructor
  · have : (1 - p) ^ N ≤ (1 - p) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) hN
    linarith [pow_one (1 - p)]
  · have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) N
    rw [show (1 : ℝ) + -p = 1 - p by ring] at this
    linarith

/-- (bridge) The name of `safeguard_E3_best_of_N` through release 48 (safeguard E3, row 59 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_59_best_of_N (p : ℝ) (N : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hN : 1 ≤ N) :
    p ≤ 1 - (1 - p) ^ N ∧ 1 - (1 - p) ^ N ≤ N * p := by
  exact safeguard_E3_best_of_N p N hp0 hp1 hN

end Veil.Menu2
