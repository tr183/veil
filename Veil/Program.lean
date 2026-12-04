/-
veil: the round's program, completed (Section 10 and Appendix C). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Program_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
The model is `Veil.Round`'s: parties form a finite type `ι` with `n = Fintype.card ι` members; `e p` is party `p`'s
exposure in one round; with `c = γ·ῑ`, `u p` party `p`'s non-deliberate hazard per unit, and `m` the number of parties
an adversary may hold, the certified hazard of `e` is `hazard m c u e = c·Top_m(e) + Σ_p u p·e p`, and the round's
allotment `a` bounds it. `Veil.Round` proves that the common cap is the most every party can be served to and, at that
floor, the only allocation; the role lottery's bound and its attainment; the cap rule's guarantee; and the room's level.
This file adds what those statements leave out: that the tight cap exists and is the largest; that the common cap is the
unique leximin-optimal allocation; the sets of best records and the closed form of the price of the floor, with
uniqueness above it; that no party gains useful work by misstating its own demand; the room's exchange and displacement;
the round with removal; and the interval of weights of Appendix C.
-/
import Veil.Round

open scoped BigOperators

namespace Veil.Program

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (helper) For `m ≤ n`, `Top_m` of one unit on each party of `T` is `min m |T|`. -/
theorem topSum_ind (m : ℕ) (T : Finset ι) (hm : m ≤ Fintype.card ι) :
    topSum m (ind T) = ((min m T.card : ℕ) : ℝ) := by
  apply le_antisymm
  · rw [topSum_le_iff m (ind T) _ hm]
    intro A hA
    have h1 : ∑ p ∈ A, ind T p ≤ (A.card : ℝ) := by
      calc ∑ p ∈ A, ind T p ≤ ∑ _p ∈ A, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
            unfold ind; split_ifs <;> norm_num
        _ = A.card := by simp
    have h2 : ∑ p ∈ A, ind T p ≤ (T.card : ℝ) := by
      rw [← sum_ind T]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun p _ _ => ind_nonneg T p
    rw [hA] at h1
    rw [Nat.cast_min]
    exact le_min h1 h2
  · rcases le_total m T.card with h | h
    · obtain ⟨A, hAT, hAc⟩ := Finset.exists_subset_card_eq h
      have h1 : ∑ p ∈ A, ind T p = (A.card : ℝ) := by
        rw [Finset.sum_congr rfl fun p hp => ind_of_mem (hAT hp)]
        simp
      have h2 := le_topSum m (ind T) A hAc
      rw [h1, hAc] at h2
      rw [min_eq_left h]
      exact h2
    · obtain ⟨A, hTA, hAc⟩ := Finset.exists_superset_card_eq h hm
      have h1 : ∑ p ∈ A, ind T p = (T.card : ℝ) := by
        rw [← sum_ind T]
        exact Finset.sum_subset (Finset.subset_univ A) fun p _ hp => ind_of_not_mem fun hpT => hp (hTA hpT)
      have h2 := le_topSum m (ind T) A hAc
      rw [h1] at h2
      rw [min_eq_right h]
      exact h2

/-- (helper) `Σ_p u p·ind T p = Σ_{p ∈ T} u p`. -/
theorem sum_mul_ind (u : ι → ℝ) (T : Finset ι) : ∑ p, u p * ind T p = ∑ p ∈ T, u p := by
  rw [← Finset.sum_add_sum_compl T (fun p => u p * ind T p)]
  have h1 : ∑ p ∈ T, u p * ind T p = ∑ p ∈ T, u p :=
    Finset.sum_congr rfl fun p hp => by rw [ind_of_mem hp, mul_one]
  have h2 : ∑ p ∈ Tᶜ, u p * ind T p = 0 :=
    Finset.sum_eq_zero fun p hp => by rw [ind_of_not_mem (Finset.mem_compl.mp hp), mul_zero]
  rw [h1, h2, add_zero]

/-- **The hazard of one unit to each party of a set (Proposition 10.2).** For `m ≤ n`, giving one unit to each party
of `T` and none to the others has `Top_m = min m |T|`, so its certified hazard is `c·min m |T| + Σ_{p ∈ T} u p`. -/
theorem hazard_ind (m : ℕ) (c : ℝ) (u : ι → ℝ) (T : Finset ι) (hm : m ≤ Fintype.card ι) :
    hazard m c u (ind T) = c * ((min m T.card : ℕ) : ℝ) + ∑ p ∈ T, u p := by
  unfold hazard
  rw [topSum_ind m T hm, sum_mul_ind u T]

/-- (helper) If every value on `A` is at most every value on `B` and `|A| = |B|`, then `Σ_A ≤ Σ_B`. -/
theorem sum_le_of_le_card (u : ι → ℝ) (A B : Finset ι) (hAB : ∀ p ∈ A, ∀ q ∈ B, u p ≤ u q)
    (hc : A.card = B.card) : ∑ p ∈ A, u p ≤ ∑ p ∈ B, u p := by
  rcases A.eq_empty_or_nonempty with h0 | hne
  · have hB : B = ∅ := Finset.card_eq_zero.mp (by rw [← hc, h0, Finset.card_empty])
    rw [h0, hB]
  · obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image A u hne
    have h1 : ∑ p ∈ A, u p ≤ (A.card : ℝ) * u p₀ := sum_le_card_mul' u (u p₀) A hmax
    have h2 : (B.card : ℝ) * u p₀ ≤ ∑ q ∈ B, u q := by
      have h3 := Finset.card_nsmul_le_sum B u (u p₀) fun q hq => hAB p₀ hp₀ q hq
      rwa [nsmul_eq_mul] at h3
    rw [hc] at h1
    linarith

/-- **The best sets are those of the best records (Proposition 10.2).** If no party of `S` has a larger
non-deliberate hazard than any party outside `S`, then every set `T` of as many parties has at least the hazard of
one unit each that `S` has. So the most work per unit of hazard over sets, `R* = max_k k/(c·min(m, k) + U_(k))` with
`U_(k)` the sum of the `k` smallest `u p`, is attained by the parties with the `k*` best records for some `k*`. -/
theorem best_set_by_record (m : ℕ) (c : ℝ) (u : ι → ℝ) (S T : Finset ι)
    (hS : ∀ p ∈ S, ∀ q ∉ S, u p ≤ u q) (hcard : T.card = S.card) :
    hazard m c u (ind S) ≤ hazard m c u (ind T) := by
  unfold hazard
  have htop : topSum m (ind S) = topSum m (ind T) := by
    rcases le_or_gt m (Fintype.card ι) with hm | hm
    · rw [topSum_ind m S hm, topSum_ind m T hm, hcard]
    · rw [topSum_of_lt _ hm, topSum_of_lt _ hm]
  rw [htop, sum_mul_ind u S, sum_mul_ind u T]
  have hS1 := Finset.sum_filter_add_sum_filter_not S (fun p => p ∈ T) u
  have hT1 := Finset.sum_filter_add_sum_filter_not T (fun p => p ∈ S) u
  have hint : S.filter (fun p => p ∈ T) = T.filter (fun p => p ∈ S) := by
    ext p
    simp only [Finset.mem_filter]
    tauto
  have hcS := Finset.card_filter_add_card_filter_not (s := S) (fun p => p ∈ T)
  have hcT := Finset.card_filter_add_card_filter_not (s := T) (fun p => p ∈ S)
  have hdiff : ∑ p ∈ S.filter (fun p => ¬ p ∈ T), u p ≤ ∑ p ∈ T.filter (fun p => ¬ p ∈ S), u p := by
    apply sum_le_of_le_card
    · intro p hp q hq
      exact hS p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).2
    · rw [hint] at hcS
      omega
  rw [hint] at hS1
  linarith

/-- (helper) `Top_m` of exposures that move continuously with a real parameter moves continuously. -/
theorem topSum_continuous (m : ℕ) (f : ℝ → ι → ℝ) (hf : ∀ p, Continuous fun θ => f θ p) :
    Continuous fun θ => topSum m (f θ) := by
  by_cases h : ((Finset.univ : Finset ι).powersetCard m).Nonempty
  · have e : (fun θ => topSum m (f θ)) =
        fun θ => ((Finset.univ : Finset ι).powersetCard m).sup' h (fun A => ∑ p ∈ A, f θ p) :=
      funext fun θ => topSum_eq_sup' (f θ) h
    rw [e]
    exact Continuous.finset_sup'_apply h fun A _ => continuous_finsetSum A fun p _ => hf p
  · have e : (fun θ => topSum m (f θ)) = fun _ => (0 : ℝ) := funext fun θ => by rw [topSum, dif_neg h]
    rw [e]
    exact continuous_const

/-- **The tight cap exists and is the largest (Proposition 10.1).** Let `c > 0`, every `u p ≥ 0`, `0 < m ≤ n`, every
demand `D p ≥ 0` and the allotment `a ≥ 0`. Some cap `θ ≥ 0` is within the allotment (`hazard (min D θ) ≤ a`) and is
tight: either it is at least every demand (demand does not bind) or it uses the whole allotment. It is the largest:
every cap `θ'` within the allotment gives every party at most what `θ` gives it. -/
theorem cap_exists (m : ℕ) (c a : ℝ) (u D : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hD : ∀ p, 0 ≤ D p) (ha : 0 ≤ a) :
    ∃ θ : ℝ, 0 ≤ θ ∧ hazard m c u (fun p => min (D p) θ) ≤ a ∧
      ((∀ q, D q ≤ θ) ∨ hazard m c u (fun p => min (D p) θ) = a) ∧
      ∀ θ' : ℝ, hazard m c u (fun p => min (D p) θ') ≤ a → ∀ p, min (D p) θ' ≤ min (D p) θ := by
  have hgc : Continuous fun θ : ℝ => hazard m c u (fun p => min (D p) θ) := by
    unfold hazard
    exact (continuous_const.mul (topSum_continuous m (fun θ p => min (D p) θ)
      fun p => continuous_const.min continuous_id)).add
      (continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_const.min continuous_id))
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ q, D q := ⟨_, rfl⟩
  have hDM : ∀ q, D q ≤ M := fun q => by
    rw [hM]
    exact Finset.single_le_sum (f := D) (fun r _ => hD r) (Finset.mem_univ q)
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun q _ => hD q
  have hg0 : hazard m c u (fun p => min (D p) 0) = 0 := by
    have e : (fun p => min (D p) 0) = fun _ => (0 : ℝ) := funext fun p => min_eq_right (hD p)
    rw [e]
    unfold hazard
    rw [topSum_zero]
    simp
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {θ | θ ∈ Set.Icc 0 M ∧ hazard m c u (fun p => min (D p) θ) ≤ a} :=
    ⟨_, rfl⟩
  have hmemS : ∀ θ, θ ∈ S ↔ (0 ≤ θ ∧ θ ≤ M) ∧ hazard m c u (fun p => min (D p) θ) ≤ a := fun θ => by
    rw [hS]
    rfl
  have hSc : IsClosed S := by
    rw [hS]
    exact isClosed_Icc.inter (isClosed_le hgc continuous_const)
  have hS0 : (0 : ℝ) ∈ S := (hmemS 0).mpr ⟨⟨le_rfl, hM0⟩, by rw [hg0]; exact ha⟩
  have hSb : BddAbove S := ⟨M, fun θ hθ => ((hmemS θ).mp hθ).1.2⟩
  have hmem : sSup S ∈ S := hSc.csSup_mem ⟨0, hS0⟩ hSb
  have hle : ∀ θ ∈ S, θ ≤ sSup S := fun θ hθ => le_csSup hSb hθ
  obtain ⟨⟨h0θ, hθM⟩, hθa⟩ := (hmemS _).mp hmem
  refine ⟨sSup S, h0θ, hθa, ?_, ?_⟩
  · by_cases hall : ∀ q, D q ≤ sSup S
    · exact Or.inl hall
    · right
      push Not at hall
      obtain ⟨q, hq⟩ := hall
      refine le_antisymm hθa ?_
      by_contra hlt
      push Not at hlt
      have hev : ∀ᶠ θ in nhds (sSup S), hazard m c u (fun p => min (D p) θ) < a :=
        (hgc.tendsto (sSup S)).eventually (gt_mem_nhds hlt)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have hθq : sSup S < M := lt_of_lt_of_le hq (hDM q)
      have h2 : sSup S < min (sSup S + ε / 2) M := lt_min (by linarith) hθq
      have hd : dist (min (sSup S + ε / 2) M) (sSup S) < ε := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_left (sSup S + ε / 2) M]
      have hy : min (sSup S + ε / 2) M ∈ S :=
        (hmemS _).mpr ⟨⟨by linarith, min_le_right _ _⟩, (hball hd).le⟩
      have h3 := hle _ hy
      linarith
  · intro θ' hθ' p
    rcases lt_or_ge θ' 0 with hneg | hnn
    · exact (min_le_right _ _).trans (hneg.le.trans (le_min (hD p) h0θ))
    · have hmin : (fun q => min (D q) (min θ' M)) = fun q => min (D q) θ' := funext fun q => by
        rw [← min_assoc]
        exact min_eq_left ((min_le_left _ _).trans (hDM q))
      have hin : min θ' M ∈ S := (hmemS _).mpr ⟨⟨le_min hnn hM0, min_le_right _ _⟩, by rw [hmin]; exact hθ'⟩
      have h1 := hle _ hin
      calc min (D p) θ' = min (D p) (min θ' M) := (congrFun hmin p).symm
        _ ≤ min (D p) (sSup S) := min_le_min_left _ h1

/-- The exposures of an allocation as a list sorted from the least up: the order in which leximin compares two
allocations (the least exposures first, then the next least, and so on). -/
noncomputable def sortedValues (e : ι → ℝ) : List ℝ :=
  (Finset.univ.val.map e).sort (· ≤ ·)

/-- (helper) The sorted values of `f` on `S` begin with the value of a party at which `f` is least on `S`. -/
theorem sort_head (f : ι → ℝ) (S : Finset ι) (r : ι) (hr : r ∈ S) (hmin : ∀ s ∈ S, f r ≤ f s) :
    (S.val.map f).sort (· ≤ ·) = f r :: ((S.erase r).val.map f).sort (· ≤ ·) := by
  have h1 : S.val.map f = f r ::ₘ (S.erase r).val.map f := by
    rw [← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase (Finset.mem_val.mpr hr)]
  rw [h1]
  apply Multiset.sort_cons
  intro b hb
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hb
  exact hmin s (Finset.mem_of_mem_erase (Finset.mem_val.mp hs))

/-- (helper) Leximin from two facts, on a set `S` of `k` parties: if some party of `S` gets less under `e` than
under `x`, and every party of `S` that gets more under `e` is at the top level of `x` on `S`, then the sorted values
of `e` on `S` are lexicographically below those of `x`. -/
theorem lex_on (e x : ι → ℝ) : ∀ (k : ℕ) (S : Finset ι), S.card = k → (∃ q ∈ S, e q < x q) →
    (∀ p ∈ S, x p < e p → ∀ r ∈ S, x r ≤ x p) →
    List.Lex (· < ·) ((S.val.map e).sort (· ≤ ·)) ((S.val.map x).sort (· ≤ ·)) := by
  intro k
  induction k with
  | zero =>
    intro S hS hlow _
    obtain ⟨q, hq, _⟩ := hlow
    rw [Finset.card_eq_zero] at hS
    rw [hS] at hq
    simp at hq
  | succ k ih =>
    intro S hS hlow htop
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hr, hrmin⟩ := Finset.exists_min_image S x hne
    obtain ⟨pe, hpe, hpemin⟩ := Finset.exists_min_image S e hne
    rcases lt_or_ge (e pe) (x r) with hlt | hge
    · rw [sort_head x S r hr hrmin, sort_head e S pe hpe hpemin]
      exact List.Lex.rel hlt
    · have her : e r = x r := by
        refine le_antisymm ?_ (hge.trans (hpemin r hr))
        by_contra hgt
        push Not at hgt
        obtain ⟨q, hq, hql⟩ := hlow
        have h1 := htop r hr hgt q hq
        have h2 := hrmin q hq
        have h3 := hpemin q hq
        linarith
      have hemin : ∀ s ∈ S, e r ≤ e s := fun s hs => by
        rw [her]
        exact hge.trans (hpemin s hs)
      rw [sort_head x S r hr hrmin, sort_head e S r hr hemin, her]
      apply List.Lex.cons
      apply ih (S.erase r)
      · rw [Finset.card_erase_of_mem hr]
        omega
      · obtain ⟨q, hq, hql⟩ := hlow
        refine ⟨q, Finset.mem_erase.mpr ⟨fun hqr => ?_, hq⟩, hql⟩
        rw [hqr, her] at hql
        exact lt_irrefl _ hql
      · intro p hp hpx r' hr'
        exact htop p (Finset.mem_of_mem_erase hp) hpx r' (Finset.mem_of_mem_erase hr')

/-- **The common cap is the unique leximin-optimal allocation (Proposition 10.1).** Let `c > 0`, every `u p ≥ 0` and
`0 < m ≤ n`, and let the cap `θ` be tight: either at least every demand, or using the whole allotment
(`hazard (min D θ) = a`). Every other allocation `e` with `0 ≤ e ≤ D` within the allotment is leximin-worse: its
exposures, sorted from the least up, are lexicographically smaller than those of `min D θ`. -/
theorem cap_leximin (m : ℕ) (c a θ : ℝ) (u D e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι)
    (htight : (∀ q, D q ≤ θ) ∨ hazard m c u (fun p => min (D p) θ) = a)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a)
    (hne : e ≠ fun p => min (D p) θ) :
    List.Lex (· < ·) (sortedValues e) (sortedValues (fun p => min (D p) θ)) := by
  unfold sortedValues
  apply lex_on e (fun p => min (D p) θ) _ Finset.univ rfl
  · by_contra hno
    push Not at hno
    apply hne
    rcases htight with hall | hcap
    · funext p
      have h1 : min (D p) θ = D p := min_eq_left (hall p)
      exact le_antisymm (by rw [h1]; exact heD p) (hno p (Finset.mem_univ p))
    · exact cap_unique_at_full_floor m c a θ u D e hc hu hm0 hm hcap (fun p => hno p (Finset.mem_univ p)) heD he
  · intro p _ hpx r _
    have hDp : min (D p) θ < D p := lt_of_lt_of_le hpx (heD p)
    have hθ : min (D p) θ = θ := by
      rcases min_choice (D p) θ with h | h
      · rw [h] at hDp
        exact absurd hDp (lt_irrefl _)
      · exact h
    show min (D r) θ ≤ min (D p) θ
    rw [hθ]
    exact min_le_right _ _

/-- **The price of the floor in closed form (Proposition 10.2).** Write `U = Σ_p u p` and let `R` be the most work per
unit of hazard over sets (`R*`). The set of all `n` parties has work `n` for hazard `c·m + U`, so
`n ≤ R·(c·m + U)`. With `n > 0`, `c > 0`, `m > 0` and `U ≥ 0`, the critical weight `ϖ* = 1 − n/((c·m + U)·R)` lies
in `[0, 1)`, and the common cap's term `1/(c·m + U)` is at least the best set's term `((1 − ϖ)/n)·R` exactly when
`ϖ ≥ ϖ*`. -/
theorem price_of_floor (n c m U R ϖ : ℝ) (hn : 0 < n) (hc : 0 < c) (hm : 0 < m) (hU : 0 ≤ U)
    (hR : n ≤ R * (c * m + U)) :
    0 ≤ 1 - n / ((c * m + U) * R) ∧ 1 - n / ((c * m + U) * R) < 1 ∧
      ((1 - ϖ) / n * R ≤ 1 / (c * m + U) ↔ 1 - n / ((c * m + U) * R) ≤ ϖ) := by
  have hK : 0 < c * m + U := by
    have := mul_pos hc hm
    linarith
  have hR0 : 0 < R := by
    by_contra h
    push Not at h
    nlinarith
  have hKR : 0 < (c * m + U) * R := mul_pos hK hR0
  have hq1 : n / ((c * m + U) * R) ≤ 1 := by
    rw [div_le_one hKR]
    linarith [mul_comm R (c * m + U)]
  have hq0 : 0 < n / ((c * m + U) * R) := div_pos hn hKR
  refine ⟨by linarith, by linarith, ?_⟩
  have e1 : (1 - ϖ) / n * R ≤ 1 / (c * m + U) ↔ (1 - ϖ) * ((c * m + U) * R) ≤ n := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hn hK, one_mul,
      show (1 - ϖ) * R * (c * m + U) = (1 - ϖ) * ((c * m + U) * R) by ring]
  have e2 : (1 - ϖ) * ((c * m + U) * R) ≤ n ↔ 1 - ϖ ≤ n / ((c * m + U) * R) := (le_div_iff₀ hKR).symm
  rw [e1, e2]
  constructor <;> intro h <;> linarith

/-- **Above the critical weight the common cap is the only optimum (Proposition 10.2).** Demand does not bind. Let
`c > 0`, every `u p ≥ 0`, `0 < m ≤ n`, `ϖ ∈ [0, 1]`, let `R` bound work per unit of hazard on sets as in
`layer_cake`, and let `ϖ` lie strictly above the critical weight: `((1 − ϖ)/n)·R < 1/(c·m + U)`. If an allocation
`e ≥ 0` within the allotment, with a floor `φ` at most every `e p`, has role-lottery value
`ϖ·φ + ((1 − ϖ)/n)·Σ_p e p` at least the common cap's value `a/(c·m + U)`, then `e` gives every party exactly
`a/(c·m + U)`. -/
theorem lottery_cap_unique (m : ℕ) (c a R ϖ φ : ℝ) (u e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1)
    (hT : ∀ T : Finset ι, T.Nonempty → (T.card : ℝ) ≤ R * hazard m c u (ind T))
    (hcrit : (1 - ϖ) / Fintype.card ι * R < 1 / (c * m + ∑ p, u p))
    (he0 : ∀ p, 0 ≤ e p) (he : hazard m c u e ≤ a) (hφ : ∀ p, φ ≤ e p)
    (hval : a / (c * m + ∑ p, u p) ≤ ϖ * φ + (1 - ϖ) / Fintype.card ι * ∑ p, e p) :
    e = fun _ => a / (c * m + ∑ p, u p) := by
  have hK := capDen_pos m c u hc hu hm0
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast lt_of_lt_of_le hm0 hm
  obtain ⟨p₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_lt_of_le hm0 hm)
  obtain ⟨q₀, -, hq₀⟩ := Finset.exists_min_image Finset.univ e ⟨p₀, Finset.mem_univ p₀⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = e q₀ := ⟨_, rfl⟩
  have hψe : ∀ p, ψ ≤ e p := fun p => by rw [hψ]; exact hq₀ p (Finset.mem_univ p)
  have hz : ∀ p, 0 ≤ e p - ψ := fun p => sub_nonneg.mpr (hψe p)
  have hsplit : hazard m c u e = hazard m c u (fun p => e p - ψ) + hazard m c u (fun _ => ψ) :=
    hazard_add_of_mono m c u e (fun p => e p - ψ) (fun _ => ψ)
      (fun p => by show e p = (e p - ψ) + ψ; ring)
      (fun p q h => by show e q - ψ ≤ e p - ψ; linarith) (fun p q _ => le_rfl)
  rw [hazard_const m c ψ u hm] at hsplit
  have hsum : ∑ p, e p = ∑ p, (e p - ψ) + (Fintype.card ι : ℝ) * ψ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hlayer : ∑ p, (e p - ψ) ≤ R * hazard m c u (fun p => e p - ψ) :=
    layer_cake m c R u (fun p => e p - ψ) hT hz
  have hzh := hazard_nonneg m c u (fun p => e p - ψ) hc.le hu hz
  obtain ⟨H, hH⟩ : ∃ H, H = hazard m c u (fun p => e p - ψ) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ p, (e p - ψ) := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K, K = c * m + ∑ p, u p := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (1 - ϖ) / Fintype.card ι := ⟨_, rfl⟩
  rw [← hH] at hsplit hlayer hzh
  rw [← hZ] at hsum hlayer
  rw [← hKd] at hsplit hcrit hval hK ⊢
  rw [← hβ] at hcrit hval
  have hβ0 : 0 ≤ β := by rw [hβ]; exact div_nonneg (by linarith) hn.le
  have hβn : β * Fintype.card ι = 1 - ϖ := by rw [hβ]; exact div_mul_cancel₀ _ hn.ne'
  have hφψ : ϖ * φ ≤ ϖ * ψ := mul_le_mul_of_nonneg_left (hφ q₀ |>.trans (by rw [hψ])) hϖ0
  have hβZ : β * Z ≤ β * (R * H) := mul_le_mul_of_nonneg_left hlayer hβ0
  have hval2 : a / K ≤ ψ + β * R * H := by
    have e1 : β * (Z + (Fintype.card ι : ℝ) * ψ) = β * Z + (β * Fintype.card ι) * ψ := by ring
    rw [hsum, e1, hβn] at hval
    have e2 : β * (R * H) = β * R * H := by ring
    linarith
  have hcritK : β * R * K < 1 := by
    have := (lt_div_iff₀ hK).mp hcrit
    linarith
  have hA : a ≤ K * ψ + K * (β * R * H) := by
    have h2 := mul_le_mul_of_nonneg_left hval2 hK.le
    rw [mul_div_cancel₀ a hK.ne', mul_add] at h2
    exact h2
  have hKψ : K * ψ + H ≤ a := by linarith
  have hH0 : H = 0 := by
    have h3 : H * (1 - β * R * K) ≤ 0 := by
      have e3 : K * (β * R * H) = H * (β * R * K) := by ring
      nlinarith
    have h4 : 0 < 1 - β * R * K := by linarith
    by_contra hne
    have h5 : 0 < H := lt_of_le_of_ne hzh (Ne.symm hne)
    have := mul_pos h5 h4
    linarith
  have hZ0 : Z ≤ 0 := by
    have := hlayer
    rw [hH0, mul_zero] at this
    exact this
  have hzero : ∀ p, e p - ψ = 0 := by
    have hZ0' : ∑ p, (e p - ψ) = 0 := le_antisymm (hZ ▸ hZ0) (Finset.sum_nonneg fun p _ => hz p)
    intro p
    exact (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hz p).mp hZ0' p (Finset.mem_univ p)
  have hψK : ψ = a / K := by
    apply le_antisymm
    · rw [le_div_iff₀ hK]
      linarith
    · rw [hH0, mul_zero, add_zero] at hval2
      exact hval2
  funext p
  have := hzero p
  linarith

/-- **No party gains useful work by misstating its own demand (Proposition 10.3(d)).** Let `c > 0`, every `u q ≥ 0`
and `0 < m ≤ n`. The others report `D` (party `p`'s own entry of `D` is replaced). Party `p`'s true demand is `d`;
reporting it, `p` is served `min d θ` under a tight cap `θ` for the reports `D` with `d` at `p`; reporting `d'`
instead, it is served `min d' θ'` under a tight cap `θ'` for the reports `D` with `d'` at `p`. (Tight: within the
allotment, and either at least every report or using the whole allotment.) The useful work it gets from the
misreport, at most its true demand, `min d (min d' θ')`, is at most what the truth gives it. -/
theorem cap_strategyproof (m : ℕ) (c a θ θ' d d' : ℝ) (u D : ι → ℝ) (p : ι) (hc : 0 < c)
    (hu : ∀ q, 0 ≤ u q) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hθ : hazard m c u (fun q => min (Function.update D p d q) θ) ≤ a)
    (hθt : (∀ q, Function.update D p d q ≤ θ) ∨
      hazard m c u (fun q => min (Function.update D p d q) θ) = a)
    (hθ' : hazard m c u (fun q => min (Function.update D p d' q) θ') ≤ a)
    (hθ't : (∀ q, Function.update D p d' q ≤ θ') ∨
      hazard m c u (fun q => min (Function.update D p d' q) θ') = a) :
    min d (min d' θ') ≤ min d θ := by
  rcases le_or_gt d θ with hdθ | hθd
  · rw [min_eq_left hdθ]
    exact min_le_left _ _
  · have hcap : hazard m c u (fun q => min (Function.update D p d q) θ) = a := by
      rcases hθt with hall | h
      · have h1 := hall p
        rw [Function.update_self] at h1
        linarith
      · exact h
    rw [min_eq_right hθd.le]
    by_contra hlt
    push Not at hlt
    obtain ⟨-, h2⟩ := lt_min_iff.mp hlt
    obtain ⟨hd', hθθ'⟩ := lt_min_iff.mp h2
    have hx : ∀ q, min (Function.update D p d q) θ ≤ min (Function.update D p d p) θ := fun q => by
      rw [Function.update_self, min_eq_right hθd.le]
      exact min_le_right _ _
    have hxy : ∀ q, min (Function.update D p d q) θ ≤ min (Function.update D p d' q) θ' := by
      intro q
      by_cases hq : q = p
      · rw [hq, Function.update_self, Function.update_self, min_eq_right hθd.le]
        exact h2.le
      · rw [Function.update_of_ne hq, Function.update_of_ne hq]
        exact min_le_min_left _ hθθ'.le
    have hkey : hazard m c u (fun q => min (Function.update D p d q) θ) +
        c * (min (Function.update D p d' p) θ' - min (Function.update D p d p) θ) ≤
        hazard m c u (fun q => min (Function.update D p d' q) θ') :=
      hazard_raise_max m c u _ _ p hc.le hu hm0 hm hx hxy
    rw [Function.update_self, Function.update_self, min_eq_right hθd.le, hcap] at hkey
    have h5 : 0 < c * (min d' θ' - θ) := mul_pos hc (by linarith)
    linarith

/-- (helper) Raising one party's exposure by `δ`. -/
theorem update_add (e : ι → ℝ) (p : ι) (δ : ℝ) (q : ι) :
    Function.update e p (e p + δ) q = e q + if q = p then δ else 0 := by
  by_cases hq : q = p
  · rw [hq, Function.update_self, if_pos rfl]
  · rw [Function.update_of_ne hq, if_neg hq, add_zero]

/-- (helper) Raising one party by `δ ≥ 0` raises `Top_m` by at most `δ`, for every `m`. -/
theorem topSum_update_le (m : ℕ) (e : ι → ℝ) (p : ι) (δ : ℝ) (hδ : 0 ≤ δ) :
    topSum m (Function.update e p (e p + δ)) ≤ topSum m e + δ := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m (Function.update e p (e p + δ)) hm
    rw [← hAe]
    have h1 : ∑ q ∈ A, Function.update e p (e p + δ) q =
        ∑ q ∈ A, e q + ∑ q ∈ A, (if q = p then δ else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => update_add e p δ q
    have h2 : ∑ q ∈ A, (if q = p then δ else 0) ≤ δ := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> linarith
    have h3 := le_topSum m e A hA
    linarith
  · rw [topSum_of_lt _ hm, topSum_of_lt _ hm]
    linarith

/-- **Total work never buys the room (Proposition 10.4(a)).** Let `c ≥ 0`. Newcomers share a room `R`, all of which
the adversary may hold, so the round's hazard is `c·(Top_m(e) + R) + Σ_q u q·e q + u₀·R`. Moving `δ ≥ 0` from the
room to an established party `p` with `u p ≤ u₀` keeps total work `Σ_q e q + R` the same and does not raise the
hazard. -/
theorem room_move_le (m : ℕ) (c u₀ R δ : ℝ) (u e : ι → ℝ) (p : ι) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hup : u p ≤ u₀) :
    (∑ q, Function.update e p (e p + δ) q) + (R - δ) = (∑ q, e q) + R ∧
      c * (topSum m (Function.update e p (e p + δ)) + (R - δ)) +
          ∑ q, u q * Function.update e p (e p + δ) q + u₀ * (R - δ) ≤
        c * (topSum m e + R) + ∑ q, u q * e q + u₀ * R := by
  have hsum : ∑ q, Function.update e p (e p + δ) q = ∑ q, e q + δ := by
    rw [Finset.sum_congr rfl fun q _ => update_add e p δ q, Finset.sum_add_distrib]
    simp
  have hus : ∀ q, u q * Function.update e p (e p + δ) q = u q * e q + (if q = p then u q * δ else 0) := by
    intro q
    rw [update_add e p δ q, mul_add, mul_ite, mul_zero]
  have hU : ∑ q, u q * Function.update e p (e p + δ) q = ∑ q, u q * e q + u p * δ := by
    rw [Finset.sum_congr rfl fun q _ => hus q, Finset.sum_add_distrib]
    simp
  have htop := topSum_update_le m e p δ hδ
  refine ⟨by rw [hsum]; ring, ?_⟩
  rw [hU]
  have h1 := mul_le_mul_of_nonneg_left htop hc
  have h2 : u p * δ ≤ u₀ * δ := mul_le_mul_of_nonneg_right hup hδ
  linarith

/-- **What a unit of room displaces (Proposition 10.4).** Demand does not bind, every established party is at a
common level and the room is `R`. If the levels `θ₁` with room `R₁` and `θ₂` with room `R₂` both use the whole
allotment `a` (`c·(Top_m(θ) + R) + Σ_p u p·θ + u₀·R = a`), with `m ≤ n` and `c·m + U > 0`, then the established work
changes by `n·(c + u₀)/(c·m + U)` per unit of room: `n·θ₁ − n·θ₂ = (n·(c + u₀)/(c·m + U))·(R₂ − R₁)`. -/
theorem room_displacement (m : ℕ) (c u₀ a θ₁ θ₂ R₁ R₂ : ℝ) (u : ι → ℝ) (hm : m ≤ Fintype.card ι)
    (hpos : 0 < c * m + ∑ p, u p)
    (h₁ : c * (topSum m (fun _ : ι => θ₁) + R₁) + ∑ p, u p * θ₁ + u₀ * R₁ = a)
    (h₂ : c * (topSum m (fun _ : ι => θ₂) + R₂) + ∑ p, u p * θ₂ + u₀ * R₂ = a) :
    (Fintype.card ι : ℝ) * θ₁ - Fintype.card ι * θ₂ =
      Fintype.card ι * (c + u₀) / (c * m + ∑ p, u p) * (R₂ - R₁) := by
  have hne := hpos.ne'
  rw [topSum_const m θ₁ hm, ← Finset.sum_mul] at h₁
  rw [topSum_const m θ₂ hm, ← Finset.sum_mul] at h₂
  have key : (c * m + ∑ p, u p) * (θ₁ - θ₂) = (c + u₀) * (R₂ - R₁) := by linarith
  have hθ : θ₁ - θ₂ = (c + u₀) / (c * m + ∑ p, u p) * (R₂ - R₁) := by
    rw [div_mul_eq_mul_div, eq_div_iff hne]
    linarith
  calc (Fintype.card ι : ℝ) * θ₁ - Fintype.card ι * θ₂ = Fintype.card ι * (θ₁ - θ₂) := by ring
    _ = Fintype.card ι * (c + u₀) / (c * m + ∑ p, u p) * (R₂ - R₁) := by rw [hθ]; ring

/-- **The round with removal: the highest common level (Proposition 10.5, item 1).** Parties in `B` have a trial
left; their lives are charged once, so each of them is served at most `θR`. Parties in `Fs` (past their trial caps,
and the unit of unlinked names) are charged every round: `c·Top_{min(m, |Fs|)}` of their exposures, the exposures
outside `Fs` counted as `0`. `N ≥ 0` newcomers each hold `x` of the room, at `c + u₀` per unit. Let `c > 0`,
`u₀ ≥ 0` and every `u p > 0`. If the round is within the allotment, `B` is nonempty, and every party and every
newcomer is served at least `ℓ`, then `ℓ ≤ θR` and `ℓ ≤ a/(c·min(m, |Fs|) + U + N·(c + u₀))`. -/
theorem removal_round_level (m : ℕ) (N c u₀ a ℓ x θR : ℝ) (u e : ι → ℝ) (B Fs : Finset ι) (hc : 0 < c)
    (hu : ∀ p, 0 < u p) (hu₀ : 0 ≤ u₀) (hN : 0 ≤ N) (hB : B.Nonempty) (hBθ : ∀ p ∈ B, e p ≤ θR)
    (hround : c * topSum (min m Fs.card) (fun p => if p ∈ Fs then e p else 0) + ∑ p, u p * e p +
      N * (c + u₀) * x ≤ a)
    (hℓe : ∀ p, ℓ ≤ e p) (hℓx : ℓ ≤ x) :
    ℓ ≤ θR ∧ ℓ ≤ a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ p, u p + N * (c + u₀)) := by
  obtain ⟨p₀, hp₀⟩ := hB
  refine ⟨(hℓe p₀).trans (hBθ p₀ hp₀), ?_⟩
  have hU : 0 < ∑ p, u p := Finset.sum_pos (fun p _ => hu p) ⟨p₀, Finset.mem_univ p₀⟩
  have hcu : 0 ≤ c + u₀ := by linarith
  have hk : (0 : ℝ) ≤ ((min m Fs.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have hden : 0 < c * ((min m Fs.card : ℕ) : ℝ) + ∑ p, u p + N * (c + u₀) := by
    have h1 := mul_nonneg hN hcu
    have h2 := mul_nonneg hc.le hk
    linarith
  rw [le_div_iff₀ hden]
  have htop : ((min m Fs.card : ℕ) : ℝ) * ℓ ≤
      topSum (min m Fs.card) (fun p => if p ∈ Fs then e p else 0) := by
    obtain ⟨A, hAFs, hAc⟩ := Finset.exists_subset_card_eq (min_le_right m Fs.card)
    have h1 : ∑ p ∈ A, (if p ∈ Fs then e p else 0) ≤
        topSum (min m Fs.card) (fun p => if p ∈ Fs then e p else 0) := le_topSum _ _ A hAc
    have h2 : ∑ p ∈ A, (if p ∈ Fs then e p else 0) = ∑ p ∈ A, e p :=
      Finset.sum_congr rfl fun p hp => if_pos (hAFs hp)
    have h3 := Finset.card_nsmul_le_sum A e ℓ fun p _ => hℓe p
    rw [nsmul_eq_mul, hAc] at h3
    linarith
  have h4 := mul_le_mul_of_nonneg_left htop hc.le
  have h5 : ∑ p, u p * ℓ ≤ ∑ p, u p * e p :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hℓe p) (hu p).le
  rw [← Finset.sum_mul] at h5
  have h6 := mul_le_mul_of_nonneg_left hℓx (mul_nonneg hN hcu)
  nlinarith [h4, h5, h6, hround]

/-- **And that level is attained (Proposition 10.5, item 1).** Under the premises on `c`, `u`, `u₀` and `N` of
`removal_round_level`, with `θR ≥ 0` and `a ≥ 0`: every party and every newcomer at
`ℓ = min θR (a/(c·min(m, |Fs|) + U + N·(c + u₀)))` keeps the round within the allotment (and the parties of `B` within
`θR`, since `ℓ ≤ θR`). -/
theorem removal_round_attained (m : ℕ) (N c u₀ a θR : ℝ) (u : ι → ℝ) (Fs : Finset ι) (hc : 0 < c)
    (hu : ∀ p, 0 < u p) (hu₀ : 0 ≤ u₀) (hN : 0 ≤ N) (hθR : 0 ≤ θR) (ha : 0 ≤ a) :
    c * topSum (min m Fs.card) (fun p => if p ∈ Fs then
          min θR (a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ q, u q + N * (c + u₀))) else 0) +
        ∑ p, u p * min θR (a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ q, u q + N * (c + u₀))) +
        N * (c + u₀) * min θR (a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ q, u q + N * (c + u₀))) ≤ a := by
  obtain ⟨K, hK⟩ : ∃ K, K = c * ((min m Fs.card : ℕ) : ℝ) + ∑ q, u q + N * (c + u₀) := ⟨_, rfl⟩
  rw [← hK]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = min θR (a / K) := ⟨_, rfl⟩
  rw [← hℓ]
  have hU : 0 ≤ ∑ q, u q := Finset.sum_nonneg fun q _ => (hu q).le
  have hcu : 0 ≤ c + u₀ := by linarith
  have hK0 : 0 ≤ K := by
    have h1 := mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) (min m Fs.card))
    have h2 := mul_nonneg hN hcu
    rw [hK]
    linarith
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]
    exact le_min hθR (div_nonneg ha hK0)
  have hkn : min m Fs.card ≤ Fintype.card ι := (min_le_right _ _).trans (Finset.card_le_univ Fs)
  have htop : topSum (min m Fs.card) (fun p => if p ∈ Fs then ℓ else 0) ≤ ((min m Fs.card : ℕ) : ℝ) * ℓ :=
    topSum_le_of_cap _ _ ℓ hkn fun p => by split_ifs <;> linarith
  have hKℓ : K * ℓ ≤ a := by
    rcases hK0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact ha
    · rw [mul_comm]
      exact (le_div_iff₀ hpos).mp (by rw [hℓ]; exact min_le_right _ _)
  rw [hK] at hKℓ
  rw [← Finset.sum_mul]
  have h1 := mul_le_mul_of_nonneg_left htop hc.le
  nlinarith [h1, hKℓ]

/-- **The weights at which an allocation is optimal reach up to `1` (Proposition C.2).** Let `X` be a set of
allocations (the feasible ones), `F` any function of allocations (the floor) and `x` an allocation. Write
`J ϖ e = ϖ·F e + ((1 − ϖ)/n)·Σ_p e p`, the role-lottery objective of Appendix C. If `x` maximizes `J ϖ₀` over `X` and
has the largest floor in `X` (it maximizes `J 1`), it maximizes `J ϖ` over `X` for every `ϖ ∈ [ϖ₀, 1]`. -/
theorem weights_up_closed (X : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (ϖ₀ ϖ : ℝ)
    (h₀ : ∀ e ∈ X, ϖ₀ * F e + (1 - ϖ₀) / Fintype.card ι * ∑ p, e p ≤
      ϖ₀ * F x + (1 - ϖ₀) / Fintype.card ι * ∑ p, x p)
    (h₁ : ∀ e ∈ X, F e ≤ F x) (hϖ₀ : ϖ₀ ≤ ϖ) (hϖ₁ : ϖ ≤ 1) :
    ∀ e ∈ X, ϖ * F e + (1 - ϖ) / Fintype.card ι * ∑ p, e p ≤
      ϖ * F x + (1 - ϖ) / Fintype.card ι * ∑ p, x p := by
  intro e he
  have h0 := h₀ e he
  have h1 := h₁ e he
  have r : ∀ w : ℝ, (1 - w) / Fintype.card ι * ∑ p, x p - (1 - w) / Fintype.card ι * ∑ p, e p =
      (1 - w) * ((∑ p, x p - ∑ p, e p) / Fintype.card ι) := fun w => by ring
  have r0 := r ϖ₀
  have r1 := r ϖ
  obtain ⟨t, ht⟩ : ∃ t, t = (∑ p, x p - ∑ p, e p) / Fintype.card ι := ⟨_, rfl⟩
  rw [← ht] at r0 r1
  have g0 : 0 ≤ ϖ₀ * (F x - F e) + (1 - ϖ₀) * t := by linarith
  suffices g : 0 ≤ ϖ * (F x - F e) + (1 - ϖ) * t by linarith
  rcases eq_or_lt_of_le (hϖ₀.trans hϖ₁) with h | h
  · have hw : ϖ = 1 := le_antisymm hϖ₁ (by rw [← h]; exact hϖ₀)
    rw [hw]
    linarith
  · have hpos : 0 < 1 - ϖ₀ := by linarith
    have hid : (1 - ϖ₀) * (ϖ * (F x - F e) + (1 - ϖ) * t) =
        (1 - ϖ) * (ϖ₀ * (F x - F e) + (1 - ϖ₀) * t) + (ϖ - ϖ₀) * (F x - F e) := by ring
    have hprod : 0 ≤ (1 - ϖ₀) * (ϖ * (F x - F e) + (1 - ϖ) * t) := by
      rw [hid]
      exact add_nonneg (mul_nonneg (by linarith) g0) (mul_nonneg (by linarith) (by linarith))
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hpos hneg
    linarith

/-- **The critical weight as a supremum (Proposition C.2).** Let `x` have the largest floor in `X` and the largest
total work among the allocations of `X` with that floor (Proposition 10.1). For `ϖ ∈ [0, 1)`, `x` maximizes `J ϖ`
over `X` exactly when every allocation of `X` with a smaller floor buys at most `ϖ/(1 − ϖ)` units of per-capita work,
`(Σ_p e p − Σ_p x p)/n`, for each unit of floor it gives up. So the least such weight `ϖ*_D` has
`ϖ*_D/(1 − ϖ*_D)` equal to the supremum of those ratios (taken as `0` if negative). -/
theorem weights_ratio_iff (X : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (ϖ : ℝ) (hϖ0 : 0 ≤ ϖ)
    (hϖ1 : ϖ < 1) (hF : ∀ e ∈ X, F e ≤ F x) (htie : ∀ e ∈ X, F e = F x → ∑ p, e p ≤ ∑ p, x p) :
    (∀ e ∈ X, ϖ * F e + (1 - ϖ) / Fintype.card ι * ∑ p, e p ≤
        ϖ * F x + (1 - ϖ) / Fintype.card ι * ∑ p, x p) ↔
      ∀ e ∈ X, F e < F x → (∑ p, e p - ∑ p, x p) / Fintype.card ι ≤ ϖ / (1 - ϖ) * (F x - F e) := by
  have hpos : 0 < 1 - ϖ := by linarith
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have r : ∀ e : ι → ℝ, (1 - ϖ) / Fintype.card ι * ∑ p, e p - (1 - ϖ) / Fintype.card ι * ∑ p, x p =
      (1 - ϖ) * ((∑ p, e p - ∑ p, x p) / Fintype.card ι) := fun e => by ring
  constructor
  · intro h e he hlt
    have h1 := h e he
    have h2 := r e
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  · intro h e he
    have h2 := r e
    rcases lt_or_eq_of_le (hF e he) with hlt | heq
    · have h1 := h e he hlt
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos] at h1
      linarith
    · have hs := htie e he heq
      have ht : (∑ p, e p - ∑ p, x p) / Fintype.card ι ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hn
      have h3 := mul_nonneg hpos.le (neg_nonneg.mpr ht)
      rw [heq]
      linarith

end Veil.Program
