/-
veil: the program of one round (V9). PROOFS, 4 December 2026.
The statements are those of statements/Round_Statements.lean, word for word.
Parties form a finite type `ι` with `n = Fintype.card ι` members; `e p` is party `p`'s exposure in the round. With
`c = γ·ῑ` the deliberate hazard per unit of an exposure the adversary holds, `u p` party `p`'s non-deliberate hazard
per unit (from its record), and `m` the number of parties an adversary may hold, the certified hazard of `e` is
`c·Top_m(e) + Σ_p u p·e p`, and the round's allotment `a` from the ledger (V1) bounds it.
-/
import Veil.TopSum

open scoped BigOperators

namespace Veil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **V9, the certified hazard of an allocation in one round.** `c·Top_m(e) + Σ_p u p·e p`. -/
noncomputable def hazard (m : ℕ) (c : ℝ) (u e : ι → ℝ) : ℝ :=
  c * topSum m e + ∑ p, u p * e p

/-- **V9, the allocation of one unit to each party of `T`.** -/
noncomputable def ind (T : Finset ι) : ι → ℝ :=
  fun p => if p ∈ T then 1 else 0

/-! ### Helper lemmas (proofs only) -/

omit [Fintype ι] in
/-- (helper) A party of `T` gets one unit. -/
theorem ind_of_mem {T : Finset ι} {p : ι} (h : p ∈ T) : ind T p = 1 := by
  simp [ind, h]

omit [Fintype ι] in
/-- (helper) A party outside `T` gets nothing. -/
theorem ind_of_not_mem {T : Finset ι} {p : ι} (h : p ∉ T) : ind T p = 0 := by
  simp [ind, h]

omit [Fintype ι] in
/-- (helper) `ind T` is nonnegative. -/
theorem ind_nonneg (T : Finset ι) (p : ι) : 0 ≤ ind T p := by
  rcases em (p ∈ T) with h | h
  · rw [ind_of_mem h]; exact zero_le_one
  · exact le_of_eq (ind_of_not_mem h).symm

/-- (helper) `ind T` sums to `|T|`. -/
theorem sum_ind (T : Finset ι) : ∑ p, ind T p = (T.card : ℝ) := by
  rw [← Finset.sum_add_sum_compl T (ind T)]
  have h1 : ∑ p ∈ T, ind T p = ∑ _p ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun p hp => ind_of_mem hp
  have h2 : ∑ p ∈ Tᶜ, ind T p = 0 :=
    Finset.sum_eq_zero fun p hp => ind_of_not_mem (Finset.mem_compl.mp hp)
  rw [h1, h2, Finset.sum_const, nsmul_eq_mul, mul_one, add_zero]

omit [DecidableEq ι] in
/-- (helper) `c·m + Σ u > 0`. -/
theorem capDen_pos (m : ℕ) (c : ℝ) (u : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m) :
    0 < c * m + ∑ p, u p := by
  have h1 : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have h2 : 0 ≤ ∑ p, u p := Finset.sum_nonneg fun p _ => hu p
  have h3 := mul_pos hc h1
  linarith

/-- (helper) `Top_m` of nothing is `0`. -/
theorem topSum_zero (m : ℕ) : topSum m (fun _ : ι => (0 : ℝ)) = 0 := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · rw [topSum_const m 0 hm, mul_zero]
  · exact topSum_of_lt _ hm

/-- (helper) Raising the largest entry of `x` raises `Top_m` by at least as much. -/
theorem topSum_raise_max (m : ℕ) (x y : ι → ℝ) (p : ι) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hx : ∀ q, x q ≤ x p) (hxy : ∀ q, x q ≤ y q) :
    topSum m x + (y p - x p) ≤ topSum m y := by
  obtain ⟨A, hA, hAx⟩ := exists_topSum_eq m x hm
  by_cases hp : p ∈ A
  · have h2 : y p - x p ≤ ∑ q ∈ A, (y q - x q) :=
      Finset.single_le_sum (f := fun q => y q - x q) (fun q _ => sub_nonneg.mpr (hxy q)) hp
    rw [Finset.sum_sub_distrib] at h2
    have h3 := le_topSum m y A hA
    linarith
  · obtain ⟨q, hq⟩ : A.Nonempty := Finset.card_pos.mp (by rw [hA]; exact hm0)
    have hpq : p ∉ A.erase q := fun h => hp (Finset.mem_of_mem_erase h)
    have hcard : (insert p (A.erase q)).card = m := by
      rw [Finset.card_insert_of_notMem hpq, Finset.card_erase_of_mem hq]
      omega
    have h1 := le_topSum m y _ hcard
    rw [Finset.sum_insert hpq] at h1
    have h2 : ∑ r ∈ A.erase q, x r ≤ ∑ r ∈ A.erase q, y r := Finset.sum_le_sum fun r _ => hxy r
    have h3 := Finset.sum_erase_add A x hq
    have h4 := hx q
    linarith

/-- (helper) A largest set of `m` parties has no outside party above an inside one. -/
theorem topSum_set_top (m : ℕ) (x : ι → ℝ) (A : Finset ι) (hA : A.card = m)
    (hAx : ∑ p ∈ A, x p = topSum m x) : ∀ p ∈ A, ∀ q ∉ A, x q ≤ x p := by
  intro p hp q hq
  have hqp : q ∉ A.erase p := fun h => hq (Finset.mem_of_mem_erase h)
  have hpos : 0 < A.card := Finset.card_pos.mpr ⟨p, hp⟩
  have hcard : (insert q (A.erase p)).card = m := by
    rw [Finset.card_insert_of_notMem hqp, Finset.card_erase_of_mem hp]
    omega
  have h1 := le_topSum m x _ hcard
  have h2 := Finset.sum_erase_add A x hp
  rw [Finset.sum_insert hqp] at h1
  linarith

/-- (helper) A set of `m` parties with no outside party above an inside one attains `Top_m`. -/
theorem topSum_of_top_set (m : ℕ) (x : ι → ℝ) (A : Finset ι) (hA : A.card = m) (hm : m ≤ Fintype.card ι)
    (htop : ∀ p ∈ A, ∀ q ∉ A, x q ≤ x p) : topSum m x = ∑ p ∈ A, x p := by
  refine le_antisymm ?_ (le_topSum m x A hA)
  rcases A.eq_empty_or_nonempty with h0 | hne
  · rw [topSum_le_iff m x _ hm]
    intro B hB
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (by rw [hB, ← hA, h0, Finset.card_empty])
    simp [hB0, h0]
  · obtain ⟨q₀, hq₀, hq₀e⟩ := Finset.exists_mem_eq_inf' hne x
    have hin : ∀ p ∈ A, x q₀ ≤ x p := fun p hp => by rw [← hq₀e]; exact Finset.inf'_le x hp
    have hout : ∀ p ∉ A, x p ≤ x q₀ := fun p hp => htop q₀ hq₀ p hp
    have hlp := topSum_le_lp m x (x q₀) hm
    have hsplit : ∑ p ∈ A, max (x p - x q₀) 0 + ∑ p ∈ Aᶜ, max (x p - x q₀) 0 =
        ∑ p, max (x p - x q₀) 0 :=
      Finset.sum_add_sum_compl A _
    have hAin : ∑ p ∈ A, max (x p - x q₀) 0 = ∑ p ∈ A, (x p - x q₀) :=
      Finset.sum_congr rfl fun p hp => max_eq_left (by linarith [hin p hp])
    have hAout : ∑ p ∈ Aᶜ, max (x p - x q₀) 0 = 0 :=
      Finset.sum_eq_zero fun p hp => max_eq_right (by linarith [hout p (Finset.mem_compl.mp hp)])
    have hc : ∑ p ∈ A, (x p - x q₀) = ∑ p ∈ A, x p - (m : ℝ) * x q₀ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hA, nsmul_eq_mul]
    linarith

/-- (helper) `Top_m` adds over two allocations each ordered like their sum. -/
theorem topSum_add_of_mono (m : ℕ) (z x y : ι → ℝ) (hzxy : ∀ p, z p = x p + y p)
    (hx : ∀ p q, z q ≤ z p → x q ≤ x p) (hy : ∀ p q, z q ≤ z p → y q ≤ y p) :
    topSum m z = topSum m x + topSum m y := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · obtain ⟨A, hA, hAz⟩ := exists_topSum_eq m z hm
    have htop := topSum_set_top m z A hA hAz
    rw [topSum_of_top_set m x A hA hm (fun p hp q hq => hx p q (htop p hp q hq)),
      topSum_of_top_set m y A hA hm (fun p hp q hq => hy p q (htop p hp q hq)), ← hAz,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => hzxy p
  · rw [topSum_of_lt z hm, topSum_of_lt x hm, topSum_of_lt y hm, add_zero]

/-- (helper) `hazard` is monotone when `c ≥ 0` and every `u p ≥ 0`. -/
theorem hazard_mono (m : ℕ) (c : ℝ) (u x y : ι → ℝ) (hc : 0 ≤ c) (hu : ∀ p, 0 ≤ u p)
    (hxy : ∀ p, x p ≤ y p) : hazard m c u x ≤ hazard m c u y := by
  unfold hazard
  have h1 := mul_le_mul_of_nonneg_left (topSum_mono m x y hxy) hc
  have h2 : ∑ p, u p * x p ≤ ∑ p, u p * y p :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hxy p) (hu p)
  linarith

/-- (helper) Raising the largest entry raises the hazard by at least `c` times as much. -/
theorem hazard_raise_max (m : ℕ) (c : ℝ) (u x y : ι → ℝ) (p : ι) (hc : 0 ≤ c) (hu : ∀ q, 0 ≤ u q)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hx : ∀ q, x q ≤ x p) (hxy : ∀ q, x q ≤ y q) :
    hazard m c u x + c * (y p - x p) ≤ hazard m c u y := by
  unfold hazard
  have h1 := mul_le_mul_of_nonneg_left (topSum_raise_max m x y p hm0 hm hx hxy) hc
  have h2 : ∑ q, u q * x q ≤ ∑ q, u q * y q :=
    Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hxy q) (hu q)
  rw [mul_add] at h1
  linarith

/-- (helper) The hazard of a common level `t` is `(c·m + Σ u)·t`. -/
theorem hazard_const (m : ℕ) (c t : ℝ) (u : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    hazard m c u (fun _ => t) = (c * m + ∑ p, u p) * t := by
  simp only [hazard]
  rw [topSum_const m t hm, add_mul, Finset.sum_mul]
  ring

/-- (helper) The hazard scales with a nonnegative factor. -/
theorem hazard_smul (m : ℕ) (c k : ℝ) (u x : ι → ℝ) (hk : 0 ≤ k) :
    hazard m c u (fun p => k * x p) = k * hazard m c u x := by
  simp only [hazard]
  rw [topSum_smul m x k hk]
  have h : ∑ p, u p * (k * x p) = k * ∑ p, u p * x p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h]
  ring

/-- (helper) The hazard of a nonnegative allocation is nonnegative. -/
theorem hazard_nonneg (m : ℕ) (c : ℝ) (u e : ι → ℝ) (hc : 0 ≤ c) (hu : ∀ p, 0 ≤ u p)
    (he : ∀ p, 0 ≤ e p) : 0 ≤ hazard m c u e := by
  have h := hazard_mono m c u (fun _ => 0) e hc hu he
  have h0 : hazard m c u (fun _ : ι => (0 : ℝ)) = 0 := by
    unfold hazard
    rw [topSum_zero]
    simp
  linarith

/-- (helper) The hazard adds over two allocations each ordered like their sum. -/
theorem hazard_add_of_mono (m : ℕ) (c : ℝ) (u z x y : ι → ℝ) (hzxy : ∀ p, z p = x p + y p)
    (hx : ∀ p q, z q ≤ z p → x q ≤ x p) (hy : ∀ p q, z q ≤ z p → y q ≤ y p) :
    hazard m c u z = hazard m c u x + hazard m c u y := by
  unfold hazard
  rw [topSum_add_of_mono m z x y hzxy hx hy]
  have h : ∑ p, u p * z p = ∑ p, u p * x p + ∑ p, u p * y p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [hzxy p]; ring
  rw [h]
  ring

/-- **V9, the common cap is the most every party can be served to.** Let `c > 0`, every `u p ≥ 0` and
`0 < m ≤ n`. If the common cap `θ` binds (some party demands more than `θ`) and uses the whole allotment
(`hazard (min D θ) = a`), then every allocation `e` within the allotment that serves every party to at least
`min (D p) φ` (a demand-truncated floor `φ`) has `φ ≤ θ`. -/
theorem floor_le_cap (m : ℕ) (c a θ φ : ℝ) (u D e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hθD : ∃ q, θ < D q) (hcap : hazard m c u (fun p => min (D p) θ) = a)
    (hfloor : ∀ p, min (D p) φ ≤ e p) (he : hazard m c u e ≤ a) :
    φ ≤ θ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hq⟩ := hθD
  have hxq : min (D q) θ = θ := min_eq_right hq.le
  have hkey : hazard m c u (fun r => min (D r) θ) + c * (e q - min (D q) θ) ≤ hazard m c u e :=
    hazard_raise_max m c u (fun r => min (D r) θ) e q hc.le hu hm0 hm
      (fun r => (min_le_right (D r) θ).trans hxq.ge)
      (fun r => (le_min (min_le_left (D r) θ) ((min_le_right (D r) θ).trans hlt.le)).trans (hfloor r))
  rw [hcap, hxq] at hkey
  have heq : θ < e q := lt_of_lt_of_le (lt_min hq hlt) (hfloor q)
  have hpos : 0 < c * (e q - θ) := mul_pos hc (by linarith)
  linarith

/-- **V9, at that floor the common cap is the only allocation.** Let `c > 0`, every `u p ≥ 0` and `0 < m ≤ n`, and
let the common cap `θ` use the whole allotment (`hazard (min D θ) = a`). Every allocation `e` with
`min (D p) θ ≤ e p ≤ D p` for every party and `hazard e ≤ a` is the common cap allocation `min D θ`. So among
allocations with `e ≤ D`, once the demand-truncated floor is at such a `θ`, no other allocation remains. Neither
statement shows that such a `θ` exists. -/
theorem cap_unique_at_full_floor (m : ℕ) (c a θ : ℝ) (u D e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hcap : hazard m c u (fun p => min (D p) θ) = a)
    (hlo : ∀ p, min (D p) θ ≤ e p) (hhi : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a) :
    e = fun p => min (D p) θ := by
  funext p
  show e p = min (D p) θ
  refine le_antisymm ?_ (hlo p)
  refine le_min (hhi p) ?_
  by_contra hlt
  push Not at hlt
  have hDp : θ < D p := lt_of_lt_of_le hlt (hhi p)
  have hxp : min (D p) θ = θ := min_eq_right hDp.le
  have hkey : hazard m c u (fun r => min (D r) θ) + c * (e p - min (D p) θ) ≤ hazard m c u e :=
    hazard_raise_max m c u (fun r => min (D r) θ) e p hc.le hu hm0 hm
      (fun r => (min_le_right (D r) θ).trans hxp.ge) hlo
  rw [hcap, hxp] at hkey
  have hpos : 0 < c * (e p - θ) := mul_pos hc (by linarith)
  linarith

/-- **V9, work per unit of hazard is decided by sets (layer cake).** If every nonempty set `T` of parties has
`|T| ≤ R·hazard (ind T)`, then every allocation `z ≥ 0` has `Σ_p z p ≤ R·hazard z`. -/
theorem layer_cake (m : ℕ) (c R : ℝ) (u z : ι → ℝ)
    (hT : ∀ T : Finset ι, T.Nonempty → (T.card : ℝ) ≤ R * hazard m c u (ind T)) (hz : ∀ p, 0 ≤ z p) :
    ∑ p, z p ≤ R * hazard m c u z := by
  -- induction on the number of parties with a positive amount: take away the smallest positive layer
  suffices H : ∀ k : ℕ, ∀ z : ι → ℝ, (∀ p, 0 ≤ z p) →
      (Finset.univ.filter (fun p => 0 < z p)).card ≤ k → ∑ p, z p ≤ R * hazard m c u z from
    H _ z hz le_rfl
  intro k
  induction k with
  | zero =>
    intro z hz hk
    have hz0 : ∀ p, z p = 0 := by
      intro p
      refine le_antisymm ?_ (hz p)
      by_contra hp
      push Not at hp
      have hmem : p ∈ Finset.univ.filter (fun p => 0 < z p) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
      have := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    have h1 : ∑ p, z p = 0 := Finset.sum_eq_zero fun p _ => hz0 p
    have h2 : hazard m c u z = 0 := by
      rw [show z = fun _ => 0 from funext hz0]
      unfold hazard
      rw [topSum_zero]
      simp
    exact le_of_eq (by rw [h1, h2, mul_zero])
  | succ k ih =>
    intro z hz hk
    obtain ⟨S, hS⟩ : ∃ S, S = Finset.univ.filter (fun p => 0 < z p) := ⟨_, rfl⟩
    rw [← hS] at hk
    have hmemS : ∀ p, p ∈ S ↔ 0 < z p := fun p => by rw [hS]; simp
    rcases S.eq_empty_or_nonempty with hS0 | hSne
    · exact ih z hz (by rw [← hS, hS0, Finset.card_empty]; exact Nat.zero_le _)
    · obtain ⟨p₀, hp₀, hp₀e⟩ := Finset.exists_mem_eq_inf' hSne z
      have hpos : 0 < z p₀ := (hmemS p₀).mp hp₀
      have hmin : ∀ p ∈ S, z p₀ ≤ z p := fun p hp => by rw [← hp₀e]; exact Finset.inf'_le z hp
      have hzS0 : ∀ p, p ∉ S → z p = 0 := fun p hp =>
        le_antisymm (not_lt.mp fun h => hp ((hmemS p).mpr h)) (hz p)
      obtain ⟨z', hz'⟩ : ∃ z' : ι → ℝ, ∀ p, z' p = z p - z p₀ * ind S p := ⟨_, fun p => rfl⟩
      have hz'S : ∀ p, p ∈ S → z' p = z p - z p₀ := fun p hp => by
        rw [hz', ind_of_mem hp, mul_one]
      have hz'n : ∀ p, p ∉ S → z' p = 0 := fun p hp => by
        rw [hz', ind_of_not_mem hp, mul_zero, sub_zero, hzS0 p hp]
      have hz'0 : ∀ p, 0 ≤ z' p := by
        intro p
        by_cases hp : p ∈ S
        · rw [hz'S p hp]; linarith [hmin p hp]
        · exact le_of_eq (hz'n p hp).symm
      have hcard : (Finset.univ.filter (fun p => 0 < z' p)).card ≤ k := by
        have hsub : Finset.univ.filter (fun p => 0 < z' p) ⊆ S.erase p₀ := by
          intro p hp
          have hp' : 0 < z' p := (Finset.mem_filter.mp hp).2
          have hpS : p ∈ S := by
            by_contra hn
            rw [hz'n p hn] at hp'
            exact lt_irrefl _ hp'
          refine Finset.mem_erase.mpr ⟨fun hpp => ?_, hpS⟩
          rw [hpp, hz'S p₀ hp₀, sub_self] at hp'
          exact lt_irrefl _ hp'
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hp₀] at h1
        omega
      have hzsplit : ∀ p, z p = z' p + z p₀ * ind S p := fun p => by rw [hz']; ring
      have hmono' : ∀ p q, z q ≤ z p → z' q ≤ z' p := by
        intro p q hqp
        by_cases hq : q ∈ S
        · have hp : p ∈ S := (hmemS p).mpr (lt_of_lt_of_le ((hmemS q).mp hq) hqp)
          rw [hz'S p hp, hz'S q hq]; linarith
        · rw [hz'n q hq]; exact hz'0 p
      have hmonoS : ∀ p q, z q ≤ z p → z p₀ * ind S q ≤ z p₀ * ind S p := by
        intro p q hqp
        by_cases hq : q ∈ S
        · have hp : p ∈ S := (hmemS p).mpr (lt_of_lt_of_le ((hmemS q).mp hq) hqp)
          exact le_of_eq (by rw [ind_of_mem hp, ind_of_mem hq])
        · rw [ind_of_not_mem hq, mul_zero]; exact mul_nonneg hpos.le (ind_nonneg S p)
      have hadd : hazard m c u z = hazard m c u z' + hazard m c u (fun p => z p₀ * ind S p) :=
        hazard_add_of_mono m c u z z' (fun p => z p₀ * ind S p) hzsplit hmono' hmonoS
      rw [hazard_smul m c (z p₀) u (ind S) hpos.le] at hadd
      have hsum : ∑ p, z p = ∑ p, z' p + z p₀ * (S.card : ℝ) := by
        rw [← sum_ind S, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => hzsplit p
      have ih' := ih z' hz'0 hcard
      have hTS := mul_le_mul_of_nonneg_left (hT S hSne) hpos.le
      have e1 : R * (hazard m c u z' + z p₀ * hazard m c u (ind S)) =
          R * hazard m c u z' + z p₀ * (R * hazard m c u (ind S)) := by ring
      rw [hsum, hadd, e1]
      linarith

/-- **V9, the role lottery's bound.** Let `c > 0`, every `u p ≥ 0`, `0 < m ≤ n`, `ϖ ∈ [0, 1]`, and let `R` bound
work per unit of hazard on sets as in `layer_cake`. For every allocation `e ≥ 0` and every `φ` at most every
`e p`, the role-lottery value `ϖ·φ + ((1 − ϖ)/n)·Σ_p e p` is at most
`max (1/(c·m + Σ_p u p)) (((1 − ϖ)/n)·R)·hazard e`. -/
theorem role_lottery_bound (m : ℕ) (c R ϖ : ℝ) (u e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1)
    (hT : ∀ T : Finset ι, T.Nonempty → (T.card : ℝ) ≤ R * hazard m c u (ind T)) (he : ∀ p, 0 ≤ e p)
    (φ : ℝ) (hφ : ∀ p, φ ≤ e p) :
    ϖ * φ + (1 - ϖ) / Fintype.card ι * ∑ p, e p ≤
      max (1 / (c * m + ∑ p, u p)) ((1 - ϖ) / Fintype.card ι * R) * hazard m c u e := by
  have hK := capDen_pos m c u hc hu hm0
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast lt_of_lt_of_le hm0 hm
  -- raise a negative floor to `0`, then split off the common level `ψ`
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = max φ 0 := ⟨_, rfl⟩
  have hψ0 : 0 ≤ ψ := by rw [hψ]; exact le_max_right _ _
  have hψe : ∀ p, ψ ≤ e p := fun p => by rw [hψ]; exact max_le (hφ p) (he p)
  have hϖφ : ϖ * φ ≤ ϖ * ψ := mul_le_mul_of_nonneg_left (by rw [hψ]; exact le_max_left _ _) hϖ0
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
  have hA : 0 ≤ (1 - ϖ) / Fintype.card ι := div_nonneg (by linarith) hn.le
  have hAn : (1 - ϖ) / Fintype.card ι * Fintype.card ι = 1 - ϖ := div_mul_cancel₀ _ hn.ne'
  have hM1 := le_max_left (1 / (c * m + ∑ p, u p)) ((1 - ϖ) / Fintype.card ι * R)
  have hM2 := le_max_right (1 / (c * m + ∑ p, u p)) ((1 - ϖ) / Fintype.card ι * R)
  have e1 : 1 / (c * m + ∑ p, u p) * ((c * m + ∑ p, u p) * ψ) ≤
      max (1 / (c * m + ∑ p, u p)) ((1 - ϖ) / Fintype.card ι * R) * ((c * m + ∑ p, u p) * ψ) :=
    mul_le_mul_of_nonneg_right hM1 (mul_nonneg hK.le hψ0)
  have e1' : 1 / (c * m + ∑ p, u p) * ((c * m + ∑ p, u p) * ψ) = ψ := by
    rw [← mul_assoc, one_div_mul_cancel hK.ne', one_mul]
  have e2 : (1 - ϖ) / Fintype.card ι * ∑ p, (e p - ψ) ≤
      (1 - ϖ) / Fintype.card ι * (R * hazard m c u (fun p => e p - ψ)) :=
    mul_le_mul_of_nonneg_left hlayer hA
  have e3 : (1 - ϖ) / Fintype.card ι * R * hazard m c u (fun p => e p - ψ) ≤
      max (1 / (c * m + ∑ p, u p)) ((1 - ϖ) / Fintype.card ι * R) * hazard m c u (fun p => e p - ψ) :=
    mul_le_mul_of_nonneg_right hM2 hzh
  have e4 : (1 - ϖ) / Fintype.card ι * (∑ p, (e p - ψ) + (Fintype.card ι : ℝ) * ψ) =
      (1 - ϖ) / Fintype.card ι * ∑ p, (e p - ψ) + ψ - ϖ * ψ := by
    rw [mul_add, ← mul_assoc, hAn]
    ring
  have e5 : (1 - ϖ) / Fintype.card ι * (R * hazard m c u (fun p => e p - ψ)) =
      (1 - ϖ) / Fintype.card ι * R * hazard m c u (fun p => e p - ψ) := by ring
  have e6 : max (1 / (c * m + ∑ p, u p)) ((1 - ϖ) / Fintype.card ι * R) *
      (hazard m c u (fun p => e p - ψ) + (c * m + ∑ p, u p) * ψ) =
      max (1 / (c * m + ∑ p, u p)) ((1 - ϖ) / Fintype.card ι * R) * hazard m c u (fun p => e p - ψ) +
        max (1 / (c * m + ∑ p, u p)) ((1 - ϖ) / Fintype.card ι * R) * ((c * m + ∑ p, u p) * ψ) := by
    ring
  rw [hsum, hsplit, e4, e6]
  linarith

/-- **V9, the common cap attains the first term.** Let `c > 0`, every `u p ≥ 0` and `0 < m ≤ n`. The allocation
giving every party `θ = a/(c·m + Σ_p u p)` uses the whole allotment, and its role-lottery value with floor `θ` is
`θ`, for every `ϖ`. -/
theorem role_lottery_cap_attains (m : ℕ) (c a ϖ : ℝ) (u : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) :
    hazard m c u (fun _ => a / (c * m + ∑ p, u p)) = a ∧
      ϖ * (a / (c * m + ∑ p, u p)) + (1 - ϖ) / Fintype.card ι * ∑ _p : ι, a / (c * m + ∑ p, u p) =
        a / (c * m + ∑ p, u p) := by
  have hK := capDen_pos m c u hc hu hm0
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < Fintype.card ι := by exact_mod_cast lt_of_lt_of_le hm0 hm
    exact h.ne'
  refine ⟨?_, ?_⟩
  · rw [hazard_const m c _ u hm]
    exact mul_div_cancel₀ a hK.ne'
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hn]
    ring

/-- **V9, a set that attains the bound attains the second term.** Let `a ≥ 0`, and let a nonempty set
`T` have `hazard (ind T) > 0` and `|T| = R·hazard (ind T)`. The allocation giving each party of `T` the amount
`a/hazard (ind T)` and every other party `0` uses the whole allotment, and its role-lottery value with floor `0` is
`((1 − ϖ)/n)·R·a`. -/
theorem role_lottery_set_attains (m : ℕ) (c a ϖ R : ℝ) (u : ι → ℝ) (ha : 0 ≤ a) (T : Finset ι)
    (hT : T.Nonempty) (hpos : 0 < hazard m c u (ind T)) (hR : (T.card : ℝ) = R * hazard m c u (ind T)) :
    hazard m c u (fun p => if p ∈ T then a / hazard m c u (ind T) else 0) = a ∧
      ϖ * 0 + (1 - ϖ) / Fintype.card ι * ∑ p, (if p ∈ T then a / hazard m c u (ind T) else 0) =
        (1 - ϖ) / Fintype.card ι * R * a := by
  have hh := hpos.ne'
  have hfun : (fun p => if p ∈ T then a / hazard m c u (ind T) else 0) =
      fun p => a / hazard m c u (ind T) * ind T p := by
    funext p
    by_cases hp : p ∈ T
    · simp [hp, ind_of_mem hp]
    · simp [hp, ind_of_not_mem hp]
  refine ⟨?_, ?_⟩
  · rw [hfun, hazard_smul m c _ u (ind T) (div_nonneg ha hpos.le)]
    exact div_mul_cancel₀ a hh
  · rw [hfun, mul_zero, zero_add, ← Finset.mul_sum, sum_ind, hR]
    have h1 : a / hazard m c u (ind T) * (R * hazard m c u (ind T)) = R * a := by
      rw [mul_comm R (hazard m c u (ind T)), ← mul_assoc, div_mul_cancel₀ a hh, mul_comm a R]
    rw [h1]
    ring

/-- **V9, a common cap at the allotment's edge guarantees `min (D p) (a/(c·m + Σ u))`.** Let `c > 0`, every
`u p ≥ 0` and `0 < m ≤ n`. Whatever the demands `D` (reported, unverifiable), if `θ` is a common cap within the
allotment and either it is at least every demand (no cap binds) or every larger cap exceeds the allotment, every
party `p` gets at least `min (D p) (a/(c·m + Σ_q u q))`. (Not all of the premises listed are needed.) -/
theorem cap_guarantee (m : ℕ) (c a θ : ℝ) (u D : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hθ : hazard m c u (fun p => min (D p) θ) ≤ a)
    (hmax : (∀ q, D q ≤ θ) ∨ ∀ θ' : ℝ, θ < θ' → a < hazard m c u (fun p => min (D p) θ')) (p : ι) :
    min (D p) (a / (c * m + ∑ q, u q)) ≤ min (D p) θ := by
  have hK := capDen_pos m c u hc hu hm0
  rcases hmax with hall | hmax
  · rw [min_eq_left (hall p)]
    exact min_le_left _ _
  · by_contra hlt
    push Not at hlt
    obtain ⟨h1, h2⟩ := lt_min_iff.mp hlt
    have hθD : θ < D p := by
      by_contra h
      push Not at h
      rw [min_eq_left h] at h1
      exact lt_irrefl _ h1
    rw [min_eq_right hθD.le] at h2
    have h3 := hmax _ h2
    have h4 : hazard m c u (fun r => min (D r) (a / (c * m + ∑ q, u q))) ≤
        hazard m c u (fun _ => a / (c * m + ∑ q, u q)) :=
      hazard_mono m c u (fun r => min (D r) (a / (c * m + ∑ q, u q))) (fun _ => a / (c * m + ∑ q, u q))
        hc.le hu fun r => min_le_right _ _
    rw [hazard_const m c (a / (c * m + ∑ q, u q)) u hm, mul_div_cancel₀ a hK.ne'] at h4
    linarith

/-- **V9, and exactly that when the others demand at least as much.** Under the premises of `cap_guarantee`, if
every party other than `p` demands at least `a/(c·m + Σ_q u q)`, then `p` gets exactly
`min (D p) (a/(c·m + Σ_q u q))`. -/
theorem cap_guarantee_exact (m : ℕ) (c a θ : ℝ) (u D : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hθ : hazard m c u (fun p => min (D p) θ) ≤ a)
    (hmax : (∀ q, D q ≤ θ) ∨ ∀ θ' : ℝ, θ < θ' → a < hazard m c u (fun p => min (D p) θ')) (p : ι)
    (hothers : ∀ q, q ≠ p → a / (c * m + ∑ r, u r) ≤ D q) :
    min (D p) θ = min (D p) (a / (c * m + ∑ q, u q)) := by
  have hK := capDen_pos m c u hc hu hm0
  have hge := cap_guarantee m c a θ u D hc hu hm0 hm hθ hmax p
  refine le_antisymm ?_ hge
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hlt
  have hgD : a / (c * m + ∑ q, u q) < D p := by
    by_contra h
    push Not at h
    rw [min_eq_left h] at h1
    exact lt_irrefl _ h1
  rw [min_eq_right hgD.le] at h2
  have hxy : ∀ r, a / (c * m + ∑ q, u q) ≤ min (D r) θ := by
    intro r
    rcases eq_or_ne r p with hr | hr
    · rw [hr]
      exact le_min hgD.le h2.le
    · exact le_min (hothers r hr) h2.le
  have hkey : hazard m c u (fun _ => a / (c * m + ∑ q, u q)) +
      c * (min (D p) θ - a / (c * m + ∑ q, u q)) ≤ hazard m c u (fun r => min (D r) θ) :=
    hazard_raise_max m c u (fun _ => a / (c * m + ∑ q, u q)) (fun r => min (D r) θ) p hc.le hu hm0 hm
      (fun _ => le_rfl) hxy
  rw [hazard_const m c (a / (c * m + ∑ q, u q)) u hm, mul_div_cancel₀ a hK.ne'] at hkey
  have h5 : a / (c * m + ∑ q, u q) < min (D p) θ := lt_min hgD h2
  have h6 : 0 < c * (min (D p) θ - a / (c * m + ∑ q, u q)) := mul_pos hc (by linarith)
  linarith

/-- **V9, a rule safe within the allotment.** A rule maps a profile of reported demands `D` to an allocation. It is
safe within the allotment `a` if, at every profile of nonnegative demands, it gives each party between `0` and its
demand and the allocation's hazard is at most `a`. -/
def RoundSafe (m : ℕ) (c a : ℝ) (u : ι → ℝ) (f : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ D : ι → ℝ, (∀ p, 0 ≤ D p) → (∀ p, 0 ≤ f D p ∧ f D p ≤ D p) ∧ hazard m c u (f D) ≤ a

/-- **V9, no safe rule guarantees every party more.** Let `c > 0`, every `u p ≥ 0` and `0 < m ≤ n`. For every rule
safe within the allotment and every common demand `d ≥ 0`, when every party demands `d` some party gets at most
`min d (a/(c·m + Σ_q u q))`. No anonymity is assumed. -/
theorem no_rule_beats_cap (m : ℕ) (c a : ℝ) (u : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (f : (ι → ℝ) → ι → ℝ) (hsafe : RoundSafe m c a u f) (d : ℝ) (hd : 0 ≤ d) :
    ∃ p, f (fun _ => d) p ≤ min d (a / (c * m + ∑ q, u q)) := by
  have hK := capDen_pos m c u hc hu hm0
  obtain ⟨hb, hhaz⟩ := hsafe (fun _ => d) (fun _ => hd)
  obtain ⟨p₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_lt_of_le hm0 hm)
  by_contra hno
  push Not at hno
  have h1 : min d (a / (c * m + ∑ q, u q)) < d := lt_of_lt_of_le (hno p₀) (hb p₀).2
  have hgd : a / (c * m + ∑ q, u q) < d := by
    rcases min_lt_iff.mp h1 with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  have hgt : ∀ p, a / (c * m + ∑ q, u q) < f (fun _ => d) p := fun p => by
    have h := hno p
    rwa [min_eq_right hgd.le] at h
  have hkey : hazard m c u (fun _ => a / (c * m + ∑ q, u q)) +
      c * (f (fun _ => d) p₀ - a / (c * m + ∑ q, u q)) ≤ hazard m c u (f (fun _ => d)) :=
    hazard_raise_max m c u (fun _ => a / (c * m + ∑ q, u q)) (f (fun _ => d)) p₀ hc.le hu hm0 hm
      (fun _ => le_rfl) (fun p => (hgt p).le)
  rw [hazard_const m c (a / (c * m + ∑ q, u q)) u hm, mul_div_cancel₀ a hK.ne'] at hkey
  have h6 : 0 < c * (f (fun _ => d) p₀ - a / (c * m + ∑ q, u q)) := mul_pos hc (by linarith [hgt p₀])
  linarith

/-- **V9, a share no larger than another's guarantees nothing.** Let `c > 0`, every `u p ≥ 0` and `0 < m ≤ n`. If an
allocation `e ≥ 0` is within the allotment and gives party `p`, demanding `d ≥ 0`, no larger a share of its demand
than party `q`, demanding `M > 0`, gets of its own (`e p·M ≤ e q·d`), then `e p ≤ d·a/(c·M)`. The proportional
rule is one such: as another party's report `M` grows, `p`'s allocation tends to `0`. -/
theorem share_rule_bound (m : ℕ) (c a d M : ℝ) (u e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (he0 : ∀ p, 0 ≤ e p) (he : hazard m c u e ≤ a) (p q : ι) (hd : 0 ≤ d)
    (hM : 0 < M) (hshare : e p * M ≤ e q * d) :
    e p ≤ d * a / (c * M) := by
  -- `q` lies in some set of `m` parties, so `e q ≤ Top_m(e)`
  obtain ⟨B, hqB, hBc⟩ := Finset.exists_superset_card_eq (s := {q}) (n := m)
    (by rw [Finset.card_singleton]; omega) hm
  have h1 : e q ≤ ∑ r ∈ B, e r :=
    Finset.single_le_sum (f := e) (fun r _ => he0 r) (Finset.singleton_subset_iff.mp hqB)
  have h2 := le_topSum m e B hBc
  have h3 : 0 ≤ ∑ r, u r * e r := Finset.sum_nonneg fun r _ => mul_nonneg (hu r) (he0 r)
  have h4 : c * e q ≤ a := by
    unfold hazard at he
    have := mul_le_mul_of_nonneg_left (h1.trans h2) hc.le
    linarith
  rw [le_div_iff₀ (mul_pos hc hM)]
  have h5 := mul_le_mul_of_nonneg_left hshare hc.le
  have h6 := mul_le_mul_of_nonneg_left h4 hd
  nlinarith [h5, h6]

/-- **V9, the highest common level with the newcomers' room.** Let `c > 0`, every `u p ≥ 0`, `u₀ ≥ 0`, `0 < m ≤ n`,
and `N > 0` (a real number) newcomers who share a room `R`, all of whom the adversary may hold at once. If the established exposures `e` and the
room are within the allotment, `c·(Top_m(e) + R) + Σ_p u p·e p + u₀·R ≤ a`, and every established party and every
newcomer's equal share `R/N` are at least `ℓ`, then `ℓ ≤ a/(c·m + Σ_p u p + N·(c + u₀))`. -/
theorem room_level (m : ℕ) (N c u₀ a ℓ R : ℝ) (u e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hu₀ : 0 ≤ u₀)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hN : 0 < N)
    (hroom : c * (topSum m e + R) + ∑ p, u p * e p + u₀ * R ≤ a) (hℓe : ∀ p, ℓ ≤ e p) (hℓR : N * ℓ ≤ R) :
    ℓ ≤ a / (c * m + ∑ p, u p + N * (c + u₀)) := by
  have hK := capDen_pos m c u hc hu hm0
  have hcu : 0 < c + u₀ := add_pos_of_pos_of_nonneg hc hu₀
  have hden : 0 < c * m + ∑ p, u p + N * (c + u₀) := by
    have := mul_pos hN hcu
    linarith
  rw [le_div_iff₀ hden]
  have h1 : topSum m (fun _ => ℓ) ≤ topSum m e := topSum_mono m (fun _ => ℓ) e hℓe
  rw [topSum_const m ℓ hm] at h1
  have h2 : ∑ p, u p * ℓ ≤ ∑ p, u p * e p :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hℓe p) (hu p)
  rw [← Finset.sum_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hc.le
  have h4 := mul_le_mul_of_nonneg_left hℓR hcu.le
  nlinarith [h2, h3, h4, hroom]

/-- **V9, the room's level is attained.** Under the premises on `c`, `u`, `u₀`, `m` and `N` of `room_level`, every
established party at `ℓ = a/(c·m + Σ_p u p + N·(c + u₀))` and the room `R = N·ℓ` use the whole allotment. -/
theorem room_level_attained (m : ℕ) (N c u₀ a : ℝ) (u : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hu₀ : 0 ≤ u₀)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hN : 0 < N) :
    c * (topSum m (fun _ : ι => a / (c * m + ∑ p, u p + N * (c + u₀))) +
        N * (a / (c * m + ∑ p, u p + N * (c + u₀)))) +
      ∑ p, u p * (a / (c * m + ∑ p, u p + N * (c + u₀))) +
        u₀ * (N * (a / (c * m + ∑ p, u p + N * (c + u₀)))) = a := by
  have hK := capDen_pos m c u hc hu hm0
  have hden : 0 < c * m + ∑ p, u p + N * (c + u₀) := by
    have := mul_pos hN (add_pos_of_pos_of_nonneg hc hu₀)
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = a / (c * m + ∑ p, u p + N * (c + u₀)) := ⟨_, rfl⟩
  rw [← hX, topSum_const m X hm, ← Finset.sum_mul]
  have h : c * (↑m * X + N * X) + (∑ p, u p) * X + u₀ * (N * X) =
      (c * m + ∑ p, u p + N * (c + u₀)) * X := by ring
  have h2 : (c * m + ∑ p, u p + N * (c + u₀)) * X = a := by
    rw [hX]
    exact mul_div_cancel₀ a hden.ne'
  linarith [h, h2]

end Veil
