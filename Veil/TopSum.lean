/-
veil: Top_m, the most that `m` parties hold together (V2(a), V2(e), V9). PROOFS, 4 December 2026.
The statements are those of statements/TopSum_Statements.lean, word for word.
Parties form a finite type `ι` with `n = Fintype.card ι` members; `e p` is party `p`'s exposure at the bottleneck in
one round. An adversary may hold any `m` parties, and a record does not tell which (mimicry), so the certified
deliberate hazard of an allocation is proportional to `topSum m e`, the largest total of `m` exposures.
-/
import Mathlib

open scoped BigOperators

namespace Veil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **V2(a), Top_m.** The largest exposure that `m` parties hold together: the largest `Σ_{p ∈ A} e p` over sets `A`
of exactly `m` parties. When there are fewer than `m` parties there is no such set, and the value is `0` by
convention; results that need a set of `m` parties assume `m ≤ n`. -/
noncomputable def topSum (m : ℕ) (e : ι → ℝ) : ℝ :=
  if h : ((Finset.univ : Finset ι).powersetCard m).Nonempty then
    ((Finset.univ : Finset ι).powersetCard m).sup' h (fun A => ∑ p ∈ A, e p)
  else 0

/-! ### Helper lemmas (proofs only) -/

omit [DecidableEq ι] in
/-- (helper) Sets of `m` parties exist when `m ≤ n`. -/
theorem powersetCard_univ_nonempty {m : ℕ} (hm : m ≤ Fintype.card ι) :
    ((Finset.univ : Finset ι).powersetCard m).Nonempty :=
  Finset.powersetCard_nonempty.mpr (by simpa using hm)

omit [DecidableEq ι] in
/-- (helper) When sets of `m` parties exist, `topSum` is their largest sum. -/
theorem topSum_eq_sup' {m : ℕ} (e : ι → ℝ) (h : ((Finset.univ : Finset ι).powersetCard m).Nonempty) :
    topSum m e = ((Finset.univ : Finset ι).powersetCard m).sup' h (fun A => ∑ p ∈ A, e p) := by
  rw [topSum, dite_eq_left h]

omit [DecidableEq ι] in
/-- (helper) For `m > n`, `topSum` is `0`. -/
theorem topSum_of_lt {m : ℕ} (e : ι → ℝ) (hm : Fintype.card ι < m) : topSum m e = 0 := by
  have h : ¬ ((Finset.univ : Finset ι).powersetCard m).Nonempty := by
    rw [Finset.powersetCard_nonempty]; simpa using hm
  rw [topSum, dite_eq_right h]

omit [Fintype ι] in
/-- (helper, as in `Veil.Caps`) Averaging inside a finset: if `m ≤ S.card`, some `A ⊆ S` with `m` elements has
`m · Σ_S e ≤ S.card · Σ_A e` (take the `m` largest; built by removing a smallest element). -/
theorem exists_subset_avg' (e : ι → ℝ) (m : ℕ) : ∀ (k : ℕ) (S : Finset ι), S.card = k → m ≤ k →
    ∃ A ⊆ S, A.card = m ∧ (m : ℝ) * ∑ p ∈ S, e p ≤ (S.card : ℝ) * ∑ p ∈ A, e p := by
  intro k
  induction k with
  | zero =>
    intro S hS hm
    have hm0 : m = 0 := by omega
    refine ⟨∅, Finset.empty_subset _, by simp [hm0], by simp [hm0]⟩
  | succ k ih =>
    intro S hS hm
    rcases Nat.lt_or_ge k m with hlt | hge
    · have hmk : m = S.card := by omega
      exact ⟨S, Finset.Subset.refl _, hmk.symm, by rw [hmk]⟩
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image S e hne
      have hcard : (S.erase p).card = k := by rw [Finset.card_erase_of_mem hp]; omega
      obtain ⟨A, hAS, hAc, hAv⟩ := ih (S.erase p) hcard hge
      refine ⟨A, hAS.trans (Finset.erase_subset p S), hAc, ?_⟩
      have hsum : ∑ q ∈ S, e q = e p + ∑ q ∈ S.erase p, e q := (Finset.add_sum_erase S e hp).symm
      have hA_ge : (m : ℝ) * e p ≤ ∑ q ∈ A, e q := by
        have h1 : ∑ _q ∈ A, e p ≤ ∑ q ∈ A, e q :=
          Finset.sum_le_sum fun q hq => hmin q (Finset.mem_of_mem_erase (hAS hq))
        simpa [Finset.sum_const, hAc, nsmul_eq_mul] using h1
      rw [hcard] at hAv
      have hSc : (S.card : ℝ) = (k : ℝ) + 1 := by rw [hS]; push_cast; ring
      rw [hsum, hSc]
      nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- (helper, as in `Veil.Caps`) `e ≤ θ` on `A` gives `Σ_A e ≤ A.card · θ`. -/
theorem sum_le_card_mul' (e : ι → ℝ) (θ : ℝ) (A : Finset ι) (h : ∀ p ∈ A, e p ≤ θ) :
    ∑ p ∈ A, e p ≤ (A.card : ℝ) * θ := by
  calc ∑ p ∈ A, e p ≤ ∑ _p ∈ A, θ := Finset.sum_le_sum h
    _ = (A.card : ℝ) * θ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **V2(a), every coalition of `m` is within Top_m.** -/
theorem le_topSum (m : ℕ) (e : ι → ℝ) (A : Finset ι) (hA : A.card = m) :
    ∑ p ∈ A, e p ≤ topSum m e := by
  have hA' : A ∈ (Finset.univ : Finset ι).powersetCard m :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩
  rw [topSum_eq_sup' e ⟨A, hA'⟩]
  exact Finset.le_sup' (fun A => ∑ p ∈ A, e p) hA' 

/-- **V2(a), Top_m is attained.** For `m ≤ n`, some set of exactly `m` parties holds `topSum m e`. -/
theorem exists_topSum_eq (m : ℕ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    ∃ A : Finset ι, A.card = m ∧ ∑ p ∈ A, e p = topSum m e := by
  have h := powersetCard_univ_nonempty (ι := ι) hm
  obtain ⟨A, hA, hAe⟩ := Finset.exists_mem_eq_sup' h (fun A => ∑ p ∈ A, e p)
  exact ⟨A, (Finset.mem_powersetCard.mp hA).2, by rw [topSum_eq_sup' e h, hAe]⟩

/-- **V2(a), a bound on Top_m is a bound on every coalition.** For `m ≤ n`, `topSum m e ≤ X` exactly when every
set of exactly `m` parties holds at most `X`. -/
theorem topSum_le_iff (m : ℕ) (e : ι → ℝ) (X : ℝ) (hm : m ≤ Fintype.card ι) :
    topSum m e ≤ X ↔ ∀ A : Finset ι, A.card = m → ∑ p ∈ A, e p ≤ X := by
  constructor
  · intro h A hA
    exact (le_topSum m e A hA).trans h
  · intro h
    obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m e hm
    rw [← hAe]
    exact h A hA

/-- **V9, the LP form of Top_m, upper bound.** For `m ≤ n` and every real `θ`,
`topSum m e ≤ m·θ + Σ_p max (e p − θ) 0`. -/
theorem topSum_le_lp (m : ℕ) (e : ι → ℝ) (θ : ℝ) (hm : m ≤ Fintype.card ι) :
    topSum m e ≤ m * θ + ∑ p, max (e p - θ) 0 := by
  obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m e hm
  rw [← hAe]
  have h1 : ∑ p ∈ A, e p ≤ ∑ p ∈ A, (θ + max (e p - θ) 0) :=
    Finset.sum_le_sum fun p _ => by have := le_max_left (e p - θ) 0; linarith
  have h2 : ∑ p ∈ A, (θ + max (e p - θ) 0) = (m : ℝ) * θ + ∑ p ∈ A, max (e p - θ) 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hA, nsmul_eq_mul]
  have h3 : ∑ p ∈ A, max (e p - θ) 0 ≤ ∑ p, max (e p - θ) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun p _ _ => le_max_right _ _
  linarith

/-- **V9, the LP form of Top_m, attained.** Some `θ` gives equality (this holds for every `m`; for `0 < m ≤ n` the
`m`-th largest exposure does). With `topSum_le_lp`, for `m ≤ n`, `topSum m e` is the least value of
`m·θ + Σ_p max (e p − θ) 0` over real `θ`. -/
theorem topSum_eq_lp (m : ℕ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    ∃ θ : ℝ, topSum m e = m * θ + ∑ p, max (e p - θ) 0 := by
  obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m e hm
  -- a party outside a largest set has exposure at most every party inside it (else swap them)
  have hex : ∀ p ∉ A, ∀ q ∈ A, e p ≤ e q := by
    intro p hp q hq
    have hpq : p ∉ A.erase q := fun h => hp (Finset.mem_of_mem_erase h)
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨q, hq⟩
    have hcard : (insert p (A.erase q)).card = m := by
      rw [Finset.card_insert_of_notMem hpq, Finset.card_erase_of_mem hq]
      omega
    have h1 := le_topSum m e _ hcard
    have h2 := Finset.sum_erase_add A e hq
    rw [Finset.sum_insert hpq] at h1
    linarith
  rcases A.eq_empty_or_nonempty with h0 | hne
  · -- `m = 0`: a level at least every exposure
    refine ⟨∑ p, |e p|, ?_⟩
    have hm0 : m = 0 := by rw [← hA, h0, Finset.card_empty]
    have hz : ∀ p, max (e p - ∑ q, |e q|) 0 = 0 := by
      intro p
      have h1 : e p ≤ |e p| := le_abs_self _
      have h2 : |e p| ≤ ∑ q, |e q| :=
        Finset.single_le_sum (f := fun q => |e q|) (fun q _ => abs_nonneg _) (Finset.mem_univ p)
      exact max_eq_right (by linarith)
    have hsum0 : ∑ p, max (e p - ∑ q, |e q|) 0 = 0 := Finset.sum_eq_zero fun p _ => hz p
    have hT : topSum m e = 0 := by rw [← hAe, h0, Finset.sum_empty]
    rw [hsum0, hT, hm0]
    simp
  · -- `m > 0`: the least exposure in a largest set
    obtain ⟨q₀, hq₀, hq₀e⟩ := Finset.exists_mem_eq_inf' hne e
    refine ⟨e q₀, ?_⟩
    have hin : ∀ p ∈ A, e q₀ ≤ e p := fun p hp => by rw [← hq₀e]; exact Finset.inf'_le e hp
    have hout : ∀ p ∉ A, e p ≤ e q₀ := fun p hp => hex p hp q₀ hq₀
    have hsplit : ∑ p ∈ A, max (e p - e q₀) 0 + ∑ p ∈ Aᶜ, max (e p - e q₀) 0 = ∑ p, max (e p - e q₀) 0 :=
      Finset.sum_add_sum_compl A _
    have hAin : ∑ p ∈ A, max (e p - e q₀) 0 = ∑ p ∈ A, (e p - e q₀) :=
      Finset.sum_congr rfl fun p hp => max_eq_left (by linarith [hin p hp])
    have hAout : ∑ p ∈ Aᶜ, max (e p - e q₀) 0 = 0 :=
      Finset.sum_eq_zero fun p hp => max_eq_right (by linarith [hout p (Finset.mem_compl.mp hp)])
    have hc : ∑ p ∈ A, (e p - e q₀) = ∑ p ∈ A, e p - (m : ℝ) * e q₀ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hA, nsmul_eq_mul]
    linarith

/-- **V9, Top_m is subadditive.** -/
theorem topSum_add_le (m : ℕ) (e e' : ι → ℝ) :
    topSum m (fun p => e p + e' p) ≤ topSum m e + topSum m e' := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m (fun p => e p + e' p) hm
    rw [← hAe, Finset.sum_add_distrib]
    exact add_le_add (le_topSum m e A hA) (le_topSum m e' A hA)
  · simp [topSum_of_lt, hm]

/-- **V9, Top_m is positively homogeneous.** For `c ≥ 0`, `topSum m (c·e) = c·topSum m e`. -/
theorem topSum_smul (m : ℕ) (e : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    topSum m (fun p => c * e p) = c * topSum m e := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · apply le_antisymm
    · obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m (fun p => c * e p) hm
      rw [← hAe, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (le_topSum m e A hA) hc
    · obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m e hm
      rw [← hAe, Finset.mul_sum]
      exact le_topSum m (fun p => c * e p) A hA
  · simp [topSum_of_lt, hm]

/-- **V9, Top_m is convex.** For `t ∈ [0, 1]`,
`topSum m (t·e + (1 − t)·e') ≤ t·topSum m e + (1 − t)·topSum m e'`. -/
theorem topSum_convex (m : ℕ) (e e' : ι → ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    topSum m (fun p => t * e p + (1 - t) * e' p) ≤ t * topSum m e + (1 - t) * topSum m e' := by
  calc topSum m (fun p => t * e p + (1 - t) * e' p)
      ≤ topSum m (fun p => t * e p) + topSum m (fun p => (1 - t) * e' p) :=
        topSum_add_le m (fun p => t * e p) (fun p => (1 - t) * e' p)
    _ = t * topSum m e + (1 - t) * topSum m e' := by
        rw [topSum_smul m e t ht0, topSum_smul m e' (1 - t) (by linarith)]

/-- **V9, Top_m is monotone.** If every party's exposure under `e` is at most its exposure under `e'`, then
`topSum m e ≤ topSum m e'`. -/
theorem topSum_mono (m : ℕ) (e e' : ι → ℝ) (h : ∀ p, e p ≤ e' p) : topSum m e ≤ topSum m e' := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m e hm
    rw [← hAe]
    exact (Finset.sum_le_sum fun p _ => h p).trans (le_topSum m e' A hA)
  · simp [topSum_of_lt, hm]

/-- **V2(a), Top_m is at least the average over sets of `m`.** For `m ≤ n`, `m·Σ_p e p ≤ n·topSum m e`, whatever
the signs of the exposures (for nonnegative exposures: the `m` largest hold at least the share `m/n` of the total). -/
theorem topSum_ge_avg (m : ℕ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    (m : ℝ) * ∑ p, e p ≤ (Fintype.card ι : ℝ) * topSum m e := by
  obtain ⟨A, _, hAc, hAv⟩ := exists_subset_avg' e m _ Finset.univ rfl (by simpa using hm)
  have hn : (0 : ℝ) ≤ Fintype.card ι := by positivity
  calc (m : ℝ) * ∑ p, e p ≤ (Fintype.card ι : ℝ) * ∑ p ∈ A, e p := by simpa using hAv
    _ ≤ (Fintype.card ι : ℝ) * topSum m e := mul_le_mul_of_nonneg_left (le_topSum m e A hAc) hn

/-- **V2(b), a cap bounds Top_m.** For `m ≤ n`, if every party's exposure is at most `θ`, then
`topSum m e ≤ m·θ`. -/
theorem topSum_le_of_cap (m : ℕ) (e : ι → ℝ) (θ : ℝ) (hm : m ≤ Fintype.card ι) (hcap : ∀ p, e p ≤ θ) :
    topSum m e ≤ m * θ := by
  obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m e hm
  rw [← hAe]
  have h := sum_le_card_mul' e θ A fun p _ => hcap p
  rw [hA] at h
  exact h

/-- **V2(b), the common cap meets it.** For `m ≤ n`, the allocation that gives every party `θ` has
`topSum m = m·θ`. -/
theorem topSum_const (m : ℕ) (θ : ℝ) (hm : m ≤ Fintype.card ι) :
    topSum m (fun _ : ι => θ) = m * θ := by
  apply le_antisymm (topSum_le_of_cap m _ θ hm fun _ => le_rfl)
  obtain ⟨A, -, hAc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by simpa using hm)
  have h := le_topSum m (fun _ : ι => θ) A hAc
  simpa [Finset.sum_const, hAc, nsmul_eq_mul] using h

/-- A rule maps a profile of demands `D` (one per party) to an allocation. It is **safe** for `m` and `K` if, at
every profile of nonnegative demands, it gives each party between `0` and its demand, and `topSum m` of the
allocation is at most `K`: for `m ≤ n`, every set of `m` parties holds at most `K` together. -/
def SafeRule (m : ℕ) (K : ℝ) (f : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ D : ι → ℝ, (∀ p, 0 ≤ D p) → (∀ p, 0 ≤ f D p ∧ f D p ≤ D p) ∧ topSum m (f D) ≤ K

/-- A rule is **anonymous** if renaming the parties renames the allocation: `f (D ∘ σ) = (f D) ∘ σ` for every
permutation `σ` of the parties. -/
def Anonymous (f : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm ι) (D : ι → ℝ), f (D ∘ σ) = f D ∘ σ

/-- The **cap rule**: each party gets its demand, up to `K/m`. -/
noncomputable def capRule (m : ℕ) (K : ℝ) (D : ι → ℝ) : ι → ℝ :=
  fun p => min (D p) (K / m)

/-- **V2(e), what no anonymous safe rule can guarantee.** Let `0 < m ≤ n` and let `f` be safe for `m` and `K` and
anonymous. When every party demands the same `d ≥ 0`, every party gets at most `min d (K/m)`. -/
theorem anonymous_guarantee_le (f : (ι → ℝ) → ι → ℝ) (m : ℕ) (K : ℝ) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hsafe : SafeRule m K f) (hanon : Anonymous f) (d : ℝ) (hd : 0 ≤ d) (p : ι) :
    f (fun _ => d) p ≤ min d (K / m) := by
  have hconst : ∀ q, f (fun _ => d) q = f (fun _ => d) p := by
    intro q
    have h := congrFun (hanon (Equiv.swap p q) (fun _ => d)) p
    change f (fun _ => d) p = f (fun _ => d) (Equiv.swap p q p) at h
    rw [Equiv.swap_apply_left] at h
    exact h.symm
  have hsafe' := hsafe (fun _ => d) fun _ => hd
  have hfun : f (fun _ => d) = fun _ => f (fun _ => d) p := funext hconst
  have htop := hsafe'.2
  rw [hfun, topSum_const m _ hm] at htop
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  refine le_min (hsafe'.1 p).2 ?_
  rw [le_div_iff₀ hm']
  linarith

/-- **V2(e), the cap rule is safe.** For `K ≥ 0` the cap rule is safe for `m` and `K` (the premise `0 < m` is not
needed). -/
theorem capRule_safe (m : ℕ) (K : ℝ) (hK : 0 ≤ K) (hm0 : 0 < m) :
    SafeRule m K (capRule (ι := ι) m K) := by
  intro D hD
  have hKm : 0 ≤ K / m := div_nonneg hK (Nat.cast_nonneg m)
  refine ⟨fun p => ⟨le_min (hD p) hKm, min_le_left _ _⟩, ?_⟩
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · have h1 : topSum m (capRule m K D) ≤ (m : ℝ) * (K / m) :=
      topSum_le_of_cap m (capRule m K D) (K / m) hm fun p => min_le_right _ _
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
    have h2 : (m : ℝ) * (K / m) = K := by field_simp
    linarith
  · rw [topSum_of_lt _ hm]
    exact hK

/-- **V2(e), the cap rule is anonymous.** -/
theorem capRule_anonymous (m : ℕ) (K : ℝ) : Anonymous (capRule (ι := ι) m K) := by
  intro σ D
  rfl

/-- **V2(e), the largest safe common cap is at least `K/m`.** If `θ` is a common cap with `topSum m (min D θ) ≤ K`
(for `m ≤ n`: every set of `m` parties holds at most `K`) and no larger cap `θ' > θ` has that property, then
`K/m ≤ θ`. (Not all of the premises listed are needed.) A consequence, not stated here in Lean: the tight cap gives
every party at least `min (D p) (K/m)`. -/
theorem largest_safe_cap_ge (m : ℕ) (K θ : ℝ) (D : ι → ℝ) (hK : 0 ≤ K) (hm0 : 0 < m) (hD : ∀ p, 0 ≤ D p)
    (hθ : topSum m (fun p => min (D p) θ) ≤ K)
    (hmax : ∀ θ' : ℝ, θ < θ' → K < topSum m (fun p => min (D p) θ')) :
    K / m ≤ θ := by
  by_contra hlt
  have h1 := hmax (K / m) (not_le.mp hlt)
  have h2 : topSum m (fun p => min (D p) (K / m)) ≤ K := (capRule_safe m K hK hm0 D hD).2
  linarith

/-- **V2(e), the cap rule's guarantee is the largest.** Let `K ≥ 0` and `0 < m ≤ n`. The cap rule is safe and
anonymous, and it gives party `p` with demand `d` the amount `min d (K/m)` whatever the others demand. For every
anonymous safe rule `f`, every party `p` and every demand `d ≥ 0`, some profile of nonnegative demands in which `p`
demands `d` has `f` give `p` no more than the cap rule gives it. -/
theorem cap_maximin (m : ℕ) (K : ℝ) (hK : 0 ≤ K) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) :
    SafeRule m K (capRule (ι := ι) m K) ∧ Anonymous (capRule (ι := ι) m K) ∧
    ∀ f : (ι → ℝ) → ι → ℝ, SafeRule m K f → Anonymous f → ∀ (p : ι) (d : ℝ), 0 ≤ d →
      ∃ D : ι → ℝ, (∀ q, 0 ≤ D q) ∧ D p = d ∧ f D p ≤ capRule m K D p := by
  refine ⟨capRule_safe m K hK hm0, capRule_anonymous m K, ?_⟩
  intro f hs ha p d hd
  exact ⟨fun _ => d, fun _ => hd, rfl, anonymous_guarantee_le f m K hm0 hm hs ha d hd p⟩

end Veil
