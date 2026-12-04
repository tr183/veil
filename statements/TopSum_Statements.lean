/-
veil: Top_m, the most that `m` parties hold together (V2(a), V2(e), V9). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/TopSum.lean` repeats every statement word for word.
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

/-- **V2(a), every coalition of `m` is within Top_m.** -/
theorem le_topSum (m : ℕ) (e : ι → ℝ) (A : Finset ι) (hA : A.card = m) :
    ∑ p ∈ A, e p ≤ topSum m e := by
  sorry

/-- **V2(a), Top_m is attained.** For `m ≤ n`, some set of exactly `m` parties holds `topSum m e`. -/
theorem exists_topSum_eq (m : ℕ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    ∃ A : Finset ι, A.card = m ∧ ∑ p ∈ A, e p = topSum m e := by
  sorry

/-- **V2(a), a bound on Top_m is a bound on every coalition.** For `m ≤ n`, `topSum m e ≤ X` exactly when every
set of exactly `m` parties holds at most `X`. -/
theorem topSum_le_iff (m : ℕ) (e : ι → ℝ) (X : ℝ) (hm : m ≤ Fintype.card ι) :
    topSum m e ≤ X ↔ ∀ A : Finset ι, A.card = m → ∑ p ∈ A, e p ≤ X := by
  sorry

/-- **V9, the LP form of Top_m, upper bound.** For `m ≤ n` and every real `θ`,
`topSum m e ≤ m·θ + Σ_p max (e p − θ) 0`. -/
theorem topSum_le_lp (m : ℕ) (e : ι → ℝ) (θ : ℝ) (hm : m ≤ Fintype.card ι) :
    topSum m e ≤ m * θ + ∑ p, max (e p - θ) 0 := by
  sorry

/-- **V9, the LP form of Top_m, attained.** Some `θ` gives equality (this holds for every `m`; for `0 < m ≤ n` the
`m`-th largest exposure does). With `topSum_le_lp`, for `m ≤ n`, `topSum m e` is the least value of
`m·θ + Σ_p max (e p − θ) 0` over real `θ`. -/
theorem topSum_eq_lp (m : ℕ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    ∃ θ : ℝ, topSum m e = m * θ + ∑ p, max (e p - θ) 0 := by
  sorry

/-- **V9, Top_m is subadditive.** -/
theorem topSum_add_le (m : ℕ) (e e' : ι → ℝ) :
    topSum m (fun p => e p + e' p) ≤ topSum m e + topSum m e' := by
  sorry

/-- **V9, Top_m is positively homogeneous.** For `c ≥ 0`, `topSum m (c·e) = c·topSum m e`. -/
theorem topSum_smul (m : ℕ) (e : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    topSum m (fun p => c * e p) = c * topSum m e := by
  sorry

/-- **V9, Top_m is convex.** For `t ∈ [0, 1]`,
`topSum m (t·e + (1 − t)·e') ≤ t·topSum m e + (1 − t)·topSum m e'`. -/
theorem topSum_convex (m : ℕ) (e e' : ι → ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    topSum m (fun p => t * e p + (1 - t) * e' p) ≤ t * topSum m e + (1 - t) * topSum m e' := by
  sorry

/-- **V9, Top_m is monotone.** If every party's exposure under `e` is at most its exposure under `e'`, then
`topSum m e ≤ topSum m e'`. -/
theorem topSum_mono (m : ℕ) (e e' : ι → ℝ) (h : ∀ p, e p ≤ e' p) : topSum m e ≤ topSum m e' := by
  sorry

/-- **V2(a), Top_m is at least the average over sets of `m`.** For `m ≤ n`, `m·Σ_p e p ≤ n·topSum m e`, whatever
the signs of the exposures (for nonnegative exposures: the `m` largest hold at least the share `m/n` of the total). -/
theorem topSum_ge_avg (m : ℕ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    (m : ℝ) * ∑ p, e p ≤ (Fintype.card ι : ℝ) * topSum m e := by
  sorry

/-- **V2(b), a cap bounds Top_m.** For `m ≤ n`, if every party's exposure is at most `θ`, then
`topSum m e ≤ m·θ`. -/
theorem topSum_le_of_cap (m : ℕ) (e : ι → ℝ) (θ : ℝ) (hm : m ≤ Fintype.card ι) (hcap : ∀ p, e p ≤ θ) :
    topSum m e ≤ m * θ := by
  sorry

/-- **V2(b), the common cap meets it.** For `m ≤ n`, the allocation that gives every party `θ` has
`topSum m = m·θ`. -/
theorem topSum_const (m : ℕ) (θ : ℝ) (hm : m ≤ Fintype.card ι) :
    topSum m (fun _ : ι => θ) = m * θ := by
  sorry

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
  sorry

/-- **V2(e), the cap rule is safe.** For `K ≥ 0` the cap rule is safe for `m` and `K` (the premise `0 < m` is not
needed). -/
theorem capRule_safe (m : ℕ) (K : ℝ) (hK : 0 ≤ K) (hm0 : 0 < m) :
    SafeRule m K (capRule (ι := ι) m K) := by
  sorry

/-- **V2(e), the cap rule is anonymous.** -/
theorem capRule_anonymous (m : ℕ) (K : ℝ) : Anonymous (capRule (ι := ι) m K) := by
  sorry

/-- **V2(e), the largest safe common cap is at least `K/m`.** If `θ` is a common cap with `topSum m (min D θ) ≤ K`
(for `m ≤ n`: every set of `m` parties holds at most `K`) and no larger cap `θ' > θ` has that property, then
`K/m ≤ θ`. (Not all of the premises listed are needed.) A consequence, not stated here in Lean: the tight cap gives
every party at least `min (D p) (K/m)`. -/
theorem largest_safe_cap_ge (m : ℕ) (K θ : ℝ) (D : ι → ℝ) (hK : 0 ≤ K) (hm0 : 0 < m) (hD : ∀ p, 0 ≤ D p)
    (hθ : topSum m (fun p => min (D p) θ) ≤ K)
    (hmax : ∀ θ' : ℝ, θ < θ' → K < topSum m (fun p => min (D p) θ')) :
    K / m ≤ θ := by
  sorry

/-- **V2(e), the cap rule's guarantee is the largest.** Let `K ≥ 0` and `0 < m ≤ n`. The cap rule is safe and
anonymous, and it gives party `p` with demand `d` the amount `min d (K/m)` whatever the others demand. For every
anonymous safe rule `f`, every party `p` and every demand `d ≥ 0`, some profile of nonnegative demands in which `p`
demands `d` has `f` give `p` no more than the cap rule gives it. -/
theorem cap_maximin (m : ℕ) (K : ℝ) (hK : 0 ≤ K) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) :
    SafeRule m K (capRule (ι := ι) m K) ∧ Anonymous (capRule (ι := ι) m K) ∧
    ∀ f : (ι → ℝ) → ι → ℝ, SafeRule m K f → Anonymous f → ∀ (p : ι) (d : ℝ), 0 ≤ d →
      ∃ D : ι → ℝ, (∀ q, 0 ≤ D q) ∧ D p = d ∧ f D p ≤ capRule m K D p := by
  sorry

end Veil
