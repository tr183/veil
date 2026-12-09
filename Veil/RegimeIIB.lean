/-
veil: release 47, the recommended regime in Lean, part B (Section 10: the three lines). PROOFS, 9 December 2026.
The statements are those of statements/RegimeIIB_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
The second part of the release-47 work for Section 10 (the first is `Veil.RegimeII`). Proposition 10.18's removal
clause in its expectation form, on a `Veil.Process`: if removal ends a unit at its finding and every attempt of every
unit, from its entry on, meets the premise of Proposition 7.19 with rates `η_t`, `κ_t`, the chance that a unit present
and not yet removed ever harms within `T` rounds is at most `ρ̄ = max_t η_t/(η_t + κ_t)` times the expected number of
units that have entered by then, `E[N₀ + Σ_t B_t]` (`units_removal_bound`). It builds on
`Veil.GuaranteeStopped.guarantee_one_identity_per_deposit`, which bounds the same chance by `ρ` times a fixed count.
Proposition 10.21(b), the round step of the first inequality: with the units that keep their seats Poisson of mean
`x` and independent Poisson entries of mean `b`, the chance of a capture in the round is at most
`b·Pr(Poisson(x + b) ≥ m* − 1)` (`capture_round_le`), which at `x = (1 − τ)μ_t` is the term that
`Veil.ThreeLinesII.threshold_bound_assembled` sums (`capture_round_le_meanPresent`), so that the chances of a capture,
summed over the rounds, are at most `Σ_t b_t^{m*}/((m* − 1)!·τ^{m* − 1})` (`capture_sum_le`). That the count process has these
laws round by round (thinning and superposition applied to the process, and the independence of the survivors and
the entries) is not stated here.
Proposition 10.21(a), the law: with entries independent Poisson and summable means, and no seat ending before the
capture, the chance of a capture ever is `Pr(Poisson(Σ_t b_t) ≥ m* − N₀)` (`patient_capture_poisson`).
-/
import Veil.RegimeII
import Veil.GuaranteeStopped
import Veil.ThreeLinesII

open scoped BigOperators

namespace Veil.RegimeIIB

open Veil Veil.GuaranteeStopped

/-! ## Proposition 10.18: the removal clause, in expectation -/

section Units

variable {α : Type} [Fintype α]

/-- The chance, from history `h`, that the test `ent` (a unit has entered) holds at `h` or at some history within the
next `n` rounds: `1` if it holds at `h`, and otherwise the average over the next round's outcomes. -/
noncomputable def enterWithin (P : Process α) (ent : List α → Bool) : ℕ → List α → ℝ
  | 0, h => if ent h then 1 else 0
  | n + 1, h => if ent h then 1 else ∑ x, P.law h x * enterWithin P ent n (x :: h)

/-- The expectation, from history `h`, of a quantity `f` of histories read `n` rounds later. -/
noncomputable def expAt (P : Process α) (f : List α → ℝ) : ℕ → List α → ℝ
  | 0, h => f h
  | n + 1, h => ∑ x, P.law h x * expAt P f n (x :: h)

/-- (helper) A test that holds at `h` and stays true holds `n` rounds later with chance `1`. -/
theorem expAt_ind_of_ent (P : Process α) (ent : List α → Bool)
    (hmono : ∀ h x, ent h = true → ent (x :: h) = true) :
    ∀ n h, ent h = true → expAt P (fun h => if ent h then 1 else 0) n h = 1 := by
  intro n
  induction n with
  | zero => intro h he; simp [expAt, he]
  | succ n ih =>
    intro h he
    simp only [expAt]
    rw [Finset.sum_congr rfl fun x _ => by rw [ih (x :: h) (hmono h x he), mul_one]]
    exact P.total h
/-- (helper) For a test that stays true once it holds, the chance that it holds within `n` rounds is the chance that it
holds `n` rounds later. -/
theorem enterWithin_eq_expAt (P : Process α) (ent : List α → Bool)
    (hmono : ∀ h x, ent h = true → ent (x :: h) = true) :
    ∀ n h, enterWithin P ent n h = expAt P (fun h => if ent h then 1 else 0) n h := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    by_cases he : ent h = true
    · rw [expAt_ind_of_ent P ent hmono (n + 1) h he]
      simp [enterWithin, he]
    · simp only [enterWithin, expAt, ite_eq_right he]
      exact Finset.sum_congr rfl fun x _ => by rw [ih (x :: h)]

/-- (helper) The expectation of a finite sum is the sum of the expectations. -/
theorem expAt_sum {ι : Type} [Fintype ι] (P : Process α) (f : ι → List α → ℝ) :
    ∀ n h, ∑ c, expAt P (f c) n h = expAt P (fun h => ∑ c, f c h) n h := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    simp only [expAt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ih (x :: h)]

/-- (helper) A test that never holds gives no harm. -/
theorem harmWithin_false (P : Process α) : ∀ n h, harmWithin P (fun _ _ => false) n h = 0 := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    simp only [harmWithin, Bool.false_eq_true, ite_false, ih, mul_zero, Finset.sum_const_zero]

/-- (helper) A chain that harms only after the unit's entry, and from every history at which the unit has entered
harms with chance at most `ρ`, harms within `n` rounds with chance at most `ρ` times the chance that the unit enters
within them. -/
theorem harm_le_enter (P : Process α) (ent : List α → Bool) (k : List α → α → Bool) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hk : ∀ h x, ent h = false → k h x = false)
    (hent : ∀ h, Reach P h → ent h = true → ∀ n, harmWithin P k n h ≤ ρ) :
    ∀ n h, Reach P h → harmWithin P k n h ≤ ρ * enterWithin P ent n h := by
  intro n
  induction n with
  | zero =>
    intro h _
    simp only [harmWithin, enterWithin]
    exact mul_nonneg hρ (by split_ifs <;> norm_num)
  | succ n ih =>
    intro h hh
    by_cases he : ent h = true
    · simp only [enterWithin, ite_eq_left he, mul_one]
      exact hent h hh he (n + 1)
    · have he' : ent h = false := by simpa using he
      simp only [enterWithin, ite_eq_right he, harmWithin]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hk h x he']
      simp only [Bool.false_eq_true, ite_false]
      rcases (P.nonneg h x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · calc P.law h x * harmWithin P k n (x :: h)
            ≤ P.law h x * (ρ * enterWithin P ent n (x :: h)) :=
              mul_le_mul_of_nonneg_left (ih (x :: h) ⟨hh, hpos⟩) (P.nonneg h x)
          _ = ρ * (P.law h x * enterWithin P ent n (x :: h)) := by ring

/-- (helper) One unit's chain from its entry: if every attempt of the unit while it has entered and is not yet removed
meets the premise of Proposition 7.19 with rates `η_t ≥ 0`, `κ_t > 0` and `η_t/(η_t + κ_t) ≤ ρ`, then from every
reachable history at which it has entered it harms within `n` rounds, before its removal, with chance at most `ρ`. -/
theorem unit_chain_le (P : Process α) (ent : List α → Bool) (harm caught : List α → α → Bool) (η κ : ℕ → ℝ)
    (ρ : ℝ) (hη : ∀ t, 0 ≤ η t) (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ)
    (hratio : ∀ h, Reach P h → ent h = true → forfeited caught h = false →
      κ h.length * raceHarmNext P.law harm h ≤ η h.length * raceCatchNext P.law harm caught h) :
    ∀ h, Reach P h → ent h = true → ∀ n,
      harmWithin P (fun h x => ent h && !forfeited caught h && harm h x) n h ≤ ρ := by
  have hρ0 : 0 ≤ ρ := le_trans (div_nonneg (hη 0) (by linarith [hη 0, hκ 0])) (hρ 0)
  set k : List α → α → Bool := fun h x => ent h && !forfeited caught h && harm h x with hk
  intro h hh _ n
  rcases le_or_gt 1 ρ with h1 | h1
  · exact (harmWithin_le_one P k n h).trans h1
  · have hkf : ∀ h x, forfeited caught h = true → k h x = false := by
      intro h x hf; simp [hk, hf]
    have hrace : ∀ h, raceReach P.law h →
        (1 - ρ) * raceHarmNext P.law k h ≤ ρ * raceCatchNext P.law k caught h := by
      intro h hh
      have hC0 : ∀ kk : List α → α → Bool, 0 ≤ raceCatchNext P.law kk caught h := fun kk =>
        Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs <;> norm_num)
      by_cases hb : ent h = true ∧ forfeited caught h = false
      · have e : k h = harm h := by
          funext x; simp [hk, hb.1, hb.2]
        have hH0 : 0 ≤ raceHarmNext P.law harm h :=
          Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs <;> norm_num)
        have := hratio h ((reach_iff' P h).mp hh) hb.1 hb.2
        unfold raceHarmNext raceCatchNext at this ⊢
        rw [e]
        exact rate_step _ _ ρ _ _ (hη _) (hκ _) (hρ _) hH0 (hC0 harm) this
      · have e : k h = fun _ => false := by
          funext x
          by_cases h1 : ent h = true
          · have h2 : forfeited caught h = true := by
              simpa using fun h3 => hb ⟨h1, h3⟩
            simp [hk, h2]
          · simp [hk, h1]
        have hz : raceHarmNext P.law k h = 0 := by
          unfold raceHarmNext; rw [e]; simp
        rw [hz, mul_zero]
        exact mul_nonneg hρ0 (hC0 k)
    have h2 := race_le P.law k caught ρ (1 - ρ) P.nonneg P.total hρ0 (by linarith) hrace n h
      ((reach_iff' P h).mpr hh)
    have e : ρ / (ρ + (1 - ρ)) = ρ := by rw [add_sub_cancel, div_one]
    rw [e] at h2
    exact (chain_le_race P k caught hkf n h).trans h2

/-- **The removal clause of Proposition 10.18, in its expectation form (Section 10, Proposition 10.18).** Index the
units that may ever be present by a finite type `ι` (any finite bound suffices: units that never enter add nothing).
For the unit `c`, `ent c h` says that it has entered by history `h` (and once entered it stays counted), `harm c h x`
that it causes a harm in the round that extends `h` by `x`, and `caught c h x` that the round ends in a finding against
it, which removes it. Suppose that at every reachable history at which the unit has entered and is not yet removed,
its next attempt meets the premise of Proposition 7.19, `κ_t·H ≤ η_t·C`, given the whole past, the other units'
outcomes included, with `η_t ≥ 0`, `κ_t > 0` and `η_t/(η_t + κ_t) ≤ ρ` (so `ρ` may be `ρ̄ = max_t η_t/(η_t + κ_t)`).
Then the chance that within `T` rounds a unit present and not yet removed harms is at most `ρ` times the expected
number of units that have entered by round `T`: `ρ̄·E[N₀ + Σ_{t<T} B_t]`. -/
theorem units_removal_bound {ι : Type} [Fintype ι] (P : Process α) (ent : ι → List α → Bool)
    (harm caught : ι → List α → α → Bool) (η κ : ℕ → ℝ) (ρ : ℝ) (T : ℕ)
    (hmono : ∀ c h x, ent c h = true → ent c (x :: h) = true)
    (hη : ∀ t, 0 ≤ η t) (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ)
    (hratio : ∀ c h, Reach P h → ent c h = true → forfeited (caught c) h = false →
      κ h.length * raceHarmNext P.law (harm c) h ≤ η h.length * raceCatchNext P.law (harm c) (caught c) h) :
    harmWithin P (fun h x => decide (∃ c, ent c h = true ∧ forfeited (caught c) h = false ∧ harm c h x = true))
        T [] ≤
      ρ * expAt P (fun h => ((Finset.univ.filter fun c => ent c h = true).card : ℝ)) T [] := by
  have hρ0 : 0 ≤ ρ := le_trans (div_nonneg (hη 0) (by linarith [hη 0, hκ 0])) (hρ 0)
  set k : ι → List α → α → Bool := fun c h x => ent c h && !forfeited (caught c) h && harm c h x with hk
  have hU := harm_union P
    (fun h x => decide (∃ c, ent c h = true ∧ forfeited (caught c) h = false ∧ harm c h x = true))
    (fun _ _ => false) k (by
      intro h x hx
      left
      simp only [decide_eq_true_eq] at hx
      obtain ⟨c, h1, h2, h3⟩ := hx
      exact ⟨c, by simp [hk, h1, h2, h3]⟩) T []
  rw [harmWithin_false, add_zero] at hU
  have hchain : ∀ c, harmWithin P (k c) T [] ≤ ρ * enterWithin P (ent c) T [] := by
    intro c
    refine harm_le_enter P (ent c) (k c) ρ hρ0 (fun h x he => by simp [hk, he]) ?_ T [] trivial
    exact unit_chain_le P (ent c) (harm c) (caught c) η κ ρ hη hκ hρ (hratio c)
  have hsum : ∑ c, ρ * enterWithin P (ent c) T [] =
      ρ * expAt P (fun h => ((Finset.univ.filter fun c => ent c h = true).card : ℝ)) T [] := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl fun c _ => enterWithin_eq_expAt P (ent c) (hmono c) T [],
      expAt_sum P (fun c h => if ent c h then (1 : ℝ) else 0) T []]
    congr 1
    funext h
    rw [Finset.sum_boole]
  calc _ ≤ ∑ c, harmWithin P (k c) T [] := hU
    _ ≤ ∑ c, ρ * enterWithin P (ent c) T [] := Finset.sum_le_sum fun c _ => hchain c
    _ = _ := hsum

end Units

/-! ## Proposition 10.21(b): the round step of the first inequality -/

open Veil.ThreeLinesII

/-- (helper) A Poisson chance is nonnegative for a nonnegative mean. -/
theorem poi_nonneg (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : 0 ≤ poi x k := by
  unfold poi
  positivity

/-- (helper) The Poisson tail `Pr(Poisson(x) ≥ n) = Σ_i P(x)(n + i)` is one less the chances below `n`. -/
theorem poi_tail_eq (x : ℝ) (n : ℕ) : ∑' i, poi x (n + i) = 1 - ∑ k ∈ Finset.range n, poi x k := by
  have hs := (poi_hasSum x).summable
  have h := hs.sum_add_tsum_nat_add n
  rw [(poi_hasSum x).tsum_eq] at h
  have e : ∑' i, poi x (i + n) = ∑' i, poi x (n + i) := tsum_congr fun i => by rw [add_comm]
  rw [e] at h
  linarith

/-- (helper) The Poisson tail lies in `[0, 1]`. -/
theorem poi_tail_mem (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ ∑' i, poi x (n + i) ∧ ∑' i, poi x (n + i) ≤ 1 := by
  refine ⟨tsum_nonneg fun i => poi_nonneg x hx _, ?_⟩
  rw [poi_tail_eq]
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range n) => poi_nonneg x hx k
  linarith

/-- (helper) The size-bias step: `P(b)(j + 1) ≤ b·P(b)(j)`. -/
theorem poi_succ_le (b : ℝ) (hb : 0 ≤ b) (j : ℕ) : poi b (j + 1) ≤ b * poi b j := by
  have e : poi b (j + 1) = b * poi b j / (j + 1) := by
    unfold poi
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [e]
  have h1 : (1 : ℝ) ≤ j + 1 := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  exact div_le_self (mul_nonneg hb (poi_nonneg b hb j)) h1

/-- (helper) The finite double sum over `j + k < n`, read along the diagonals. -/
theorem diag_sum (f : ℕ → ℕ → ℝ) :
    ∀ n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (n - j), f j k =
      ∑ s ∈ Finset.range n, ∑ j ∈ Finset.range (s + 1), f j (s - j) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : ∀ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1 - j), f j k =
        ∑ k ∈ Finset.range (n - j), f j k + f j (n - j) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - j = n - j + 1 by omega, Finset.sum_range_succ]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ (fun j => ∑ k ∈ Finset.range (n - j), f j k),
      Nat.sub_self, Finset.sum_range_zero, add_zero, ih,
      Finset.sum_range_succ (fun s => ∑ j ∈ Finset.range (s + 1), f j (s - j)) n]

/-- (helper) Mixing the tail of `Poisson(x)` over the shift of an independent `Poisson(b)` gives the tail of
`Poisson(x + b)`: `Σ_j P(b)(j)·Pr(Poisson(x) ≥ n − j) = Pr(Poisson(x + b) ≥ n)` (superposition). -/
theorem poi_mix_tail (x b : ℝ) (n : ℕ) :
    HasSum (fun j => poi b j * ∑' i, poi x (n - j + i)) (∑' i, poi (x + b) (n + i)) := by
  have hF : ∀ j, poi b j * ∑' i, poi x (n - j + i) =
      poi b j - poi b j * ∑ k ∈ Finset.range (n - j), poi x k := fun j => by rw [poi_tail_eq]; ring
  have hfin : HasSum (fun j => poi b j * ∑ k ∈ Finset.range (n - j), poi x k)
      (∑ j ∈ Finset.range n, poi b j * ∑ k ∈ Finset.range (n - j), poi x k) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have : n - j = 0 := by
      have := Finset.mem_range.not.mp hj
      omega
    rw [this, Finset.sum_range_zero, mul_zero]
  have hconv : ∑ j ∈ Finset.range n, poi b j * ∑ k ∈ Finset.range (n - j), poi x k =
      ∑ s ∈ Finset.range n, poi (x + b) s := by
    simp_rw [Finset.mul_sum]
    rw [diag_sum (fun j k => poi b j * poi x k) n]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [poi_superposition b x s, add_comm]
  have h := (poi_hasSum b).sub hfin
  rw [hconv, ← poi_tail_eq] at h
  exact h.congr_fun hF

/-- **Proposition 10.21(b), the round step of the first inequality.** In a round, let the units present before it that
keep their seats number `X`, Poisson of mean `x ≥ 0`, and let the entries `B` be Poisson of mean `b ≥ 0`, independent
of `X`. A capture in the round needs `B ≥ 1` and `X + B ≥ m*`; its chance,
`Σ_{j ≥ 1} Pr(B = j)·Pr(X ≥ m* − j)`, is at most `b·Pr(Poisson(x + b) ≥ m* − 1)`: the size-bias step
`Pr(B = j + 1) ≤ b·Pr(B = j)`, then superposition. -/
theorem capture_round_le (x b : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b) (m : ℕ) :
    ∑' j, poi b (j + 1) * ∑' i, poi x (m - (j + 1) + i) ≤ b * ∑' i, poi (x + b) (m - 1 + i) := by
  have hmix := poi_mix_tail x b (m - 1)
  have hle : ∀ j, poi b (j + 1) * ∑' i, poi x (m - (j + 1) + i) ≤
      b * (poi b j * ∑' i, poi x (m - 1 - j + i)) := by
    intro j
    rw [show m - (j + 1) = m - 1 - j by omega, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (poi_succ_le b hb j) (poi_tail_mem x hx _).1
  have hg : Summable (fun j => b * (poi b j * ∑' i, poi x (m - 1 - j + i))) := hmix.summable.mul_left b
  have hf : Summable (fun j => poi b (j + 1) * ∑' i, poi x (m - (j + 1) + i)) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (poi_nonneg b hb _) (poi_tail_mem x hx _).1) hle hg
  calc ∑' j, poi b (j + 1) * ∑' i, poi x (m - (j + 1) + i)
      ≤ ∑' j, b * (poi b j * ∑' i, poi x (m - 1 - j + i)) := hf.tsum_le_tsum hle hg
    _ = b * ∑' i, poi (x + b) (m - 1 + i) := by rw [tsum_mul_left, hmix.tsum_eq]

/-- **The round step at the count's mean (Proposition 10.21(b)).** With seats that end with chance `τ` a round and
entries of means `b_t ≥ 0`, let the units that keep their seats into round `t` be Poisson of mean `(1 − τ)·μ_t`
(`μ_t = Veil.ThreeLines.meanPresent τ b t`) and the entries Poisson of mean `b_t`, independent. Then the chance of a
capture in round `t` is at most `b_t·Pr(Poisson(μ_{t+1}) ≥ m* − 1)`, the term whose sum over the rounds
`Veil.ThreeLinesII.threshold_bound_assembled` bounds. -/
theorem capture_round_le_meanPresent (τ : ℝ) (hτ1 : τ ≤ 1) (b : ℕ → ℝ) (hb : ∀ t, 0 ≤ b t) (m t : ℕ) :
    ∑' j, poi (b t) (j + 1) * ∑' i, poi ((1 - τ) * Veil.ThreeLines.meanPresent τ b t) (m - (j + 1) + i) ≤
      b t * ∑' i, poi (Veil.ThreeLines.meanPresent τ b (t + 1)) (m - 1 + i) := by
  have hx : 0 ≤ (1 - τ) * Veil.ThreeLines.meanPresent τ b t :=
    mul_nonneg (by linarith) (Veil.ThreeLines.meanPresent_nonneg τ hτ1 b hb t)
  have := capture_round_le _ _ hx (hb t) m
  rwa [show (1 - τ) * Veil.ThreeLines.meanPresent τ b t + b t = Veil.ThreeLines.meanPresent τ b (t + 1) from rfl]
    at this

/-- **The first inequality of Proposition 10.21(b) with the second, round by round and summed (Proposition 10.21(b)).**
With the laws of `capture_round_le_meanPresent` in every round, `τ ∈ (0, 1]`, entries of means `b_t ≥ 0` and
`m* ≥ 1`, the chances of a capture in rounds `0, …, T − 1`, summed, are at most
`Σ_{t<T} b_t^{m*}/((m* − 1)!·τ^{m* − 1})`. -/
theorem capture_sum_le (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (b : ℕ → ℝ) (hb : ∀ t, 0 ≤ b t) (m : ℕ) (hm : 1 ≤ m)
    (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ∑' j, poi (b t) (j + 1) * ∑' i, poi ((1 - τ) * Veil.ThreeLines.meanPresent τ b t) (m - (j + 1) + i) ≤
      (∑ t ∈ Finset.range T, b t ^ m) / ((m - 1).factorial * τ ^ (m - 1)) := by
  exact (Finset.sum_le_sum fun t _ => capture_round_le_meanPresent τ hτ1 b hb m t).trans
    ((threshold_bound_assembled τ hτ0 hτ1 b hb m hm).1 T)

/-! ## Proposition 10.21(a): the law of a patient coalition's capture -/

section Patient

open MeasureTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- (helper) Partial sums of independent Poisson counts: `B_0 + ⋯ + B_T` is Poisson with mean `b_0 + ⋯ + b_T`. -/
theorem partial_sum_hasLaw (P : Measure Ω) (B : ℕ → Ω → ℕ) (b : ℕ → ℝ≥0) (hind : ProbabilityTheory.iIndepFun B P)
    (hmeas : ∀ t, Measurable (B t)) (hlaw : ∀ t, ProbabilityTheory.HasLaw (B t) (ProbabilityTheory.poissonMeasure (b t)) P) :
    ∀ T, ProbabilityTheory.HasLaw (∑ t ∈ Finset.range (T + 1), B t)
      (ProbabilityTheory.poissonMeasure (∑ t ∈ Finset.range (T + 1), b t)) P := by
  intro T
  induction T with
  | zero => simpa using hlaw 0
  | succ T ih =>
    rw [Finset.sum_range_succ B (T + 1), Finset.sum_range_succ b (T + 1)]
    exact (hind.indepFun_sum_range_succ hmeas (T + 1)).hasLaw_add_poissonMeasure ih (hlaw (T + 1))

/-- **The law of a patient coalition's capture (Proposition 10.21(a)).** Let no unit's seats end before the capture,
let `N₀ < m*` units be present at the start, and let the entries `B_t` be independent, Poisson of means `b_t` with
`Σ_t b_t < ∞`. Then the chance that the function is ever captured, that `N₀ + Σ_{t<T} B_t ≥ m*` for some `T`, is
`Pr(Poisson(Σ_t b_t) ≥ m* − N₀)`. -/
theorem patient_capture_poisson (P : Measure Ω) [IsProbabilityMeasure P] (B : ℕ → Ω → ℕ) (b : ℕ → ℝ≥0)
    (hind : ProbabilityTheory.iIndepFun B P) (hmeas : ∀ t, Measurable (B t))
    (hlaw : ∀ t, ProbabilityTheory.HasLaw (B t) (ProbabilityTheory.poissonMeasure (b t)) P) (hb : Summable b)
    (N₀ m : ℕ) (hN : N₀ < m) :
    P.real {ω | ∃ T, m ≤ N₀ + ∑ t ∈ Finset.range T, B t ω} = ∑' i, poi (∑' t, (b t : ℝ)) (m - N₀ + i) := by
  set k := m - N₀ with hk
  set A : ℕ → Set Ω := fun T => {ω | k ≤ (∑ t ∈ Finset.range (T + 1), B t) ω} with hA
  have hAmono : Monotone A := by
    intro T T' hTT' ω hω
    simp only [hA, Set.mem_ofPred_eq, Finset.sum_apply] at hω ⊢
    exact hω.trans (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega)))
  have hU : {ω | ∃ T, m ≤ N₀ + ∑ t ∈ Finset.range T, B t ω} = ⋃ T, A T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hA, Finset.sum_apply]
    constructor
    · rintro ⟨T, hT⟩
      refine ⟨T, ?_⟩
      have := Finset.sum_le_sum_of_subset (f := fun t => B t ω) (Finset.range_subset_range.mpr (Nat.le_add_right T 1))
      omega
    · rintro ⟨T, hT⟩
      exact ⟨T + 1, by omega⟩
  have hAval : ∀ T, P.real (A T) = 1 - ∑ j ∈ Finset.range k, poi (∑ t ∈ Finset.range (T + 1), (b t : ℝ)) j := by
    intro T
    have hL := partial_sum_hasLaw P B b hind hmeas hlaw T
    have e1 : P.real (A T) =
        (ProbabilityTheory.poissonMeasure (∑ t ∈ Finset.range (T + 1), b t)).real {n | k ≤ n} :=
      hL.measureReal_eq (p := fun n => k ≤ n) MeasurableSet.of_discrete
    have e2 : {n : ℕ | k ≤ n} = (↑(Finset.range k) : Set ℕ)ᶜ := by
      ext n
      simp
    rw [e1, e2, probReal_compl_eq_one_sub MeasurableSet.of_discrete, ← sum_measureReal_singleton]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ProbabilityTheory.poissonMeasure_real_singleton, poi, NNReal.coe_sum]
  have hs : Summable (fun t => (b t : ℝ)) := NNReal.summable_coe.mpr hb
  have hpartial : Tendsto (fun T => ∑ t ∈ Finset.range (T + 1), (b t : ℝ)) atTop (𝓝 (∑' t, (b t : ℝ))) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hc : Continuous (fun x : ℝ => 1 - ∑ j ∈ Finset.range k, poi x j) := by
    unfold poi
    fun_prop
  have h1 : Tendsto (fun T => P.real (A T)) atTop (𝓝 (P.real (⋃ T, A T))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iUnion_atTop (μ := P) hAmono)
  have h2 : Tendsto (fun T => P.real (A T)) atTop (𝓝 (1 - ∑ j ∈ Finset.range k, poi (∑' t, (b t : ℝ)) j)) :=
    ((hc.tendsto _).comp hpartial).congr fun T => (hAval T).symm
  rw [hU, poi_tail_eq]
  exact tendsto_nhds_unique h1 h2

end Patient

end Veil.RegimeIIB
