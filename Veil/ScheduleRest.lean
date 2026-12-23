/-
veil: release 57, what the paper's proofs of Propositions 10.28 and 5.9 still held on paper.
PROOFS, 23 December 2026.
The statements are those of statements/ScheduleRest_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.AdviceRest
import Veil.Decompose
import Veil.Formulas

/-!
# Veil.ScheduleRest: prices, rotated configurations, and the split of the allowance

Two propositions of the monograph whose released proofs (`Veil.AdviseProps`, `Veil.Decompose`) left steps to the paper.

1. *Prices, and configurations rotated over rounds (Proposition 10.28).* There are finitely many configurations, each
   with a cost and a bound. `hull` is the least average bound over lotteries of configurations within an average cost
   (`hull_least`); it is convex and does not rise (`hull_convex`), it is the largest convex function below `Φ*`
   (`hull_greatest_convex`), prices reach it (`hull_eq_max_price`, the equality of (a)), and it equals `Φ*` at its
   vertices (`hull_eq_at_vertex`). (b): a configuration is best at some price exactly when it lies on the hull
   (`supported_iff`), at a vertex or inside a straight piece (`vertex_or_piece`); the prices on a piece
   (`price_on_piece`) and at every budget, a vertex included (`prices_at_budget`); prices never rise with the budget
   (`prices_fall`). (c): no schedule fixed in advance is below the hull, its switches counted (`no_schedule_below`,
   and `no_schedule_below_long_run` for a long-run average); two stretches at two vertices attain it less one switch
   (`schedule_attains`); a fixed configuration has `T Φ*(B)` (`fixed_total`). (d): the rounds the allowance lasts are
   convex on a piece (`rounds_convex_on_piece`), and a price on time supports only what a price on the bound supports
   (`time_price_supported`).
2. *Splitting the allowance, and moving it (Proposition 5.9).* (a) `pooling_never_worse`, `split_serves_half`. (b) for
   differentiable values: `marginal_iff`, `equal_marginals_optimal`. (c) the closed forms: `linear_greedy`,
   `isoelastic_split`, `equal_lifetimes`, and for rounds of service `lifetime_whole`, `growing_split`,
   `corner_optimal`, and `falling_split`. (d) `best_split_merged`, `hull_rule`, and for whole rounds under growing
   charges `growing_vertices` and `growing_rounds_lose_one`. (e) `chosen_allotment_covered`, `moves_keep_total`,
   `allotment_measurable`, `moved_allowance_safe`, and the example at every `p` and `T`, `private_move`.

Letters: `F` the configurations, or a subsystem's options; `c` a cost, or an allowance taken; `Φ` a bound; `υ` a
price; `B` a budget; `w` a switch's cost; `θ` a share of rounds; `L₀` the allowance; `C`, `ζ` a charge and its factor
a round; `Λ` the price of the allowance; `H x` a round's harm event at the allotment `x`; `𝓕` a ledger's information.

What stays a premise, as in the paper: that a schedule's rounds are each charged their configuration's own bound, and
the certificate's cover at every allotment fixed in advance. The controls are in `Veil.ScheduleRestControls`. -/

open Finset Veil.AdviceRest

namespace Veil.ScheduleRest

/-! ## 1. Prices and the lower convex hull (Proposition 10.28(a)) -/

section Hull
variable {ι : Type*}

/-- (definition) **A lottery** over the configurations `F`: chances at least `0` that add up to `1`. -/
def IsLottery (F : Finset ι) (p : ι → ℝ) : Prop := (∀ σ ∈ F, 0 ≤ p σ) ∧ ∑ σ ∈ F, p σ = 1

/-- (definition) The average bounds of the lotteries whose average cost is within `B`. -/
def lotteryBounds (F : Finset ι) (c Φ : ι → ℝ) (B : ℝ) : Set ℝ :=
  {y | ∃ p, IsLottery F p ∧ ∑ σ ∈ F, p σ * c σ ≤ B ∧ y = ∑ σ ∈ F, p σ * Φ σ}

/-- (definition) **`Φ̌(B)`**, read as the least average bound over lotteries of configurations whose average cost is
within `B`. `hull_greatest_convex` shows that it is the lower convex hull of `Φ*`, the largest convex function below
it. -/
noncomputable def hull (F : Finset ι) (c Φ : ι → ℝ) (B : ℝ) : ℝ := sInf (lotteryBounds F c Φ B)

/-- (definition) The value of the price `υ` at the budget `B`: the least over configurations of the bound plus `υ` times
the cost, less `υ B` (Proposition 10.28(a)). -/
noncomputable def priceVal (F : Finset ι) (hF : F.Nonempty) (c Φ : ι → ℝ) (υ B : ℝ) : ℝ :=
  F.inf' hF (fun σ => Φ σ + υ * c σ) - υ * B

/-- (definition) The budgets that some configuration is within. -/
def budgets (F : Finset ι) (c : ι → ℝ) : Set ℝ := {B | ∃ σ ∈ F, c σ ≤ B}

variable {F : Finset ι} {c Φ : ι → ℝ}

/-- (helper) A larger budget is a budget. -/
theorem budgets_mono {B B' : ℝ} (h : B ∈ budgets F c) (hB : B ≤ B') : B' ∈ budgets F c := by
  obtain ⟨σ, hσ, hc⟩ := h
  exact ⟨σ, hσ, hc.trans hB⟩

/-- (helper) One configuration as a lottery. -/
theorem point_lottery {σ : ι} (hσ : σ ∈ F) :
    ∃ p, IsLottery F p ∧ ∀ f : ι → ℝ, ∑ ρ ∈ F, p ρ * f ρ = f σ := by
  classical
  refine ⟨fun ρ => if ρ = σ then 1 else 0, ⟨fun ρ _ => by positivity, by simp [hσ]⟩, fun f => by simp [hσ]⟩

/-- (helper) A mix of two lotteries is a lottery, and averages mix. -/
theorem mix_lottery {p q : ι → ℝ} (hp : IsLottery F p) (hq : IsLottery F q) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : IsLottery F (fun σ => s * p σ + t * q σ) ∧
      ∀ f : ι → ℝ, ∑ σ ∈ F, (s * p σ + t * q σ) * f σ = s * ∑ σ ∈ F, p σ * f σ + t * ∑ σ ∈ F, q σ * f σ := by
  refine ⟨⟨fun σ hσ => add_nonneg (mul_nonneg hs (hp.1 σ hσ)) (mul_nonneg ht (hq.1 σ hσ)), ?_⟩, fun f => ?_⟩
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, hq.2, mul_one, mul_one, hst]
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun σ _ => by ring

/-- (helper) A lottery's average is at least the least value. -/
theorem lottery_ge {p : ι → ℝ} (hp : IsLottery F p) {f : ι → ℝ} {m : ℝ} (hm : ∀ σ ∈ F, m ≤ f σ) :
    m ≤ ∑ σ ∈ F, p σ * f σ := by
  calc m = ∑ σ ∈ F, p σ * m := by rw [← sum_mul, hp.2, one_mul]
    _ ≤ _ := sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hm σ hσ) (hp.1 σ hσ)

/-- (helper) No price's value exceeds the average bound of a lottery within the budget. -/
theorem priceVal_le (hF : F.Nonempty) {υ B : ℝ} (hυ : 0 ≤ υ) {y : ℝ} (hy : y ∈ lotteryBounds F c Φ B) :
    priceVal F hF c Φ υ B ≤ y := by
  obtain ⟨p, hp, hc, rfl⟩ := hy
  have h1 := lottery_ge hp (f := fun σ => Φ σ + υ * c σ) (m := F.inf' hF fun σ => Φ σ + υ * c σ)
    fun σ hσ => inf'_le _ hσ
  have h2 : ∑ σ ∈ F, p σ * (Φ σ + υ * c σ) = ∑ σ ∈ F, p σ * Φ σ + υ * ∑ σ ∈ F, p σ * c σ := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun σ _ => by ring
  unfold priceVal
  nlinarith [mul_le_mul_of_nonneg_left hc hυ]

/-- **The least average bound is attained (Proposition 10.28(a)).** Within a budget that some configuration meets, some
lottery has the average bound `Φ̌(B)`, and none within the budget has a smaller one. -/
theorem hull_least {B : ℝ} (hB : B ∈ budgets F c) : IsLeast (lotteryBounds F c Φ B) (hull F c Φ B) := by
  classical
  obtain ⟨σ₀, hσ₀, hc₀⟩ := hB
  have hF : F.Nonempty := ⟨σ₀, hσ₀⟩
  set K : Set (F → ℝ) := {p | ((∀ σ, 0 ≤ p σ) ∧ ∑ σ, p σ = 1) ∧ ∑ σ : F, p σ * c σ ≤ B} with hK
  have hcomp : IsCompact K := by
    refine (isCompact_univ_pi fun _ : F => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · have h1 : IsClosed {p : F → ℝ | ∀ σ, 0 ≤ p σ} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun σ => isClosed_le continuous_const (continuous_apply σ)
      have h2 : IsClosed {p : F → ℝ | ∑ σ, p σ = 1} := isClosed_eq (by fun_prop) continuous_const
      have h3 : IsClosed {p : F → ℝ | ∑ σ : F, p σ * c σ ≤ B} := isClosed_le (by fun_prop) continuous_const
      exact (h1.inter h2).inter h3
    · rintro p ⟨⟨h1, h2⟩, _⟩ σ _
      exact ⟨h1 σ, h2 ▸ single_le_sum (fun ρ _ => h1 ρ) (mem_univ σ)⟩
  have hext : ∀ p : F → ℝ, ∀ f : ι → ℝ,
      ∑ σ ∈ F, (if h : σ ∈ F then p ⟨σ, h⟩ else 0) * f σ = ∑ σ : F, p σ * f σ := by
    intro p f
    rw [← sum_coe_sort F]
    exact sum_congr rfl fun σ _ => by simp
  have hlift : ∀ p ∈ K, ∑ σ : F, p σ * Φ σ ∈ lotteryBounds F c Φ B := by
    rintro p ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun σ => if h : σ ∈ F then p ⟨σ, h⟩ else 0, ⟨fun σ hσ => by simp [hσ, h1], ?_⟩, ?_, (hext p Φ).symm⟩
    · have := hext p fun _ => 1
      simp only [mul_one] at this
      rw [this]; exact h2
    · rw [hext]; exact h3
  have hdown : ∀ y ∈ lotteryBounds F c Φ B, ∃ p ∈ K, ∑ σ : F, p σ * Φ σ = y := by
    rintro y ⟨p, ⟨h1, h2⟩, h3, rfl⟩
    refine ⟨fun σ => p σ, ⟨⟨fun σ => h1 σ σ.2, ?_⟩, ?_⟩, sum_coe_sort F fun σ => p σ * Φ σ⟩
    · rw [sum_coe_sort F p]; exact h2
    · exact (sum_coe_sort F fun σ => p σ * c σ).trans_le h3
  have hne : (lotteryBounds F c Φ B).Nonempty := by
    obtain ⟨p, hp, hpf⟩ := point_lottery hσ₀
    exact ⟨_, p, hp, by rw [hpf]; exact hc₀, rfl⟩
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨p₀, hp₀, _⟩ := hdown y₀ hy₀
  obtain ⟨p, hpK, hmin⟩ := hcomp.exists_isMinOn ⟨p₀, hp₀⟩
    (f := fun p : F → ℝ => ∑ σ : F, p σ * Φ σ) (by fun_prop)
  have hleast : IsLeast (lotteryBounds F c Φ B) (∑ σ : F, p σ * Φ σ) := by
    refine ⟨hlift p hpK, fun y hy => ?_⟩
    obtain ⟨q, hq, rfl⟩ := hdown y hy
    exact hmin hq
  have : hull F c Φ B = ∑ σ : F, p σ * Φ σ := hleast.csInf_eq
  rw [this]; exact hleast

/-- (helper) `Φ̌` is at most the bound of each configuration within the budget. -/
theorem hull_le_bound {B : ℝ} {σ : ι} (hσ : σ ∈ F) (hc : c σ ≤ B) : hull F c Φ B ≤ Φ σ := by
  obtain ⟨p, hp, hpf⟩ := point_lottery hσ
  exact (hull_least ⟨σ, hσ, hc⟩).2 ⟨p, hp, by rw [hpf]; exact hc, (hpf Φ).symm⟩

/-- **The equality of Proposition 10.28(a): prices reach the hull.** Within a budget that some configuration meets,
`Φ̌(B)` is the greatest, over prices `υ ≥ 0`, of the least of bound plus `υ` times cost, less `υ B`, and some price
attains it. -/
theorem hull_eq_max_price {B : ℝ} (hB : B ∈ budgets F c) (hF : F.Nonempty) :
    IsGreatest {y | ∃ υ, 0 ≤ υ ∧ y = priceVal F hF c Φ υ B} (hull F c Φ B) := by
  have hleast := hull_least (Φ := Φ) hB
  refine ⟨?_, ?_⟩
  · -- the least price at which no configuration above the budget undercuts the hull
    set R := F.filter fun σ => B < c σ with hR
    set υ := (insert 0 (R.image fun σ => (hull F c Φ B - Φ σ) / (c σ - B))).max' (insert_nonempty _ _) with hυ
    have hυ0 : 0 ≤ υ := le_max' _ _ (mem_insert_self _ _)
    refine ⟨υ, hυ0, le_antisymm ?_ (priceVal_le hF hυ0 hleast.1)⟩
    have key : ∀ σ ∈ F, hull F c Φ B ≤ Φ σ + υ * (c σ - B) := by
      intro σ hσ
      by_cases hc : B < c σ
      · have h1 : (hull F c Φ B - Φ σ) / (c σ - B) ≤ υ :=
          le_max' (insert 0 (R.image fun σ => (hull F c Φ B - Φ σ) / (c σ - B))) _
            (mem_insert_of_mem (mem_image.mpr ⟨σ, mem_filter.mpr ⟨hσ, hc⟩, rfl⟩))
        rw [div_le_iff₀ (by linarith)] at h1
        linarith
      · push Not at hc
        have h0 := hull_le_bound (Φ := Φ) hσ hc
        -- the price is one of the finitely many slopes, or zero
        have hmem : υ ∈ insert 0 (R.image fun σ => (hull F c Φ B - Φ σ) / (c σ - B)) := max'_mem _ _
        rw [mem_insert, mem_image] at hmem
        rcases hmem with h | ⟨ρ, hρ, h⟩
        · rw [h]; linarith
        · obtain ⟨hρF, hρc⟩ := mem_filter.mp hρ
          -- the mix of `σ` and `ρ` that costs `B`
          have hd : 0 < c ρ - c σ := by linarith
          obtain ⟨p, hp, hpf⟩ := point_lottery hσ
          obtain ⟨q, hq, hqf⟩ := point_lottery hρF
          have hs : 0 ≤ (c ρ - B) / (c ρ - c σ) := div_nonneg (by linarith) hd.le
          have ht : 0 ≤ (B - c σ) / (c ρ - c σ) := div_nonneg (by linarith) hd.le
          obtain ⟨hm, hmf⟩ := mix_lottery hp hq hs ht (by rw [← add_div, div_eq_one_iff_eq hd.ne']; ring)
          have h2 := hleast.2 ⟨_, hm, le_of_eq (by rw [hmf, hpf, hqf]; field_simp; ring), rfl⟩
          rw [hmf, hpf, hqf, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hd] at h2
          have h3 : υ * (c ρ - B) = hull F c Φ B - Φ ρ := by
            rw [← h, div_mul_cancel₀ _ (by linarith : c ρ - B ≠ 0)]
          have h4 : 0 ≤ (c ρ - B) * (Φ σ + υ * (c σ - B) - hull F c Φ B) := by
            have : (c ρ - B) * (Φ σ + υ * (c σ - B) - hull F c Φ B) =
                (c ρ - B) * (Φ σ - hull F c Φ B) + (υ * (c ρ - B)) * (c σ - B) := by ring
            rw [this, h3]
            nlinarith
          have h5 := nonneg_of_mul_nonneg_right h4 (by linarith : (0 : ℝ) < c ρ - B)
          linarith
    unfold priceVal
    rw [le_sub_iff_add_le]
    exact le_inf' _ _ fun σ hσ => by linarith [key σ hσ]
  · rintro y ⟨υ, hυ, rfl⟩
    exact priceVal_le hF hυ hleast.1

/-- **`Φ̌` is convex, and does not rise with the budget (Proposition 10.28(a)).** -/
theorem hull_convex (F : Finset ι) (c Φ : ι → ℝ) :
    ConvexOn ℝ (budgets F c) (hull F c Φ) ∧ AntitoneOn (hull F c Φ) (budgets F c) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    rcases le_total x y with h | h
    · refine budgets_mono hx ?_
      simp only [smul_eq_mul]
      calc x = a * x + b * x := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h hb]
    · refine budgets_mono hy ?_
      simp only [smul_eq_mul]
      calc y = a * y + b * y := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h ha]
  · intro x hx y hy a b ha hb hab
    obtain ⟨p, hp, hpc, hpy⟩ := (hull_least (Φ := Φ) hx).1
    obtain ⟨q, hq, hqc, hqy⟩ := (hull_least (Φ := Φ) hy).1
    obtain ⟨hm, hmf⟩ := mix_lottery hp hq ha hb hab
    have hin : a * ∑ σ ∈ F, p σ * c σ + b * ∑ σ ∈ F, q σ * c σ ≤ a * x + b * y :=
      add_le_add (mul_le_mul_of_nonneg_left hpc ha) (mul_le_mul_of_nonneg_left hqc hb)
    have hmem : a * hull F c Φ x + b * hull F c Φ y ∈ lotteryBounds F c Φ (a * x + b * y) :=
      ⟨_, hm, by rw [hmf]; exact hin, by rw [hmf, hpy, hqy]⟩
    simp only [smul_eq_mul]
    exact csInf_le ⟨hull F c Φ (a * x + b * y), by
      have hF : F.Nonempty := by obtain ⟨σ, hσ, _⟩ := hx; exact ⟨σ, hσ⟩
      obtain ⟨σ, hσ, hσx⟩ := hx
      obtain ⟨ρ, hρ, hρy⟩ := hy
      refine (hull_least ?_).2
      rcases le_total x y with h | h
      · exact ⟨σ, hσ, hσx.trans (by
          calc x = a * x + b * x := by rw [← add_mul, hab, one_mul]
            _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h hb])⟩
      · exact ⟨ρ, hρ, hρy.trans (by
          calc y = a * y + b * y := by rw [← add_mul, hab, one_mul]
            _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h ha])⟩⟩ hmem
  · intro x hx y hy hxy
    obtain ⟨p, hp, hpc, hpy⟩ := (hull_least (Φ := Φ) hx).1
    exact (hull_least (Φ := Φ) hy).2 ⟨p, hp, hpc.trans hxy, hpy⟩

/-- (helper) A function below `Φ*` is one below the bound of each configuration within the budget. -/
theorem le_leastBound_iff {B y : ℝ} : (y : WithTop ℝ) ≤ leastBound F c Φ B ↔ ∀ σ ∈ F, c σ ≤ B → y ≤ Φ σ := by
  unfold leastBound
  rw [Finset.le_inf_iff]
  simp only [mem_filter, and_imp, WithTop.coe_le_coe]

/-- **`Φ̌` is the largest convex function below `Φ*` (Proposition 10.28).** `Φ̌ ≤ Φ*` at every budget that some
configuration meets, and every convex function `g` there with `g ≤ Φ*` is at most `Φ̌`. -/
theorem hull_greatest_convex (F : Finset ι) (c Φ : ι → ℝ) :
    (∀ B ∈ budgets F c, (hull F c Φ B : WithTop ℝ) ≤ leastBound F c Φ B) ∧
      ∀ g : ℝ → ℝ, ConvexOn ℝ (budgets F c) g → (∀ B ∈ budgets F c, (g B : WithTop ℝ) ≤ leastBound F c Φ B) →
        ∀ B ∈ budgets F c, g B ≤ hull F c Φ B := by
  refine ⟨fun B _ => le_leastBound_iff.mpr fun σ hσ hc => hull_le_bound hσ hc, fun g hg hle B hB => ?_⟩
  obtain ⟨p, hp, hpc, hpy⟩ := (hull_least (Φ := Φ) hB).1
  set b := ∑ σ ∈ F, p σ * c σ with hb
  have hF : F.Nonempty := by obtain ⟨σ, hσ, _⟩ := hB; exact ⟨σ, hσ⟩
  have hdom : ∀ σ ∈ F, c σ ∈ budgets F c := fun σ hσ => ⟨σ, hσ, le_rfl⟩
  -- Jensen
  have h1 : g b ≤ ∑ σ ∈ F, p σ * g (c σ) := by
    have := hg.map_sum_le (t := F) (w := p) (p := c) hp.1 hp.2 hdom
    simpa only [smul_eq_mul] using this
  have h2 : ∑ σ ∈ F, p σ * g (c σ) ≤ ∑ σ ∈ F, p σ * Φ σ := sum_le_sum fun σ hσ =>
    mul_le_mul_of_nonneg_left (le_leastBound_iff.mp (hle _ (hdom σ hσ)) σ hσ le_rfl) (hp.1 σ hσ)
  have hbdom : b ∈ budgets F c := by
    have := hg.1.sum_mem (t := F) (w := p) (z := c) hp.1 hp.2 hdom
    simpa only [smul_eq_mul] using this
  rw [hpy]
  refine le_trans ?_ (h1.trans h2)
  -- a convex function bounded above does not rise
  by_contra hlt
  push Not at hlt
  have hbB : b < B := lt_of_le_of_ne hpc fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  obtain ⟨σ₀, hσ₀, hc₀⟩ := hB
  set r := (g B - g b) / (B - b) with hr
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  set z := B + (|Φ σ₀ - g B| + 1) / r with hz
  have hzB : B < z := by have : 0 < (|Φ σ₀ - g B| + 1) / r := by positivity
                         linarith
  have h3 := hg.slope_mono_adjacent hbdom (budgets_mono ⟨σ₀, hσ₀, hc₀⟩ hzB.le) hbB hzB
  have h4 := le_leastBound_iff.mp (hle z (budgets_mono ⟨σ₀, hσ₀, hc₀⟩ hzB.le)) σ₀ hσ₀ (hc₀.trans hzB.le)
  rw [← hr, le_div_iff₀ (by linarith)] at h3
  have h5 : r * (z - B) = |Φ σ₀ - g B| + 1 := by rw [hz]; field_simp; ring
  rw [h5] at h3
  linarith [le_abs_self (Φ σ₀ - g B)]

end Hull

/-! ## 2. What a price supports (Proposition 10.28(b)) -/

section Prices
variable {ι : Type*} {F : Finset ι} {c Φ : ι → ℝ}

/-- (definition) The configuration `σ` is least for the bound plus `υ` times the cost. -/
def Supported (F : Finset ι) (c Φ : ι → ℝ) (υ : ℝ) (σ : ι) : Prop :=
  σ ∈ F ∧ ∀ ρ ∈ F, Φ σ + υ * c σ ≤ Φ ρ + υ * c ρ

/-- (definition) **`υ` is a price of the resource at the budget `B`**: a line of slope `−υ`, `υ ≥ 0`, through the
point of the hull at `B` leaves the hull on or above it. -/
def PriceAt (F : Finset ι) (c Φ : ι → ℝ) (υ B : ℝ) : Prop :=
  0 ≤ υ ∧ ∀ x ∈ budgets F c, hull F c Φ B - υ * (x - B) ≤ hull F c Φ x

/-- (definition) **A vertex of the hull**: its point at `B` is an extreme point of the set on or above the hull. -/
def Vertex (F : Finset ι) (c Φ : ι → ℝ) (B : ℝ) : Prop :=
  (B, hull F c Φ B) ∈ Set.extremePoints ℝ {q : ℝ × ℝ | q.1 ∈ budgets F c ∧ hull F c Φ q.1 ≤ q.2}

/-- (helper) A price at `B` is one whose value attains the hull there; and then `Φ̌(B) + υ B` is the least over
configurations of the bound plus `υ` times the cost. -/
theorem priceAt_iff (hF : F.Nonempty) {υ B : ℝ} (hυ : 0 ≤ υ) (hB : B ∈ budgets F c) :
    PriceAt F c Φ υ B ↔ priceVal F hF c Φ υ B = hull F c Φ B := by
  constructor
  · intro h
    refine le_antisymm (priceVal_le hF hυ (hull_least hB).1) ?_
    unfold priceVal
    rw [le_sub_iff_add_le]
    refine le_inf' _ _ fun σ hσ => ?_
    have h1 := h.2 (c σ) ⟨σ, hσ, le_rfl⟩
    have h2 := hull_le_bound (c := c) (Φ := Φ) hσ le_rfl
    linarith
  · refine fun h => ⟨hυ, fun x hx => ?_⟩
    have h1 := priceVal_le (Φ := Φ) hF hυ (hull_least hx).1
    rw [← h]
    unfold priceVal at h1 ⊢
    linarith

/-- (helper) Every budget that some configuration meets has a price. -/
theorem exists_price {B : ℝ} (hB : B ∈ budgets F c) : ∃ υ, PriceAt F c Φ υ B := by
  have hF : F.Nonempty := by obtain ⟨σ, hσ, _⟩ := hB; exact ⟨σ, hσ⟩
  obtain ⟨υ, hυ, h⟩ := (hull_eq_max_price (Φ := Φ) hB hF).1
  exact ⟨υ, (priceAt_iff hF hυ hB).mpr h.symm⟩

/-- **What a price supports (Proposition 10.28(b)).** A configuration minimizes the bound plus `υ` times the cost, for
some price `υ ≥ 0`, exactly when its point lies on the hull, `Φ(σ) = Φ̌(cost σ)`; and the prices that support it are the
prices of the resource at its cost. -/
theorem supported_iff {σ : ι} (hσ : σ ∈ F) :
    ((∃ υ, 0 ≤ υ ∧ Supported F c Φ υ σ) ↔ Φ σ = hull F c Φ (c σ)) ∧
      ∀ υ, 0 ≤ υ → (Supported F c Φ υ σ ↔ Φ σ = hull F c Φ (c σ) ∧ PriceAt F c Φ υ (c σ)) := by
  have hF : F.Nonempty := ⟨σ, hσ⟩
  have hB : c σ ∈ budgets F c := ⟨σ, hσ, le_rfl⟩
  have key : ∀ υ, 0 ≤ υ → (Supported F c Φ υ σ ↔ Φ σ = hull F c Φ (c σ) ∧ PriceAt F c Φ υ (c σ)) := by
    intro υ hυ
    have h2 := hull_le_bound (c := c) (Φ := Φ) hσ le_rfl
    constructor
    · intro h
      have h1 : F.inf' hF (fun ρ => Φ ρ + υ * c ρ) = Φ σ + υ * c σ :=
        le_antisymm (inf'_le _ hσ) (le_inf' _ _ h.2)
      have h3 := priceVal_le (Φ := Φ) hF hυ (hull_least hB).1
      have h4 : priceVal F hF c Φ υ (c σ) = Φ σ := by unfold priceVal; rw [h1]; ring
      have h5 : Φ σ = hull F c Φ (c σ) := le_antisymm (h4 ▸ h3) h2
      exact ⟨h5, (priceAt_iff hF hυ hB).mpr (h4.trans h5)⟩
    · rintro ⟨h, hp⟩
      refine ⟨hσ, fun ρ hρ => ?_⟩
      have h1 := hp.2 (c ρ) ⟨ρ, hρ, le_rfl⟩
      have h3 := hull_le_bound (c := c) (Φ := Φ) hρ le_rfl
      rw [← h] at h1
      linarith
  refine ⟨⟨fun ⟨υ, hυ, h⟩ => ((key υ hυ).mp h).1, fun h => ?_⟩, key⟩
  obtain ⟨υ, hυ⟩ := exists_price (Φ := Φ) hB
  exact ⟨υ, hυ.1, (key υ hυ.1).mpr ⟨h, hυ⟩⟩

/-- **Prices never rise as the budget grows (Proposition 10.28(b)).** -/
theorem prices_fall {υ υ' B B' : ℝ} (hB : B ∈ budgets F c) (hB' : B' ∈ budgets F c) (h : PriceAt F c Φ υ B)
    (h' : PriceAt F c Φ υ' B') (hlt : B < B') : υ' ≤ υ := by
  have h1 := h.2 B' hB'
  have h2 := h'.2 B hB
  by_contra hc
  push Not at hc
  nlinarith

/-- (helper) A price is at least minus the slope from `B` to any later budget, and at most minus the slope from any
earlier one. -/
theorem price_between {υ B : ℝ} (h : PriceAt F c Φ υ B) :
    (∀ y ∈ budgets F c, B < y → (hull F c Φ B - hull F c Φ y) / (y - B) ≤ υ) ∧
      ∀ x ∈ budgets F c, x < B → υ ≤ (hull F c Φ x - hull F c Φ B) / (B - x) := by
  refine ⟨fun y hy hlt => ?_, fun x hx hlt => ?_⟩
  · rw [div_le_iff₀ (by linarith)]; linarith [h.2 y hy]
  · rw [le_div_iff₀ (by linarith)]; linarith [h.2 x hx]

/-- (helper) A line below the hull on a stretch around `B` that it touches at `B` is below it everywhere: convexity. -/
theorem line_right {υ B y : ℝ} (hB : B ∈ budgets F c) (hy : B < y) (hv : hull F c Φ B - υ * (y - B) ≤ hull F c Φ y)
    {t : ℝ} (ht : y ≤ t) : hull F c Φ B - υ * (t - B) ≤ hull F c Φ t := by
  rcases ht.eq_or_lt with rfl | ht
  · exact hv
  have h := (hull_convex F c Φ).1.slope_mono_adjacent hB (budgets_mono hB (hy.le.trans ht.le)) hy ht
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
  have h1 : 0 < y - B := by linarith
  have h2 : 0 < t - y := by linarith
  nlinarith

/-- (helper) The same to the left. -/
theorem line_left {υ B x : ℝ} (hB : B ∈ budgets F c) (hx : x < B) (hv : hull F c Φ B - υ * (x - B) ≤ hull F c Φ x)
    {t : ℝ} (htd : t ∈ budgets F c) (ht : t ≤ x) : hull F c Φ B - υ * (t - B) ≤ hull F c Φ t := by
  rcases ht.eq_or_lt with rfl | ht
  · exact hv
  have h := (hull_convex F c Φ).1.slope_mono_adjacent htd hB ht hx
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
  have h1 : 0 < B - x := by linarith
  have h2 : 0 < x - t := by linarith
  nlinarith

/-- **On a straight piece `υ` is the price (Proposition 10.28(b)).** If the hull is a straight line of slope `−υ₀`
from `x` to `y`, the one price of the resource at each budget strictly between is `υ₀`, and it is what the next unit
of the budget, while on the piece, removes from the bound along the hull. -/
theorem price_on_piece {x y υ₀ : ℝ} (hx : x ∈ budgets F c)
    (hline : ∀ t ∈ Set.Icc x y, hull F c Φ t = hull F c Φ x - υ₀ * (t - x)) {B : ℝ} (hB : B ∈ Set.Ioo x y) :
    (∀ υ, PriceAt F c Φ υ B ↔ υ = υ₀) ∧ (B + 1 ≤ y → hull F c Φ B - hull F c Φ (B + 1) = υ₀) := by
  obtain ⟨h1, h2⟩ := hB
  have hBd : B ∈ budgets F c := budgets_mono hx h1.le
  have hyd : y ∈ budgets F c := budgets_mono hBd h2.le
  have eB := hline B ⟨h1.le, h2.le⟩
  have ex := hline x ⟨le_rfl, (h1.trans h2).le⟩
  have ey := hline y ⟨(h1.trans h2).le, le_rfl⟩
  have huniq : ∀ υ, PriceAt F c Φ υ B → υ = υ₀ := by
    intro υ h
    obtain ⟨h3, h4⟩ := price_between h
    have h5 := h3 y hyd h2
    have h6 := h4 x hx h1
    rw [div_le_iff₀ (by linarith)] at h5
    rw [le_div_iff₀ (by linarith)] at h6
    refine le_antisymm ?_ ?_
    · by_contra hc; push Not at hc; nlinarith
    · by_contra hc; push Not at hc; nlinarith
  refine ⟨fun υ => ⟨huniq υ, ?_⟩, fun h => ?_⟩
  · rintro rfl
    obtain ⟨υ', hυ'⟩ := exists_price (Φ := Φ) hBd
    rwa [huniq υ' hυ'] at hυ'
  · rw [eB, hline (B + 1) ⟨by linarith, h⟩]; ring

/-- **The prices at a vertex (Proposition 10.28(b)).** Let the hull be straight just to the right of `B`, of slope
`−υr` as far as some `y > B`. If it is also straight just to the left, of slope `−υl` from some `x < B`, then the
prices at `B` are those from minus the slope on the right to minus the slope on the left, `υr ≤ υ ≤ υl`. At the least
budget that some configuration meets, the first vertex, they are all `υ ≥ υr`, with no upper end. -/
theorem prices_at_vertex {B y υr : ℝ} (hB : B ∈ budgets F c) (hy : B < y)
    (hr : ∀ t ∈ Set.Icc B y, hull F c Φ t = hull F c Φ B - υr * (t - B)) :
    (∀ x υl, x ∈ budgets F c → x < B → (∀ t ∈ Set.Icc x B, hull F c Φ t = hull F c Φ B - υl * (t - B)) →
        ∀ υ, PriceAt F c Φ υ B ↔ υr ≤ υ ∧ υ ≤ υl) ∧
      ((∀ x ∈ budgets F c, B ≤ x) → ∀ υ, PriceAt F c Φ υ B ↔ υr ≤ υ) := by
  have hyd : y ∈ budgets F c := budgets_mono hB hy.le
  have ey := hr y ⟨hy.le, le_rfl⟩
  have hr0 : 0 ≤ υr := by
    have := (hull_convex F c Φ).2 hB hyd hy.le
    rw [ey] at this
    by_contra hc; push Not at hc; nlinarith
  have hright : ∀ υ, υr ≤ υ → ∀ t, B ≤ t → hull F c Φ B - υ * (t - B) ≤ hull F c Φ t := by
    intro υ hυ t ht
    have h1 : hull F c Φ B - υr * (t - B) ≤ hull F c Φ t := by
      rcases le_total t y with h | h
      · exact (hr t ⟨ht, h⟩).ge
      · exact line_right hB hy ey.ge h
    nlinarith
  have hlow : ∀ υ, PriceAt F c Φ υ B → υr ≤ υ := by
    intro υ h
    have := (price_between h).1 y hyd hy
    rw [ey, div_le_iff₀ (by linarith)] at this
    by_contra hc; push Not at hc; nlinarith
  refine ⟨fun x υl hx hxB hl υ => ⟨fun h => ⟨hlow υ h, ?_⟩, fun ⟨h1, h2⟩ => ⟨hr0.trans h1, fun t ht => ?_⟩⟩,
    fun hfirst υ => ⟨hlow υ, fun h => ⟨hr0.trans h, fun t ht => hright υ h t (hfirst t ht)⟩⟩⟩
  · have := (price_between h).2 x hx hxB
    rw [hl x ⟨le_rfl, hxB.le⟩, le_div_iff₀ (by linarith)] at this
    by_contra hc; push Not at hc; nlinarith
  · rcases le_total B t with h | h
    · exact hright υ h1 t h
    · have h3 : hull F c Φ B - υl * (t - B) ≤ hull F c Φ t := by
        rcases le_total x t with h' | h'
        · exact (hl t ⟨h', h⟩).ge
        · exact line_left hB hxB (hl x ⟨le_rfl, hxB.le⟩).ge ht h'
      nlinarith

/-- (helper) A lottery that attains the hull at `B` uses only configurations that the price at `B` supports, and
spends the budget when the price is positive. -/
theorem lottery_active (hF : F.Nonempty) {υ B : ℝ} (hB : B ∈ budgets F c) (h : PriceAt F c Φ υ B) {p : ι → ℝ}
    (hp : IsLottery F p) (hpc : ∑ σ ∈ F, p σ * c σ ≤ B) (hpy : hull F c Φ B = ∑ σ ∈ F, p σ * Φ σ) :
    (∀ σ ∈ F, 0 < p σ → Supported F c Φ υ σ) ∧ (0 < υ → ∑ σ ∈ F, p σ * c σ = B) := by
  set m := F.inf' hF fun σ => Φ σ + υ * c σ with hm
  have hval : m - υ * B = hull F c Φ B := (priceAt_iff hF h.1 hB).mp h
  have hsum : ∑ σ ∈ F, p σ * (Φ σ + υ * c σ) = ∑ σ ∈ F, p σ * Φ σ + υ * ∑ σ ∈ F, p σ * c σ := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun σ _ => by ring
  have hle : ∀ σ ∈ F, m ≤ Φ σ + υ * c σ := fun σ hσ => inf'_le _ hσ
  have hge := lottery_ge hp hle
  have hslack : υ * ∑ σ ∈ F, p σ * c σ ≤ υ * B := mul_le_mul_of_nonneg_left hpc h.1
  have heq : ∑ σ ∈ F, p σ * (Φ σ + υ * c σ) = m := by linarith
  have hzero : ∑ σ ∈ F, p σ * (Φ σ + υ * c σ - m) = 0 := by
    have : ∑ σ ∈ F, p σ * (Φ σ + υ * c σ - m) = ∑ σ ∈ F, p σ * (Φ σ + υ * c σ) - (∑ σ ∈ F, p σ) * m := by
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun σ _ => by ring
    rw [this, heq, hp.2]; ring
  have hall := (sum_eq_zero_iff_of_nonneg fun σ hσ =>
    mul_nonneg (hp.1 σ hσ) (sub_nonneg.mpr (hle σ hσ))).mp hzero
  refine ⟨fun σ hσ hpos => ⟨hσ, fun ρ hρ => ?_⟩, fun hυ => ?_⟩
  · have h1 := (mul_eq_zero.mp (hall σ hσ)).resolve_left hpos.ne'
    linarith [hle ρ hρ]
  · have : υ * ∑ σ ∈ F, p σ * c σ = υ * B := by linarith
    exact mul_left_cancel₀ hυ.ne' this

/-- (helper) Two numbers on one side of their mix are both equal to it. -/
theorem split_eq {s t x₁ x₂ a : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) (h1 : a ≤ x₁) (h2 : a ≤ x₂)
    (e : s * x₁ + t * x₂ = a) : x₁ = a ∧ x₂ = a := by
  have q1 : 0 ≤ s * (x₁ - a) := mul_nonneg hs.le (by linarith)
  have q2 : 0 ≤ t * (x₂ - a) := mul_nonneg ht.le (by linarith)
  have q3 : s * (x₁ - a) + t * (x₂ - a) = 0 := by
    have : s * (x₁ - a) + t * (x₂ - a) = s * x₁ + t * x₂ - (s + t) * a := by ring
    rw [this, e, hst]; ring
  have r1 := (mul_eq_zero.mp (le_antisymm (by linarith) q1)).resolve_left hs.ne'
  have r2 := (mul_eq_zero.mp (le_antisymm (by linarith) q2)).resolve_left ht.ne'
  constructor <;> linarith

/-- (helper) A supported configuration's cost is a vertex when no supported configuration costs less. -/
theorem vertex_of_least {υ : ℝ} {a : ι} (hυ : 0 ≤ υ) (ha : Supported F c Φ υ a)
    (hmin : ∀ σ, Supported F c Φ υ σ → c a ≤ c σ) : Vertex F c Φ (c a) := by
  have hF : F.Nonempty := ⟨a, ha.1⟩
  have hB : c a ∈ budgets F c := ⟨a, ha.1, le_rfl⟩
  obtain ⟨_, hprice⟩ := ((supported_iff ha.1).2 υ hυ).mp ha
  refine mem_extremePoints.mpr ⟨⟨hB, le_rfl⟩, ?_⟩
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ ⟨s, t, hs, ht, hst, heq⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at heq hx₁ hy₁ hx₂ hy₂
  obtain ⟨e1, e2⟩ := heq
  have l1 := hprice.2 x₁ hx₁
  have l2 := hprice.2 x₂ hx₂
  have g1 : 0 ≤ s * (y₁ - (hull F c Φ (c a) - υ * (x₁ - c a))) := mul_nonneg hs.le (by linarith)
  have g2 : 0 ≤ t * (y₂ - (hull F c Φ (c a) - υ * (x₂ - c a))) := mul_nonneg ht.le (by linarith)
  have g3 : s * (y₁ - (hull F c Φ (c a) - υ * (x₁ - c a))) + t * (y₂ - (hull F c Φ (c a) - υ * (x₂ - c a))) = 0 := by
    have : s * (y₁ - (hull F c Φ (c a) - υ * (x₁ - c a))) + t * (y₂ - (hull F c Φ (c a) - υ * (x₂ - c a))) =
        (s * y₁ + t * y₂) - (s + t) * hull F c Φ (c a) + υ * ((s * x₁ + t * x₂) - (s + t) * c a) := by ring
    rw [this, e1, e2, hst]; ring
  have k1 : y₁ = hull F c Φ (c a) - υ * (x₁ - c a) := by
    have := (mul_eq_zero.mp (le_antisymm (by linarith) g1)).resolve_left hs.ne'
    linarith
  have k2 : y₂ = hull F c Φ (c a) - υ * (x₂ - c a) := by
    have := (mul_eq_zero.mp (le_antisymm (by linarith) g2)).resolve_left ht.ne'
    linarith
  -- neither point lies to the left
  have hnot : ∀ x ∈ budgets F c, hull F c Φ x = hull F c Φ (c a) - υ * (x - c a) → c a ≤ x := by
    intro x hx hxe
    have hpx : PriceAt F c Φ υ x := ⟨hυ, fun w hw => by linarith [hprice.2 w hw]⟩
    obtain ⟨p, hp, hpc, hpy⟩ := (hull_least (Φ := Φ) hx).1
    have hact := (lottery_active hF hx hpx hp hpc hpy).1
    refine le_trans ?_ hpc
    calc c a = ∑ σ ∈ F, p σ * c a := by rw [← sum_mul, hp.2, one_mul]
      _ ≤ _ := sum_le_sum fun σ hσ => by
        rcases (hp.1 σ hσ).eq_or_lt with h | h
        · rw [← h]; simp
        · exact mul_le_mul_of_nonneg_left (hmin σ (hact σ hσ h)) h.le
  have m1 := hnot x₁ hx₁ (le_antisymm (k1 ▸ hy₁) l1)
  have m2 := hnot x₂ hx₂ (le_antisymm (k2 ▸ hy₂) l2)
  obtain ⟨n1, n2⟩ := split_eq hs ht hst m1 m2 e1
  subst n1
  rw [n2] at k2 ⊢
  simp only [sub_self, mul_zero, sub_zero] at k1 k2
  simp [k1, k2]

/-- (helper) The same for the greatest cost, at a positive price. -/
theorem vertex_of_greatest {υ : ℝ} {b : ι} (hυ : 0 < υ) (hb : Supported F c Φ υ b)
    (hmax : ∀ σ, Supported F c Φ υ σ → c σ ≤ c b) : Vertex F c Φ (c b) := by
  have hF : F.Nonempty := ⟨b, hb.1⟩
  have hB : c b ∈ budgets F c := ⟨b, hb.1, le_rfl⟩
  obtain ⟨_, hprice⟩ := ((supported_iff hb.1).2 υ hυ.le).mp hb
  refine mem_extremePoints.mpr ⟨⟨hB, le_rfl⟩, ?_⟩
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ ⟨s, t, hs, ht, hst, heq⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at heq hx₁ hy₁ hx₂ hy₂
  obtain ⟨e1, e2⟩ := heq
  have l1 := hprice.2 x₁ hx₁
  have l2 := hprice.2 x₂ hx₂
  have g1 : 0 ≤ s * (y₁ - (hull F c Φ (c b) - υ * (x₁ - c b))) := mul_nonneg hs.le (by linarith)
  have g2 : 0 ≤ t * (y₂ - (hull F c Φ (c b) - υ * (x₂ - c b))) := mul_nonneg ht.le (by linarith)
  have g3 : s * (y₁ - (hull F c Φ (c b) - υ * (x₁ - c b))) + t * (y₂ - (hull F c Φ (c b) - υ * (x₂ - c b))) = 0 := by
    have : s * (y₁ - (hull F c Φ (c b) - υ * (x₁ - c b))) + t * (y₂ - (hull F c Φ (c b) - υ * (x₂ - c b))) =
        (s * y₁ + t * y₂) - (s + t) * hull F c Φ (c b) + υ * ((s * x₁ + t * x₂) - (s + t) * c b) := by ring
    rw [this, e1, e2, hst]; ring
  have k1 : y₁ = hull F c Φ (c b) - υ * (x₁ - c b) := by
    have := (mul_eq_zero.mp (le_antisymm (by linarith) g1)).resolve_left hs.ne'
    linarith
  have k2 : y₂ = hull F c Φ (c b) - υ * (x₂ - c b) := by
    have := (mul_eq_zero.mp (le_antisymm (by linarith) g2)).resolve_left ht.ne'
    linarith
  have hnot : ∀ x ∈ budgets F c, hull F c Φ x = hull F c Φ (c b) - υ * (x - c b) → x ≤ c b := by
    intro x hx hxe
    have hpx : PriceAt F c Φ υ x := ⟨hυ.le, fun w hw => by linarith [hprice.2 w hw]⟩
    obtain ⟨p, hp, hpc, hpy⟩ := (hull_least (Φ := Φ) hx).1
    obtain ⟨hact, hspend⟩ := lottery_active hF hx hpx hp hpc hpy
    rw [← hspend hυ]
    calc ∑ σ ∈ F, p σ * c σ ≤ ∑ σ ∈ F, p σ * c b := sum_le_sum fun σ hσ => by
          rcases (hp.1 σ hσ).eq_or_lt with h | h
          · rw [← h]; simp
          · exact mul_le_mul_of_nonneg_left (hmax σ (hact σ hσ h)) h.le
      _ = c b := by rw [← sum_mul, hp.2, one_mul]
  have m1 := hnot x₁ hx₁ (le_antisymm (k1 ▸ hy₁) l1)
  have m2 := hnot x₂ hx₂ (le_antisymm (k2 ▸ hy₂) l2)
  obtain ⟨n1', n2'⟩ := split_eq hs ht hst (neg_le_neg m1) (neg_le_neg m2) (by linarith)
  have n1 : x₁ = c b := neg_injective n1'
  have n2 : x₂ = c b := neg_injective n2'
  subst n1
  rw [n2] at k2 ⊢
  simp only [sub_self, mul_zero, sub_zero] at k1 k2
  simp [k1, k2]

/-- **The configurations at the vertices on either side of a budget (Proposition 10.28(b), (c)).** At each budget `B`
that some configuration meets there is a price `υ ≥ 0`, and either a configuration `a` at a vertex of the hull, within
`B`, whose bound is `Φ̌(B)`; or two configurations `a` and `b` at vertices, at costs on either side of `B`, that the
price supports, and a share `θ` of the first that spends exactly `B` and averages the bound `Φ̌(B)`. -/
theorem vertices_either_side {B : ℝ} (hB : B ∈ budgets F c) :
    ∃ υ, PriceAt F c Φ υ B ∧
      ((∃ a, Supported F c Φ υ a ∧ Vertex F c Φ (c a) ∧ c a ≤ B ∧ (c a = B ∨ υ = 0) ∧ hull F c Φ B = Φ a) ∨
        ∃ a b θ, 0 < υ ∧ Supported F c Φ υ a ∧ Supported F c Φ υ b ∧ Vertex F c Φ (c a) ∧ Vertex F c Φ (c b) ∧
          c a < B ∧ B < c b ∧ 0 < θ ∧ θ < 1 ∧ θ * c a + (1 - θ) * c b = B ∧
          θ * Φ a + (1 - θ) * Φ b = hull F c Φ B) := by
  classical
  have hF : F.Nonempty := by obtain ⟨σ, hσ, _⟩ := hB; exact ⟨σ, hσ⟩
  obtain ⟨υ, hυ⟩ := exists_price (Φ := Φ) hB
  refine ⟨υ, hυ, ?_⟩
  obtain ⟨p, hp, hpc, hpy⟩ := (hull_least (Φ := Φ) hB).1
  obtain ⟨hact, hspend⟩ := lottery_active hF hB hυ hp hpc hpy
  -- the supported configurations
  set A := F.filter fun σ => Supported F c Φ υ σ with hA
  have hAne : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : ∑ σ ∈ F, p σ = 0 := sum_eq_zero fun σ hσ => by
      by_contra hne
      have := hact σ hσ ((hp.1 σ hσ).lt_of_ne' hne)
      have h1 : σ ∈ A := mem_filter.mpr ⟨hσ, this⟩
      rw [h] at h1; exact notMem_empty _ h1
    rw [hp.2] at this; exact one_ne_zero this
  obtain ⟨a, haA, hamin⟩ := A.exists_min_image c hAne
  obtain ⟨b, hbA, hbmax⟩ := A.exists_max_image c hAne
  have ha := (mem_filter.mp haA).2
  have hb := (mem_filter.mp hbA).2
  have hmin : ∀ σ, Supported F c Φ υ σ → c a ≤ c σ := fun σ h => hamin σ (mem_filter.mpr ⟨h.1, h⟩)
  have hmax : ∀ σ, Supported F c Φ υ σ → c σ ≤ c b := fun σ h => hbmax σ (mem_filter.mpr ⟨h.1, h⟩)
  have hva := vertex_of_least hυ.1 ha hmin
  have haB : c a ≤ B := by
    refine le_trans ?_ hpc
    calc c a = ∑ σ ∈ F, p σ * c a := by rw [← sum_mul, hp.2, one_mul]
      _ ≤ _ := sum_le_sum fun σ hσ => by
        rcases (hp.1 σ hσ).eq_or_lt with h | h
        · rw [← h]; simp
        · exact mul_le_mul_of_nonneg_left (hmin σ (hact σ hσ h)) h.le
  have hline : ∀ σ, Supported F c Φ υ σ → hull F c Φ B = Φ σ + υ * c σ - υ * B := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := ((supported_iff hσ.1).2 υ hυ.1).mp hσ
    have h3 := h2.2 B hB
    have h4 := hυ.2 (c σ) ⟨σ, hσ.1, le_rfl⟩
    rw [h1]; linarith
  rcases hυ.1.eq_or_lt with h0 | hpos
  · refine Or.inl ⟨a, ha, hva, haB, Or.inr h0.symm, ?_⟩
    rw [hline a ha, ← h0]; ring
  have hvb := vertex_of_greatest hpos hb hmax
  have hbB : B ≤ c b := by
    rw [← hspend hpos]
    calc ∑ σ ∈ F, p σ * c σ ≤ ∑ σ ∈ F, p σ * c b := sum_le_sum fun σ hσ => by
          rcases (hp.1 σ hσ).eq_or_lt with h | h
          · rw [← h]; simp
          · exact mul_le_mul_of_nonneg_left (hmax σ (hact σ hσ h)) h.le
      _ = c b := by rw [← sum_mul, hp.2, one_mul]
  rcases haB.eq_or_lt with h1 | h1
  · exact Or.inl ⟨a, ha, hva, haB, Or.inl h1, by rw [hline a ha, ← h1]; ring⟩
  rcases hbB.eq_or_lt with h2 | h2
  · exact Or.inl ⟨b, hb, hvb, h2.ge, Or.inl h2.symm, by rw [hline b hb, h2]; ring⟩
  have hd : 0 < c b - c a := by linarith
  have h3 : (c b - B) / (c b - c a) * c a + (1 - (c b - B) / (c b - c a)) * c b = B := by field_simp; ring
  refine Or.inr ⟨a, b, (c b - B) / (c b - c a), hpos, ha, hb, hva, hvb, h1, h2, div_pos (by linarith) hd,
    (div_lt_one hd).mpr (by linarith), h3, ?_⟩
  have ea := hline a ha
  have eb := hline b hb
  set θ := (c b - B) / (c b - c a)
  have e1 : Φ a = hull F c Φ B + υ * B - υ * c a := by linarith
  have e2 : Φ b = hull F c Φ B + υ * B - υ * c b := by linarith
  rw [e1, e2]
  linear_combination -υ * h3

/-- **At a vertex the hull and `Φ*` agree (Proposition 10.28(a)):** some configuration costs that budget and has that
bound. -/
theorem hull_eq_at_vertex {B : ℝ} (hv : Vertex F c Φ B) :
    (hull F c Φ B : WithTop ℝ) = leastBound F c Φ B ∧ ∃ σ ∈ F, c σ ≤ B ∧ Φ σ = hull F c Φ B := by
  have hB : B ∈ budgets F c := hv.1.1
  suffices h : ∃ σ ∈ F, c σ ≤ B ∧ Φ σ = hull F c Φ B by
    refine ⟨le_antisymm ((hull_greatest_convex F c Φ).1 B hB) ?_, h⟩
    obtain ⟨σ, hσ, hc, h1⟩ := h
    exact h1 ▸ inf_le (mem_filter.mpr ⟨hσ, hc⟩)
  obtain ⟨υ, _, h | h⟩ := vertices_either_side (Φ := Φ) hB
  · obtain ⟨a, ha, _, h1, _, h2⟩ := h
    exact ⟨a, ha.1, h1, h2.symm⟩
  · obtain ⟨a, b, θ, _, ha, hb, _, _, h1, _, h3, h4, h5, h6⟩ := h
    have hda : c a ∈ budgets F c := ⟨a, ha.1, le_rfl⟩
    have hdb : c b ∈ budgets F c := ⟨b, hb.1, le_rfl⟩
    have := (mem_extremePoints.mp hv).2 (c a, Φ a) ⟨hda, hull_le_bound ha.1 le_rfl⟩ (c b, Φ b)
      ⟨hdb, hull_le_bound hb.1 le_rfl⟩ ⟨θ, 1 - θ, h3, by linarith, by ring, by simp [h5, h6]⟩
    have h7 : c a = B := congrArg Prod.fst this.1
    linarith

/-- **Every point of the hull is a vertex or lies inside a straight piece (Proposition 10.28(b)).** -/
theorem vertex_or_piece {B : ℝ} (hB : B ∈ budgets F c) :
    Vertex F c Φ B ∨ ∃ x y υ, x ∈ budgets F c ∧ x < B ∧ B < y ∧ PriceAt F c Φ υ B ∧
      ∀ t ∈ Set.Icc x y, hull F c Φ t = hull F c Φ x - υ * (t - x) := by
  obtain ⟨υ, hυ, h | h⟩ := vertices_either_side (Φ := Φ) hB
  · obtain ⟨a, ha, hv, h1, h2, h3⟩ := h
    rcases h1.eq_or_lt with h4 | h4
    · exact Or.inl (h4 ▸ hv)
    · have h0 : υ = 0 := h2.resolve_left h4.ne
      subst h0
      have hda : c a ∈ budgets F c := ⟨a, ha.1, le_rfl⟩
      have hflat : ∀ t ∈ budgets F c, c a ≤ t → hull F c Φ t = hull F c Φ B := by
        intro t ht hat
        refine le_antisymm ?_ (by simpa using hυ.2 t ht)
        rw [h3]; exact hull_le_bound ha.1 hat
      refine Or.inr ⟨c a, B + 1, 0, hda, h4, by linarith, hυ, fun t ht => ?_⟩
      rw [hflat t (budgets_mono hda ht.1) ht.1, hflat (c a) hda le_rfl]; ring
  · obtain ⟨a, b, θ, hpos, ha, hb, _, _, h1, h2, h3, h4, h5, h6⟩ := h
    have hda : c a ∈ budgets F c := ⟨a, ha.1, le_rfl⟩
    have hdb : c b ∈ budgets F c := ⟨b, hb.1, le_rfl⟩
    obtain ⟨ea, pa⟩ := ((supported_iff ha.1).2 υ hυ.1).mp ha
    obtain ⟨eb, pb⟩ := ((supported_iff hb.1).2 υ hυ.1).mp hb
    have e1 : hull F c Φ (c b) = hull F c Φ (c a) - υ * (c b - c a) := by
      linarith [pa.2 (c b) hdb, pb.2 (c a) hda]
    refine Or.inr ⟨c a, c b, υ, hda, h1, h2, hυ, fun t ht => le_antisymm ?_ (pa.2 t (budgets_mono hda ht.1))⟩
    -- the chord is above a convex function
    have hd : 0 < c b - c a := by linarith
    have k1 : 0 ≤ (c b - t) / (c b - c a) := div_nonneg (by linarith [ht.2]) hd.le
    have k2 : 0 ≤ (t - c a) / (c b - c a) := div_nonneg (by linarith [ht.1]) hd.le
    have h7 := (hull_convex F c Φ).1.2 hda hdb k1 k2 (by rw [← add_div, div_eq_one_iff_eq hd.ne']; ring)
    have h8 : (c b - t) / (c b - c a) * c a + (t - c a) / (c b - c a) * c b = t := by field_simp; ring
    simp only [smul_eq_mul] at h7
    rw [h8, e1] at h7
    refine h7.trans (le_of_eq ?_)
    field_simp
    ring

/-- (helper) Between the costs of neighboring configurations the hull is straight. Let `B` be no configuration's cost.
Some configuration costs less than `B`, and from its cost to the least cost above `B`, or without end when there is
none, the hull is a line of slope `−υ`, `υ ≥ 0`. -/
theorem straight_between {B : ℝ} (hB : B ∈ budgets F c) (hne : ∀ σ ∈ F, c σ ≠ B) :
    ∃ υ, 0 ≤ υ ∧ ∃ a ∈ F, c a < B ∧ ∀ t, c a ≤ t → (∀ σ ∈ F, B < c σ → t ≤ c σ) →
      hull F c Φ t = hull F c Φ (c a) - υ * (t - c a) := by
  obtain ⟨υ, hυ, h | h⟩ := vertices_either_side (Φ := Φ) hB
  · obtain ⟨a, ha, hv, h1, h2, h3⟩ := h
    have h4 : c a < B := lt_of_le_of_ne h1 (hne a ha.1)
    have h0 : υ = 0 := h2.resolve_left h4.ne
    subst h0
    have hda : c a ∈ budgets F c := ⟨a, ha.1, le_rfl⟩
    have hflat : ∀ t ∈ budgets F c, c a ≤ t → hull F c Φ t = hull F c Φ B := by
      intro t ht hat
      refine le_antisymm ?_ (by simpa using hυ.2 t ht)
      rw [h3]; exact hull_le_bound ha.1 hat
    refine ⟨0, le_rfl, a, ha.1, h4, fun t ht _ => ?_⟩
    rw [hflat t (budgets_mono hda ht) ht, hflat (c a) hda le_rfl]; ring
  · obtain ⟨a, b, θ, hpos, ha, hb, _, _, h1, h2, h3, h4, h5, h6⟩ := h
    have hda : c a ∈ budgets F c := ⟨a, ha.1, le_rfl⟩
    have hdb : c b ∈ budgets F c := ⟨b, hb.1, le_rfl⟩
    obtain ⟨ea, pa⟩ := ((supported_iff ha.1).2 υ hυ.1).mp ha
    obtain ⟨eb, pb⟩ := ((supported_iff hb.1).2 υ hυ.1).mp hb
    have e1 : hull F c Φ (c b) = hull F c Φ (c a) - υ * (c b - c a) := by
      linarith [pa.2 (c b) hdb, pb.2 (c a) hda]
    refine ⟨υ, hυ.1, a, ha.1, h1, fun t ht htb => le_antisymm ?_ (pa.2 t (budgets_mono hda ht))⟩
    have htb' := htb b hb.1 h2
    -- the chord is above a convex function
    have hd : 0 < c b - c a := by linarith
    have k1 : 0 ≤ (c b - t) / (c b - c a) := div_nonneg (by linarith) hd.le
    have k2 : 0 ≤ (t - c a) / (c b - c a) := div_nonneg (by linarith) hd.le
    have h7 := (hull_convex F c Φ).1.2 hda hdb k1 k2 (by rw [← add_div, div_eq_one_iff_eq hd.ne']; ring)
    have h8 : (c b - t) / (c b - c a) * c a + (t - c a) / (c b - c a) * c b = t := by field_simp; ring
    simp only [smul_eq_mul] at h7
    rw [h8, e1] at h7
    refine h7.trans (le_of_eq ?_)
    field_simp
    ring

/-- (helper) To the right of each budget the hull is straight for a while. -/
theorem straight_right {B : ℝ} (hB : B ∈ budgets F c) :
    ∃ y υ, B < y ∧ 0 ≤ υ ∧ ∀ t ∈ Set.Icc B y, hull F c Φ t = hull F c Φ B - υ * (t - B) := by
  obtain ⟨y, hy, hyF⟩ : ∃ y, B < y ∧ ∀ σ ∈ F, B < c σ → y ≤ c σ := by
    rcases (F.filter fun σ => B < c σ).eq_empty_or_nonempty with h | h
    · refine ⟨B + 1, by linarith, fun σ hσ hc => ?_⟩
      have : σ ∈ F.filter fun σ => B < c σ := mem_filter.mpr ⟨hσ, hc⟩
      rw [h] at this; exact absurd this (notMem_empty _)
    · obtain ⟨σ, hσ, hmin⟩ := exists_min_image _ c h
      exact ⟨c σ, (mem_filter.mp hσ).2, fun ρ hρ hc => hmin ρ (mem_filter.mpr ⟨hρ, hc⟩)⟩
  have hmid : B < (B + y) / 2 ∧ (B + y) / 2 < y := ⟨by linarith, by linarith⟩
  have hgap : ∀ σ ∈ F, c σ < y → c σ ≤ B := fun σ hσ h => by
    by_contra hc; exact absurd (hyF σ hσ (not_le.mp hc)) (not_le.mpr h)
  obtain ⟨υ, hυ, a, ha, h1, h2⟩ := straight_between (Φ := Φ) (budgets_mono hB hmid.1.le)
    fun σ hσ he => absurd (hgap σ hσ (he ▸ hmid.2)) (not_le.mpr (he ▸ hmid.1))
  have haB := hgap a ha (h1.trans hmid.2)
  have h3 : ∀ t ∈ Set.Icc B y, hull F c Φ t = hull F c Φ (c a) - υ * (t - c a) := fun t ht =>
    h2 t (haB.trans ht.1) fun σ hσ hc => ht.2.trans (hyF σ hσ (hmid.1.trans hc))
  refine ⟨y, υ, hy, hυ, fun t ht => ?_⟩
  rw [h3 t ht, h3 B ⟨le_rfl, hy.le⟩]; ring

/-- (helper) To the left of each budget but the least the hull is straight for a while. -/
theorem straight_left {B : ℝ} (hB : ∃ σ ∈ F, c σ < B) :
    ∃ x υ, x ∈ budgets F c ∧ x < B ∧ ∀ t ∈ Set.Icc x B, hull F c Φ t = hull F c Φ B - υ * (t - B) := by
  obtain ⟨σ₀, hσ₀, hc₀⟩ := hB
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image (F.filter fun σ => c σ < B) c ⟨σ₀, mem_filter.mpr ⟨hσ₀, hc₀⟩⟩
  obtain ⟨hσF, hσB⟩ := mem_filter.mp hσ
  have hgap : ∀ ρ ∈ F, c σ < c ρ → B ≤ c ρ := fun ρ hρ h => by
    by_contra hc; exact absurd (hmax ρ (mem_filter.mpr ⟨hρ, not_le.mp hc⟩)) (not_le.mpr h)
  have hmid : c σ < (c σ + B) / 2 ∧ (c σ + B) / 2 < B := ⟨by linarith, by linarith⟩
  obtain ⟨υ, _, a, ha, h1, h2⟩ := straight_between (Φ := Φ) (B := (c σ + B) / 2) ⟨σ, hσF, hmid.1.le⟩
    fun ρ hρ he => absurd (hgap ρ hρ (he ▸ hmid.1)) (not_le.mpr (he ▸ hmid.2))
  have haσ : c a ≤ c σ := by
    by_contra hc; exact absurd (hgap a ha (not_le.mp hc)) (not_le.mpr (h1.trans hmid.2))
  have h3 : ∀ t ∈ Set.Icc (c σ) B, hull F c Φ t = hull F c Φ (c a) - υ * (t - c a) := fun t ht =>
    h2 t (haσ.trans ht.1) fun ρ hρ hc => ht.2.trans (hgap ρ hρ (hmid.1.trans hc))
  refine ⟨c σ, υ, ⟨σ, hσF, le_rfl⟩, hσB, fun t ht => ?_⟩
  rw [h3 t ht, h3 B ⟨hσB.le, le_rfl⟩]; ring

/-- **The prices at every budget (Proposition 10.28(b)).** At a budget `B` that some configuration meets, the hull is
straight just to the right, of slope `−υr` with `υr ≥ 0`. If `B` is the least such budget, the first vertex, the prices
at `B` are all `υ ≥ υr`. Otherwise the hull is also straight just to the left, of slope `−υl`, and the prices are those
from `υr` to `υl`. -/
theorem prices_at_budget {B : ℝ} (hB : B ∈ budgets F c) :
    ∃ y υr, B < y ∧ 0 ≤ υr ∧ (∀ t ∈ Set.Icc B y, hull F c Φ t = hull F c Φ B - υr * (t - B)) ∧
      (((∀ x ∈ budgets F c, B ≤ x) ∧ ∀ υ, PriceAt F c Φ υ B ↔ υr ≤ υ) ∨
        ∃ x υl, x ∈ budgets F c ∧ x < B ∧ (∀ t ∈ Set.Icc x B, hull F c Φ t = hull F c Φ B - υl * (t - B)) ∧
          ∀ υ, PriceAt F c Φ υ B ↔ υr ≤ υ ∧ υ ≤ υl) := by
  obtain ⟨y, υr, hy, hr0, hr⟩ := straight_right (Φ := Φ) hB
  obtain ⟨h1, h2⟩ := prices_at_vertex hB hy hr
  refine ⟨y, υr, hy, hr0, hr, ?_⟩
  by_cases h : ∃ σ ∈ F, c σ < B
  · obtain ⟨x, υl, hx, hxB, hl⟩ := straight_left (Φ := Φ) h
    exact Or.inr ⟨x, υl, hx, hxB, hl, h1 x υl hx hxB hl⟩
  · push Not at h
    have hleast : ∀ x ∈ budgets F c, B ≤ x := fun x ⟨σ, hσ, hc⟩ => (h σ hσ).trans hc
    exact Or.inl ⟨hleast, h2 hleast⟩

end Prices

/-! ## 3. Configurations rotated over rounds (Proposition 10.28(c)) -/

section Schedules
variable {ι : Type*} {F : Finset ι} {c Φ : ι → ℝ}

open Classical in
/-- (definition) The number of switches of a schedule in its first `T` rounds: the rounds after the first whose
configuration is not that of the round before. -/
noncomputable def switches (T : ℕ) (s : ℕ → ι) : ℕ := ((range (T - 1)).filter fun t => s t ≠ s (t + 1)).card

/-- **No schedule is below the hull (Proposition 10.28(c)).** A schedule fixed in advance runs the configuration `s t`
in round `t`; each switch costs `w ≥ 0`. If its costs and switches come to at most `T B` over `T` rounds, its total
charge, the sum of the rounds' bounds, is at least `T Φ̌(B)`. -/
theorem no_schedule_below {T : ℕ} (s : ℕ → ι) (hs : ∀ t, s t ∈ F) {w B : ℝ} (hw : 0 ≤ w)
    (hbud : ∑ t ∈ range T, c (s t) + w * switches T s ≤ T * B) :
    T * hull F c Φ B ≤ ∑ t ∈ range T, Φ (s t) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hF : F.Nonempty := ⟨s 0, hs 0⟩
  have hsum : ∑ t ∈ range T, c (s t) ≤ T * B := by
    have : 0 ≤ w * switches T s := by positivity
    linarith
  have hB : B ∈ budgets F c := by
    by_contra h
    have h1 : ∀ t ∈ range T, B < c (s t) := fun t _ => by
      by_contra hc
      exact h ⟨s t, hs t, not_lt.mp hc⟩
    have := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hT.ne') h1
    rw [sum_const, card_range, nsmul_eq_mul] at this
    linarith
  obtain ⟨υ, hυ, h⟩ := (hull_eq_max_price (Φ := Φ) hB hF).1
  rw [h, sum_range]
  rw [sum_range] at hsum
  exact AdviseProps.schedule_lower F hF c Φ hυ (fun t : Fin T => s t) (fun t => hs t) hsum

/-- **The same for a long-run average (Proposition 10.28(c)).** If the average cost of a schedule over its first `T`
rounds is, in the long run, at most `B`, its average charge is, in the long run, at least `Φ̌(B)`: for every `ε > 0`
there is a round from which on the average cost is at most `B + ε`, and then one from which on the average charge is
at least `Φ̌(B) − ε`. -/
theorem no_schedule_below_long_run (s : ℕ → ι) (hs : ∀ t, s t ∈ F) {B : ℝ} (hB : B ∈ budgets F c)
    (hbud : ∀ ε > 0, ∃ T₀, ∀ T ≥ T₀, (∑ t ∈ range T, c (s t)) / T ≤ B + ε) :
    ∀ ε > 0, ∃ T₀, ∀ T ≥ T₀, hull F c Φ B - ε ≤ (∑ t ∈ range T, Φ (s t)) / T := by
  intro ε hε
  have hF : F.Nonempty := ⟨s 0, hs 0⟩
  obtain ⟨υ, hυ, h⟩ := (hull_eq_max_price (Φ := Φ) hB hF).1
  obtain ⟨T₀, hT₀⟩ := hbud (ε / (υ + 1)) (by positivity)
  refine ⟨T₀ + 1, fun T hT => ?_⟩
  have hT' : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h1 := hT₀ T (by omega)
  rw [div_le_iff₀ hT', sum_range, mul_comm] at h1
  have h2 := AdviseProps.schedule_lower F hF c Φ hυ (fun t : Fin T => s t) (fun t => hs t) h1
  rw [le_div_iff₀ hT', sum_range, h, priceVal]
  have h3 : υ * (ε / (υ + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

/-- **The best fixed configuration has `T Φ*(B)` (Proposition 10.28(c)):** some configuration within `B` has the bound
`Φ*(B)`, and `T` rounds of any one within `B` are charged at least `T` times it. -/
theorem fixed_total {B : ℝ} (hB : B ∈ budgets F c) (T : ℕ) :
    ∃ σ ∈ F, c σ ≤ B ∧ (Φ σ : WithTop ℝ) = leastBound F c Φ B ∧
      ∀ ρ ∈ F, c ρ ≤ B → ∑ _t ∈ range T, Φ σ ≤ ∑ _t ∈ range T, Φ ρ := by
  obtain ⟨σ₀, hσ₀, hc₀⟩ := hB
  obtain ⟨σ, hσ, hmin⟩ := (F.filter fun σ => c σ ≤ B).exists_min_image Φ ⟨σ₀, mem_filter.mpr ⟨hσ₀, hc₀⟩⟩
  obtain ⟨hσF, hσc⟩ := mem_filter.mp hσ
  have hle : ∀ ρ ∈ F, c ρ ≤ B → Φ σ ≤ Φ ρ := fun ρ hρ hc => hmin ρ (mem_filter.mpr ⟨hρ, hc⟩)
  exact ⟨σ, hσF, hσc, le_antisymm (le_leastBound_iff.mpr hle) (inf_le hσ),
    fun ρ hρ hc => sum_le_sum fun _ _ => hle ρ hρ hc⟩

/-- (helper) A sum over two stretches of rounds. -/
theorem sum_two_stretches (f : ι → ℝ) (a b : ι) {T₁ T : ℕ} (h : T₁ ≤ T) :
    ∑ t ∈ range T, f (if t < T₁ then a else b) = T₁ * f a + ((T : ℝ) - T₁) * f b := by
  rw [← sum_range_add_sum_Ico _ h]
  have h1 : ∑ t ∈ range T₁, f (if t < T₁ then a else b) = ∑ _t ∈ range T₁, f a :=
    sum_congr rfl fun t ht => by rw [ite_eq_left (mem_range.mp ht)]
  have h2 : ∑ t ∈ Ico T₁ T, f (if t < T₁ then a else b) = ∑ _t ∈ Ico T₁ T, f b :=
    sum_congr rfl fun t ht => by rw [ite_eq_right (not_lt.mpr (mem_Ico.mp ht).1)]
  rw [h1, h2, sum_const, sum_const, card_range, Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub h]

/-- (helper) Two stretches switch once at most. -/
theorem switches_two_stretches (a b : ι) (T₁ T : ℕ) : switches T (fun t => if t < T₁ then a else b) ≤ 1 := by
  classical
  unfold switches
  refine card_le_one.mpr fun i hi j hj => ?_
  have key : ∀ t, (if t < T₁ then a else b) ≠ (if t + 1 < T₁ then a else b) → t + 1 = T₁ := by
    intro t h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact h (by rw [ite_eq_left h1, ite_eq_left (by omega)])
    · exact h (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
  have h1 := key i (mem_filter.mp hi).2
  have h2 := key j (mem_filter.mp hj).2
  omega

/-- **The schedule that attains the hull (Proposition 10.28(c)).** Let a switch cost `w ≥ 0`, counted in the budget `T
B`, and let some configuration be within `B − w/T`. There are configurations `a` and `b` at vertices of the hull, `a`
at a cost at most `B − w/T`, and a share `θ` of the rounds, such that, when `θ T` is a whole number `T₁`, the schedule
that runs `a` in the first `T₁` rounds and `b` in the rest keeps its costs and its switch within `T B` and has the
total charge `T Φ̌(B − w/T)`. Unless one configuration does it alone (`a = b`, and no switch), the two costs lie on
either side of `B − w/T` and the shares spend the budget less the one switch: `θ cost a + (1 − θ) cost b = B − w/T`.
-/
theorem schedule_attains {T : ℕ} (hT : 0 < T) {w B : ℝ} (hw : 0 ≤ w) (hB : B - w / T ∈ budgets F c) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ θ : ℝ, Vertex F c Φ (c a) ∧ Vertex F c Φ (c b) ∧ Φ a = hull F c Φ (c a) ∧
      Φ b = hull F c Φ (c b) ∧ 0 < θ ∧ θ ≤ 1 ∧ c a ≤ B - w / T ∧
      (a = b ∨ (B - w / T < c b ∧ θ * c a + (1 - θ) * c b = B - w / T)) ∧
      ∀ T₁ : ℕ, (T₁ : ℝ) = θ * T → let s : ℕ → ι := fun t => if t < T₁ then a else b
        ∑ t ∈ range T, c (s t) + w * switches T s ≤ T * B ∧
          ∑ t ∈ range T, Φ (s t) = T * hull F c Φ (B - w / T) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hwT : (T : ℝ) * (B - w / T) = T * B - w := by field_simp
  have hsw : ∀ T₁ a b, w * switches T (fun t => if t < T₁ then a else b) ≤ w := fun T₁ (a b : ι) => by
    have : (switches T (fun t => if t < T₁ then a else b) : ℝ) ≤ 1 := by exact_mod_cast switches_two_stretches a b T₁ T
    nlinarith
  obtain ⟨υ, hυ, h | h⟩ := vertices_either_side (Φ := Φ) hB
  · obtain ⟨a, ha, hv, h1, _, h2⟩ := h
    have ea := (((supported_iff ha.1).2 υ hυ.1).mp ha).1
    refine ⟨a, ha.1, a, ha.1, 1, hv, hv, ea, ea, one_pos, le_rfl, h1, Or.inl rfl, fun T₁ hT₁ => ?_⟩
    have hle : T₁ ≤ T := by rw [one_mul] at hT₁; exact (Nat.cast_injective hT₁).le
    refine ⟨?_, ?_⟩
    · rw [sum_two_stretches c a a hle]
      have h3 := mul_le_mul_of_nonneg_left h1 hT'.le
      linarith [hsw T₁ a a]
    · rw [sum_two_stretches Φ a a hle, h2]; ring
  · obtain ⟨a, b, θ, _, ha, hb, hva, hvb, h1, h2, h3, h4, h5, h6⟩ := h
    have ea := (((supported_iff ha.1).2 υ hυ.1).mp ha).1
    have eb := (((supported_iff hb.1).2 υ hυ.1).mp hb).1
    refine ⟨a, ha.1, b, hb.1, θ, hva, hvb, ea, eb, h3, h4.le, h1.le, Or.inr ⟨h2, h5⟩, fun T₁ hT₁ => ?_⟩
    have hle : T₁ ≤ T := by
      have : (T₁ : ℝ) ≤ T := by rw [hT₁]; nlinarith
      exact_mod_cast this
    refine ⟨?_, ?_⟩
    · rw [sum_two_stretches c a b hle, hT₁]
      have h7 : θ * T * c a + ((T : ℝ) - θ * T) * c b = T * (B - w / T) := by rw [← h5]; ring
      linarith [hsw T₁ a b]
    · rw [sum_two_stretches Φ a b hle, hT₁, ← h6]; ring

end Schedules

/-! ## 4. The rounds the allowance lasts (Proposition 10.28(d)) -/

section Rounds

/-- (helper) `L₀ / u` is convex in `u > 0`, strictly when `L₀ > 0`. -/
theorem inv_mix {u v s t : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    1 / (s * u + t * v) ≤ s * (1 / u) + t * (1 / v) ∧ (u ≠ v → 1 / (s * u + t * v) < s * (1 / u) + t * (1 / v)) := by
  have hw : 0 < s * u + t * v := by positivity
  have hid : s * (1 / u) + t * (1 / v) - 1 / (s * u + t * v) = s * t * (u - v) ^ 2 / (u * v * (s * u + t * v)) := by
    have hs' : s = 1 - t := by linarith
    subst hs'
    field_simp
    ring
  constructor
  · have : 0 ≤ s * t * (u - v) ^ 2 / (u * v * (s * u + t * v)) := by positivity
    linarith
  · intro hne
    have h2 : 0 < (u - v) ^ 2 := by have := sub_ne_zero.mpr hne; positivity
    have : 0 < s * t * (u - v) ^ 2 / (u * v * (s * u + t * v)) := by positivity
    linarith

/-- **On a straight piece the rounds are convex in the budget (Proposition 10.28(d)).** On a piece from `x` to `y` the
bound is `h t = h x − υ (t − x)`, with `U ≥ 0` what the round's charge adds, and the round's charge `h t + U` is
positive. The rounds `L₀ / (h t + U)` are convex on the piece, strictly when the piece has a positive price; so of two
equal steps `e > 0` of the budget on the piece, the later buys more rounds. -/
theorem rounds_convex_on_piece {h : ℝ → ℝ} {x y υ U L₀ : ℝ} (hL : 0 < L₀)
    (hline : ∀ t ∈ Set.Icc x y, h t = h x - υ * (t - x)) (hpos : ∀ t ∈ Set.Icc x y, 0 < h t + U) :
    ConvexOn ℝ (Set.Icc x y) (fun t => L₀ / (h t + U)) ∧
      (0 < υ → StrictConvexOn ℝ (Set.Icc x y) (fun t => L₀ / (h t + U)) ∧
        ∀ t t' e, x ≤ t → t < t' → 0 < e → t' + e ≤ y →
          L₀ / (h (t + e) + U) - L₀ / (h t + U) < L₀ / (h (t' + e) + U) - L₀ / (h t' + U)) := by
  have hmix : ∀ t ∈ Set.Icc x y, ∀ t' ∈ Set.Icc x y, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      h (a * t + b * t') + U = a * (h t + U) + b * (h t' + U) := by
    intro t ht t' ht' a b ha hb hab
    have hin : a * t + b * t' ∈ Set.Icc x y := (convex_Icc x y) ht ht' ha.le hb.le hab
    rw [hline _ hin, hline t ht, hline t' ht']
    have ha' : a = 1 - b := by linarith
    subst ha'; ring
  have hstrict : 0 < υ → StrictConvexOn ℝ (Set.Icc x y) (fun t => L₀ / (h t + U)) := by
    intro hυ
    refine ⟨convex_Icc x y, fun t ht t' ht' hne a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    rw [hmix t ht t' ht' a b ha hb hab]
    have hne' : h t + U ≠ h t' + U := by
      rw [hline t ht, hline t' ht']
      intro he
      exact hne (mul_left_cancel₀ hυ.ne' (by linarith))
    have := mul_lt_mul_of_pos_left ((inv_mix (hpos t ht) (hpos t' ht') ha hb hab).2 hne') hL
    calc _ = L₀ * (1 / (a * (h t + U) + b * (h t' + U))) := by ring
      _ < _ := this
      _ = _ := by ring
  refine ⟨⟨convex_Icc x y, fun t ht t' ht' a b ha hb hab => ?_⟩, fun hυ => ⟨hstrict hυ, ?_⟩⟩
  · rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; simp
    rcases hb.eq_or_lt with rfl | hb
    · have : a = 1 := by linarith
      subst this; simp
    simp only [smul_eq_mul]
    rw [hmix t ht t' ht' a b ha hb hab]
    have := mul_le_mul_of_nonneg_left (inv_mix (hpos t ht) (hpos t' ht') ha hb hab).1 hL.le
    calc _ = L₀ * (1 / (a * (h t + U) + b * (h t' + U))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · intro t t' e h1 h2 h3 h4
    -- both inner points are mixes of the outer two
    have ht : t ∈ Set.Icc x y := ⟨h1, by linarith⟩
    have ht' : t' + e ∈ Set.Icc x y := ⟨by linarith, h4⟩
    have hd : 0 < t' + e - t := by linarith
    have k1 : 0 < (t' - t) / (t' + e - t) := div_pos (by linarith) hd
    have k2 : 0 < e / (t' + e - t) := div_pos h3 hd
    have k3 : (t' - t) / (t' + e - t) + e / (t' + e - t) = 1 := by field_simp; ring
    have j1 := (hstrict hυ).2 ht ht' (by linarith : t ≠ t' + e) k1 k2 k3
    have j2 := (hstrict hυ).2 ht ht' (by linarith : t ≠ t' + e) k2 k1 (by linarith)
    simp only [smul_eq_mul] at j1 j2
    have e1 : (t' - t) / (t' + e - t) * t + e / (t' + e - t) * (t' + e) = t + e := by field_simp; ring
    have e2 : e / (t' + e - t) * t + (t' - t) / (t' + e - t) * (t' + e) = t' := by field_simp; ring
    rw [e1] at j1
    rw [e2] at j2
    have k4 : (t' - t) / (t' + e - t) = 1 - e / (t' + e - t) := by linarith
    rw [k4] at j1 j2
    linarith

/-- **A price on time supports only what a price on the bound supports (Proposition 10.28(d)).** If a configuration
maximizes the rounds `L₀ / (Φ + U)` less `υ'` times the cost, it is least for the bound plus `υ' (Φ(σ) + U)² / L₀` times
the cost. -/
theorem time_price_supported {ι : Type*} {F : Finset ι} {c Φ : ι → ℝ} {U L₀ υ' : ℝ} (hL : 0 < L₀)
    (hpos : ∀ σ ∈ F, 0 < Φ σ + U) {σ : ι} (hσ : σ ∈ F)
    (hmax : ∀ ρ ∈ F, L₀ / (Φ ρ + U) - υ' * c ρ ≤ L₀ / (Φ σ + U) - υ' * c σ) :
    Supported F c Φ (υ' * (Φ σ + U) ^ 2 / L₀) σ := by
  refine ⟨hσ, fun ρ hρ => ?_⟩
  have h1 := hpos σ hσ
  have h2 := hpos ρ hρ
  have h3 := hmax ρ hρ
  -- the rounds lie above their tangent in the bound
  have h4 : L₀ / (Φ σ + U) - L₀ * (Φ ρ - Φ σ) / (Φ σ + U) ^ 2 ≤ L₀ / (Φ ρ + U) := by
    have : L₀ / (Φ ρ + U) - (L₀ / (Φ σ + U) - L₀ * (Φ ρ - Φ σ) / (Φ σ + U) ^ 2) =
        L₀ * (Φ ρ - Φ σ) ^ 2 / ((Φ ρ + U) * (Φ σ + U) ^ 2) := by field_simp; ring
    have h5 : 0 ≤ L₀ * (Φ ρ - Φ σ) ^ 2 / ((Φ ρ + U) * (Φ σ + U) ^ 2) := by positivity
    linarith
  have h6 : -(L₀ * (Φ ρ - Φ σ) / (Φ σ + U) ^ 2) ≤ υ' * (c ρ - c σ) := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (Φ σ + U) ^ 2 / L₀)
  have h8 : (Φ σ + U) ^ 2 / L₀ * -(L₀ * (Φ ρ - Φ σ) / (Φ σ + U) ^ 2) = -(Φ ρ - Φ σ) := by field_simp
  have h9 : (Φ σ + U) ^ 2 / L₀ * (υ' * (c ρ - c σ)) =
      υ' * (Φ σ + U) ^ 2 / L₀ * c ρ - υ' * (Φ σ + U) ^ 2 / L₀ * c σ := by ring
  rw [h8, h9] at h7
  linarith

end Rounds

/-! ## 5. Splitting the allowance among subsystems (Proposition 5.9(a) to (c)) -/

section Split
variable {κ : Type*}

/-- **Pooling is never worse (Proposition 5.9(a)).** Let a plan `x` spend `s x i ω` from subsystem `i`'s allotment on
the path `ω`. Every plan that keeps each subsystem within its share `L i`, on every path, for shares that add up to at
most `L₀`, keeps the total within `L₀` on every path. So whatever a plan is worth, the best plan on one ledger is
worth at least as much as the best under the split. -/
theorem pooling_never_worse {X Ω : Type*} (I : Finset κ) (s : X → κ → Ω → ℝ) {L : κ → ℝ} {L₀ : ℝ}
    (hL : ∑ i ∈ I, L i ≤ L₀) :
    {x | ∀ i ∈ I, ∀ ω, s x i ω ≤ L i} ⊆ {x | ∀ ω, ∑ i ∈ I, s x i ω ≤ L₀} ∧
      ∀ (v : X → EReal), ⨆ x ∈ {x | ∀ i ∈ I, ∀ ω, s x i ω ≤ L i}, v x ≤
        ⨆ x ∈ {x | ∀ ω, ∑ i ∈ I, s x i ω ≤ L₀}, v x := by
  have h : {x | ∀ i ∈ I, ∀ ω, s x i ω ≤ L i} ⊆ {x | ∀ ω, ∑ i ∈ I, s x i ω ≤ L₀} :=
    fun x hx ω => (sum_le_sum fun i hi => hx i hi ω).trans hL
  exact ⟨h, fun v => biSup_mono h⟩

/-- **What a split loses when one subsystem will need everything (Proposition 5.9(a)).** One of two subsystems,
unknown in advance, will need all of `L₀`. One ledger serves it in full whichever it is, for the needs then add up to
`L₀`. Under a split into `l₁` and `l₂` a subsystem that needs `L₀` is served `min(L₀, lᵢ)`; the worse of the two cases
is served at most half of `L₀`, and exactly half when the split is in halves. -/
theorem split_serves_half {L₀ : ℝ} (hL : 0 ≤ L₀) :
    (∀ d₁ d₂ : ℝ, (d₁ = L₀ ∧ d₂ = 0) ∨ (d₁ = 0 ∧ d₂ = L₀) → d₁ + d₂ ≤ L₀) ∧
      (∀ l₁ l₂ : ℝ, l₁ + l₂ ≤ L₀ → min (min L₀ l₁) (min L₀ l₂) ≤ L₀ / 2) ∧
      min (min L₀ (L₀ / 2)) (min L₀ (L₀ / 2)) = L₀ / 2 := by
  refine ⟨?_, fun l₁ l₂ h => ?_, ?_⟩
  · rintro d₁ d₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> linarith
  · by_contra hc
    push Not at hc
    have h1 : L₀ / 2 < l₁ := hc.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : L₀ / 2 < l₂ := hc.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  · rw [min_self, min_eq_right (by linarith)]

/-- **The condition for differentiable values (Proposition 5.9(b)).** Let `V` be concave on allowances `x ≥ 0`, with the
derivative `d` at `a ≥ 0` (from the right when `a = 0`). The line of slope `Λ` through the point at `a` is above `V`
everywhere exactly when `d = Λ`, if `a > 0`, and exactly when `d ≤ Λ`, if `a = 0`. -/
theorem marginal_iff {V : ℝ → ℝ} (hV : ConcaveOn ℝ (Set.Ici 0) V) {a d Λ : ℝ} (ha : 0 ≤ a)
    (hd : HasDerivWithinAt V d (Set.Ici 0) a) :
    (∀ x, 0 ≤ x → V x ≤ V a + Λ * (x - a)) ↔ (0 < a → d = Λ) ∧ (a = 0 → d ≤ Λ) := by
  constructor
  · intro h
    refine ⟨fun hpos => ?_, fun h0 => ?_⟩
    · have hd' : HasDerivAt V d a := hd.hasDerivAt (Ici_mem_nhds hpos)
      have hmin : IsLocalMin (fun x => V a + Λ * (x - a) - V x) a := by
        filter_upwards [Ici_mem_nhds hpos] with x hx
        simp only [sub_self, mul_zero, add_zero]
        linarith [h x hx]
      have h2 : HasDerivAt (fun x => V a + Λ * (x - a) - V x) (Λ * 1 - d) a :=
        ((((hasDerivAt_id a).sub_const a).const_mul Λ).const_add (V a)).sub hd'
      linarith [hmin.hasDerivAt_eq_zero h2]
    · subst h0
      have h1 : Filter.Tendsto (slope V 0) (nhdsWithin 0 (Set.Ici 0 \ {0})) (nhds d) :=
        hasDerivWithinAt_iff_tendsto_slope.mp hd
      have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by ext x; simp [lt_iff_le_and_ne, eq_comm]
      rw [hset] at h1
      refine le_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : (0 : ℝ) < x := hx
      rw [slope_def_field, div_le_iff₀ (by linarith)]
      linarith [h x hx'.le]
  · rintro ⟨h1, h2⟩ x hx
    rcases lt_trichotomy x a with hlt | rfl | hlt
    · have hpos : 0 < a := hx.trans_lt hlt
      have := hV.le_slope_of_hasDerivWithinAt hx ha hlt hd
      rw [slope_def_field, le_div_iff₀ (by linarith), h1 hpos] at this
      linarith
    · simp
    · have := hV.slope_le_of_hasDerivWithinAt ha hx hlt hd
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      have hdΛ : d ≤ Λ := by
        rcases ha.eq_or_lt with h0 | hpos
        · exact h2 h0.symm
        · exact (h1 hpos).le
      nlinarith

/-- **Equal marginal value, for differentiable values (Proposition 5.9(b)).** Let every subsystem's value `V i` be
concave on allowances `x ≥ 0`, with the derivative `d i` at `Lstar i ≥ 0`, and let the `Lstar i` add up to `L₀`. If
for some `Λ ≥ 0` the derivative is `Λ` wherever `Lstar i > 0`, and at most `Λ` wherever `Lstar i = 0`, no split of
`L₀` gives more total value. -/
theorem equal_marginals_optimal (I : Finset κ) (V : κ → ℝ → ℝ) (Lstar d : κ → ℝ) {L₀ Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hV : ∀ i ∈ I, ConcaveOn ℝ (Set.Ici 0) (V i)) (hpos : ∀ i ∈ I, 0 ≤ Lstar i) (hsum : ∑ i ∈ I, Lstar i = L₀)
    (hd : ∀ i ∈ I, HasDerivWithinAt (V i) (d i) (Set.Ici 0) (Lstar i))
    (h1 : ∀ i ∈ I, 0 < Lstar i → d i = Λ) (h2 : ∀ i ∈ I, Lstar i = 0 → d i ≤ Λ)
    (L : κ → ℝ) (hL : ∀ i ∈ I, 0 ≤ L i) (hLs : ∑ i ∈ I, L i ≤ L₀) :
    ∑ i ∈ I, V i (L i) ≤ ∑ i ∈ I, V i (Lstar i) := by
  exact Decompose.equimarginal_optimal I V Lstar L₀ Λ hΛ hsum
    (fun i hi => (marginal_iff (hV i hi) (hpos i hi) (hd i hi)).mpr ⟨h1 i hi, h2 i hi⟩) L hL hLs

/-- (helper) Weights that never rise turn larger partial sums into a larger weighted sum. -/
theorem abel_le {n : ℕ} {r x : ℕ → ℝ} (hr : ∀ i, i + 1 < n → r (i + 1) ≤ r i) (hr0 : ∀ i < n, 0 ≤ r i)
    (hx : ∀ k ≤ n, 0 ≤ ∑ i ∈ range k, x i) : 0 ≤ ∑ i ∈ range n, r i * x i := by
  suffices h : ∀ k, k + 1 ≤ n → r k * ∑ i ∈ range (k + 1), x i ≤ ∑ i ∈ range (k + 1), r i * x i by
    rcases n with _ | k
    · simp
    · exact (mul_nonneg (hr0 k (by omega)) (hx (k + 1) le_rfl)).trans (h k le_rfl)
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [sum_range_succ, sum_range_succ _ (k + 1), mul_add]
    have h1 := ih (by omega)
    have h2 := mul_le_mul_of_nonneg_right (hr k (by omega)) (hx (k + 1) (by omega))
    linarith

/-- (definition) The greedy split of `L₀` in the order `0, 1, 2, …`: each takes its cap `cap i`, or what is left. -/
def greedy (cap : ℕ → ℝ) (L₀ : ℝ) (i : ℕ) : ℝ := min (cap i) (max 0 (L₀ - ∑ j ∈ range i, cap j))

/-- (helper) What the greedy split has given out after `k` subsystems. -/
theorem greedy_sum {cap : ℕ → ℝ} {L₀ : ℝ} (hcap : ∀ i, 0 ≤ cap i) (hL : 0 ≤ L₀) (k : ℕ) :
    ∑ i ∈ range k, greedy cap L₀ i = min (∑ i ∈ range k, cap i) L₀ := by
  induction k with
  | zero => simp [hL]
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    unfold greedy
    have := hcap k
    rcases le_total (∑ i ∈ range k, cap i) L₀ with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      rcases le_total (cap k) (L₀ - ∑ i ∈ range k, cap i) with h' | h'
      · rw [min_eq_left h', min_eq_left (by linarith)]
      · rw [min_eq_right h', min_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith), min_eq_right this, min_eq_right (by linarith)]; ring

/-- **Linear values: the largest rate first (Proposition 5.9(c)).** Subsystem `i`'s work is `r i L i`, with the
subsystems `0, …, n − 1` numbered so that the rates `r i ≥ 0` never rise, and with `cap i ≥ 0` the allowance at its
cap on work. The greedy split fills them in that order, each up to its cap; it stays within `L₀`, and no split within
the caps and `L₀` sustains more work. (With no cap on the first subsystem, `cap 0 ≥ L₀`, the first takes all of `L₀`.)
-/
theorem linear_greedy {n : ℕ} {r cap : ℕ → ℝ} {L₀ : ℝ} (hr : ∀ i, i + 1 < n → r (i + 1) ≤ r i)
    (hr0 : ∀ i < n, 0 ≤ r i) (hcap : ∀ i, 0 ≤ cap i) (hL : 0 ≤ L₀) :
    ((∀ i, 0 ≤ greedy cap L₀ i ∧ greedy cap L₀ i ≤ cap i) ∧ ∑ i ∈ range n, greedy cap L₀ i ≤ L₀) ∧
      (∀ L : ℕ → ℝ, (∀ i < n, 0 ≤ L i ∧ L i ≤ cap i) → ∑ i ∈ range n, L i ≤ L₀ →
        ∑ i ∈ range n, r i * L i ≤ ∑ i ∈ range n, r i * greedy cap L₀ i) ∧
      (L₀ ≤ cap 0 → greedy cap L₀ 0 = L₀ ∧ ∀ i, 0 < i → greedy cap L₀ i = 0) := by
  refine ⟨⟨fun i => ⟨le_min (hcap i) (le_max_left _ _), min_le_left _ _⟩, ?_⟩, fun L h1 h2 => ?_, fun h0 => ⟨?_, ?_⟩⟩
  · rw [greedy_sum hcap hL]; exact min_le_right _ _
  · have h := abel_le (x := fun i => greedy cap L₀ i - L i) hr hr0 fun k hk => by
      rw [sum_sub_distrib, greedy_sum hcap hL, sub_nonneg]
      refine le_min (sum_le_sum fun i hi => (h1 i ((mem_range.mp hi).trans_le hk)).2) (le_trans ?_ h2)
      exact sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i hi _ => (h1 i (mem_range.mp hi)).1
    have e : ∑ i ∈ range n, r i * (greedy cap L₀ i - L i) =
        ∑ i ∈ range n, r i * greedy cap L₀ i - ∑ i ∈ range n, r i * L i := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [e] at h; linarith
  · unfold greedy; rw [range_zero, sum_empty, sub_zero, max_eq_right hL, min_eq_right h0]
  · intro i hi
    have : cap 0 ≤ ∑ j ∈ range i, cap j := single_le_sum (fun j _ => hcap j) (mem_range.mpr hi)
    unfold greedy
    rw [max_eq_left (by linarith), min_eq_right (hcap i)]

/-- (helper) For `t > 0` and a power `p ≤ 1` other than `0`, `(t^p − 1)/p ≤ t − 1`. -/
theorem power_tangent {t p : ℝ} (ht : 0 < t) (hp : p ≤ 1) (hp0 : p ≠ 0) : (t ^ p - 1) / p ≤ t - 1 := by
  rcases lt_or_gt_of_ne hp0 with h | h
  · rw [div_le_iff_of_neg h]
    have h1 : 1 + p * Real.log t ≤ t ^ p := by
      rw [Real.rpow_def_of_pos ht]
      linarith [Real.add_one_le_exp (Real.log t * p)]
    nlinarith [Real.log_le_sub_one_of_pos ht]
  · rw [div_le_iff₀ h]
    have := rpow_one_add_le_one_add_mul_self (s := t - 1) (by linarith) h.le hp
    rw [add_sub_cancel] at this
    linarith

/-- **Isoelastic values (Proposition 5.9(c)).** Let subsystem `i`'s value be `v i (r i L i)^(1−ϑ)/(1−ϑ)`, with `v i`
and `r i` positive, `ϑ > 0`, and `ϑ ≠ 1`. The split of `L₀ > 0` in proportion to `v i^(1/ϑ) r i^(1/ϑ − 1)` adds up to
`L₀` and is at least as good as any split of it into positive shares. (For `ϑ > 1` a share of `0` is worth minus
infinity.) -/
theorem isoelastic_split (I : Finset κ) (hI : I.Nonempty) {v r : κ → ℝ} (hv : ∀ i ∈ I, 0 < v i)
    (hr : ∀ i ∈ I, 0 < r i) {ϑ L₀ : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≠ 1) (hL₀ : 0 < L₀) :
    let w : κ → ℝ := fun i => v i ^ (1 / ϑ) * r i ^ (1 / ϑ - 1)
    let Lstar : κ → ℝ := fun i => L₀ * w i / ∑ j ∈ I, w j
    ∑ i ∈ I, Lstar i = L₀ ∧ ∀ L : κ → ℝ, (∀ i ∈ I, 0 < L i) → ∑ i ∈ I, L i ≤ L₀ →
      ∑ i ∈ I, v i * (r i * L i) ^ (1 - ϑ) / (1 - ϑ) ≤ ∑ i ∈ I, v i * (r i * Lstar i) ^ (1 - ϑ) / (1 - ϑ) := by
  intro w Lstar
  have hw : ∀ i ∈ I, 0 < w i := fun i hi =>
    mul_pos (Real.rpow_pos_of_pos (hv i hi) _) (Real.rpow_pos_of_pos (hr i hi) _)
  have hW : 0 < ∑ j ∈ I, w j := sum_pos hw hI
  have hsum : ∑ i ∈ I, Lstar i = L₀ := by
    simp only [Lstar]
    rw [← sum_div, ← mul_sum, mul_div_assoc, div_self hW.ne', mul_one]
  refine ⟨hsum, fun L hL hLs => ?_⟩
  have hk : 0 < L₀ / ∑ j ∈ I, w j := div_pos hL₀ hW
  refine Decompose.equimarginal_core I (fun i x => v i * (r i * x) ^ (1 - ϑ) / (1 - ϑ)) Lstar L L₀
    ((L₀ / ∑ j ∈ I, w j) ^ (-ϑ)) (Real.rpow_nonneg hk.le _) hsum (fun i hi => ?_) hLs
  have hvi := hv i hi
  have hri := hr i hi
  have hxi := hL i hi
  have hLi : 0 < Lstar i := div_pos (mul_pos hL₀ (hw i hi)) hW
  have hp0 : 1 - ϑ ≠ 0 := sub_ne_zero.mpr hϑ1.symm
  -- the marginal value at the split is the same for all
  have hmarg : v i * r i ^ (1 - ϑ) * Lstar i ^ (-ϑ) = (L₀ / ∑ j ∈ I, w j) ^ (-ϑ) := by
    have e1 : Lstar i = L₀ / (∑ j ∈ I, w j) * w i := by simp only [Lstar]; ring
    rw [e1, Real.mul_rpow hk.le (hw i hi).le]
    have e2 : w i ^ (-ϑ) = (v i)⁻¹ * r i ^ (ϑ - 1) := by
      simp only [w]
      rw [Real.mul_rpow (Real.rpow_nonneg hvi.le _) (Real.rpow_nonneg hri.le _), ← Real.rpow_mul hvi.le,
        ← Real.rpow_mul hri.le, ← Real.rpow_neg_one]
      congr 2 <;> field_simp
      ring
    rw [e2]
    have e3 : r i ^ (1 - ϑ) * r i ^ (ϑ - 1) = 1 := by
      rw [← Real.rpow_add hri]; simp
    calc _ = (L₀ / ∑ j ∈ I, w j) ^ (-ϑ) * (v i * (v i)⁻¹) * (r i ^ (1 - ϑ) * r i ^ (ϑ - 1)) := by ring
      _ = _ := by rw [e3, mul_inv_cancel₀ hvi.ne', mul_one, mul_one]
  have key := power_tangent (div_pos hxi hLi) (by linarith : 1 - ϑ ≤ 1) hp0
  rw [Real.div_rpow hxi.le hLi.le] at key
  have hLp : 0 < Lstar i ^ (1 - ϑ) := Real.rpow_pos_of_pos hLi _
  have e4 : Lstar i ^ (1 - ϑ) = Lstar i * Lstar i ^ (-ϑ) := by
    rw [sub_eq_add_neg, Real.rpow_add hLi, Real.rpow_one]
  have h5 := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ v i * r i ^ (1 - ϑ) * Lstar i ^ (1 - ϑ))
  show v i * (r i * L i) ^ (1 - ϑ) / (1 - ϑ) ≤ v i * (r i * Lstar i) ^ (1 - ϑ) / (1 - ϑ) + _ * (L i - Lstar i)
  rw [← hmarg, Real.mul_rpow hri.le hxi.le, Real.mul_rpow hri.le hLi.le]
  have e6 : v i * r i ^ (1 - ϑ) * Lstar i ^ (1 - ϑ) * ((L i ^ (1 - ϑ) / Lstar i ^ (1 - ϑ) - 1) / (1 - ϑ)) =
      v i * (r i ^ (1 - ϑ) * L i ^ (1 - ϑ)) / (1 - ϑ) - v i * (r i ^ (1 - ϑ) * Lstar i ^ (1 - ϑ)) / (1 - ϑ) := by
    field_simp
  have e7 : v i * r i ^ (1 - ϑ) * Lstar i ^ (1 - ϑ) * (L i / Lstar i - 1) =
      v i * r i ^ (1 - ϑ) * Lstar i ^ (-ϑ) * (L i - Lstar i) := by
    rw [e4]; field_simp
  rw [e6, e7] at h5
  linarith

/-- **Subsystems that are to last equally long (Proposition 5.9(c)).** Subsystem `i` charges `h i > 0` a round. The
shares that add up to `L₀` and last equally long are `L₀ h i / Σ h`; they last `L₀ / Σ h` rounds, as long as one
ledger that pays all the charges; and under every split some subsystem lasts no longer. -/
theorem equal_lifetimes (I : Finset κ) (hI : I.Nonempty) {h : κ → ℝ} (hh : ∀ i ∈ I, 0 < h i) {L₀ : ℝ} :
    (∀ L : κ → ℝ, ∑ i ∈ I, L i = L₀ → ((∃ τ, ∀ i ∈ I, L i / h i = τ) ↔ ∀ i ∈ I, L i = L₀ * h i / ∑ j ∈ I, h j)) ∧
      (∑ i ∈ I, L₀ * h i / ∑ j ∈ I, h j = L₀) ∧
      (∀ i ∈ I, L₀ * h i / (∑ j ∈ I, h j) / h i = L₀ / ∑ j ∈ I, h j) ∧
      ∀ L : κ → ℝ, ∑ i ∈ I, L i ≤ L₀ → ∃ i ∈ I, L i / h i ≤ L₀ / ∑ j ∈ I, h j := by
  have hH : 0 < ∑ j ∈ I, h j := sum_pos hh hI
  have hlast : ∀ i ∈ I, L₀ * h i / (∑ j ∈ I, h j) / h i = L₀ / ∑ j ∈ I, h j := fun i hi => by
    have := (hh i hi).ne'; field_simp
  refine ⟨fun L hL => ⟨?_, fun hall => ⟨L₀ / ∑ j ∈ I, h j, fun i hi => by rw [hall i hi, hlast i hi]⟩⟩, ?_, hlast,
    fun L hL => ?_⟩
  · rintro ⟨τ, hτ⟩ i hi
    have h1 : ∀ j ∈ I, L j = τ * h j := fun j hj => (div_eq_iff (hh j hj).ne').mp (hτ j hj)
    have h2 : L₀ = τ * ∑ j ∈ I, h j := by rw [← hL, mul_sum]; exact sum_congr rfl h1
    rw [h1 i hi, h2]; field_simp
  · rw [← sum_div, ← mul_sum, mul_div_assoc, div_self hH.ne', mul_one]
  · by_contra hc
    push Not at hc
    have h1 : ∑ i ∈ I, L₀ / (∑ j ∈ I, h j) * h i < ∑ i ∈ I, L i :=
      sum_lt_sum_of_nonempty hI fun i hi => (lt_div_iff₀ (hh i hi)).mp (hc i hi)
    rw [← mul_sum, div_mul_cancel₀ _ hH.ne'] at h1
    linarith

end Split

/-! ## 6. Splitting the allowance for rounds of service (Proposition 5.9(c)) -/

section Lifetimes
variable {κ : Type*}

/-- (definition) **The rounds of service of Proposition 8.9, read as a real number**: with the charge `C ζ^t` in round
`t` against an allowance `L`, `ln(1 + (ζ − 1) L/C) / ln ζ`. `lifetime_whole` shows that its whole part is the number
of rounds that fit. -/
noncomputable def lifetime (C ζ L : ℝ) : ℝ := Real.log (1 + (ζ - 1) * L / C) / Real.log ζ

/-- (helper) The threshold of a falling charge: below `C/(1 − ζ)` the number under the logarithm is positive. -/
theorem below_threshold {C ζ L : ℝ} (hC : 0 < C) (hζ1 : ζ < 1) :
    0 < 1 + (ζ - 1) * L / C ↔ L < C / (1 - ζ) := by
  have h : 1 + (ζ - 1) * L / C = 1 - (1 - ζ) * L / C := by ring
  rw [h, sub_pos, div_lt_one hC, lt_div_iff₀ (by linarith), mul_comm]

/-- **The rounds that fit (Propositions 5.9(c) and 8.9).** For `C > 0` and an allowance `L ≥ 0`, `T` rounds of charges
`C ζ^t` fit within `L` exactly when `T` is at most `lifetime C ζ L`: for charges that grow, `ζ > 1`, at every `L`; for
charges that fall, `0 ≤ ζ < 1`, at every `L` below `C/(1 − ζ)`. From `C/(1 − ζ)` on, a falling charge is served for
good, and below it not. -/
theorem lifetime_whole {C ζ L : ℝ} (hC : 0 < C) (hL : 0 ≤ L) :
    (1 < ζ → ∀ T : ℕ, ∑ t ∈ range T, C * ζ ^ t ≤ L ↔ (T : ℝ) ≤ lifetime C ζ L) ∧
      (0 ≤ ζ → ζ < 1 →
        (L < C / (1 - ζ) → ∀ T : ℕ, ∑ t ∈ range T, C * ζ ^ t ≤ L ↔ (T : ℝ) ≤ lifetime C ζ L) ∧
          ((∀ T : ℕ, ∑ t ∈ range T, C * ζ ^ t ≤ L) ↔ C / (1 - ζ) ≤ L)) := by
  refine ⟨fun hζ T => ?_, fun hζ0 hζ1 => ⟨fun hlt T => ?_, ?_⟩⟩
  · have hA : 0 < 1 + (ζ - 1) * L / C := by
      have : 0 ≤ (ζ - 1) * L / C := div_nonneg (mul_nonneg (by linarith) hL) hC.le
      linarith
    rw [Formulas.growth_sum_le_iff hC hζ, lifetime, le_div_iff₀ (Real.log_pos hζ), ← Real.log_pow,
      Real.log_le_log_iff (by positivity) hA]
  · have hA := (below_threshold hC hζ1).mpr hlt
    rcases hζ0.eq_or_lt with rfl | hζ0
    · rw [lifetime, Real.log_zero, div_zero]
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp [hL]
      · have h1 : C ≤ ∑ t ∈ range T, C * (0 : ℝ) ^ t := by
          have := single_le_sum (f := fun t : ℕ => C * (0 : ℝ) ^ t) (fun t _ => by positivity) (mem_range.mpr hT)
          simpa using this
        have h2 : (0 : ℝ) < T := by exact_mod_cast hT
        rw [sub_zero, div_one] at hlt
        constructor <;> intro h <;> linarith
    · rw [Formulas.decay_sum_le_iff hC hζ1, lifetime, le_div_iff_of_neg (Real.log_neg hζ0 hζ1), ← Real.log_pow,
        Real.log_le_log_iff hA (by positivity)]
      have h : 1 + (ζ - 1) * L / C = 1 - (1 - ζ) * L / C := by ring
      rw [h]
  · rw [Formulas.decay_forever_iff hC hζ0 hζ1, div_le_iff₀ (by linarith), mul_comm]

/-- (helper) The logarithm is concave. -/
theorem log_mix {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log u + b * Real.log v ≤ Real.log (a * u + b * v) := by
  simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 (x := u) (y := v) hu hv ha hb hab

/-- (helper) No allowance, no rounds. -/
theorem lifetime_zero (C ζ : ℝ) : lifetime C ζ 0 = 0 := by simp [lifetime]

/-- **Charges that grow give concave rounds (Proposition 5.9(c)).** For `C > 0` and `ζ > 1`, the rounds are concave in
the allowance `L ≥ 0`, and one more unit of allowance buys them at the rate `(ζ − 1) / ((C + (ζ − 1) L) ln ζ) > 0`. -/
theorem lifetime_growing {C ζ : ℝ} (hC : 0 < C) (hζ : 1 < ζ) :
    ConcaveOn ℝ (Set.Ici 0) (lifetime C ζ) ∧
      ∀ L, 0 ≤ L → HasDerivWithinAt (lifetime C ζ) ((ζ - 1) / ((C + (ζ - 1) * L) * Real.log ζ)) (Set.Ici 0) L ∧
        0 < (ζ - 1) / ((C + (ζ - 1) * L) * Real.log ζ) := by
  have hlog := Real.log_pos hζ
  have hA : ∀ L, 0 ≤ L → 0 < 1 + (ζ - 1) * L / C := fun L hL => by
    have : 0 ≤ (ζ - 1) * L / C := div_nonneg (mul_nonneg (by linarith) hL) hC.le
    linarith
  refine ⟨⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩, fun L hL => ⟨?_, ?_⟩⟩
  · have h := log_mix (hA x hx) (hA y hy) ha hb hab
    simp only [smul_eq_mul]
    have e : a * (1 + (ζ - 1) * x / C) + b * (1 + (ζ - 1) * y / C) = 1 + (ζ - 1) * (a * x + b * y) / C := by
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    rw [e] at h
    unfold lifetime
    calc _ = (a * Real.log (1 + (ζ - 1) * x / C) + b * Real.log (1 + (ζ - 1) * y / C)) / Real.log ζ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h hlog.le
  · have h1 : HasDerivAt (fun L => 1 + (ζ - 1) * L / C) ((ζ - 1) * 1 / C) L :=
      (((hasDerivAt_id L).const_mul (ζ - 1)).div_const C).const_add 1
    have h2 := (h1.log (hA L hL).ne').div_const (Real.log ζ)
    refine h2.hasDerivWithinAt.congr_deriv ?_
    have h3 : 0 < C + (ζ - 1) * L := by nlinarith [mul_nonneg (by linarith : 0 ≤ ζ - 1) hL]
    have h4 : 1 + (ζ - 1) * L / C = (C + (ζ - 1) * L) / C := by field_simp
    rw [h4]; field_simp
  · have : 0 < C + (ζ - 1) * L := by nlinarith [mul_nonneg (by linarith : 0 ≤ ζ - 1) hL]
    exact div_pos (by linarith) (mul_pos this hlog)

/-- **Growing charges: the split equalizes the marginal rounds (Proposition 5.9(c)).** Let each subsystem's charge be
`C i ζ i^t` with `C i > 0` and `ζ i > 1`. A split of `L₀` at which one more unit of allowance buys the same rate of
rounds `Λ` in every subsystem that has a share, and no more in one that has none, buys the most rounds in all. -/
theorem growing_split (I : Finset κ) {C ζ Lstar : κ → ℝ} {L₀ Λ : ℝ} (hΛ : 0 ≤ Λ) (hC : ∀ i ∈ I, 0 < C i)
    (hζ : ∀ i ∈ I, 1 < ζ i) (hpos : ∀ i ∈ I, 0 ≤ Lstar i) (hsum : ∑ i ∈ I, Lstar i = L₀)
    (h1 : ∀ i ∈ I, 0 < Lstar i → (ζ i - 1) / ((C i + (ζ i - 1) * Lstar i) * Real.log (ζ i)) = Λ)
    (h2 : ∀ i ∈ I, Lstar i = 0 → (ζ i - 1) / ((C i + (ζ i - 1) * Lstar i) * Real.log (ζ i)) ≤ Λ)
    (L : κ → ℝ) (hL : ∀ i ∈ I, 0 ≤ L i) (hLs : ∑ i ∈ I, L i ≤ L₀) :
    ∑ i ∈ I, lifetime (C i) (ζ i) (L i) ≤ ∑ i ∈ I, lifetime (C i) (ζ i) (Lstar i) := by
  exact equal_marginals_optimal I (fun i => lifetime (C i) (ζ i)) Lstar _ hΛ
    (fun i hi => (lifetime_growing (hC i hi) (hζ i hi)).1) hpos hsum
    (fun i hi => ((lifetime_growing (hC i hi) (hζ i hi)).2 _ (hpos i hi)).1) h1 h2 L hL hLs

/-- **Charges that fall give convex rounds (Proposition 5.9(c)).** For `C > 0` and `0 ≤ ζ < 1`, below the allowance
`C/(1 − ζ)` that serves for good the rounds are convex in the allowance, and at least `0`. -/
theorem lifetime_falling {C ζ : ℝ} (hC : 0 < C) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    ConvexOn ℝ (Set.Ico 0 (C / (1 - ζ))) (lifetime C ζ) ∧ ∀ L ∈ Set.Ico 0 (C / (1 - ζ)), 0 ≤ lifetime C ζ L := by
  have hlog : Real.log ζ ≤ 0 := Real.log_nonpos hζ0 hζ1.le
  refine ⟨⟨convex_Ico _ _, fun x hx y hy a b ha hb hab => ?_⟩, fun L hL => ?_⟩
  · have h := log_mix ((below_threshold hC hζ1).mpr hx.2) ((below_threshold hC hζ1).mpr hy.2) ha hb hab
    simp only [smul_eq_mul]
    have e : a * (1 + (ζ - 1) * x / C) + b * (1 + (ζ - 1) * y / C) = 1 + (ζ - 1) * (a * x + b * y) / C := by
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    rw [e] at h
    unfold lifetime
    calc _ ≤ (a * Real.log (1 + (ζ - 1) * x / C) + b * Real.log (1 + (ζ - 1) * y / C)) / Real.log ζ :=
        div_le_div_of_nonpos_of_le hlog h
      _ = _ := by ring
  · refine div_nonneg_of_nonpos (Real.log_nonpos ((below_threshold hC hζ1).mpr hL.2).le ?_) hlog
    have : (ζ - 1) * L / C ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hL.1) hC.le
    linarith

/-- **Convex values make the split a corner (Proposition 5.9(c)).** Let each `V i` be convex on allowances from `0` to
`R`, with `V i 0 = 0` and `V i R ≥ 0`. Giving all of `R` to a subsystem `j` with the largest `V j R` is at least as
good as any split of `R`; and so in whole rounds: the whole parts of any split's values add up to at most the whole
part of `V j R`. -/
theorem corner_optimal (I : Finset κ) (hI : I.Nonempty) (V : κ → ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hV : ∀ i ∈ I, ConvexOn ℝ (Set.Icc 0 R) (V i)) (h0 : ∀ i ∈ I, V i 0 = 0) (hpos : ∀ i ∈ I, 0 ≤ V i R) :
    ∃ j ∈ I, ∀ L : κ → ℝ, (∀ i ∈ I, 0 ≤ L i) → ∑ i ∈ I, L i ≤ R →
      ∑ i ∈ I, V i (L i) ≤ V j R ∧ ∑ i ∈ I, ⌊V i (L i)⌋ ≤ ⌊V j R⌋ := by
  obtain ⟨j, hj, hmax⟩ := I.exists_max_image (fun i => V i R) hI
  refine ⟨j, hj, fun L hL hLs => ?_⟩
  have hle : ∀ i ∈ I, L i ≤ R := fun i hi => (single_le_sum hL hi).trans hLs
  have key : ∑ i ∈ I, V i (L i) ≤ V j R := by
    rcases hR.eq_or_lt with rfl | hR
    · have : ∀ i ∈ I, V i (L i) = 0 := fun i hi => by
        rw [le_antisymm (hle i hi) (hL i hi), h0 i hi]
      rw [sum_congr rfl this, sum_const_zero]; exact hpos j hj
    have h1 : ∀ i ∈ I, V i (L i) ≤ L i / R * V j R := fun i hi => by
      have hs : 0 ≤ L i / R := div_nonneg (hL i hi) hR.le
      have hs1 : L i / R ≤ 1 := (div_le_one hR).mpr (hle i hi)
      have := (hV i hi).2 (x := R) (y := 0) ⟨hR.le, le_rfl⟩ ⟨le_rfl, hR.le⟩ hs (sub_nonneg.mpr hs1) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, h0 i hi, div_mul_cancel₀ _ hR.ne'] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hmax i hi) hs)
    calc _ ≤ ∑ i ∈ I, L i / R * V j R := sum_le_sum h1
      _ = (∑ i ∈ I, L i) / R * V j R := by rw [← sum_mul, ← sum_div]
      _ ≤ 1 * V j R := mul_le_mul_of_nonneg_right ((div_le_one hR).mpr hLs) (hpos j hj)
      _ = _ := one_mul _
  refine ⟨key, Int.le_floor.mpr ?_⟩
  push_cast
  exact (sum_le_sum fun i _ => Int.floor_le (V i (L i))).trans key

/-- **Falling charges: one subsystem up to its threshold before the next (Proposition 5.9(c)).** Each subsystem's
charge is `C i ζ i^t`, with `C i > 0` and `0 ≤ ζ i < 1`, and is served for good from the threshold `θ i = C i / (1 − ζ
i)` on. Take any split of `L₀`, let `G` be the subsystems that it serves for good, and suppose some are left. Put
those of `G` at their thresholds, which leaves `R`, at least what the split gives to the rest. Either `R` reaches the
threshold of one of the rest, which can then be served for good too; or all of `R` is best given to one subsystem `j`
of the rest: that buys at least as many rounds as the split does for the rest together, in real numbers and in whole
rounds. -/
theorem falling_split [DecidableEq κ] (I : Finset κ) {C ζ L : κ → ℝ} {L₀ : ℝ} (hC : ∀ i ∈ I, 0 < C i)
    (hζ0 : ∀ i ∈ I, 0 ≤ ζ i) (hζ1 : ∀ i ∈ I, ζ i < 1) (hL : ∀ i ∈ I, 0 ≤ L i) (hLs : ∑ i ∈ I, L i ≤ L₀)
    {G : Finset κ} (hGI : G ⊆ I) (hG : ∀ i ∈ I, i ∈ G ↔ C i / (1 - ζ i) ≤ L i) (hne : (I \ G).Nonempty) :
    let R := L₀ - ∑ i ∈ G, C i / (1 - ζ i)
    ∑ i ∈ I \ G, L i ≤ R ∧
      ((∃ j ∈ I \ G, C j / (1 - ζ j) ≤ R) ∨
        ∃ j ∈ I \ G, R < C j / (1 - ζ j) ∧
          ∑ i ∈ I \ G, lifetime (C i) (ζ i) (L i) ≤ lifetime (C j) (ζ j) R ∧
            ∑ i ∈ I \ G, ⌊lifetime (C i) (ζ i) (L i)⌋ ≤ ⌊lifetime (C j) (ζ j) R⌋) := by
  intro R
  have hsplit : ∑ i ∈ I \ G, L i + ∑ i ∈ G, L i = ∑ i ∈ I, L i := sum_sdiff hGI
  have hth : ∑ i ∈ G, C i / (1 - ζ i) ≤ ∑ i ∈ G, L i := sum_le_sum fun i hi => (hG i (hGI hi)).mp hi
  have hrest : ∑ i ∈ I \ G, L i ≤ R := by simp only [R]; linarith
  have hsub : ∀ i ∈ I \ G, i ∈ I := fun i hi => (mem_sdiff.mp hi).1
  have hR : 0 ≤ R := (sum_nonneg fun i hi => hL i (hsub i hi)).trans hrest
  refine ⟨hrest, ?_⟩
  by_cases h : ∃ j ∈ I \ G, C j / (1 - ζ j) ≤ R
  · exact Or.inl h
  push Not at h
  have hin : ∀ i ∈ I \ G, Set.Icc 0 R ⊆ Set.Ico 0 (C i / (1 - ζ i)) := fun i hi x hx => ⟨hx.1, hx.2.trans_lt (h i hi)⟩
  obtain ⟨j, hj, hbest⟩ := corner_optimal (I \ G) hne (fun i => lifetime (C i) (ζ i)) hR
    (fun i hi => (lifetime_falling (hC i (hsub i hi)) (hζ0 i (hsub i hi)) (hζ1 i (hsub i hi))).1.subset (hin i hi)
      (convex_Icc _ _))
    (fun i _ => lifetime_zero _ _)
    (fun i hi => (lifetime_falling (hC i (hsub i hi)) (hζ0 i (hsub i hi)) (hζ1 i (hsub i hi))).2 R
      (hin i hi ⟨hR, le_rfl⟩))
  exact Or.inr ⟨j, hj, h j hj, hbest L (fun i hi => hL i (hsub i hi)) hrest⟩

end Lifetimes

/-! ## 7. Values that are not concave (Proposition 5.9(d)) -/

section NotConcave
open scoped Pointwise

/-- (definition) What a subsystem reports: its frontier of value against allowance, over the finitely many options
`F`, an option `σ` taking the allowance `c σ` and giving the value `v σ`. Less allowance and more value are better. -/
def report {α : Type*} (F : Finset α) (c v : α → ℝ) : Set (ℝ × ℝᵒᵈ) :=
  Decompose.front ((fun σ => (c σ, OrderDual.toDual (v σ))) '' (F : Set α))

/-- (helper) The frontier of a sum may be taken from the frontiers of its parts. -/
theorem front_sum_fronts {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] (l : List (Set M))
    (hl : ∀ A ∈ l, A.Finite) : Decompose.front (l.map Decompose.front).sum = Decompose.front l.sum := by
  induction l with
  | nil => rfl
  | cons A l ih =>
    have hl' : ∀ B ∈ l, B.Finite := fun B hB => hl B (by simp [hB])
    have hfin : (l.map Decompose.front).sum.Finite := by
      refine Decompose.sum_finite _ fun B hB => ?_
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
      exact (hl' C hC).subset fun x hx => hx.1
    rw [List.map_cons, List.sum_cons, List.sum_cons, Decompose.front_add_left (hl A (by simp)),
      ← Decompose.front_add_right A hfin, ih hl', Decompose.front_add_right A (Decompose.sum_finite l hl')]

/-- **The best split is read off the merged frontiers (Proposition 5.9(d)).** Each subsystem `i` has finitely many
options `F i`, an option taking an allowance and giving a value, and reports its frontier. Merge the reports, one
after another. Every point of the merged frontier is the total allowance and the total value of some choice of an
option for each subsystem; and for every choice within `L₀` some point of the merged frontier within `L₀` has at least
its value. So the point of greatest value within `L₀` is the best split, with nothing asked of the values. -/
theorem best_split_merged {κ α : Type*} [Nonempty α] (I : Finset κ) (F : κ → Finset α) (c v : κ → α → ℝ) (L₀ : ℝ) :
    let M := Decompose.mergeAll (I.toList.map fun i => report (F i) (c i) (v i))
    (∀ p ∈ M, ∃ σ : κ → α, (∀ i ∈ I, σ i ∈ F i) ∧ ∑ i ∈ I, c i (σ i) = p.1 ∧
        ∑ i ∈ I, v i (σ i) = OrderDual.ofDual p.2) ∧
      ∀ σ : κ → α, (∀ i ∈ I, σ i ∈ F i) → ∑ i ∈ I, c i (σ i) ≤ L₀ →
        ∃ p ∈ M, p.1 ≤ L₀ ∧ ∑ i ∈ I, v i (σ i) ≤ OrderDual.ofDual p.2 := by
  classical
  intro M
  set S : κ → Set (ℝ × ℝᵒᵈ) := fun i => (fun σ => (c i σ, OrderDual.toDual (v i σ))) '' (F i : Set α) with hS
  have hSfin : ∀ i, (S i).Finite := fun i => (F i).finite_toSet.image _
  have hfin : ∀ A ∈ I.toList.map S, A.Finite := fun A hA => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
    exact hSfin i
  have hM : M = Decompose.front (∑ i ∈ I, S i) := by
    have h1 : (I.toList.map fun i => report (F i) (c i) (v i)) = (I.toList.map S).map Decompose.front := by
      rw [List.map_map]; rfl
    have h2 : ∀ A ∈ (I.toList.map S).map Decompose.front, A.Finite := fun A hA => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
      exact (hfin B hB).subset fun x hx => hx.1
    simp only [M]
    rw [h1, Decompose.mergeAll_eq _ h2, front_sum_fronts _ hfin, sum_map_toList]
  have hsumfin : (∑ i ∈ I, S i).Finite := by
    rw [← sum_map_toList]; exact Decompose.sum_finite _ hfin
  -- the total of a choice is a point of the sum
  have hmk : ∀ σ : κ → α, ∑ i ∈ I, (c i (σ i), OrderDual.toDual (v i (σ i))) =
      (∑ i ∈ I, c i (σ i), OrderDual.toDual (∑ i ∈ I, v i (σ i))) := fun σ => by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum]; rfl
  refine ⟨fun p hp => ?_, fun σ hσ hc => ?_⟩
  · rw [hM] at hp
    obtain ⟨g, hg, hgp⟩ := (Set.mem_finsetSum _ _ _).mp hp.1
    have hg' : ∀ i, i ∈ I → ∃ s, s ∈ (F i : Set α) ∧ (c i s, OrderDual.toDual (v i s)) = g i := fun i hi => hg hi
    choose! σ hσ hσg using hg'
    have h1 : p = (∑ i ∈ I, c i (σ i), OrderDual.toDual (∑ i ∈ I, v i (σ i))) := by
      rw [← hgp, ← hmk]
      exact (sum_congr rfl fun i hi => (hσg i hi)).symm
    exact ⟨σ, fun i hi => hσ i hi, by rw [h1], by rw [h1]; rfl⟩
  · have hmem : (∑ i ∈ I, c i (σ i), OrderDual.toDual (∑ i ∈ I, v i (σ i))) ∈ ∑ i ∈ I, S i := by
      rw [← hmk]
      exact (Set.mem_finsetSum _ _ _).mpr ⟨_, fun {i} hi => ⟨σ i, hσ i hi, rfl⟩, rfl⟩
    obtain ⟨p, hp, hle⟩ := (Decompose.front_covers hsumfin).2 _ hmem
    rw [hM]
    exact ⟨p, hp, hle.1.trans hc, hle.2⟩

variable {α : Type*} {F : Finset α} {c : α → ℝ}

/-- (definition) **The concave hull of a subsystem's value** at the allowance `L`: the greatest average value over
lotteries of its options whose average allowance is within `L`. -/
noncomputable def valueHull (F : Finset α) (c v : α → ℝ) (L : ℝ) : ℝ := -hull F c (fun σ => -v σ) L

/-- (definition) **Adjacent vertices** of a hull: two vertices with none between. -/
def Adjacent (F : Finset α) (c Φ : α → ℝ) (x y : ℝ) : Prop :=
  x < y ∧ Vertex F c Φ x ∧ Vertex F c Φ y ∧ ∀ t ∈ Set.Ioo x y, ¬Vertex F c Φ t

/-- (helper) Two options that one price supports have no vertex strictly between them. -/
theorem no_vertex_between {Φ : α → ℝ} {υ : ℝ} {a b : α} (hυ : 0 ≤ υ) (ha : Supported F c Φ υ a)
    (hb : Supported F c Φ υ b) : ∀ t ∈ Set.Ioo (c a) (c b), ¬Vertex F c Φ t := by
  rintro t ⟨h1, h2⟩ hv
  obtain ⟨ea, pa⟩ := ((supported_iff ha.1).2 υ hυ).mp ha
  have hab : Φ b = Φ a - υ * (c b - c a) := by linarith [ha.2 b hb.1, hb.2 a ha.1]
  have hda : c a ∈ budgets F c := ⟨a, ha.1, le_rfl⟩
  have hdb : c b ∈ budgets F c := ⟨b, hb.1, le_rfl⟩
  have hdt : t ∈ budgets F c := budgets_mono hda h1.le
  have hd : 0 < c b - c a := by linarith
  have k1 : 0 < (c b - t) / (c b - c a) := div_pos (by linarith) hd
  have k2 : 0 < (t - c a) / (c b - c a) := div_pos (by linarith) hd
  have k3 : (c b - t) / (c b - c a) + (t - c a) / (c b - c a) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hd.ne']; ring
  have h8 : (c b - t) / (c b - c a) * c a + (t - c a) / (c b - c a) * c b = t := by field_simp; ring
  have h9 : (c b - t) / (c b - c a) * Φ a + (t - c a) / (c b - c a) * Φ b = Φ a - υ * (t - c a) := by
    rw [hab]; field_simp; ring
  have h10 : hull F c Φ t = Φ a - υ * (t - c a) := by
    refine le_antisymm ?_ (ea ▸ pa.2 t hdt)
    have h7 := (hull_convex F c Φ).1.2 hda hdb k1.le k2.le k3
    simp only [smul_eq_mul] at h7
    rw [h8] at h7
    have hub := hull_le_bound (c := c) (Φ := Φ) hb.1 le_rfl
    rw [← ea] at h7
    calc hull F c Φ t ≤ _ := h7
      _ ≤ (c b - t) / (c b - c a) * Φ a + (t - c a) / (c b - c a) * Φ b := by
        linarith [mul_le_mul_of_nonneg_left hub k2.le]
      _ = _ := h9
  have := (mem_extremePoints.mp hv).2 (c a, Φ a) ⟨hda, hull_le_bound ha.1 le_rfl⟩ (c b, Φ b)
    ⟨hdb, hull_le_bound hb.1 le_rfl⟩ ⟨_, _, k1, k2, k3, by
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; rw [h8, h9, h10]⟩
  have h11 : c a = t := congrArg Prod.fst this.1
  linarith

/-- (helper) At each price, the supported options of least and of greatest allowance are at vertices, with no vertex
between. -/
theorem ends_of_price (hF : F.Nonempty) (Φ : α → ℝ) {υ : ℝ} (hυ : 0 ≤ υ) :
    ∃ a b, Supported F c Φ υ a ∧ Supported F c Φ υ b ∧ (∀ σ, Supported F c Φ υ σ → c a ≤ c σ ∧ c σ ≤ c b) ∧
      Vertex F c Φ (c a) ∧ (0 < υ → Vertex F c Φ (c b)) := by
  classical
  obtain ⟨σ₀, hσ₀, hmin⟩ := F.exists_min_image (fun σ => Φ σ + υ * c σ) hF
  have hne : (F.filter fun σ => Supported F c Φ υ σ).Nonempty := ⟨σ₀, mem_filter.mpr ⟨hσ₀, hσ₀, hmin⟩⟩
  obtain ⟨a, haA, hamin⟩ := exists_min_image _ c hne
  obtain ⟨b, hbA, hbmax⟩ := exists_max_image _ c hne
  have ha := (mem_filter.mp haA).2
  have hb := (mem_filter.mp hbA).2
  have h1 : ∀ σ, Supported F c Φ υ σ → c a ≤ c σ := fun σ h => hamin σ (mem_filter.mpr ⟨h.1, h⟩)
  have h2 : ∀ σ, Supported F c Φ υ σ → c σ ≤ c b := fun σ h => hbmax σ (mem_filter.mpr ⟨h.1, h⟩)
  exact ⟨a, b, ha, hb, fun σ h => ⟨h1 σ h, h2 σ h⟩, vertex_of_least hυ ha h1, fun hpos => vertex_of_greatest hpos hb h2⟩

variable {κ : Type*} [Fintype κ]

/-- (helper) A choice for all subsystems that a price supports is, subsystem by subsystem, one that it supports. -/
theorem supported_parts [DecidableEq κ] {F : κ → Finset α} {c Φ : κ → α → ℝ} {υ : ℝ} {a : κ → α}
    (ha : Supported (Fintype.piFinset F) (fun σ => ∑ i, c i (σ i)) (fun σ => ∑ i, Φ i (σ i)) υ a) (i : κ) :
    Supported (F i) (c i) (Φ i) υ (a i) := by
  have haF := Fintype.mem_piFinset.mp ha.1
  refine ⟨haF i, fun ρ hρ => ?_⟩
  have hmem : Function.update a i ρ ∈ Fintype.piFinset F := Fintype.mem_piFinset.mpr fun j => by
    rcases eq_or_ne j i with rfl | h
    · rw [Function.update_self]; exact hρ
    · rw [Function.update_of_ne h]; exact haF j
  have h := ha.2 _ hmem
  have hup : ∀ f : κ → α → ℝ, ∑ j, f j (Function.update a i ρ j) = ∑ j, f j (a j) - f i (a i) + f i ρ := by
    intro f
    rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun j => f j (a j)) (mem_univ i),
      Function.update_self]
    have : ∑ j ∈ univ.erase i, f j (Function.update a i ρ j) = ∑ j ∈ univ.erase i, f j (a j) :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [this]; ring
  simp only at h
  rw [hup, hup] at h
  linarith

/-- **The rule of (b) on the concave hulls (Proposition 5.9(d)).** Each subsystem `i` has finitely many options `F i`,
an option `σ` taking the allowance `c i σ` and giving the value `v i σ`, and some choice of one option each is within
`L₀`. Then there is a price `Λ ≥ 0` of the allowance, the same in every subsystem, and a choice `σ` of one option
each, within `L₀`, such that every `σ i` gives the most value less `Λ` times its allowance and lies at a vertex of its
subsystem's concave hull, and such that no split of `L₀` over the concave hulls, and so no split over the values
themselves, gives more than its total value by more than `Δ`. Here `Δ` is `0` or the rise in value between two
adjacent vertices of one subsystem's hull, from its `σ j` to the next. -/
theorem hull_rule (F : κ → Finset α) (c v : κ → α → ℝ) {L₀ : ℝ}
    (hfeas : ∃ σ : κ → α, (∀ i, σ i ∈ F i) ∧ ∑ i, c i (σ i) ≤ L₀) :
    ∃ Λ, 0 ≤ Λ ∧ ∃ σ : κ → α, ∑ i, c i (σ i) ≤ L₀ ∧
      (∀ i, σ i ∈ F i ∧ (∀ ρ ∈ F i, v i ρ - Λ * c i ρ ≤ v i (σ i) - Λ * c i (σ i)) ∧
        Vertex (F i) (c i) (fun ρ => -v i ρ) (c i (σ i))) ∧
      ∃ Δ, (Δ = 0 ∨ ∃ j, ∃ b ∈ F j, Adjacent (F j) (c j) (fun ρ => -v j ρ) (c j (σ j)) (c j b) ∧
          Δ = v j b - v j (σ j)) ∧
        (∀ L : κ → ℝ, (∀ i, L i ∈ budgets (F i) (c i)) → ∑ i, L i ≤ L₀ →
          ∑ i, valueHull (F i) (c i) (v i) (L i) ≤ ∑ i, v i (σ i) + Δ) ∧
        ∀ ρ : κ → α, (∀ i, ρ i ∈ F i) → ∑ i, c i (ρ i) ≤ L₀ → ∑ i, v i (ρ i) ≤ ∑ i, v i (σ i) + Δ := by
  classical
  obtain ⟨σ₀, hσ₀, hc₀⟩ := hfeas
  have hF : ∀ i, (F i).Nonempty := fun i => ⟨σ₀ i, hσ₀ i⟩
  set Φ : κ → α → ℝ := fun i ρ => -v i ρ with hΦ
  have hB : L₀ ∈ budgets (Fintype.piFinset F) (fun σ => ∑ i, c i (σ i)) :=
    ⟨σ₀, Fintype.mem_piFinset.mpr hσ₀, hc₀⟩
  -- a price at which the choices of least and of greatest allowance lie on either side of the allowance
  obtain ⟨Λ, hΛ, hsides⟩ : ∃ Λ, 0 ≤ Λ ∧ ∃ a b : κ → α, (∀ i, Supported (F i) (c i) (Φ i) Λ (a i)) ∧
      (∀ i, Supported (F i) (c i) (Φ i) Λ (b i)) ∧ ∑ i, c i (a i) ≤ L₀ ∧ (Λ = 0 ∨ L₀ ≤ ∑ i, c i (b i)) := by
    obtain ⟨υ, hυ, h | h⟩ := vertices_either_side (Φ := fun σ => ∑ i, Φ i (σ i)) hB
    · obtain ⟨a, ha, _, h1, h2, _⟩ := h
      exact ⟨υ, hυ.1, a, a, supported_parts ha, supported_parts ha, h1, h2.symm.imp_right fun h => h.ge⟩
    · obtain ⟨a, b, _, _, ha, hb, _, _, h1, h2, _⟩ := h
      exact ⟨υ, hυ.1, a, b, supported_parts ha, supported_parts hb, h1.le, Or.inr h2.le⟩
  obtain ⟨a₀, b₀, ha₀, hb₀, hle, hge⟩ := hsides
  choose a b ha hb hab hva hvb using fun i => ends_of_price (c := c i) (hF i) (Φ i) hΛ
  have hale : ∑ i, c i (a i) ≤ L₀ := (sum_le_sum fun i _ => (hab i _ (ha₀ i)).1).trans hle
  have hbge : Λ = 0 ∨ L₀ ≤ ∑ i, c i (b i) :=
    hge.imp_right fun h => h.trans (sum_le_sum fun i _ => (hab i _ (hb₀ i)).2)
  -- a supported choice is as good as any split, up to the price of what it leaves
  have hdual : ∀ σ : κ → α, (∀ i, Supported (F i) (c i) (Φ i) Λ (σ i)) → ∀ L : κ → ℝ,
      (∀ i, L i ∈ budgets (F i) (c i)) → ∑ i, L i ≤ L₀ →
        ∑ i, valueHull (F i) (c i) (v i) (L i) ≤ ∑ i, v i (σ i) + Λ * (L₀ - ∑ i, c i (σ i)) := by
    intro σ hσ L hL hLs
    have h1 : ∀ i, valueHull (F i) (c i) (v i) (L i) ≤ v i (σ i) + Λ * (L i - c i (σ i)) := by
      intro i
      obtain ⟨e, p⟩ := ((supported_iff (hσ i).1).2 Λ hΛ).mp (hσ i)
      have := p.2 (L i) (hL i)
      rw [← e] at this
      simp only [hΦ] at this
      unfold valueHull
      linarith
    calc _ ≤ ∑ i, (v i (σ i) + Λ * (L i - c i (σ i))) := sum_le_sum fun i _ => h1 i
      _ = ∑ i, v i (σ i) + Λ * (∑ i, L i - ∑ i, c i (σ i)) := by
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hLs hΛ]
  -- the values themselves are below their hulls
  have hself : ∀ (σ : κ → α) (Δ : ℝ), (∀ L : κ → ℝ, (∀ i, L i ∈ budgets (F i) (c i)) → ∑ i, L i ≤ L₀ →
      ∑ i, valueHull (F i) (c i) (v i) (L i) ≤ ∑ i, v i (σ i) + Δ) → ∀ ρ : κ → α, (∀ i, ρ i ∈ F i) →
        ∑ i, c i (ρ i) ≤ L₀ → ∑ i, v i (ρ i) ≤ ∑ i, v i (σ i) + Δ := by
    intro σ Δ h ρ hρ hc
    refine le_trans (sum_le_sum fun i _ => ?_) (h (fun i => c i (ρ i)) (fun i => ⟨ρ i, hρ i, le_rfl⟩) hc)
    have := hull_le_bound (c := c i) (Φ := Φ i) (hρ i) le_rfl
    unfold valueHull
    simp only [hΦ] at this
    linarith
  have hopt : ∀ i ρ, Supported (F i) (c i) (Φ i) Λ ρ → ∀ ρ' ∈ F i, v i ρ' - Λ * c i ρ' ≤ v i ρ - Λ * c i ρ := by
    intro i ρ h ρ' hρ'
    have := h.2 ρ' hρ'
    simp only [hΦ] at this
    linarith
  rcases hΛ.eq_or_lt with h0 | hpos
  · refine ⟨Λ, hΛ, a, hale, fun i => ⟨(ha i).1, hopt i _ (ha i), hva i⟩, 0, Or.inl rfl, ?_⟩
    have h : ∀ L : κ → ℝ, (∀ i, L i ∈ budgets (F i) (c i)) → ∑ i, L i ≤ L₀ →
        ∑ i, valueHull (F i) (c i) (v i) (L i) ≤ ∑ i, v i (a i) + 0 := fun L hL hLs => by
      have := hdual a ha L hL hLs
      rwa [← h0, zero_mul] at this
    exact ⟨h, hself a 0 h⟩
  -- put as many subsystems as fit at the greater of their two vertices
  set pick : Finset κ → κ → α := fun S i => if i ∈ S then b i else a i with hpick
  have hpickS : ∀ S i, Supported (F i) (c i) (Φ i) Λ (pick S i) := fun S i => by
    simp only [hpick]; split_ifs; exacts [hb i, ha i]
  have hpickV : ∀ S i, Vertex (F i) (c i) (Φ i) (c i (pick S i)) := fun S i => by
    simp only [hpick]; split_ifs; exacts [hvb i hpos, hva i]
  obtain ⟨S, hS, hmax⟩ := (univ.filter fun S : Finset κ => ∑ i, c i (pick S i) ≤ L₀).exists_max_image card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simpa [hpick] using hale⟩⟩
  have hSle := (mem_filter.mp hS).2
  refine ⟨Λ, hΛ, pick S, hSle, fun i => ⟨(hpickS S i).1, hopt i _ (hpickS S i), hpickV S i⟩, ?_⟩
  by_cases hall : S = univ
  · refine ⟨0, Or.inl rfl, ?_⟩
    have hbeq : ∑ i, c i (pick S i) = L₀ := le_antisymm hSle (by
      have := hbge.resolve_left hpos.ne'
      simpa [hpick, hall] using this)
    have h : ∀ L : κ → ℝ, (∀ i, L i ∈ budgets (F i) (c i)) → ∑ i, L i ≤ L₀ →
        ∑ i, valueHull (F i) (c i) (v i) (L i) ≤ ∑ i, v i (pick S i) + 0 := fun L hL hLs => by
      have := hdual _ (hpickS S) L hL hLs
      rwa [hbeq, sub_self, mul_zero] at this
    exact ⟨h, hself _ 0 h⟩
  · obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
      by_contra h; push Not at h; exact hall (eq_univ_iff_forall.mpr h)
    have hover : L₀ < ∑ i, c i (pick (insert j S) i) := by
      by_contra h
      have := hmax _ (mem_filter.mpr ⟨mem_univ _, not_lt.mp h⟩)
      rw [card_insert_of_notMem hj] at this
      omega
    have hstep : ∑ i, c i (pick (insert j S) i) = ∑ i, c i (pick S i) + (c j (b j) - c j (a j)) := by
      rw [← add_sum_erase univ _ (mem_univ j), ← add_sum_erase univ (fun i => c i (pick S i)) (mem_univ j)]
      have h1 : ∑ i ∈ univ.erase j, c i (pick (insert j S) i) = ∑ i ∈ univ.erase j, c i (pick S i) :=
        sum_congr rfl fun i hi => by simp [hpick, mem_insert, ne_of_mem_erase hi]
      have h2 : pick (insert j S) j = b j := by simp [hpick]
      have h3 : pick S j = a j := by simp [hpick, hj]
      rw [h1, h2, h3]; ring
    have hpj : pick S j = a j := by simp [hpick, hj]
    have hlt : c j (a j) < c j (b j) := by linarith
    have hrise : v j (b j) - v j (a j) = Λ * (c j (b j) - c j (a j)) := by
      have h1 := hopt j _ (ha j) _ (hb j).1
      have h2 := hopt j _ (hb j) _ (ha j).1
      linarith
    refine ⟨v j (b j) - v j (a j), Or.inr ⟨j, b j, (hb j).1, ?_, by rw [hpj]⟩, ?_⟩
    · rw [hpj]
      exact ⟨hlt, hva j, hvb j hpos, no_vertex_between hΛ (ha j) (hb j)⟩
    · have h : ∀ L : κ → ℝ, (∀ i, L i ∈ budgets (F i) (c i)) → ∑ i, L i ≤ L₀ →
          ∑ i, valueHull (F i) (c i) (v i) (L i) ≤ ∑ i, v i (pick S i) + (v j (b j) - v j (a j)) := fun L hL hLs => by
        have h1 := hdual _ (hpickS S) L hL hLs
        have h2 : Λ * (L₀ - ∑ i, c i (pick S i)) ≤ Λ * (c j (b j) - c j (a j)) :=
          mul_le_mul_of_nonneg_left (by linarith) hΛ
        rw [hrise]; linarith
      exact ⟨h, hself _ _ h⟩

/-- **Under growing charges, adjacent vertices differ by one round (Proposition 5.9(d)).** Let the options be `0` to
`N` whole rounds, `T` rounds taking the allowance `∑_{t<T} h t`, with charges `h t > 0` that grow each round. Every
number of rounds is at a vertex of the hull of rounds against allowance, and so adjacent vertices differ by one round.
-/
theorem growing_vertices {h : ℕ → ℝ} (h0 : 0 < h 0) (hgrow : StrictMono h) (N : ℕ) :
    let c : ℕ → ℝ := fun T => ∑ t ∈ range T, h t
    (∀ T ∈ range (N + 1), Vertex (range (N + 1)) c (fun T => -(T : ℝ)) (c T)) ∧
      ∀ T ∈ range (N + 1), ∀ T' ∈ range (N + 1),
        Adjacent (range (N + 1)) c (fun T => -(T : ℝ)) (c T) (c T') → T' = T + 1 := by
  intro c
  have hpos : ∀ t, 0 < h t := fun t => h0.trans_le (hgrow.monotone (Nat.zero_le t))
  have hcm : StrictMono c := strictMono_nat_of_lt_succ fun T => by
    simp only [c, sum_range_succ]; linarith [hpos T]
  have hvert : ∀ T ∈ range (N + 1), Vertex (range (N + 1)) c (fun T => -(T : ℝ)) (c T) := by
    intro T hT
    -- a price strictly between the values of a unit of allowance in the last round and in the next
    obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m, 0 < m ∧ m < h T ∧ ∀ t < T, h t < m := by
      rcases Nat.eq_zero_or_pos T with rfl | hT0
      · exact ⟨h 0 / 2, by linarith, by linarith, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
      · obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
        have := hgrow (Nat.lt_succ_self S)
        exact ⟨(h S + h (S + 1)) / 2, by linarith [hpos S, hpos (S + 1)], by linarith,
          fun t ht => by linarith [hgrow.monotone (Nat.le_of_lt_succ ht)]⟩
    have hup : ∀ k, m * k ≤ c (T + k) - c T ∧ (0 < k → m * k < c (T + k) - c T) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have e : c (T + (k + 1)) = c (T + k) + h (T + k) := by simp only [c, ← add_assoc, sum_range_succ]
        have : h T ≤ h (T + k) := hgrow.monotone (Nat.le_add_right T k)
        rw [e]; push_cast
        constructor
        · linarith [ih.1]
        · intro _; linarith [ih.1]
    have hdown : ∀ S k, S + k = T → c T - c S ≤ m * k ∧ (0 < k → c T - c S < m * k) := by
      intro S k
      induction k generalizing S with
      | zero => rintro rfl; simp
      | succ k ih =>
        intro hS
        have e : c (S + 1) = c S + h S := by simp only [c, sum_range_succ]
        have h1 := (ih (S + 1) (by omega)).1
        have h2 := hm2 S (by omega)
        push_cast
        constructor
        · linarith
        · intro _; linarith
    have hstrict : ∀ S, S ≠ T → -(T : ℝ) + m⁻¹ * c T < -(S : ℝ) + m⁻¹ * c S := by
      intro S hS
      have key : (S : ℝ) - T < m⁻¹ * (c S - c T) := by
        rw [inv_mul_eq_div, lt_div_iff₀ hm0]
        rcases lt_or_gt_of_ne hS with hlt | hlt
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
          have := (hdown S (k + 1) (by omega)).2 (Nat.succ_pos k)
          push_cast at this ⊢; linarith
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
          have := (hup (k + 1)).2 (Nat.succ_pos k)
          rw [← add_assoc] at this
          push_cast at this ⊢; linarith
      linarith
    have hsup : Supported (range (N + 1)) c (fun T => -(T : ℝ)) m⁻¹ T := ⟨hT, fun S _ => by
      rcases eq_or_ne S T with rfl | hne
      · exact le_rfl
      · exact (hstrict S hne).le⟩
    refine vertex_of_least (inv_nonneg.mpr hm0.le) hsup fun S hS => ?_
    rcases eq_or_ne S T with rfl | hne
    · exact le_rfl
    · exact absurd (hS.2 T hT) (not_le.mpr (hstrict S hne))
  refine ⟨hvert, fun T hT T' hT' hadj => ?_⟩
  obtain ⟨hlt, _, _, hnone⟩ := hadj
  have h1 : T < T' := hcm.lt_iff_lt.mp hlt
  by_contra hne
  have h2 : T + 1 < T' := by omega
  refine hnone (c (T + 1)) ⟨hcm (Nat.lt_succ_self T), hcm h2⟩ (hvert (T + 1) (mem_range.mpr ?_))
  have := mem_range.mp hT'
  omega

/-- **Growing charges in whole rounds: the rule loses at most one round (Proposition 5.9(c), (d)).** Subsystem `i`
charges `h i t > 0` in round `t`, more each round. There is a price `Λ ≥ 0` of the allowance, and there are whole
numbers of rounds `T i` whose charges fit `L₀ ≥ 0`, each the most rounds less `Λ` times their charges for its
subsystem, such that no whole numbers of rounds whose charges fit `L₀` add up to more than one round more. -/
theorem growing_rounds_lose_one {h : κ → ℕ → ℝ} (h0 : ∀ i, 0 < h i 0) (hgrow : ∀ i, StrictMono (h i)) {L₀ : ℝ}
    (hL₀ : 0 ≤ L₀) :
    ∃ Λ, 0 ≤ Λ ∧ ∃ T : κ → ℕ, ∑ i, ∑ t ∈ range (T i), h i t ≤ L₀ ∧
      (∀ i, ∀ S : ℕ, ∑ t ∈ range S, h i t ≤ L₀ →
        (S : ℝ) - Λ * ∑ t ∈ range S, h i t ≤ T i - Λ * ∑ t ∈ range (T i), h i t) ∧
      ∀ S : κ → ℕ, ∑ i, ∑ t ∈ range (S i), h i t ≤ L₀ → ∑ i, S i ≤ ∑ i, T i + 1 := by
  set c : κ → ℕ → ℝ := fun i T => ∑ t ∈ range T, h i t with hc
  have hpos : ∀ i t, 0 < h i t := fun i t => (h0 i).trans_le ((hgrow i).monotone (Nat.zero_le t))
  have hc0 : ∀ i S, 0 ≤ c i S := fun i S => sum_nonneg fun t _ => (hpos i t).le
  set N : κ → ℕ := fun i => ⌈L₀ / h i 0⌉₊ with hN
  have hfit : ∀ i S, c i S ≤ L₀ → S ∈ range (N i + 1) := by
    intro i S hS
    have h1 : (S : ℝ) * h i 0 ≤ c i S := by
      calc (S : ℝ) * h i 0 = ∑ _t ∈ range S, h i 0 := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun t _ => (hgrow i).monotone (Nat.zero_le t)
    have h2 : (S : ℝ) ≤ L₀ / h i 0 := (le_div_iff₀ (h0 i)).mpr (h1.trans hS)
    have h3 : (S : ℝ) ≤ N i := h2.trans (Nat.le_ceil _)
    exact mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast h3))
  obtain ⟨Λ, hΛ, T, hT, hTi, Δ, hΔ, _, hbest⟩ := hull_rule (fun i => range (N i + 1)) c (fun _ T => (T : ℝ))
    (L₀ := L₀) ⟨fun _ => 0, fun i => mem_range.mpr (Nat.succ_pos _), by simpa [hc] using hL₀⟩
  refine ⟨Λ, hΛ, T, hT, fun i S hS => (hTi i).2.1 S (hfit i S hS), fun S hS => ?_⟩
  have h1 := hbest S (fun i => hfit i (S i)
    ((single_le_sum (f := fun i => c i (S i)) (fun j _ => hc0 j _) (mem_univ i)).trans hS)) hS
  have h2 : Δ ≤ 1 := by
    rcases hΔ with rfl | ⟨j, b, hb, hadj, rfl⟩
    · exact zero_le_one
    · have := (growing_vertices (h0 j) (hgrow j) (N j)).2 (T j) (hTi j).1 b hb hadj
      rw [this]; push_cast; linarith
  have h3 : ((∑ i, S i : ℕ) : ℝ) ≤ ((∑ i, T i + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast h3

end NotConcave

/-! ## 8. Moving allowance that is unspent (Proposition 5.9(e)) -/

section Moving
open MeasureTheory
open scoped ENNReal NNReal

variable {Ω ι : Type*}

/-- **An allotment chosen on the certificate's own information is covered (Proposition 5.9(e)).** Let `H x` be the
harm event of a round at the allotment `x`, larger at a larger one, and let the certificate cover each allotment fixed
in advance on the information `𝓕`: on every event `A` that `𝓕` contains, the harm while the certificate `G` holds has
chance at most `x μ(A)`, which is to say its chance given `𝓕` is at most `x`. Then an allotment `a` that depends on
the path, and is measurable in `𝓕`, is covered too: on every such `A` the harm has chance at most the mean of `a` over
`A`. -/
theorem chosen_allotment_covered {𝓕 mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h𝓕 : 𝓕 ≤ mΩ) {H : ℝ≥0 → Set Ω} {G : Set Ω} (hH : Monotone H)
    (hcert : ∀ x A, MeasurableSet[𝓕] A → μ (A ∩ (H x ∩ G)) ≤ x * μ A) {a : Ω → ℝ≥0} (ha : Measurable[𝓕] a)
    {A : Set Ω} (hA : MeasurableSet[𝓕] A) :
    μ (A ∩ ({ω | ω ∈ H (a ω)} ∩ G)) ≤ ∫⁻ ω in A, a ω ∂μ := by
  have ham : Measurable a := ha.mono h𝓕 le_rfl
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  have hn0 : (0 : ℝ≥0) < n := (inv_pos.mpr hε).trans hn
  have hnε : (n : ℝ≥0)⁻¹ ≤ ε := by
    rw [inv_le_comm₀ hn0 hε]; exact hn.le
  -- the paths by the allotment, rounded down to a multiple of `1/n`
  set B : ℕ → Set Ω := fun k => A ∩ {ω | ⌊a ω * n⌋₊ = k} with hB
  have hBm : ∀ k, MeasurableSet[𝓕] (B k) := fun k => by
    refine MeasurableSet.inter hA ?_
    have h1 : Measurable[𝓕] fun ω => ⌊a ω * n⌋₊ := Nat.measurable_floor.comp (ha.mul_const _)
    exact h1 (measurableSet_singleton k)
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro k l hkl
    refine Set.disjoint_left.mpr fun ω h1 h2 => hkl ?_
    exact h1.2.symm.trans h2.2
  have hunion : ⋃ k, B k = A := by
    ext ω
    simp only [hB, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
  have hsub : A ∩ ({ω | ω ∈ H (a ω)} ∩ G) ⊆ ⋃ k : ℕ, B k ∩ (H ((k + 1) / n) ∩ G) := by
    rintro ω ⟨h1, h2, h3⟩
    refine Set.mem_iUnion.mpr ⟨⌊a ω * n⌋₊, ⟨h1, rfl⟩, hH ?_ h2, h3⟩
    rw [le_div_iff₀ hn0]
    exact (Nat.lt_floor_add_one _).le
  have hpart : ∀ k : ℕ, (((k + 1) / n : ℝ≥0) : ℝ≥0∞) * μ (B k) ≤ ∫⁻ ω in B k, (a ω + ε) ∂μ := by
    intro k
    rw [← setLIntegral_const]
    refine setLIntegral_mono' (h𝓕 _ (hBm k)) fun ω hω => ?_
    have h1 : (k : ℝ≥0) ≤ a ω * n := by
      rw [← (hω.2 : ⌊a ω * n⌋₊ = k)]; exact Nat.floor_le (zero_le)
    have h2 : ((k : ℝ≥0) + 1) / n ≤ a ω + ε := by
      rw [add_div]
      refine add_le_add ((div_le_iff₀ hn0).mpr h1) ?_
      rw [one_div]; exact hnε
    exact_mod_cast h2
  calc μ (A ∩ ({ω | ω ∈ H (a ω)} ∩ G)) ≤ μ (⋃ k : ℕ, B k ∩ (H ((k + 1) / n) ∩ G)) := measure_mono hsub
    _ ≤ ∑' k : ℕ, μ (B k ∩ (H ((k + 1) / n) ∩ G)) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ∫⁻ ω in B k, (a ω + ε) ∂μ :=
        tsum_le_tsum fun k => (hcert _ _ (hBm k)).trans (hpart k)
    _ = ∫⁻ ω in A, (a ω + ε) ∂μ := by
        rw [← lintegral_iUnion (fun k => h𝓕 _ (hBm k)) hdisj, hunion]
    _ = ∫⁻ ω in A, a ω ∂μ + ε * μ A := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ ∫⁻ ω in A, a ω ∂μ + ε := by
        gcongr
        exact mul_le_of_le_one_right (zero_le) prob_le_one

/-- (definition) **The unspent balance of ledger `i`** at the start of round `t`. It starts at its allowance `L i`. In
round `t` it gives the amounts `mv i j t`, receives the amounts `mv j i t`, and then spends what its rule says, at
most what it then holds. Spent allowance is gone; nothing puts it back. -/
noncomputable def balance (I : Finset ι) (L : ι → ℝ≥0) (mv : ι → ι → ℕ → Ω → ℝ≥0)
    (rule : ι → ℕ → ℝ≥0 → Ω → ℝ≥0) (i : ι) : ℕ → Ω → ℝ≥0
  | 0, _ => L i
  | t + 1, ω =>
    let held := balance I L mv rule i t ω - ∑ j ∈ I, mv i j t ω + ∑ j ∈ I, mv j i t ω
    held - min (rule i t held ω) held

/-- (definition) What ledger `i` holds in round `t`, after the moves of that round. -/
noncomputable def held (I : Finset ι) (L : ι → ℝ≥0) (mv : ι → ι → ℕ → Ω → ℝ≥0) (rule : ι → ℕ → ℝ≥0 → Ω → ℝ≥0)
    (i : ι) (t : ℕ) (ω : Ω) : ℝ≥0 :=
  balance I L mv rule i t ω - ∑ j ∈ I, mv i j t ω + ∑ j ∈ I, mv j i t ω

/-- (definition) **The allotment of ledger `i` in round `t`**: what its rule says, at most what it holds. -/
noncomputable def allotment (I : Finset ι) (L : ι → ℝ≥0) (mv : ι → ι → ℕ → Ω → ℝ≥0)
    (rule : ι → ℕ → ℝ≥0 → Ω → ℝ≥0) (i : ι) (t : ℕ) (ω : Ω) : ℝ≥0 :=
  min (rule i t (held I L mv rule i t ω) ω) (held I L mv rule i t ω)

variable {I : Finset ι} {L : ι → ℝ≥0} {mv : ι → ι → ℕ → Ω → ℝ≥0} {rule : ι → ℕ → ℝ≥0 → Ω → ℝ≥0}

/-- **Moving unspent allowance leaves the joint spend unchanged (Proposition 5.9(e)).** If every ledger gives only
from its unspent balance, then on every path all the ledgers' allotments over `T` rounds, and what is left, add up to
what the ledgers were given at the start. -/
theorem moves_keep_total {T : ℕ} {ω : Ω}
    (hgive : ∀ i ∈ I, ∀ t < T, ∑ j ∈ I, mv i j t ω ≤ balance I L mv rule i t ω) :
    ∑ i ∈ I, ∑ t ∈ range T, allotment I L mv rule i t ω + ∑ i ∈ I, balance I L mv rule i T ω = ∑ i ∈ I, L i := by
  induction T with
  | zero => simp [balance]
  | succ T ih =>
    rw [← ih fun i hi t ht => hgive i hi t (by omega)]
    simp only [sum_range_succ, sum_add_distrib, add_assoc]
    congr 1
    have h1 : ∑ i ∈ I, allotment I L mv rule i T ω + ∑ i ∈ I, balance I L mv rule i (T + 1) ω =
        ∑ i ∈ I, held I L mv rule i T ω := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => add_tsub_cancel_of_le (min_le_right _ _)
    have h2 : ∑ i ∈ I, held I L mv rule i T ω + ∑ i ∈ I, ∑ j ∈ I, mv i j T ω =
        ∑ i ∈ I, balance I L mv rule i T ω + ∑ i ∈ I, ∑ j ∈ I, mv i j T ω := by
      have h3 : ∑ i ∈ I, ∑ j ∈ I, mv j i T ω = ∑ i ∈ I, ∑ j ∈ I, mv i j T ω := sum_comm
      have h4 : ∑ i ∈ I, (balance I L mv rule i T ω - ∑ j ∈ I, mv i j T ω) + ∑ i ∈ I, ∑ j ∈ I, mv i j T ω =
          ∑ i ∈ I, balance I L mv rule i T ω := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i hi => tsub_add_cancel_of_le (hgive i hi T (Nat.lt_succ_self T))
      unfold held
      rw [sum_add_distrib, h3, h4]
    rw [h1]
    exact add_right_cancel h2

/-- (helper) A rule read at an amount that may be read gives an amount that may be read. -/
theorem rule_measurable [MeasurableSpace Ω] {r : ℝ≥0 → Ω → ℝ≥0} {f : Ω → ℝ≥0}
    (hr : Measurable (Function.uncurry r)) (hf : Measurable f) : Measurable fun ω => r (f ω) ω := by
  exact hr.comp (hf.prodMk measurable_id)

/-- **Allotments stay measurable in the ledger's own information (Proposition 5.9(e)).** Let ledger `i`'s information
`𝓕 t` grow with `t`, let its rule read only that information and what the ledger holds, and let every amount that it
gives or receives in round `t` be measurable in `𝓕 t`, as an amount fixed in advance is. Then so are its balance and
its allotment in every round. -/
theorem allotment_measurable {𝓕 : ℕ → MeasurableSpace Ω} (hmono : Monotone 𝓕) {i : ι}
    (hrule : ∀ t, @Measurable _ _ (@Prod.instMeasurableSpace _ _ _ (𝓕 t)) _ (Function.uncurry (rule i t)))
    (hgive : ∀ j ∈ I, ∀ t, Measurable[𝓕 t] (mv i j t)) (hget : ∀ j ∈ I, ∀ t, Measurable[𝓕 t] (mv j i t)) (t : ℕ) :
    Measurable[𝓕 t] (balance I L mv rule i t) ∧ Measurable[𝓕 t] (allotment I L mv rule i t) := by
  have hheld : ∀ t, Measurable[𝓕 t] (balance I L mv rule i t) → Measurable[𝓕 t] (held I L mv rule i t) := fun t h =>
    (h.sub (Finset.measurable_fun_sum _ fun j hj => hgive j hj t)).add
      (Finset.measurable_fun_sum _ fun j hj => hget j hj t)
  have hallot : ∀ t, Measurable[𝓕 t] (balance I L mv rule i t) → Measurable[𝓕 t] (allotment I L mv rule i t) :=
    fun t h => (@rule_measurable Ω (𝓕 t) _ _ (hrule t) (hheld t h)).min (hheld t h)
  have hbal : Measurable[𝓕 t] (balance I L mv rule i t) := by
    induction t with
    | zero => exact measurable_const
    | succ t ih => exact ((hheld t ih).sub (hallot t ih)).mono (hmono (Nat.le_succ t)) le_rfl
  exact ⟨hbal, hallot t hbal⟩

/-- **Allowance that is unspent may be moved (Proposition 5.9(e)).** Finitely many ledgers `i ∈ I` start with
allowances that add up to at most `L₀`. Ledger `i`'s information `𝓕 i t` grows with `t`. Its harm event in round `t`
at the allotment `x` is `H i t x`, larger at a larger one, and its certificate covers every allotment fixed in
advance, on its own information. In every round, ledgers give one another amounts from their unspent balances, each
amount measurable both in the giver's information and in the receiver's; then each allots what its rule says, on its
own information and what it holds. If every severe harm of a round is charged by some ledger at its allotment, the
certificates fall and stay fallen, and the chance that one has failed by `T` is at most `δ`, then the chance of a
severe harm by `T` is at most `δ + L₀`: Proposition 5.8 holds as if nothing had been moved. -/
theorem moved_allowance_safe {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℕ)
    (𝓕 : ι → ℕ → MeasurableSpace Ω) (h𝓕 : ∀ i t, 𝓕 i t ≤ mΩ) (hmono : ∀ i, Monotone (𝓕 i))
    (harm : ℕ → Set Ω) (G : ι → ℕ → Set Ω) (H : ι → ℕ → ℝ≥0 → Set Ω) (δ : ℝ≥0∞) (L₀ : ℝ≥0)
    (hL : ∑ i ∈ I, L i ≤ L₀) (hH : ∀ i ∈ I, ∀ t < T, Monotone (H i t))
    (hcert : ∀ i ∈ I, ∀ t < T, ∀ x A, MeasurableSet[𝓕 i t] A → μ (A ∩ (H i t x ∩ G i t)) ≤ x * μ A)
    (hrule : ∀ i ∈ I, ∀ t, @Measurable _ _ (@Prod.instMeasurableSpace _ _ _ (𝓕 i t)) _ (Function.uncurry (rule i t)))
    (hmv : ∀ i ∈ I, ∀ j ∈ I, ∀ t, Measurable[𝓕 i t] (mv i j t) ∧ Measurable[𝓕 j t] (mv i j t))
    (hunspent : ∀ i ∈ I, ∀ t < T, ∀ ω, ∑ j ∈ I, mv i j t ω ≤ balance I L mv rule i t ω)
    (hattr : ∀ t < T, harm (t + 1) ⊆ ⋃ i ∈ I, {ω | ω ∈ H i t (allotment I L mv rule i t ω)})
    (hF : Decompose.Falls I T G) (hG : Decompose.Certs μ I T G δ) :
    μ (⋃ t ∈ range T, harm (t + 1)) ≤ δ + L₀ := by
  have hmeas : ∀ i ∈ I, ∀ t, Measurable[𝓕 i t] (allotment I L mv rule i t) := fun i hi t =>
    (allotment_measurable (hmono i) (hrule i hi) (fun j hj t => (hmv i hi j hj t).1)
      (fun j hj t => (hmv j hj i hi t).2) t).2
  refine Decompose.ledgers_compose μ I T harm
    (fun i t => {ω | ω ∈ H i (t - 1) (allotment I L mv rule i (t - 1) ω)}) G
    (fun i t ω => (allotment I L mv rule i t ω : ℝ≥0∞)) δ L₀ hattr hF (fun i hi t ht => ?_) (fun i hi t _ => ?_)
    (fun ω => ?_) hG
  · have h := chosen_allotment_covered μ (h𝓕 i t) (hH i hi t ht) (hcert i hi t ht) (hmeas i hi t) MeasurableSet.univ
    simpa only [Set.univ_inter, Measure.restrict_univ, Nat.add_sub_cancel] using h
  · exact ((hmeas i hi t).mono (h𝓕 i t) le_rfl).coe_nnreal_ennreal
  · have h := moves_keep_total (T := T) fun i hi t ht => hunspent i hi t ht ω
    have h1 : ∑ i ∈ I, ∑ t ∈ range T, allotment I L mv rule i t ω ≤ L₀ := (le_add_of_nonneg_right (zero_le)).trans
      (h.le.trans hL)
    simp only []
    exact_mod_cast h1

/-- **Moved by amounts fixed in advance (Proposition 5.9(e)).** An amount fixed in advance is measurable in every
ledger's information, so `moved_allowance_safe` holds for it. -/
theorem moved_on_schedule_safe {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℕ)
    (𝓕 : ι → ℕ → MeasurableSpace Ω) (h𝓕 : ∀ i t, 𝓕 i t ≤ mΩ) (hmono : ∀ i, Monotone (𝓕 i)) (move : ι → ι → ℕ → ℝ≥0)
    (harm : ℕ → Set Ω) (G : ι → ℕ → Set Ω) (H : ι → ℕ → ℝ≥0 → Set Ω) (δ : ℝ≥0∞) (L₀ : ℝ≥0)
    (hL : ∑ i ∈ I, L i ≤ L₀) (hH : ∀ i ∈ I, ∀ t < T, Monotone (H i t))
    (hcert : ∀ i ∈ I, ∀ t < T, ∀ x A, MeasurableSet[𝓕 i t] A → μ (A ∩ (H i t x ∩ G i t)) ≤ x * μ A)
    (hrule : ∀ i ∈ I, ∀ t, @Measurable _ _ (@Prod.instMeasurableSpace _ _ _ (𝓕 i t)) _ (Function.uncurry (rule i t)))
    (hunspent : ∀ i ∈ I, ∀ t < T, ∀ ω, ∑ j ∈ I, move i j t ≤ balance I L (fun i j t _ => move i j t) rule i t ω)
    (hattr : ∀ t < T, harm (t + 1) ⊆
      ⋃ i ∈ I, {ω | ω ∈ H i t (allotment I L (fun i j t _ => move i j t) rule i t ω)})
    (hF : Decompose.Falls I T G) (hG : Decompose.Certs μ I T G δ) :
    μ (⋃ t ∈ range T, harm (t + 1)) ≤ δ + L₀ := by
  exact moved_allowance_safe μ T 𝓕 h𝓕 hmono harm G H δ L₀ hL hH hcert hrule
    (fun _ _ _ _ _ => ⟨measurable_const, measurable_const⟩) hunspent hattr hF hG

end Moving

/-! ## 9. Allowance moved on information that the receiver lacks (Proposition 5.9(e)) -/

section Private

/-- (definition) A path of the example of Proposition 5.9(e): whether the hidden state is bad in each of `T` rounds, and
whether the harm comes when the receiver spends in a bad state. -/
abbrev HiddenPath (T : ℕ) : Type := (Fin T → Bool) × Bool

/-- (definition) The chance of a path: the state is bad with chance `p` each round, independently, and the harm comes
with chance `q` when the receiver spends in a bad state. -/
def pathChance {T : ℕ} (p q : ℝ) (ω : HiddenPath T) : ℝ :=
  (∏ t, if ω.1 t = true then p else 1 - p) * if ω.2 = true then q else 1 - q

/-- (definition) Round `t` is the first bad round. -/
def FirstBad {T : ℕ} (ω : HiddenPath T) (t : Fin T) : Prop := ω.1 t = true ∧ ∀ s < t, ω.1 s = false

/-- (helper) `FirstBad` is decidable. -/
instance {T : ℕ} (ω : HiddenPath T) (t : Fin T) : Decidable (FirstBad ω t) := by
  unfold FirstBad; infer_instance

/-- (helper) A sum over paths of a product over rounds, with the last coin. -/
theorem sum_paths {T : ℕ} (f : Fin T → Bool → ℝ) (g : Bool → ℝ) :
    ∑ ω : HiddenPath T, (∏ t, f t (ω.1 t)) * g ω.2 = (∏ t, (f t true + f t false)) * (g true + g false) := by
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, Fintype.sum_bool, ← sum_mul]
  congr 1
  rw [← Fintype.prod_sum]
  simp only [Fintype.sum_bool]

/-- (helper) The chances of the paths add up to `1`. -/
theorem pathChance_total (T : ℕ) (p q : ℝ) : ∑ ω : HiddenPath T, pathChance p q ω = 1 := by
  have h := sum_paths (T := T) (fun _ b => if b = true then p else 1 - p) (fun b => if b = true then q else 1 - q)
  simp only [ite_true, Bool.false_eq_true, ite_false, add_sub_cancel, prod_const_one, mul_one] at h
  exact h

/-- (helper) The chance that some round is bad and the coin is up. -/
theorem some_bad_chance (T : ℕ) (p q : ℝ) :
    ∑ ω : HiddenPath T, (if (∃ t, ω.1 t = true) ∧ ω.2 = true then pathChance p q ω else 0) =
      (1 - (1 - p) ^ T) * q := by
  have h1 := sum_paths (T := T) (fun _ b => if b = true then p else 1 - p) (fun b => if b = true then q else 0)
  have h2 := sum_paths (T := T) (fun _ b => if b = true then 0 else 1 - p) (fun b => if b = true then q else 0)
  simp only [ite_true, Bool.false_eq_true, ite_false, add_sub_cancel, prod_const_one, one_mul, add_zero, zero_add,
    prod_const, card_univ, Fintype.card_fin] at h1 h2
  have e : (1 - (1 - p) ^ T) * q =
      ∑ ω : HiddenPath T, ((∏ t, if ω.1 t = true then p else 1 - p) * (if ω.2 = true then q else 0) -
        (∏ t, if ω.1 t = true then 0 else 1 - p) * if ω.2 = true then q else 0) := by
    rw [sum_sub_distrib, h1, h2]; ring
  rw [e]
  refine sum_congr rfl fun ω _ => ?_
  unfold pathChance
  by_cases hu : ω.2 = true
  · by_cases hb : ∃ t, ω.1 t = true
    · obtain ⟨t, ht⟩ := hb
      have : ∏ t, (if ω.1 t = true then 0 else 1 - p) = 0 := prod_eq_zero (mem_univ t) (by simp [ht])
      rw [this]
      simp only [hu, and_true, ite_true, zero_mul, sub_zero]
      exact ite_eq_left ⟨t, ht⟩
    · have hb' : ∀ t, ω.1 t = false := fun t => by
        by_contra h; exact hb ⟨t, by simpa using h⟩
      simp [hb']
  · simp [hu]

/-- (helper) Some round is the first bad one exactly when some round is bad. -/
theorem exists_firstBad {T : ℕ} (ω : HiddenPath T) : (∃ t, FirstBad ω t) ↔ ∃ t, ω.1 t = true := by
  constructor
  · rintro ⟨t, h, _⟩; exact ⟨t, h⟩
  · intro h
    obtain ⟨t, ht, hmin⟩ := (univ.filter fun t => ω.1 t = true).exists_min_image id
      (by obtain ⟨t, ht⟩ := h; exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩)
    refine ⟨t, (mem_filter.mp ht).2, fun s hs => ?_⟩
    by_contra hc
    have := hmin s (mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩)
    exact absurd hs (not_lt.mpr this)

/-- (helper) There is at most one first bad round. -/
theorem firstBad_unique {T : ℕ} {ω : HiddenPath T} {s t : Fin T} (hs : FirstBad ω s) (ht : FirstBad ω t) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have := ht.2 s h; rw [hs.1] at this; exact absurd this (by simp)
  · exact h
  · have := hs.2 t h; rw [ht.1] at this; exact absurd this (by simp)

/-- **Moved on information that the receiver's certificate does not condition on, allowance can multiply the harm
(Proposition 5.9(e)).** A hidden state is bad with chance `p` each round, independently, `0 < p ≤ 1`. The giver sees
it; the receiver does not, and its escape chance is `1` in the bad state and `0` otherwise, so that its certified rate
is `p`. At the first bad round the giver hands over its unspent `L ≥ 0`, and the receiver spends it at once, on an
exposure that does harm in a bad state with chance `min(1, L/p)`. - On every path the receiver allots at most `L`. -
The chances of the paths are at least `0` and add up to `1`. - The first bad round is round `t` (counted from `0`) and
the harm comes there with chance `p (1 − p)^t min(1, L/p)`. - So the chance of a harm in `T` rounds is `(1 − (1 −
p)^T) min(1, L/p)`, against `L` charged. - Spent at a round `t` fixed in advance, the same amount brings a harm with
chance `p min(1, L/p) ≤ L`, as charged, and exactly `L` when `L ≤ p`. -/
theorem private_move {T : ℕ} {p L : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hL : 0 ≤ L) :
    let q := min 1 (L / p)
    (∀ ω : HiddenPath T, ∑ t, (if FirstBad ω t then L else 0) ≤ L) ∧
      ((∀ ω : HiddenPath T, 0 ≤ pathChance p q ω) ∧ ∑ ω : HiddenPath T, pathChance p q ω = 1) ∧
      (∀ t : Fin T, ∑ ω : HiddenPath T, (if FirstBad ω t ∧ ω.2 = true then pathChance p q ω else 0) =
        p * (1 - p) ^ (t : ℕ) * q) ∧
      ∑ ω : HiddenPath T, (if (∃ t, FirstBad ω t) ∧ ω.2 = true then pathChance p q ω else 0) =
        (1 - (1 - p) ^ T) * q ∧
      ∀ t : Fin T, ∑ ω : HiddenPath T, (if ω.1 t = true ∧ ω.2 = true then pathChance p q ω else 0) = p * q ∧
        p * q ≤ L ∧ (L ≤ p → p * q = L) := by
  intro q
  have hq0 : 0 ≤ q := le_min zero_le_one (div_nonneg hL hp.le)
  have hq1 : q ≤ 1 := min_le_left _ _
  refine ⟨fun ω => ?_, ⟨fun ω => ?_, pathChance_total T p q⟩, fun t => ?_, ?_, fun t => ⟨?_, ?_, fun h => ?_⟩⟩
  · by_cases h : ∃ t, FirstBad ω t
    · obtain ⟨t, ht⟩ := h
      rw [sum_eq_single t (fun s _ hs => ite_eq_right fun h => hs (firstBad_unique h ht))
        (fun h => absurd (mem_univ t) h), ite_eq_left ht]
    · push Not at h
      rw [sum_eq_zero fun t _ => ite_eq_right (h t)]; exact hL
  · refine mul_nonneg (prod_nonneg fun t _ => ?_) ?_ <;> split_ifs <;> linarith
  · have h := sum_paths (T := T)
      (fun s b => if s < t then (if b = true then 0 else 1 - p) else if s = t then (if b = true then p else 0) else
        (if b = true then p else 1 - p)) (fun b => if b = true then q else 0)
    have hprod : ∏ s, ((if s < t then (if true = true then 0 else 1 - p) else if s = t then
        (if true = true then p else 0) else (if true = true then p else 1 - p)) +
        (if s < t then (if false = true then 0 else 1 - p) else if s = t then
        (if false = true then p else 0) else (if false = true then p else 1 - p))) = p * (1 - p) ^ (t : ℕ) := by
      calc _ = ∏ s, ((if s < t then 1 - p else 1) * if s = t then p else 1) := prod_congr rfl fun s _ => by
            by_cases h1 : s < t
            · simp [h1, h1.ne]
            · by_cases h2 : s = t
              · simp [h2]
              · simp [h1, h2]
        _ = _ := by
          rw [prod_mul_distrib, prod_ite_eq' univ t, ite_eq_left (mem_univ t), prod_ite, prod_const,
            prod_const_one, mul_one, mul_comm]
          congr 2
          have : univ.filter (fun s : Fin T => s < t) = Iio t := by ext s; simp
          rw [this, Fin.card_Iio]
    rw [hprod] at h
    simp only [ite_true, Bool.false_eq_true, ite_false, add_zero] at h
    rw [← h]
    refine sum_congr rfl fun ω _ => ?_
    unfold pathChance
    by_cases hu : ω.2 = true
    · by_cases hb : FirstBad ω t
      · rw [ite_eq_left ⟨hb, hu⟩, ite_eq_left hu, ite_eq_left hu]
        congr 1
        refine prod_congr rfl fun s _ => ?_
        by_cases h1 : s < t
        · simp [h1, hb.2 s h1]
        · by_cases h2 : s = t
          · subst h2; simp [hb.1]
          · simp [h1, h2]
      · rw [ite_eq_right fun h => hb h.1]
        have : ∏ s, (if s < t then (if ω.1 s = true then 0 else 1 - p) else if s = t then
            (if ω.1 s = true then p else 0) else (if ω.1 s = true then p else 1 - p)) = 0 := by
          unfold FirstBad at hb
          by_cases ht : ω.1 t = true
          · have : ∃ s < t, ω.1 s = true := by
              by_contra hc; push Not at hc
              exact hb ⟨ht, fun s hs => by simpa using hc s hs⟩
            obtain ⟨s, hs, hsb⟩ := this
            exact prod_eq_zero (mem_univ s) (by simp [hs, hsb])
          · exact prod_eq_zero (mem_univ t) (by simp [ht])
        rw [this, zero_mul]
    · simp [hu]
  · simp only [exists_firstBad]
    exact some_bad_chance T p q
  · have h := sum_paths (T := T)
      (fun s b => if s = t then (if b = true then p else 0) else (if b = true then p else 1 - p))
      (fun b => if b = true then q else 0)
    have hprod : ∏ s, ((if s = t then (if true = true then p else 0) else (if true = true then p else 1 - p)) +
        (if s = t then (if false = true then p else 0) else (if false = true then p else 1 - p))) = p := by
      calc _ = ∏ s, (if s = t then p else 1) := prod_congr rfl fun s _ => by
            by_cases h2 : s = t <;> simp [h2]
        _ = _ := by rw [prod_ite_eq' univ t, ite_eq_left (mem_univ t)]
    rw [hprod] at h
    simp only [ite_true, Bool.false_eq_true, ite_false, add_zero] at h
    rw [← h]
    refine sum_congr rfl fun ω _ => ?_
    unfold pathChance
    by_cases hu : ω.2 = true
    · by_cases ht : ω.1 t = true
      · rw [ite_eq_left ⟨ht, hu⟩, ite_eq_left hu, ite_eq_left hu]
        congr 1
        refine prod_congr rfl fun s _ => ?_
        by_cases h2 : s = t
        · subst h2; simp [ht]
        · simp [h2]
      · rw [ite_eq_right fun h => ht h.1]
        have : ∏ s, (if s = t then (if ω.1 s = true then p else 0) else (if ω.1 s = true then p else 1 - p)) = 0 :=
          prod_eq_zero (mem_univ t) (by simp [ht])
        rw [this, zero_mul]
    · simp [hu]
  · calc p * q ≤ p * (L / p) := mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le
      _ = L := by field_simp
  · have : q = L / p := min_eq_right ((div_le_one hp).mpr h)
    rw [this]; field_simp

end Private

end Veil.ScheduleRest
