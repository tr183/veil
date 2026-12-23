/-
veil: release 57, negative controls and worked numbers for `Veil.AdviceRest` (Section 10). PROOFS, 23 December 2026.
The statements are those of statements/AdviceRestControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.AdviceRest

/-!
# Veil.AdviceRestControls: negative controls for `Veil.AdviceRest`

Each control drops one premise and shows the conclusion fail: seats magnify a move, and so does a term read twice
(10.30(a)); the routes a least plan leaves at zero count in a configuration's factor (10.30(b)); a planned value worse
than what is certified stops the procedure of 10.31(a) too early; a safeguard that moves two terms, or costs nothing,
breaks "at most one to a term" (10.27(e)); an entry of the potency that is too low can cost more than the spread of the
part no potency multiplies; without a floor under the certificates a grid leaves infinitely many values (10.33(d)).
Then the paper's worked numbers: the example of "Redundancy, priced", and the counts up to which the series of 10.31(d)
is cheaper than an even split.
-/

open Finset Veil.Advise Veil.AdviceRest

namespace Veil.AdviceRestControls

/-- **Two seats magnify a move (Proposition 10.30(a)).** In the read-once route `x ^ 2` the term is not bare: a move of
`1/10` moves the route by `19/100`. -/
theorem seats_magnify : (Route.seats (.term ()) 2).ReadOnce ∧ ¬ (Route.seats (.term ()) 2).Bare () ∧
    |(Route.seats (.term ()) 2).eval (fun _ => (1 : ℝ)) - (Route.seats (.term ()) 2).eval fun _ => (9 / 10 : ℝ)| =
      19 / 100 ∧ |(1 : ℝ) - 9 / 10| = 1 / 10 := by
  refine ⟨by simp [Route.ReadOnce, Route.terms], by simp [Route.Bare, Route.terms], ?_, ?_⟩
  · simp only [Route.eval]; rw [abs_of_nonneg] <;> norm_num
  · rw [abs_of_nonneg] <;> norm_num

/-- **Read-once is needed (Proposition 10.30(a)).** In `x ⊕ x` the term is bare but read twice: a move of `1/10`, from
`0`, moves the route by `19/100`. -/
theorem read_twice_magnifies : ¬ (Route.either (.term ()) (.term ())).ReadOnce ∧
    (Route.either (.term ()) (.term ())).Bare () ∧
    |(Route.either (.term ()) (.term ())).eval (fun _ => (1 / 10 : ℝ)) -
      (Route.either (.term ()) (.term ())).eval fun _ => (0 : ℝ)| = 19 / 100 := by
  refine ⟨by simp [Route.ReadOnce, Route.terms], by simp [Route.Bare], ?_⟩
  simp only [Route.eval, oplus]; rw [abs_of_nonneg] <;> norm_num

/-- **The routes that the least plan leaves at zero count (Proposition 10.30(b), Appendix F.2).** One party with unit
demand: the least hazard over plans is the lesser of its escape chance and its outside rate. One configuration has
`(1/10, 1/2)`, exact; the other is estimated at `(1/8, 1/4)`, its outside rate off by at most `5`, truly `1/20`. On the
estimates both serve, so the routes their least plans charge are exact, and the first is least; truly the second is. -/
theorem zero_routes_count :
    min (1 / 10 : ℝ) (1 / 2) < min (1 / 8) (1 / 4) ∧ min (1 / 8 : ℝ) (1 / 4) = 1 / 8 ∧ (1 / 4 : ℝ) ≤ 5 * (1 / 20) ∧
      min (1 / 8 : ℝ) (1 / 20) < min (1 / 10) (1 / 2) := by
  norm_num

/-- **Planned values must be no better than certified ones (Proposition 10.31(a)).** Two configurations, each of one
level. The first is measured at `2/5`; the second is planned at `3/5` and would certify `1/5`. The advice on the mixed
values uses measured levels only, so the procedure stops at once, and yet the second is least. Every other premise of
`certify_ends` holds. -/
theorem optimism_needed :
    let plan : Bool → ℝ := fun l => if l then 2 / 5 else 3 / 5
    let cert : Bool → ℝ := fun l => if l then 2 / 5 else 1 / 5
    let g : Bool → (Bool → ℝ) → ℝ := fun σ v => v σ
    (∀ σ, Monotone (g σ)) ∧ (∀ σ v w, (∀ l ∈ ({σ} : Finset Bool), v l = w l) → g σ v = g σ w) ∧
      (∀ σ, g true (mixed plan cert {true}) ≤ g σ (mixed plan cert {true})) ∧ ({true} : Finset Bool) ⊆ {true} ∧
      g false cert < g true cert := by
  refine ⟨fun σ v w h => h σ, fun σ v w h => h σ (by simp), fun σ => ?_, subset_rfl, by norm_num⟩
  cases σ <;> simp [mixed]; norm_num

/-- **Each safeguard must move one term (Proposition 10.27(e)).** Two safeguards that each certify both terms, one at
`(1/10, 1/2)` and one at `(1/2, 1/10)`: with a bound that adds the terms, both installed give `1/5` and either alone
`3/5`, so the least configuration has two safeguards on each term. -/
theorem two_terms_need_two : min (1 / 10 : ℝ) (1 / 2) + min (1 / 2) (1 / 10) = 1 / 5 ∧
    (1 / 10 : ℝ) + 1 / 2 = 3 / 5 ∧ (1 / 5 : ℝ) < 3 / 5 := by
  norm_num

/-- **"Every one has" needs positive costs (Proposition 10.27(e)).** Two safeguards on one term, both certifying `1/2`,
at no cost: both installed are of least bound and least cost, two on one term. -/
theorem free_safeguards_pile_up :
    LeastOfLeastCost (fun _ => True)
      (fun σ => termValue (fun _ : Bool => ()) (fun _ => 1 / 2) (fun _ => 1) σ ()) (fun _ => 0) univ ∧
      ((univ : Finset Bool).filter fun _ => () = ()).card = 2 := by
  refine ⟨⟨trivial, fun ρ _ => ?_⟩, by simp⟩
  have h1 : ∀ σ : Finset Bool, (1 / 2 : ℝ) ≤ termValue (fun _ : Bool => ()) (fun _ => 1 / 2) (fun _ => 1) σ () :=
    fun σ => le_termValue_iff.mpr ⟨by norm_num, fun _ _ _ => le_rfl⟩
  have h2 : termValue (fun _ : Bool => ()) (fun _ => (1 / 2 : ℝ)) (fun _ => 1) univ () = 1 / 2 :=
    le_antisymm ((le_termValue_iff.mp le_rfl).2 true (mem_univ _) rfl) (h1 _)
  rcases (h1 ρ).lt_or_eq with h | h
  · exact Or.inl (h2.trans_lt h)
  · exact Or.inr ⟨h2.trans h, by simp⟩

/-- **An entry that is too low is not covered by the spread of the part no potency multiplies (after Proposition
10.27).** Of two options, `x` with `b = 0` and `a = 1` and `y` with `b = 1/2` and `a = 0`, the first is least at the
potency `1/4` entered; at the true potency `1` its excess is `1/2`, and `max 0 (b x − b y)` is `0`. -/
theorem low_entry_costs_more : (0 : ℝ) + 1 / 4 * 1 ≤ 1 / 2 + 1 / 4 * 0 ∧
    max 0 ((0 : ℝ) - 1 / 2) < 0 + 1 * 1 - (1 / 2 + 1 * 0) := by
  norm_num

/-- **The grid needs a floor under the certificates (Proposition 10.33(d)).** Over all certified values above `0`, the
values rounded up to the grid are infinitely many. -/
theorem grid_needs_floor {K₀ : ℝ} (hK : 1 < K₀) : (gridUp K₀ '' Set.Ioc 0 1).Infinite := by
  have hK0 : 0 < K₀ := by linarith
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (K₀⁻¹) ^ n) ?_ fun n => ?_
  · exact (pow_right_strictAnti₀ (inv_pos.mpr hK0) (inv_lt_one_of_one_lt₀ hK)).injective
  · refine ⟨(K₀⁻¹) ^ n, ⟨by positivity, pow_le_one₀ (inv_pos.mpr hK0).le (inv_lt_one_of_one_lt₀ hK).le⟩, ?_⟩
    unfold gridUp
    rw [one_div, ← inv_pow, inv_inv, Real.logb_pow, Real.logb_self_eq_one hK, mul_one, Nat.floor_natCast]

/-- (helper) The example of "Redundancy, priced": one term at `1`; `true` certifies `1/10` and `false` `1/5`. -/
noncomputable def exVal (s : Bool) : ℝ := if s then 1 / 10 else 1 / 5

/-- (helper) Its value under a configuration. -/
noncomputable def exTerm (σ : Finset Bool) : ℝ := termValue (fun _ => ()) exVal (fun _ => 1) σ ()

/-- (helper) The values of the four configurations. -/
theorem exTerm_values : exTerm {true} = 1 / 10 ∧ exTerm {false} = 1 / 5 ∧ exTerm univ = 1 / 10 ∧ exTerm ∅ = 1 := by
  have h : ∀ σ : Finset Bool, ∀ v : ℝ, exTerm σ = v ↔ v ≤ exTerm σ ∧ exTerm σ ≤ v := fun σ v =>
    ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
  have hs : ∀ σ : Finset Bool, ∀ s ∈ σ, exTerm σ ≤ exVal s := fun σ s hs => (le_termValue_iff.mp le_rfl).2 s hs rfl
  have hb : ∀ σ : Finset Bool, ∀ v : ℝ, v ≤ exTerm σ ↔ v ≤ 1 ∧ ∀ s ∈ σ, v ≤ exVal s := fun σ v => by
    unfold exTerm; rw [le_termValue_iff]; simp
  refine ⟨(h _ _).mpr ⟨(hb _ _).mpr ?_, ?_⟩, (h _ _).mpr ⟨(hb _ _).mpr ?_, ?_⟩, (h _ _).mpr ⟨(hb _ _).mpr ?_, ?_⟩,
    (h _ _).mpr ⟨(hb _ _).mpr ?_, (le_termValue_iff.mp le_rfl).1⟩⟩
  · norm_num [exVal]
  · simpa [exVal] using hs {true} true (by simp)
  · norm_num [exVal]
  · simpa [exVal] using hs {false} false (by simp)
  · norm_num [exVal]
  · simpa [exVal] using hs univ true (by simp)
  · norm_num

/-- **The worked example of "Redundancy, priced" (Section 10).** One term at `1`, A certifying `1/10` and B `1/5`,
each at a cost of `1`, and a budget of `2`. With no certificate dropped, A alone and both have the bound `1/10`, and A
costs less. With any one dropped, A alone has the bound `1`, B alone `1`, and both `1/5`: the advice takes both. -/
theorem worked_redundancy :
    let f := fun j σ => redundant (fun _ : Bool => ()) exVal (fun _ => 1) (fun v => v ()) j σ
    f 0 {true} = 1 / 10 ∧ f 0 univ = 1 / 10 ∧ f 0 {false} = 1 / 5 ∧ f 1 {true} = 1 ∧ f 1 {false} = 1 ∧
      f 1 univ = 1 / 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := exTerm_values
  have hle : ∀ σ : Finset Bool, exTerm σ ≤ 1 := fun σ => (le_termValue_iff.mp le_rfl).1
  have hge : ∀ σ D : Finset Bool, D ⊆ σ → D.card ≤ 1 →
      exTerm (σ \ D) ≤ redundant (fun _ : Bool => ()) exVal (fun _ => 1) (fun v => v ()) 1 σ := fun σ D hD hc =>
    le_sup' (fun D => termValue (fun _ : Bool => ()) exVal (fun _ => 1) (σ \ D) ())
      (mem_filter.mpr ⟨mem_powerset.mpr hD, hc⟩)
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (redundant_zero _ _).trans h1
  · exact (redundant_zero _ _).trans h3
  · exact (redundant_zero _ _).trans h2
  · refine le_antisymm (sup'_le _ _ fun D _ => hle _) ?_
    have := hge {true} {true} subset_rfl (by simp)
    rwa [sdiff_self, bot_eq_empty, h4] at this
  · refine le_antisymm (sup'_le _ _ fun D _ => hle _) ?_
    have := hge {false} {false} subset_rfl (by simp)
    rwa [sdiff_self, bot_eq_empty, h4] at this
  · refine le_antisymm (sup'_le _ _ fun D hD => ?_) ?_
    · have hc := (mem_filter.mp hD).2
      obtain ⟨s, hs⟩ : (univ \ D).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset (subset_univ _)]
        simp only [card_univ, Fintype.card_bool]; omega
      refine ((le_termValue_iff.mp le_rfl).2 s hs rfl).trans ?_
      cases s <;> norm_num [exVal]
    · have := hge univ {true} (subset_univ _) (by simp)
      have h5 : (univ : Finset Bool) \ {true} = {false} := by decide
      rwa [h5, h2] at this

/-- **How many levels in order are cheaper than an even split (after Proposition 10.31).** The series costs less than
the even split over `94` levels for `21` of them and not for `22`; over `293`, for `41` and not `42`; over `930`, for
`77` and not `78`: `j! (j + 1)!` against `n ^ j`. -/
theorem worked_series :
    (21).factorial * (22).factorial < 94 ^ 21 ∧ 94 ^ 22 < (22).factorial * (23).factorial ∧
      (41).factorial * (42).factorial < 293 ^ 41 ∧ 293 ^ 42 < (42).factorial * (43).factorial ∧
      (77).factorial * (78).factorial < 930 ^ 77 ∧ 930 ^ 78 < (78).factorial * (79).factorial := by
  norm_num [Nat.factorial]

end Veil.AdviceRestControls
