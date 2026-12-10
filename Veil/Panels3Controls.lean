/-
veil: negative controls for `Veil.Panels3`. PROOFS, 5 December 2026.
The statements are those of statements/Panels3Controls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Panels3

open scoped BigOperators

namespace Veil.Panels3Controls

open Veil.Panels3

/-- **Control for Proposition 7.4: a certificate on `π_j` is moved by conduct on plants.** In the worked example the
switch raises `π_2` from `π⁰_2 = 0.0176` to `0.0335`: `π_2 ≤ π⁰_2` fails once the adversarial seats pass plants, so a
bound certified on `π_j` while they caught plants is not a bound on `π_j` after the switch. -/
theorem p719_switch_moves_pi :
    ¬ ((1 / 100 : ℝ) + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 2 ≤
      1 / 100 * (1 - 6 / 100) ^ 2 + (1 - 1 / 100) * ((1 - 6 / 100) * (1 / 10)) ^ 2) := by
  norm_num

/-- **Control for `p719_env_double`: the shares must be at most the share doubled from.** With `k = 1`, share `1` for
`V_1` and `b = 0`, `x_0 = 1`, `x_1 = 0`, the left side is `1` and the right side `0`. -/
theorem p719_env_double_needs_share :
    ¬ (∑ j ∈ Finset.range 2, ((Nat.choose 1 j : ℝ)) * (0 : ℝ) ^ (1 - j) *
        envV (if j = 0 then 0 else 1) j (fun i => if i = 0 then 1 else 0) ≤
      ∑ i ∈ Finset.range 2, ((Nat.choose 1 i : ℝ)) * (2 * 0 : ℝ) ^ (1 - i) * (if i = 0 then 1 else 0)) := by
  norm_num [envV, Finset.sum_range_succ]

end Veil.Panels3Controls

namespace Veil.Panels3Controls
open Finset

open Veil.Panels3

/-- (helper) The six pairs of four seats. -/
theorem unitk_pairs_four : (univ : Finset (Fin 4)).powersetCard 2 =
    {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide

/-- **Control for `unitk_le_seat`: units of equal size are needed.** Two units, one of one seat (seat `0`) and one of
three (seats `1, 2, 3`), with miss chances `1` and `1/2`. The panel of both units escapes with chance `1/2`; a panel of
two seats drawn uniformly escapes with chance `(3·(1/2)² + 3·(1·1/2))/6 = 3/8 < 1/2`. -/
theorem unitk_needs_equal_units :
    let un : Fin 4 → Fin 2 := ![0, 1, 1, 1]
    let t : Fin 2 → ℝ := ![1, 1 / 2]
    (∑ X ∈ (univ : Finset (Fin 4)).powersetCard 2, ∏ x ∈ X, t (un x)) / ((4 : ℕ).choose 2 : ℝ) <
      (∑ S ∈ (univ : Finset (Fin 2)).powersetCard 2, ∏ u ∈ S, t u) / ((2 : ℕ).choose 2 : ℝ) := by
  intro un t
  have h2 : (univ : Finset (Fin 2)).powersetCard 2 = {univ} := by decide
  rw [unitk_pairs_four, h2]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  simp (disch := decide) only [prod_insert, prod_singleton]
  norm_num [un, t, Nat.choose]

end Veil.Panels3Controls

namespace Veil.Panels3Controls

open Veil.Panels3

/-- (helper) A sum over `Fin 2 → Bool`, written out. -/
theorem thr_sum_fin2 (F : (Fin 2 → Bool) → ℝ) : ∑ ω, F ω = ∑ b0 : Bool, ∑ b1 : Bool, F ![b0, b1] := by
  rw [← (Fin.consEquiv fun _ : Fin 2 => Bool).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 1 => Bool).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Fintype.sum_unique]
  simp only [Fin.consEquiv_apply]
  congr 1

/-- **Control for `thrTail_mono`: the chances must stay within `[0, 1]`.** Raising a chance from `1` to `2` lowers
`B_2(·, 1)` from `1` to `0`. -/
theorem thr_mono_needs_le_one :
    ¬ ∀ p p' : ℝ, 0 ≤ p → p ≤ p' → binTail 2 p 1 ≤ binTail 2 p' 1 := by
  intro h
  have := h 1 2 (by norm_num) (by norm_num)
  rw [binTail_eq_btC, binTail_eq_btC] at this
  simp [btC, binPt, Finset.sum_range_succ] at this
  norm_num at this

/-- **Control for `thr_escape_le`: independence among honest seats carries weight.** Two honest seats, no adversarial
one, a panel acting when one of two passes (`k = 2`, `r = 1`): under a joint law in which each seat passes with chance
`1/2` and exactly one passes, the panel acts with chance `1`, above `B_2(1/2, 1) = 3/4`, the bound of (a) under
independence. -/
theorem thr_escape_needs_independence :
    ∃ Q : (Fin 2 → Bool) → ℝ, (∀ σ, 0 ≤ Q σ) ∧ ∑ σ, Q σ = 1 ∧
      (∀ i, ∑ σ, Q σ * (if σ i = true then 1 else 0) ≤ 1 / 2) ∧
      binTail 2 (1 / 2) 1 < ∑ σ, Q σ * (if (1 : ℤ) ≤ thrCount σ then 1 else 0) := by
  refine ⟨fun σ => if σ 0 = σ 1 then 0 else 1 / 2, ?_, ?_, ?_, ?_⟩
  · intro σ; dsimp only; split_ifs <;> norm_num
  · rw [thr_sum_fin2]; simp; norm_num
  · intro i
    rw [thr_sum_fin2]
    fin_cases i <;> simp
  · rw [thr_sum_fin2, binTail_eq_btC]
    simp only [Fintype.sum_bool, thrCount, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [btC, binPt, Finset.sum_range_succ]

end Veil.Panels3Controls

namespace Veil.Panels3Controls

open Veil Veil.Panels3

/-- (definition) The process with one outcome, which happens with chance one. -/
noncomputable def seatOne : Process Unit where
  law := fun _ _ => 1
  nonneg := fun _ _ => zero_le_one
  total := fun _ => by simp

/-- **Control for `seat_fail_le`: the rate premise is needed.** A seat that refuses every plant, every request being
a plant, with `λ = 1`, `f̄ = 1/2` and `ε_S = 1/2`, fails within two plants with chance `1 > 1/2`: its test process is
`(3/2)^2 ≥ 2`. -/
theorem seat_fail_needs_rate :
    ¬ ∀ n, harmWithin seatOne (fun h x => decide (1 / (1 / 2 : ℝ) ≤
      seatM 1 (1 / 2) (fun _ _ => true) (fun _ _ => true) (x :: h))) n [] ≤ 1 / 2 := by
  intro hall
  have h := hall 2
  simp [harmWithin, seatM, seatOne] at h
  norm_num at h

/-- **Control for `seat_refusals_le`: the premise that the seat has not failed is needed.** With `λ = 1`, `f̄ = 1/2`
and `ε_S = 1/2`, a seat that refused all of ten plants has refused more than `(ln(1/ε_S) + 10ℓ₀)/ℓ₁ = 11 ln 2/ln 3`. -/
theorem seat_refusals_needs_unfailed :
    ¬ ∀ n R : ℕ, R ≤ n → (R : ℝ) ≤ (Real.log (1 / (1 / 2)) + n * seatL0 1 (1 / 2)) / seatL1 1 (1 / 2) := by
  intro hall
  have h := hall 10 10 le_rfl
  have hl0 : seatL0 1 (1 / 2) = Real.log 2 := by
    unfold seatL0; rw [show (1 : ℝ) - 1 * (1 / 2) = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hl1 : seatL1 1 (1 / 2) = Real.log 3 := by unfold seatL1; norm_num
  rw [hl0, hl1, show (1 : ℝ) / (1 / 2) = 2 by norm_num] at h
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ h3] at h
  have hlt : Real.log ((2 : ℝ) ^ 11) < Real.log ((3 : ℝ) ^ 10) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlt
  push_cast at h hlt
  linarith

/-- (definition) A stream on which the seat sees whether a request is a plant: the observation `o` equals the plant
flag, each with chance `1/2`. -/
noncomputable def seatSees : Process (Bool × Bool) where
  law := fun _ x => if x.1 = x.2 then 1 / 2 else 0
  nonneg := fun _ x => by split_ifs <;> norm_num
  total := fun _ => by norm_num [Fintype.sum_prod_type]

/-- **Control for `seat_honest_ratio`: the independence of plant status from what the seat observes is needed.** When
the seat sees which requests are plants and refuses exactly those, at `ψ = 1/2`, over one request, it refuses no honest
request while it refuses plants `1/2` of the time in expectation, so the ratio `(1 − ψ)/ψ = 1` fails. -/
theorem seat_ratio_needs_independence :
    seatTerm seatSees (fun _ => false) (fun h => 1 * (seatRefused (reqRefuse (fun _ o => o)) h : ℝ) +
        (-1) * (seatPlantsRefused reqPlant (reqRefuse (fun _ o => o)) h : ℝ)) 1 [] = 0 ∧
      seatTerm seatSees (fun _ => false) (fun h => (seatPlantsRefused reqPlant (reqRefuse (fun _ o => o)) h : ℝ)) 1 [] =
        1 / 2 := by
  simp [seatTerm, seatSees, seatRefused, seatPlantsRefused, reqPlant, reqRefuse, Fintype.sum_prod_type]

end Veil.Panels3Controls

namespace Veil.Panels3Controls
open Filter Topology

open Veil.Panels3

/-- **Control for Proposition 7.13: more authorizers need not mean less escape.** At `η = 1` and the worked inputs, a
second authorizer raises the escape chance from `0.16246` to `0.3396`; so the escape of `s + (1 − s)ρ_A^k`
(Proposition 7.1) cannot be carried to authorizers that know the panel. -/
theorem know_second_raises :
    knowEscape (1 / 100) (423 / 500) 1 1 < knowEscape (1 / 100) (423 / 500) 1 2 := by
  have h2 : ((2 : ℕ) : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  simp only [knowEscape, knowPass, h2, Nat.cast_one, Real.one_rpow]
  norm_num

/-- **Control for `know_strict_mono`: `r > 0` is needed.** At `r = 0` every `P_k` is `1`, and `P_1 < P_2` fails. -/
theorem know_strict_needs_r : ¬ (knowPass 0 1 1 < knowPass 0 1 2) := by
  simp [knowPass]

/-- **Control for Proposition 7.11(b): concavity is needed.** For the convex, strictly increasing utility `exp`, at
`W = 0`, `x = 1`, `y = 0`, `T = (e − 1)/(e − e^(−1)) > 1/2 = (1 + y)/(1 + x)`. -/
theorem fear_needs_concave : ¬ ∀ U : ℝ → ℝ, StrictMono U → fearT U 0 1 0 ≤ (1 + 0) / (1 + 1) := by
  intro h
  have h1 := h Real.exp Real.exp_strictMono
  unfold fearT at h1
  norm_num at h1
  have he : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have hinv : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (-1) := Real.exp_pos _
  have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
  rw [div_le_iff₀ (by linarith)] at h1
  nlinarith [mul_pos (sub_pos.2 he) (sub_pos.2 he)]

/-- **Control for Proposition 7.11(c): constant absolute risk aversion is needed.** Under logarithmic utility a
payment of `10` on every decision moves `T` from below `0.00815` to above `0.01025`. -/
theorem fear_log_payment_moves : fearT Real.log 60 52 0 ≠ fearT Real.log 70 52 0 := by
  have h := fear_worked_log
  intro he
  linarith [h.1.2, h.2.1.1]

end Veil.Panels3Controls

namespace Veil.Panels3Controls

open Veil.Panels3

/-- **Control for `lapse_release_iff`: a hold that stands is not released by the lapse count.** At `N = 100`,
`Q = 67`, two lost, the coalition of `32` meets the lapse count `32` but under a hold that stands it has fewer than
`Q = 67` approvals and fewer than the split count `36`. -/
theorem stands_not_released_by_lapse_count :
    (100 : ℤ) - 67 + 1 - 2 ≤ 32 ∧ (32 : ℕ) < 67 ∧ (32 : ℤ) < 2 * 67 - 100 + 2 := by
  norm_num

/-- **Control for `inert_quorum_exists_iff`: `N ≥ 2f + x + 1` is needed.** At `N = 100`, `f = 32`, `x = 36` no
`Q'` is both out of the coalition's reach and live. -/
theorem no_inert_quorum_past_35 : ¬ ∃ Q', 32 < Q' ∧ Q' + 36 + 32 ≤ 100 := by
  rintro ⟨q, h1, h2⟩
  omega

/-- **Control for `slots_assignable_iff`: Hall's condition is needed.** Two obligations served only by one slot fail
Hall's condition at the whole set and have no assignment. -/
theorem hall_fails_one_slot :
    ¬ (∀ R : Finset (Fin 2), R.card ≤ (R.biUnion (fun _ => ({0} : Finset (Fin 1)))).card) ∧
      ¬ ∃ f : Fin 2 → Fin 1, Function.Injective f := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h Finset.univ
    have hu : (Finset.univ : Finset (Fin 2)).biUnion (fun _ => ({0} : Finset (Fin 1))) = {0} := by
      ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
    rw [hu] at this
    simp at this
  · rintro ⟨f, hf⟩
    have := Fintype.card_le_of_injective f hf
    simp at this

/-- **Control for `deadline_count_iff`: the nested premise is needed.** Without it the per-deadline count can pass
while no assignment exists (`specialist_count_passes`). -/
theorem deadline_count_needs_nested :
    ∃ (E : Fin 2 → Finset (Fin 2)), (Finset.univ : Finset (Fin 2)).card ≤ ({0, 1} : Finset (Fin 2)).card ∧
      ¬ ∃ f : Fin 2 → Fin 2, Function.Injective f ∧ ∀ i, f i ∈ E i := by
  exact ⟨fun _ => {0}, specialist_count_passes⟩

/-- **Control for `invariant_check_same`: invariance is needed.** The largest outgoing weight `|w|` is not invariant:
the one-unit layer `w = 1, b = 0, v = 1` and its rescaling by `c = 1/10` compute the same function, yet the statistic
falls from `1` to `1/10`, so a check passing below `1/2` passes the rescaled candidate only. -/
theorem noninvariant_check_differs :
    (∀ x : Fin 1 → ℝ, reluLayer (fun _ _ => (1 / 10 : ℝ) * 1) (fun _ : Fin 1 => (1 / 10 : ℝ) * 0)
        (fun _ => (1 : ℝ) / (1 / 10)) x = reluLayer (fun _ _ => (1 : ℝ)) (fun _ : Fin 1 => 0) (fun _ => 1) x) ∧
      ((1 / 10 : ℝ) * 1 < 1 / 2) ∧ ¬ ((1 : ℝ) < 1 / 2) := by
  refine ⟨fun x => ?_, by norm_num, by norm_num⟩
  have := rescale_same (I := Fin 1) (H := Fin 1) (fun _ _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1 / 10)
    (fun _ => by norm_num) x
  simpa using this

/-- **Control for `double_signers_ge`: `Q ≤ |A|` is needed.** At `N = 4`, `Q = 3`, the sets `{0}` and `{1}` share no
signer though `2Q − N = 2`. -/
theorem double_signers_needs_card :
    ¬ (2 * 3 - 4 ≤ (({0} : Finset (Fin 4)) ∩ {1}).card) := by
  decide

/-- **Control for `share_counts_iff`: `oP > 0` is needed.** At `oP = 0` no share works: at `p = 1/2`, the condition's
right side `0` is below `1/100` yet the judge is not moved (`share_none_of_oP_zero`). -/
theorem share_needs_oP :
    ¬ ((1 + 0 : ℝ) / ((1 - 0) * (100 - 0)) < 1 / 2 / (1 - 1 / 2) * (0 / 1)) ∧
      ¬ (1 - oppPosterior (1 / 2) 0 0 1) * 1 - oppPosterior (1 / 2) 0 0 1 * 100 < -0 := by
  exact ⟨by norm_num, share_none_of_oP_zero _ _ _ _ _ _ zero_le_one le_rfl⟩

end Veil.Panels3Controls

namespace Veil.Panels3Controls

/-- **Control for `Veil.Panels3.cert_answers_stand_fin`: the certificate is needed.** One outcome, one bad record,
an answer that changes at `X = 1` though certified at radius `1`: it changes with chance `1 > 𝔼[X]/(1 + 1) = 1/2`. -/
theorem cert_needs_radius :
    (∑ _ω : Unit, (if ∃ _i : Unit, (1 : ℕ) ≤ 1 ∧ True then (1 : ℝ) else 0)) >
      (∑ _ω : Unit, (1 : ℝ) * ((1 : ℕ) : ℝ)) / ((1 : ℕ) + 1) := by
  norm_num

/-- **Control for `Veil.Panels3.reach_cap_safe`: `c_I ≤ c` is needed.** One party, `m = 1`, `c = 1`, `c_I = 2`,
`φ = 1`, `u = 0`, `a = 1`: the cap `1/(1·(1 + 1) + 0) = 1/2` gives the hazard `1·(1/2) + 2·(1/2) = 3/2 > 1`. -/
theorem reach_needs_cI_le :
    Veil.hazard 1 1 (fun _ : Fin 1 => 0) (fun _ => 1 / 2) + 2 * ∑ _p : Fin 1, 1 * (1 / 2 : ℝ) > 1 := by
  rw [Veil.hazard_const 1 1 (1 / 2) _ (by simp)]
  norm_num

/-- **Control for `Veil.Panels3.lineage_removal_eq`: disjointness is needed.** Two parties found against on the same
event of chance `w = 1/2`: the whole-lineage rule removes with chance `1/2`, not `2·(1/2) = 1`. -/
theorem lineage_eq_needs_disjoint :
    (∑ ω : Bool, (if ∃ _i : Fin 2, ω = true then (1 / 2 : ℝ) else 0)) ≠ (2 : ℕ) * (1 / 2) := by
  norm_num

/-- **Control for `Veil.Panels3.lineage_removal_le`: it bounds removal through wrongful findings only.** Two parties,
no wrongful finding (`w = 0`), and a right finding against the adversary's party with chance `1`: the whole-lineage
rule removes the honest member with chance `1 > N_L·w = 0` (`Veil.Panels3.lineage_removal_all_le` adds that chance). -/
theorem lineage_removal_needs_wrongful :
    (∑ _ω : Unit, (if (∃ _i : Fin 2, False) ∨ True then (1 : ℝ) else 0)) = 1 ∧
      ¬ ((1 : ℝ) ≤ ((2 : ℕ) : ℝ) * 0) := by
  constructor
  · simp
  · norm_num

/-- **Control for `Veil.Panels3.excuse_factor_iff`: `κ_x > 0` is needed.** At `κ_o = 1`, `κ_x = 0`, `π_x = 1/2`,
`h_x = 0`, the factor is `1 ≤ 1` while the stated limit on `π_x` is `0 < 1/2`. -/
theorem excuse_needs_kx :
    ¬ (((1 : ℝ) + 0) / (1 + (1 - 1 / 2) * 0) ≤ 1 + 0 ↔ (1 / 2 : ℝ) ≤ 0 * (1 + 0) / ((1 + 0) * 0)) := by
  norm_num

end Veil.Panels3Controls

namespace Veil.Panels3Controls
open Veil.Panels3

/-- **Control: equal chances sum to the most.** At `ε = 3/4` and `T = 2`, the equal chances `1/2, 1/2` leave no harm
with chance `1/4 = 1 − ε` and sum to `1`; the unequal chances `3/4, 0` leave no harm with the same chance and sum to
`3/4`. -/
theorem eqChance_unequal_less : (1 - (1 / 2 : ℝ)) * (1 - 1 / 2) = 1 - 3 / 4 ∧
    (1 - (3 / 4 : ℝ)) * (1 - 0) = 1 - 3 / 4 ∧ (3 / 4 : ℝ) + 0 < 1 / 2 + 1 / 2 := by
  norm_num

/-- **Control: the charge needs `d_q > 0`.** If a qualification never finds the rise (`d_q = 0`), the rise stays
unseen in every round, and harm at chance `η = 1/10` each round sums past any bound: over `100` rounds it is `10`. -/
theorem requal_needs_dq : ∑ _t ∈ Finset.range 100, (1 / 10 : ℝ) * (1 - 0) ^ 0 = 10 := by
  norm_num

end Veil.Panels3Controls
