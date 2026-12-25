/-
veil: statistics of certification, second part (Section 7's statistical numbers; supplement Section S10,
Propositions S10.1, S10.4 and S10.6, and the catalog's Section 3). PROOFS, 5 December 2026.
The definitions and statements are those of statements/MeasuredII_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs are checked here: the word-for-word check, a build,
the axiom audit and a replay.
One round, or one draw of a pool's state, is a finite set of outcomes with nonnegative weights, as in `Veil.Measured`.
Numbers that are exact rationals are certified by `norm_num`; numbers that need a logarithm or a real power are pinned
by rational bounds (`Veil.Panels.log_bounds`, `Veil.Panels.ratio_bound`, and powers compared after raising to an
integer power). Reused here: `Veil.Measured.drawn_seats_conservative` and `choose_filter_eq_sum` (Proposition S10.4),
`Veil.Measured.foresight_cover_joint` (Proposition S10.1), `Veil.Measured.iotaW` and `rolloutHazard` (Proposition S10.5
and the load effect of Section 7), `Veil.Panels.log_bounds` and `ratio_bound`.
-/
import Veil.Measured
import Veil.Panels

open scoped BigOperators

namespace Veil.MeasuredII

open Veil Veil.Measured

noncomputable section

/-! ## Proposition S10.4: the estimate from selected records is unbiased when every seat drawn answers -/

section Selection

variable {Ω R : Type} [Fintype Ω] [DecidableEq R]

/-- **Proposition S10.4, the estimate from the passing seats has the rule's mean.** As in
`Veil.Measured.drawn_seats_conservative`: each plant's record `r` is fixed before any seat sees it, the plants selected
are those whose record passes `sel` (with at least `k` seats drawn), and, given the record, the seats drawn are a
uniform draw, so that every set of `k` of them all passes with the chance `π r` (`hdraw`). Then the estimate
`C(y, k)/C(n_A, k)`, with `y` the number of drawn seats that would pass, has over the selected plants exactly the mean
of `π`. -/
theorem drawn_seats_mean_eq (N k : ℕ) (P : Ω → ℝ) (rec : Ω → R) (seats : R → Finset (Fin N)) (sel : R → Bool)
    (pass : Ω → Fin N → Bool) (π : R → ℝ)
    (hsel : ∀ r, sel r = true → k ≤ (seats r).card)
    (hdraw : ∀ r, sel r = true →
      ∑ K ∈ (seats r).powersetCard k,
          ∑ ω, P ω * (if rec ω = r ∧ ∀ i ∈ K, pass ω i = true then 1 else 0) =
        ((seats r).card.choose k : ℝ) * π r * ∑ ω, P ω * (if rec ω = r then 1 else 0)) :
    ∑ ω, P ω * (if sel (rec ω) then π (rec ω) else 0) =
      ∑ ω, P ω * (if sel (rec ω) then
        ((((seats (rec ω)).filter (fun i => pass ω i = true)).card.choose k : ℕ) : ℝ) /
          (((seats (rec ω)).card.choose k : ℕ) : ℝ) else 0) := by
  have hfib : ∀ Φ : Ω → ℝ, ∑ ω, Φ ω = ∑ r ∈ Finset.univ.image rec, ∑ ω, (if rec ω = r then Φ ω else 0) := by
    intro Φ
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image rec) (g := rec)
      (fun ω _ => Finset.mem_image_of_mem rec (Finset.mem_univ ω)) Φ]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_filter _ _
  rw [hfib, hfib (fun ω => P ω * (if sel (rec ω) then
      ((((seats (rec ω)).filter (fun i => pass ω i = true)).card.choose k : ℕ) : ℝ) /
        (((seats (rec ω)).card.choose k : ℕ) : ℝ) else 0))]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hs : sel r = true
  · have hC : (((seats r).card.choose k : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (hsel r hs)).ne'
    have e1 : ∀ ω, (if rec ω = r then P ω * (if sel (rec ω) then π (rec ω) else 0) else 0) =
        π r * (P ω * (if rec ω = r then 1 else 0)) := by
      intro ω
      by_cases h1 : rec ω = r
      · simp [h1, hs]; ring
      · simp [h1]
    have e2 : ∀ ω, (if rec ω = r then P ω * (if sel (rec ω) then
        ((((seats (rec ω)).filter (fun i => pass ω i = true)).card.choose k : ℕ) : ℝ) /
          (((seats (rec ω)).card.choose k : ℕ) : ℝ) else 0) else 0) =
        (1 / (((seats r).card.choose k : ℕ) : ℝ)) * ∑ K ∈ (seats r).powersetCard k,
          P ω * (if rec ω = r ∧ ∀ i ∈ K, pass ω i = true then 1 else 0) := by
      intro ω
      by_cases h1 : rec ω = r
      · rw [if_pos h1, h1, if_pos hs, choose_filter_eq_sum, Finset.sum_div]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ => ?_
        by_cases h2 : ∀ i ∈ K, pass ω i = true
        · rw [if_pos h2, if_pos ⟨trivial, h2⟩]; ring
        · rw [if_neg h2, if_neg fun h => h2 h.2]; ring
      · simp [h1]
    rw [Finset.sum_congr rfl fun ω _ => e1 ω, Finset.sum_congr rfl fun ω _ => e2 ω, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_comm, hdraw r hs]
    field_simp
  · have hs' : sel r = false := by simpa using hs
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : rec ω = r
    · simp [h1, hs']
    · simp [h1]

/-- **Proposition S10.4, "and is unbiased when every seat drawn answers".** Under the premises of
`Veil.Measured.drawn_seats_conservative`, if on every selected plant every seat drawn answers, the estimate
`C(c, k)/C(n_A, k)`, with `c` the number of drawn seats that passed the plant or gave no answer, has over the selected
plants exactly the mean of the rule's chance `π`: the inequality of `drawn_seats_conservative` is an equality. -/
theorem drawn_seats_unbiased (N k : ℕ) (P : Ω → ℝ) (rec : Ω → R) (seats : R → Finset (Fin N)) (sel : R → Bool)
    (pass ans : Ω → Fin N → Bool) (π : R → ℝ)
    (hsel : ∀ r, sel r = true → k ≤ (seats r).card)
    (hdraw : ∀ r, sel r = true →
      ∑ K ∈ (seats r).powersetCard k,
          ∑ ω, P ω * (if rec ω = r ∧ ∀ i ∈ K, pass ω i = true then 1 else 0) =
        ((seats r).card.choose k : ℝ) * π r * ∑ ω, P ω * (if rec ω = r then 1 else 0))
    (hans : ∀ ω, sel (rec ω) = true → ∀ i ∈ seats (rec ω), ans ω i = true) :
    ∑ ω, P ω * (if sel (rec ω) then π (rec ω) else 0) =
      ∑ ω, P ω * (if sel (rec ω) then
        ((((seats (rec ω)).filter (fun i => pass ω i = true ∨ ans ω i = false)).card.choose k : ℕ) : ℝ) /
          (((seats (rec ω)).card.choose k : ℕ) : ℝ) else 0) := by
  rw [drawn_seats_mean_eq N k P rec seats sel pass π hsel hdraw]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hs : sel (rec ω) = true
  · have hf : (seats (rec ω)).filter (fun i => pass ω i = true ∨ ans ω i = false) =
        (seats (rec ω)).filter (fun i => pass ω i = true) := by
      refine Finset.filter_congr fun i hi => ?_
      simp [hans ω hs i hi]
    rw [hf]
  · have hs' : sel (rec ω) = false := by simpa using hs
    simp [hs']

end Selection

/-! ## Proposition S10.4: the test on several selections, the premise, and the load envelope -/

/-- **Proposition S10.4, "δ_s is split among them" (Boole's inequality).** Several changes or selections are tried on the
same records; test `i` errs (certifies when its null holds) on the outcomes where `err i` holds, with chance at most
`δ i`, and the `δ i` sum to at most `δ_s`. Then the chance that any of them errs is at most `δ_s`. -/
theorem boole_split {Ω : Type} [Fintype Ω] {n : ℕ} (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (err : Fin n → Ω → Bool)
    (δ : Fin n → ℝ) (δs : ℝ) (herr : ∀ i, ∑ ω, P ω * (if err i ω then 1 else 0) ≤ δ i) (hδ : ∑ i, δ i ≤ δs) :
    ∑ ω, P ω * (if ∃ i, err i ω = true then 1 else 0) ≤ δs := by
  have hpt : ∀ ω, P ω * (if ∃ i, err i ω = true then 1 else 0) ≤ ∑ i, P ω * (if err i ω then 1 else 0) := by
    intro ω
    by_cases h : ∃ i, err i ω = true
    · obtain ⟨i, hi⟩ := h
      rw [if_pos ⟨i, hi⟩]
      calc P ω * 1 = P ω * (if err i ω then 1 else 0) := by rw [if_pos hi]
        _ ≤ ∑ j, P ω * (if err j ω then 1 else 0) :=
          Finset.single_le_sum (f := fun j => P ω * (if err j ω then (1 : ℝ) else 0))
            (fun j _ => mul_nonneg (hP ω) (by split_ifs <;> norm_num)) (Finset.mem_univ i)
    · rw [if_neg h, mul_zero]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hP ω) (by split_ifs <;> norm_num)
  calc ∑ ω, P ω * (if ∃ i, err i ω = true then 1 else 0)
      ≤ ∑ ω, ∑ i, P ω * (if err i ω then 1 else 0) := Finset.sum_le_sum fun ω _ => hpt ω
    _ = ∑ i, ∑ ω, P ω * (if err i ω then 1 else 0) := Finset.sum_comm
    _ ≤ ∑ i, δ i := Finset.sum_le_sum fun i _ => herr i
    _ ≤ δs := hδ

/-- **Proposition S10.4, when the premise holds.** Let `f ℓ` be the chance that `k` authorizers drawn by the rule all pass
at load `ℓ` (the seats answering as they would under the change), nondecreasing in the load, and let `ℓ*` be the upper
end of the set `Λ` of loads the change can induce. Then `π*`, the largest such chance at those loads, is `f ℓ*`; and a
selected round whose load, given everything recorded before it, has any law (weights `w` summing to one) on loads at
least `ℓ*` has, given that past, chance at least `π*` that all `k` pass. -/
theorem monotone_load_premise {ι : Type} [Fintype ι] (f : ℝ → ℝ) (hf : Monotone f) (Λ : Set ℝ) (lstar : ℝ)
    (hstar : lstar ∈ Λ) (hup : ∀ l ∈ Λ, l ≤ lstar) (w load : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hsel : ∀ i, lstar ≤ load i) :
    IsGreatest (f '' Λ) (f lstar) ∧ f lstar ≤ ∑ i, w i * f (load i) := by
  refine ⟨⟨⟨lstar, hstar, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨l, hl, rfl⟩
    exact hf (hup l hl)
  · calc f lstar = ∑ i, w i * f lstar := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ i, w i * f (load i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf (hsel i)) (hw i)

/-- **Proposition S10.4, without a monotone load response rounds at `ℓ*` certify nothing.** Let `ℓ₀ < ℓ*` both be loads
the change can induce. If all `k` pass with chance `1` below `ℓ*` and `0` from `ℓ*` on, every round at a load of at
least `ℓ*` shows `0`, exactly as when all `k` pass with chance `0` at every load; yet `π*`, the largest chance at the
two loads, is `1` in the first and `0` in the second. -/
theorem falling_response_certifies_nothing (l0 lstar : ℝ) (h : l0 < lstar) :
    (∀ l, lstar ≤ l → (if l < lstar then (1 : ℝ) else 0) = 0) ∧
      max (if l0 < lstar then (1 : ℝ) else 0) (if lstar < lstar then (1 : ℝ) else 0) = 1 ∧
      max (0 : ℝ) 0 = 0 := by
  refine ⟨fun l hl => if_neg (not_lt.mpr hl), ?_, max_self 0⟩
  rw [if_pos h, if_neg (lt_irrefl lstar)]
  exact max_eq_left zero_le_one

/-- **Proposition S10.4, the load envelope.** Let bounds `U j` on the chance at the tested loads `ℓ j` hold together, and
suppose that throughout a set `S` of loads holding them and the load `ℓ`, the chance changes by at most `ϑ` per unit of
load. Then at `ℓ` the chance is at most `1` and at most `U j + ϑ·|ℓ − ℓ j|` for every `j`: at most
`min(1, min_j U j + ϑ·|ℓ − ℓ j|)`. -/
theorem load_envelope {J : Type} (f : ℝ → ℝ) (S : Set ℝ) (lj U : J → ℝ) (ϑ l : ℝ) (hl : l ∈ S)
    (hlj : ∀ j, lj j ∈ S) (hU : ∀ j, f (lj j) ≤ U j)
    (hlip : ∀ a ∈ S, ∀ b ∈ S, |f a - f b| ≤ ϑ * |a - b|) (h1 : f l ≤ 1) :
    f l ≤ 1 ∧ ∀ j, f l ≤ U j + ϑ * |l - lj j| := by
  refine ⟨h1, fun j => ?_⟩
  have h := hlip l hl (lj j) (hlj j)
  have h' := le_abs_self (f l - f (lj j))
  linarith [hU j]

/-- **The load envelope's worked numbers (Proposition S10.4; `examples/load_envelope.py`).** With every `U j = 8/1000`
and `ϑ = 1/1000` per unit of load, the envelope at distance `d ≥ 0` from a tested load meets the target `1/100` exactly
when `d ≤ 2`: within two units of a tested load. -/
theorem worked_load_envelope : ∀ d : ℝ, 8 / 1000 + 1 / 1000 * d ≤ 1 / 100 ↔ d ≤ 2 := by
  intro d
  constructor <;> intro h <;> linarith

/-! ## Proposition S10.6: access before intake -/

/-- **Proposition S10.6(1).** With `N > 0` eligible people of whom `A > 0` reach intake and `S` are served on time,
access is the share that reaches intake times the rate among applicants: `S/N = (A/N)·(S/A)`. -/
theorem access_split (N A S : ℝ) (hN : 0 < N) (hA : 0 < A) : S / N = (A / N) * (S / A) := by
  field_simp

/-- **Proposition S10.6(2).** If the share that reaches intake is at least `α ≥ 0` and the rate among applicants at
least `r ≥ 0`, access is at least `α·r`. -/
theorem access_lower (N A S α r : ℝ) (hN : 0 < N) (hA : 0 < A) (hα0 : 0 ≤ α) (hr0 : 0 ≤ r) (hα : α ≤ A / N)
    (hr : r ≤ S / A) : α * r ≤ S / N := by
  rw [access_split N A S hN hA]
  exact mul_le_mul hα hr hr0 (div_nonneg hA.le hN.le)

/-- **Proposition S10.6(3), first sentence.** The rate among applicants bounds access from below by nothing: for every
rate `r ∈ (0, 1]` and every `ε > 0` some counts `S ≤ A ≤ N` of people have the rate `S/A = 1`, at least `r`, and access
`S/N < ε`. -/
theorem rate_bounds_access_by_nothing (r ε : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hε : 0 < ε) :
    ∃ N A S : ℕ, S ≤ A ∧ A ≤ N ∧ 0 < A ∧ (S : ℝ) / A = 1 ∧ r ≤ (S : ℝ) / A ∧ (S : ℝ) / N < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (1 / ε))
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNe : 1 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  refine ⟨N, 1, 1, le_rfl, ?_, one_pos, by norm_num, by norm_num; exact hr1, ?_⟩
  · have : (1 : ℝ) ≤ N := hN1.le
    exact_mod_cast this
  · have hNpos : (0 : ℝ) < N := lt_trans one_pos hN1
    rw [Nat.cast_one, div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hε] at hNe
    linarith

/-- **Proposition S10.6(3), second sentence: the worked example (`examples/intake_access.py`).** Two groups of `50`
eligible people each all apply and `40` in each are served on time. After a change in the terms of entry `50` and `20`
apply and `45` and `18` are served on time. The rate among applicants rises from `80%` to `90%` in both groups;
access in the second group falls from `80%` to `36%`, and in total from `80/100` to `63/100`. -/
theorem worked_intake_access :
    ((40 : ℝ) / 50 < 45 / 50 ∧ (40 : ℝ) / 50 < 18 / 20) ∧ ((40 : ℝ) / 50 = 80 / 100 ∧ (45 : ℝ) / 50 = 90 / 100 ∧
      (18 : ℝ) / 20 = 90 / 100) ∧
      ((18 : ℝ) / 50 < 40 / 50 ∧ (18 : ℝ) / 50 = 36 / 100) ∧ ((45 + 18 : ℝ) / 100 < (40 + 40) / 100 ∧
      (45 + 18 : ℝ) = 63) := by
  norm_num

/-! ## Section S10: an exact randomization test on matched pairs -/

/-- **Section S10, the resolution of matched pairs.** `K ≥ 1` matched pairs are each assigned by a fair draw, so each of
the `2^K` sign assignments `σ` has chance `1/2^K`; the statistic `T` changes sign when every assignment is flipped. The
exact two-sided randomization p-value of the observed assignment `σ` is the share of assignments whose `|T|` is at least
the observed one. It is at least `2/2^K`, whatever the outcomes. -/
theorem randomization_p_floor (K : ℕ) (hK : 1 ≤ K) (T : (Fin K → Bool) → ℝ)
    (hT : ∀ σ, T (fun i => !σ i) = -T σ) (σ : Fin K → Bool) :
    (2 : ℝ) / 2 ^ K ≤ ((Finset.univ.filter fun σ' => |T σ| ≤ |T σ'|).card : ℝ) / 2 ^ K := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hne : σ ≠ fun i => !σ i := by
    intro h
    have := congrFun h ⟨0, hK⟩
    cases hσ : σ ⟨0, hK⟩ <;> simp [hσ] at this
  have hsub : ({σ, fun i => !σ i} : Finset (Fin K → Bool)) ⊆
      Finset.univ.filter fun σ' => |T σ| ≤ |T σ'| := by
    intro τ hτ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hτ with rfl | rfl
    · exact le_rfl
    · rw [hT, abs_neg]
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at this
  exact_mod_cast this

/-- **The pairs' worked numbers (`examples/pair_resolution.py`).** The least p-value is `2/2^5 = 1/16`, above `0.05`,
with five pairs, and `2/2^6 = 1/32`, at most `0.05`, with six. -/
theorem worked_pair_resolution :
    (2 : ℝ) / 2 ^ 5 = 1 / 16 ∧ (5 / 100 : ℝ) < 1 / 16 ∧ (2 : ℝ) / 2 ^ 6 = 1 / 32 ∧ (1 / 32 : ℝ) ≤ 5 / 100 := by
  norm_num

/-! ## The catalog's Section 3.1: reductions from safeguards do not add -/

section Joint

variable {Ω : Type} [Fintype Ω]

/-- **The catalog's Section 3.1, two marginal bounds give a joint bound of the smaller.** Two checks miss a harmful
request on the outcomes where `A`, respectively `B`, holds, with chances at most `a` and `b`. Then both miss with chance
at most `min(a, b)`. -/
theorem joint_miss_le_min (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (A B : Ω → Bool) (a b : ℝ)
    (hA : ∑ ω, P ω * (if A ω then 1 else 0) ≤ a) (hB : ∑ ω, P ω * (if B ω then 1 else 0) ≤ b) :
    ∑ ω, P ω * (if A ω && B ω then 1 else 0) ≤ min a b := by
  have h1 : ∑ ω, P ω * (if A ω && B ω then 1 else 0) ≤ ∑ ω, P ω * (if A ω then 1 else 0) :=
    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (by cases A ω <;> cases B ω <;> simp) (hP ω)
  have h2 : ∑ ω, P ω * (if A ω && B ω then 1 else 0) ≤ ∑ ω, P ω * (if B ω then 1 else 0) :=
    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (by cases A ω <;> cases B ω <;> simp) (hP ω)
  exact le_min (h1.trans hA) (h2.trans hB)

/-- **The catalog's Section 3.1, the marginal bounds cannot give the product.** Two checks that miss together on the
same event of chance `1/10` each miss with chance `1/10` and miss jointly with chance `1/10`, not `1/100`; two that miss
the same `1` in `200` miss jointly with chance `1/200`, within `1/100`. -/
theorem joint_miss_attained (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let P : Bool → ℝ := fun b => if b then p else 1 - p
    (∑ ω, P ω * (if ω then 1 else 0) = p ∧ ∑ ω, P ω * (if ω && ω then 1 else 0) = p) ∧
      ((1 / 10 : ℝ) * (1 / 10) < 1 / 10 ∧ (1 / 200 : ℝ) ≤ 1 / 100) := by
  intro P
  refine ⟨⟨?_, ?_⟩, by norm_num⟩ <;> simp [P, Fintype.sum_bool]

/-- **The catalog's Section 3.1, one sufficient route to the product.** If the second check misses at most a share `c`
of what the first misses, and the first misses with chance at most `a`, both miss with chance at most `c·a`: `1/100` for
`c = a = 1/10`. -/
theorem joint_miss_conditional (P : Ω → ℝ) (A B : Ω → Bool) (a c : ℝ) (hc : 0 ≤ c)
    (hA : ∑ ω, P ω * (if A ω then 1 else 0) ≤ a)
    (hBA : ∑ ω, P ω * (if A ω && B ω then 1 else 0) ≤ c * ∑ ω, P ω * (if A ω then 1 else 0)) :
    ∑ ω, P ω * (if A ω && B ω then 1 else 0) ≤ c * a ∧ (1 / 10 : ℝ) * (1 / 10) = 1 / 100 := by
  exact ⟨hBA.trans (mul_le_mul_of_nonneg_left hA hc), by norm_num⟩

end Joint

/-- **The catalog's Section 3.2, two upper bounds give no difference.** If the candidate's chance `c` and the rival's
`r` are only known to lie in `[0, 92]` and `[0, 140]` (per million), the difference `r − c` can be anywhere in `[−92,
140]`, both ends attained; chances `90` and `10` are consistent with the bounds, and then the configuration with the
smaller bound has the larger chance by `80`. -/
theorem bounds_allow_any_difference :
    (∀ c r : ℝ, 0 ≤ c → c ≤ 92 → 0 ≤ r → r ≤ 140 → -92 ≤ r - c ∧ r - c ≤ 140) ∧
      ((140 : ℝ) - 0 = 140 ∧ (0 : ℝ) - 92 = -92) ∧
      ((90 : ℝ) ≤ 92 ∧ (10 : ℝ) ≤ 140 ∧ (90 : ℝ) - 10 = 80) := by
  refine ⟨fun c r h0 h1 h2 h3 => ⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩

/-- **The catalog's Section 3.2, the additive rule's numbers (`examples/menu_choice.py`).** With a tolerance of `100`
per million and a failure chance of `50` per million, the additive rule `b + α ≤ ε` allows a chance of harm with the
certificates holding of at most `50` per million; the total-probability form `b + (1 − b)·α ≤ ε` allows `b` up to
`(ε − α)/(1 − α)`, `50.0025` per million to four decimals (as a share: `|b·10^6 − 50.0025| ≤ 5·10⁻⁵`); a test at the
`0.5%` level fails with chance up to `5,000` per million. -/
theorem worked_menu_additive :
    (∀ b : ℝ, b + 50 / 10 ^ 6 ≤ 100 / 10 ^ 6 ↔ b ≤ 50 / 10 ^ 6) ∧
      (∀ b : ℝ, b + (1 - b) * (50 / 10 ^ 6) ≤ 100 / 10 ^ 6 ↔ b ≤ (50 / 10 ^ 6) / (1 - 50 / 10 ^ 6)) ∧
      |(50 / 10 ^ 6 : ℝ) / (1 - 50 / 10 ^ 6) * 10 ^ 6 - 500025 / 10000| ≤ 5 / 10 ^ 5 ∧
      (5 / 1000 : ℝ) * 10 ^ 6 = 5000 := by
  refine ⟨fun b => ⟨fun h => by linarith, fun h => by linarith⟩, fun b => ?_, by norm_num [abs_le], by norm_num⟩
  rw [le_div_iff₀ (by norm_num)]
  constructor <;> intro h <;> nlinarith

/-- **The catalog's Section 3.2, a menu that omits a configuration (`examples/menu_omission.py`).** Three configurations
of equal service and cost have exact chances `80`, `90` and `40` per million; a menu that registers only the first two
selects `80`, while the omitted configuration has half that chance. -/
theorem worked_menu_omission : min (80 : ℝ) 90 = 80 ∧ (40 : ℝ) = 80 / 2 ∧ min (min (80 : ℝ) 90) 40 = 40 := by
  norm_num

/-! ## The catalog's Section 3.5: three elementary rows of its table of safeguards -/

/-- **The catalog's Section 3.5 (safeguard E3), the best of `N` tries.** `N` independent tries each pass with chance `p
∈ [0, 1]` (the law on `Fin N → Bool` that is the product of the tries' laws). At least one passes with chance `1 − (1 −
p)^N`. -/
theorem best_of_tries (N : ℕ) (p : ℝ) :
    ∑ σ : Fin N → Bool, (∏ i, (if σ i then p else 1 - p)) * (if ∃ i, σ i = true then 1 else 0) =
      1 - (1 - p) ^ N := by
  have htot : ∑ σ : Fin N → Bool, ∏ i, (if σ i then p else 1 - p) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) => if b then p else 1 - p)]
    simp [Fintype.sum_bool]
  have hnone : ∑ σ : Fin N → Bool, (∏ i, (if σ i then p else 1 - p)) * (if ∀ i, σ i = false then 1 else 0) =
      (1 - p) ^ N := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro σ _ hσ
      have : ¬ ∀ i, σ i = false := fun h => hσ (funext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsplit : ∀ σ : Fin N → Bool, (∏ i, (if σ i then p else 1 - p)) * (if ∃ i, σ i = true then 1 else 0) =
      ∏ i, (if σ i then p else 1 - p) - (∏ i, (if σ i then p else 1 - p)) * (if ∀ i, σ i = false then 1 else 0) := by
    intro σ
    by_cases h : ∀ i, σ i = false
    · have : ¬ ∃ i, σ i = true := fun ⟨i, hi⟩ => by simp [h i] at hi
      simp [h, this]
    · have : ∃ i, σ i = true := by
        push_neg at h
        obtain ⟨i, hi⟩ := h
        exact ⟨i, by simpa using hi⟩
      simp [h, this]
  rw [Finset.sum_congr rfl fun σ _ => hsplit σ, Finset.sum_sub_distrib, htot, hnone]

/-- **The catalog's Section 3.5 (safeguard E6), a leak over `T` rounds.** A leak with chance `ℓ ∈ [0, 1]` a round,
independently, happens within `T` rounds with chance `1 − (1 − ℓ)^T ≤ ℓ·T` (Bernoulli's inequality). -/
theorem leak_within_le (ℓ : ℝ) (T : ℕ) (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ 1) : 1 - (1 - ℓ) ^ T ≤ ℓ * T := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ℓ by linarith) T
  have e : (1 : ℝ) + -ℓ = 1 - ℓ := by ring
  rw [e] at this
  linarith

/-- **The catalog's Section 3.5 (safeguard L11), corrupted groups.** If the number `X ≥ 0` of corrupted groups among
those that answer has mean `E[X]`, and a certified answer changes only when more than `r` of them are corrupted, it
changes with chance at most `E[X]/(r + 1)` (Markov's inequality, on a finite set of outcomes with weights `P` summing to
one). -/
theorem corrupted_groups_markov {Ω : Type} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (X : Ω → ℕ) (r : ℕ) :
    ∑ ω, P ω * (if r + 1 ≤ X ω then 1 else 0) ≤ (∑ ω, P ω * (X ω : ℝ)) / (r + 1) := by
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : r + 1 ≤ X ω
  · rw [if_pos h, mul_one]
    have : ((r : ℝ) + 1) ≤ X ω := by exact_mod_cast h
    nlinarith [hP ω]
  · rw [if_neg h, mul_zero, zero_mul]
    exact mul_nonneg (hP ω) (Nat.cast_nonneg _)

/-! ## Proposition S10.1 with independent verdicts and the certificate event together -/

section Foresight

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- **Proposition S10.1, one round, with the certificate event and independent verdicts.** As in
`Veil.Measured.foresight_cover_joint`, but where the certificates hold in a round that is not blind an attempt through
party `p` escapes with chance at most the product `∏ i, pass ω p i` of its `k` authorizers' pass chances given the
state (the verdicts independent given the state), each in `[0, ρ_A]`. Then the chance of a harm through the bottleneck
while the certificates hold is at most `γ·ῑ·Top_m(e) + Σ_p u p·e p` with `ῑ = s̄ + (1 − s̄)·ρ_A^k`, whatever the
adversary knows. -/
theorem foresight_cover_product (m k : ℕ) (γ ρ sbar pS own : ℝ) (P : Ω → ℝ) (blind cert : Ω → Bool)
    (A : Ω → Finset ι) (att esc hm : Ω → ι → ℝ) (pass : Ω → ι → Fin k → ℝ) (u e : ι → ℝ)
    (hm_le : m ≤ Fintype.card ι) (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (hs : ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar)
    (hγ : 0 ≤ γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (he : ∀ p, 0 ≤ e p)
    (hA : ∀ ω, cert ω = true → (A ω).card ≤ m)
    (hatt0 : ∀ ω p, 0 ≤ att ω p) (hatt1 : ∀ ω p, att ω p ≤ 1)
    (hesc0 : ∀ ω p, 0 ≤ esc ω p) (hesc1 : ∀ ω p, esc ω p ≤ 1)
    (hpass0 : ∀ ω p i, 0 ≤ pass ω p i) (hpass : ∀ ω p i, cert ω = true → blind ω = false → pass ω p i ≤ ρ)
    (hdraw : ∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ∏ i, pass ω p i)
    (hhm0 : ∀ ω p, 0 ≤ hm ω p) (hhm : ∀ ω p, cert ω = true → hm ω p ≤ γ * e p)
    (hown : own ≤ ∑ p, u p * e p)
    (hS : pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own) :
    pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρ ^ k)) u e := by
  refine foresight_cover_joint m γ (ρ ^ k) sbar pS own P blind cert A att esc hm u e hm_le hP0 hP1 hs hγ
    (pow_nonneg hρ0 k) (pow_le_one₀ hρ0 hρ1) he hA hatt0 hatt1 hesc0 hesc1 ?_ hhm0 hhm hown hS
  intro ω p hc hb
  refine (hdraw ω p hc hb).trans ?_
  calc ∏ i, pass ω p i ≤ ∏ _i : Fin k, ρ :=
        Finset.prod_le_prod₀ (s := Finset.univ) (h0 := fun i _ => hpass0 ω p i)
          (h1 := fun i _ => hpass ω p i hc hb)
    _ = ρ ^ k := by simp

end Foresight

/-! ## Proposition 7.20 and supplement Section S8: five fronts -/

/-- **Five fronts at one removal bound (Section 7, after Proposition 7.20; supplement Section S8).** For `η, κ ≥ 0` with
`η + κ > 0` and `M` lives, the value `1 − (κ/(η + κ))^M` of attacking one front at a time is at most `M·η/(η + κ)`. -/
theorem fronts_value_le (η κ : ℝ) (M : ℕ) (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hpos : 0 < η + κ) :
    1 - (κ / (η + κ)) ^ M ≤ M * (η / (η + κ)) := by
  have hx0 : 0 ≤ η / (η + κ) := div_nonneg hη hpos.le
  have hx1 : η / (η + κ) ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have e : κ / (η + κ) = 1 - η / (η + κ) := by field_simp; ring
  rw [e]
  have := leak_within_le (η / (η + κ)) M hx0 hx1
  linarith

/-- (helper) The worked removal's power `g = (1 − s_J)·P(Bin(12, 423/500) ≥ 10)` as a rational. -/
theorem worked_g_eq :
    (1 - 1 / 10 ^ 4 : ℝ) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j) =
        352497917568077544568419774128524869 / 488281250000000000000000000000000000 := by
  have hIcc : Finset.Icc 10 12 = {10, 11, 12} := by decide
  rw [hIcc]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

/-- **The five fronts' worked numbers (Section 7, after Proposition 7.20; `examples/removal_check.py`).** With the worked
removal's `η = γ·ῑ_2` and `κ = (1 − ῑ_2)·g` (`Veil.Panels.worked_removal`), attacking the five fronts one at a time
gives `1 − (κ/(η + κ))^5 = 2.3987·10⁻⁴` and the bound `5η/(η + κ)` is `2.3990·10⁻⁴` (each to five significant
figures), the first below the second. (The text's `2.3988·10⁻⁴` is the script's, with `g` rounded to `0.7219`.) -/
theorem worked_five_fronts :
    let g : ℝ := (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j)
    let η : ℝ := 1 / 1000 * Veil.Panels.iota2
    let κ : ℝ := (1 - Veil.Panels.iota2) * g
    |1 - (κ / (η + κ)) ^ 5 - 23987 / 10 ^ 8| ≤ 5 / 10 ^ 9 ∧ |5 * (η / (η + κ)) - 23990 / 10 ^ 8| ≤ 5 / 10 ^ 9 ∧
      1 - (κ / (η + κ)) ^ 5 < 5 * (η / (η + κ)) := by
  intro g η κ
  have hg : g = 352497917568077544568419774128524869 / 488281250000000000000000000000000000 := worked_g_eq
  have hκv : κ = (1 - Veil.Panels.iota2) * g := rfl
  have hηv : η = 1 / 1000 * Veil.Panels.iota2 := rfl
  rw [hκv, hηv, hg]
  norm_num [Veil.Panels.iota2, abs_le]

/-! ## Section 7: the worked numbers of strength, load, the hold and its rivals -/

/-- **Strength (Section 7; `examples/delta_strength.py`).** With `Δ = 1/10` and `π_1 = (1 − q̄)/10 = 47/500`, the bound
with `q̄ + Δ` in place of `q̄`, `s + (1 − s)(q̄ + Δ + π_1)^2`, is `0.074` to three decimals. -/
theorem worked_delta_bound :
    |1 / 100 + (1 - 1 / 100) * (6 / 100 + 1 / 10 + (1 - 6 / 100) * (1 / 10) : ℝ) ^ 2 - 74 / 1000| ≤ 5 / 10000 := by
  norm_num [abs_le]

/-- (helper) `iotaW k` is nondecreasing on `[0, ∞)`. -/
theorem iotaW_mono (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : iotaW k x ≤ iotaW k y := by
  unfold iotaW
  have h1 : 0 ≤ 6 / 100 + (1 - 6 / 100) * x := by nlinarith
  have h2 : 6 / 100 + (1 - 6 / 100) * x ≤ 6 / 100 + (1 - 6 / 100) * y := by nlinarith
  have := pow_le_pow_left₀ h1 h2 k
  nlinarith

/-- (helper) The change at its full extent, `rolloutHazard 1`, is nondecreasing in the miss chance on `[0, ∞)`. -/
theorem rolloutHazard_one_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : rolloutHazard 1 x ≤ rolloutHazard 1 y := by
  unfold rolloutHazard
  have h3 := iotaW_mono 3 hx hxy
  have h2 := iotaW_mono 2 hx hxy
  nlinarith

/-- (helper) `b^(p/q) ≤ c` when `b^p ≤ c^q`, for `b, c ≥ 0`, `q ≥ 1`. -/
theorem rpow_div_le (b c : ℝ) (p q : ℕ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : q ≠ 0) (h : b ^ p ≤ c ^ q) :
    b ^ ((p : ℝ) / q) ≤ c := by
  have hpow : (b ^ ((p : ℝ) / q)) ^ q = b ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, div_mul_cancel₀ _ (by exact_mod_cast hq), Real.rpow_natCast]
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hb _) hc hq, hpow]
  exact h

/-- (helper) `c ≤ b^(p/q)` when `c^q ≤ b^p`, for `b, c ≥ 0`, `q ≥ 1`. -/
theorem le_rpow_div (b c : ℝ) (p q : ℕ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : q ≠ 0) (h : c ^ q ≤ b ^ p) :
    c ≤ b ^ ((p : ℝ) / q) := by
  have hpow : (b ^ ((p : ℝ) / q)) ^ q = b ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, div_mul_cancel₀ _ (by exact_mod_cast hq), Real.rpow_natCast]
  rw [← pow_le_pow_iff_left₀ hc (Real.rpow_nonneg hb _) hq, hpow]
  exact h

/-- **The load effect (Section 7, "Load"; `examples/spillover.py`, part B).** A third authorizer on the half of every
party's exposure that lies in one class raises the load by a quarter; if the honest miss chance grows with load as
`(1/10)·(5/4)^η`, the change at its full extent lowers the round's hazard below that of the plan in force for every
elasticity `η ∈ [0, 1.745]` and raises it for every `η ≥ 1.755`: the gain is gone at `η = 1.75`, to two decimals. -/
theorem worked_breakeven_elasticity :
    (∀ η : ℝ, 0 ≤ η → η ≤ 349 / 200 →
        rolloutHazard 1 (1 / 10 * (5 / 4 : ℝ) ^ η) < rolloutHazard 0 (1 / 10)) ∧
      ∀ η : ℝ, 351 / 200 ≤ η → rolloutHazard 0 (1 / 10) < rolloutHazard 1 (1 / 10 * (5 / 4 : ℝ) ^ η) := by
  have hw := worked_rollout
  obtain ⟨-, -, -, -, -, -, -, -, hlo, hhi⟩ := hw
  constructor
  · intro η h0 h1
    have hmono : (5 / 4 : ℝ) ^ η ≤ (5 / 4 : ℝ) ^ ((349 : ℕ) / (200 : ℕ) : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      norm_num; exact h1
    have hb : (5 / 4 : ℝ) ^ ((349 : ℕ) / (200 : ℕ) : ℝ) ≤ 1477 / 1000 :=
      rpow_div_le _ _ 349 200 (by norm_num) (by norm_num) (by norm_num)
        (by rw [show (349 : ℕ) = 100 * 3 + 49 by norm_num, pow_add, pow_mul]; norm_num)
    have hx0 : 0 ≤ 1 / 10 * (5 / 4 : ℝ) ^ η := by positivity
    have hle : 1 / 10 * (5 / 4 : ℝ) ^ η ≤ 1477 / 10000 := by linarith
    exact lt_of_le_of_lt (rolloutHazard_one_mono hx0 hle) hlo
  · intro η h1
    have hmono : (5 / 4 : ℝ) ^ ((351 : ℕ) / (200 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) ^ η := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      norm_num; exact h1
    have hb : 1479 / 1000 ≤ (5 / 4 : ℝ) ^ ((351 : ℕ) / (200 : ℕ) : ℝ) :=
      le_rpow_div _ _ 351 200 (by norm_num) (by norm_num) (by norm_num)
        (by rw [show (351 : ℕ) = 27 * 13 by norm_num, pow_mul]; norm_num)
    have hge : 1479 / 10000 ≤ 1 / 10 * (5 / 4 : ℝ) ^ η := by linarith
    exact lt_of_lt_of_le hhi (rolloutHazard_one_mono (by norm_num) hge)

/-- **One law is enough for the sign to turn (supplement, after Proposition S10.5).** With the honest miss chance
`(1/10)·(ℓ/ℓ₀)^2`, at share `σ = 1/2` (load `9/8`) a request with the third authorizer escapes with chance `0.0157`
against `0.0417` without it, and the change at its full extent (load `5/4`) has hazard `0.0356`, above the plan in
force (`0.0335`). -/
theorem worked_square_law :
    |iotaW 3 (1 / 10 * (9 / 8) ^ 2) - 157 / 10000| ≤ 5 / 10 ^ 5 ∧
      |iotaW 2 (1 / 10 * (9 / 8) ^ 2) - 417 / 10000| ≤ 5 / 10 ^ 5 ∧
      |rolloutHazard 1 (1 / 10 * (5 / 4) ^ 2) - 356 / 10000| ≤ 5 / 10 ^ 5 ∧
      rolloutHazard 0 (1 / 10) < rolloutHazard 1 (1 / 10 * (5 / 4) ^ 2) := by
  simp only [rolloutHazard, iotaW]
  norm_num [abs_le]

/-- **The hold's observed plants (Section 7, after Proposition 7.17; `examples/hold_observed_plants.py`).** With `900`
draws at `δ/8 = 1/8000` and no batch in which exactly one plant of the class passed, the bound
`1 − (1/8000)^(1/900)` on that event's chance divided by `P = 3` is `0.0033`; a fourth plant of the class in each batch
raises halts outside blind rounds to `1 − (1 − ((1 − q̄)·θ₀)^2)^4 = 0.035`. -/
theorem worked_hold_top :
    |(1 - (1 / 8000 : ℝ) ^ ((1 : ℝ) / 900)) / 3 - 33 / 10000| ≤ 5 / 10 ^ 5 ∧
      |1 - (1 - (94 / 100 * (1 / 10) : ℝ) ^ 2) ^ 4 - 35 / 1000| ≤ 5 / 10000 := by
  have hlo : (495031959 / 500000000 : ℝ) ≤ (1 / 8000 : ℝ) ^ ((1 : ℝ) / 900) := by
    rw [Veil.Panels.le_rpow_iff _ _ 900 900 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      show (900 : ℕ) = 180 * 5 by norm_num, pow_mul]
    norm_num
  have hhi : (1 / 8000 : ℝ) ^ ((1 : ℝ) / 900) ≤ 990063919 / 1000000000 := by
    rw [Veil.Panels.rpow_le_iff _ _ 900 900 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      show (900 : ℕ) = 180 * 5 by norm_num, pow_mul]
    norm_num
  refine ⟨?_, by norm_num [abs_le]⟩
  rw [abs_le]
  constructor <;> linarith

/-- (definition) An honest request is refused by at least one of `k` seats: by honest seats only (refusing with chance
`f = 1/100`), or with adversarial seats (share `q̄ = 6/100`) refusing every honest request. -/
def refusalK (k : ℕ) (adversary : Bool) : ℝ :=
  if adversary then 1 - ((1 - 6 / 100) * (1 - 1 / 100)) ^ k else 1 - (1 - 1 / 100) ^ k

/-- (definition) A batch with three plants on panels of two seats halts: outside blind rounds with honest seats only
(each seat passing a plant with chance `(1 − q̄)·θ₀ = 47/500`), or when adversarial seats pass plants (each seat with
chance `ρ_A = 77/500`). -/
def haltHold (adversary : Bool) : ℝ :=
  if adversary then 1 - (1 - (77 / 500 : ℝ) ^ 2) ^ 3 else 1 - (1 - (47 / 500 : ℝ) ^ 2) ^ 3

/-- **The hold against its rivals: budget and escape (Section 7; `examples/hold_rival.py`).** With `100/9` requests a
batch, three plants on panels of two cost `6·9/100 = 0.54` extra seat reviews a request. At `k = 3` the rival matched in
budget (one more authorizer for `54` requests in `100`) escapes with chance `0.0120` and a fourth authorizer with
`0.0106`; at `k = 2`, `0.0228` and `0.0136`. -/
theorem worked_hold_rivals :
    (6 : ℝ) / (100 / 9) = 54 / 100 ∧
      |54 / 100 * Veil.Panels.iota3 + (1 - 54 / 100) * Veil.Panels.iota3 - Veil.Panels.iota3| = 0 ∧
      |54 / 100 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 4) + (1 - 54 / 100) * Veil.Panels.iota3 - 120 / 10000|
        ≤ 5 / 10 ^ 5 ∧
      |1 / 100 + (1 - 1 / 100) * (77 / 500 : ℝ) ^ 4 - 106 / 10000| ≤ 5 / 10 ^ 5 ∧
      |54 / 100 * Veil.Panels.iota3 + (1 - 54 / 100) * Veil.Panels.iota2 - 228 / 10000| ≤ 5 / 10 ^ 5 ∧
      |Veil.Panels.iota3 - 136 / 10000| ≤ 5 / 10 ^ 5 := by
  norm_num [Veil.Panels.iota2, Veil.Panels.iota3, abs_le]

/-- **The hold's service (Section 7; `examples/hold_rival.py`).** With `f = 1/100` and honest seats only, a request at
`k = 3` is delivered in its own round with chance `(1 − refused)(1 − halt)`: `0.945` under the hold, `0.961` under a
fourth authorizer, `0.970` under three, and by the next round under the hold `(1 − refused)(1 − halt^2) = 0.970`; with
adversarial seats that refuse sound requests and pass plants, `0.750`, `0.750` and `0.806`. In a blind round a held
batch halts with chance at least `1 − (1 − (94/100)^2)^3 = 0.998`. A request delivered costs `3.54/((1 − halt)(1 −
refused))` seat reviews under the hold, `3.75`; `4/(1 − refused)` under a fourth authorizer, `4.16`; and
`3.54/(1 − refused)` under the matched rival, `3.67`. The least share `v` of the work's value a fallback must deliver for
the hold to deliver as much within the round as a fourth authorizer, `((1 − ref₄)/(1 − ref₃) − (1 − halt))/halt`, is
`0.619`, so `v ≥ 0.62` suffices. -/
theorem worked_hold_service :
    |(1 - refusalK 3 false) * (1 - haltHold false) - 945 / 1000| ≤ 5 / 10000 ∧
      |1 - refusalK 4 false - 961 / 1000| ≤ 5 / 10000 ∧ |1 - refusalK 3 false - 970 / 1000| ≤ 5 / 10000 ∧
      |(1 - refusalK 3 false) * (1 - haltHold false ^ 2) - 970 / 1000| ≤ 5 / 10000 ∧
      |(1 - refusalK 3 true) * (1 - haltHold true) - 750 / 1000| ≤ 5 / 10000 ∧
      |1 - refusalK 4 true - 750 / 1000| ≤ 5 / 10000 ∧ |1 - refusalK 3 true - 806 / 1000| ≤ 5 / 10000 ∧
      998 / 1000 ≤ 1 - (1 - (94 / 100 : ℝ) ^ 2) ^ 3 ∧
      |(3 + 54 / 100) / ((1 - haltHold false) * (1 - refusalK 3 false)) - 375 / 100| ≤ 5 / 1000 ∧
      |4 / (1 - refusalK 4 false) - 416 / 100| ≤ 5 / 1000 ∧
      |(3 + 54 / 100) / (1 - (54 / 100 * refusalK 4 false + (1 - 54 / 100) * refusalK 3 false)) - 367 / 100|
        ≤ 5 / 1000 ∧
      |((1 - refusalK 4 false) / (1 - refusalK 3 false) - (1 - haltHold false)) / haltHold false - 619 / 1000|
        ≤ 5 / 10000 := by
  norm_num [refusalK, haltHold, abs_le]

/-- **Fully blind worlds under the hold (Section 7; `examples/horizon_labels.py`).** Where the blind rounds are fully
blind, three plants on panels of two leave an escape only when every plant's panel holds an adversarial seat; the
hazard they add is `γ·s·m·D·(1 − (94/100)^2)^3`, `9.5·10⁻⁸` a round, and through them alone the chance
`1 − (1 − q)^t` of a harm reaches `1%` at `t = ln(0.99)/ln(1 − q)`, about `106,000` rounds (between `105,500` and
`106,500`). -/
theorem worked_fully_blind :
    let q : ℝ := 1 / 1000 * (1 / 100) * 6 * 1 * (1 - (94 / 100) ^ 2) ^ 3
    |q - 95 / 10 ^ 9| ≤ 5 / 10 ^ 10 ∧ |Real.log (99 / 100) / Real.log (1 - q) - 106000| ≤ 500 := by
  intro q
  have hA := Veil.Panels.log_bounds (99 / 100) (1 / 100) 6 (by norm_num) (by norm_num) (by norm_num)
  have hB := Veil.Panels.log_bounds (1 - q) q 2 rfl (by norm_num [q]) (by norm_num [q])
  refine ⟨by norm_num [q, abs_le], ?_⟩
  exact Veil.Panels.ratio_bound hA.1 hA.2 hB.1 hB.2 (by norm_num [Finset.sum_range_succ])
    (by norm_num [q, Finset.sum_range_succ]) (by norm_num)
    (by norm_num [q, Finset.sum_range_succ]) (by norm_num [q, Finset.sum_range_succ])

/-! ## Section 7: wrongful findings -/

/-- (definition) A panel of `k` judges' wrongful chance when they are wrong together with chance `s_J = 10⁻⁶` and
independently otherwise, each with chance `q_J = 1/4`: `w_k = s_J + (1 − s_J)·q_J^k`. -/
def wk (k : ℕ) : ℝ := 1 / 10 ^ 6 + (1 - 1 / 10 ^ 6) * (1 / 4) ^ k

/-- **Trials covered by even charges (Section 7, after Proposition 7.18; `examples/wrongful_findings.py`).** Even
charges cover `⌊ε_W/w_k⌋` trials with `ε_W = 1/100`: panels of `12` cover `9,437`; panels of `17` or more cover
`9,999`, for every `k ≥ 17`; and no panel covers `ε_W/s_J = 10,000`. -/
theorem worked_panel_counts_all :
    ⌊(1 / 100 : ℝ) / wk 12⌋₊ = 9437 ∧ (∀ k : ℕ, 17 ≤ k → ⌊(1 / 100 : ℝ) / wk k⌋₊ = 9999) ∧
      ∀ k : ℕ, ⌊(1 / 100 : ℝ) / wk k⌋₊ < 10000 := by
  have hpos : ∀ k, 0 < wk k := fun k => by unfold wk; positivity
  have hlt : ∀ k, (1 / 100 : ℝ) / wk k < 10000 := by
    intro k
    rw [div_lt_iff₀ (hpos k)]
    unfold wk
    have : (0 : ℝ) < (1 / 4) ^ k := by positivity
    nlinarith
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [Nat.floor_eq_iff (div_nonneg (by norm_num) (hpos 12).le)]
    constructor
    · rw [le_div_iff₀ (hpos 12)]; norm_num [wk]
    · rw [div_lt_iff₀ (hpos 12)]; norm_num [wk]
  · intro k hk
    rw [Nat.floor_eq_iff (div_nonneg (by norm_num) (hpos k).le)]
    constructor
    · rw [le_div_iff₀ (hpos k)]
      have hp : (1 / 4 : ℝ) ^ k ≤ (1 / 4) ^ 17 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      unfold wk
      have : ((9999 : ℕ) : ℝ) * (1 / 10 ^ 6 + (1 - 1 / 10 ^ 6) * (1 / 4) ^ 17) ≤ 1 / 100 := by norm_num
      nlinarith
    · have := hlt k
      norm_num at this ⊢
      linarith
  · have h := hlt k
    have h0 : (0 : ℝ) ≤ (1 / 100 : ℝ) / wk k := by have := hpos k; positivity
    have := Nat.floor_lt h0 |>.mpr (by exact_mod_cast h)
    exact_mod_cast this

/-- (helper) `y^n > 1/2` when `n < log(1/2)/log y`, for `0 < y < 1`. -/
theorem half_lt_pow_of_lt (y : ℝ) (n : ℕ) (hy0 : 0 < y) (hy1 : y < 1)
    (h : (n : ℝ) < Real.log (1 / 2) / Real.log y) : 1 / 2 < y ^ n := by
  have hL : Real.log y < 0 := Real.log_neg hy0 hy1
  rw [lt_div_iff_of_neg hL] at h
  rw [← Real.exp_log hy0, ← Real.exp_nat_mul]
  calc (1 / 2 : ℝ) = Real.exp (Real.log (1 / 2)) := (Real.exp_log (by norm_num)).symm
    _ < Real.exp (n * Real.log y) := Real.exp_lt_exp.mpr h

/-- (helper) `y^n ≤ 1/2` when `log(1/2)/log y ≤ n`, for `0 < y < 1`. -/
theorem pow_le_half_of_le (y : ℝ) (n : ℕ) (hy0 : 0 < y) (hy1 : y < 1)
    (h : Real.log (1 / 2) / Real.log y ≤ (n : ℝ)) : y ^ n ≤ 1 / 2 := by
  have hL : Real.log y < 0 := Real.log_neg hy0 hy1
  rw [div_le_iff_of_neg hL] at h
  rw [← Real.exp_log hy0, ← Real.exp_nat_mul]
  calc Real.exp (n * Real.log y) ≤ Real.exp (Real.log (1 / 2)) := Real.exp_le_exp.mpr h
    _ = 1 / 2 := Real.exp_log (by norm_num)

/-- **An unbounded life, the 50% crossing (Section 7; `examples/wrongful_times.py`).** With a rate of wrongful findings
`w·0.0199 = 1.376·10⁻⁴·0.0199` a round, the bound `1 − (1 − rate)^t` is below `50%` through round `253,135` and reaches it
at round `253,136`: `50%` no sooner than after `253,135` rounds. -/
theorem worked_half_crossing :
    let rate : ℝ := 1376 / 10 ^ 7 * (199 / 10000)
    1 - (1 - rate) ^ 253135 < 1 / 2 ∧ 1 / 2 ≤ 1 - (1 - rate) ^ 253136 := by
  intro rate
  have hrate : rate = 1376 / 10 ^ 7 * (199 / 10000) := rfl
  clear_value rate
  have hB := Veil.Panels.log_bounds (1 - rate) rate 2 rfl (by norm_num [hrate]) (by norm_num [hrate])
  have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have hr : |Real.log (1 / 2) / Real.log (1 - rate) - 25313565 / 100| ≤ 3 / 10 := by
    rw [h2]
    exact Veil.Panels.ratio_bound (pl := -(6931471808 / 10 ^ 10)) (pu := -(6931471803 / 10 ^ 10))
      (by norm_num at h2b ⊢; linarith) (by norm_num at h2a ⊢; linarith) hB.1 hB.2 (by norm_num)
      (by norm_num [hrate, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [hrate, Finset.sum_range_succ]) (by norm_num [hrate, Finset.sum_range_succ])
  rw [abs_le] at hr
  have hy0 : (0 : ℝ) < 1 - rate := by norm_num [hrate]
  have hy1 : 1 - rate < 1 := by norm_num [hrate]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 253135 := ⟨_, rfl⟩
  have hnR : (n : ℝ) = 253135 := by rw [hn]; norm_num
  have hn1R : ((n + 1 : ℕ) : ℝ) = 253136 := by rw [hn]; norm_num
  rw [show (253136 : ℕ) = n + 1 by omega, show (253135 : ℕ) = n by omega]
  have hA := half_lt_pow_of_lt (1 - rate) n hy0 hy1 (by rw [hnR]; linarith [hr.1])
  have hB := pow_le_half_of_le (1 - rate) (n + 1) hy0 hy1 (by rw [hn1R]; linarith [hr.2])
  constructor
  · linarith
  · linarith

/-! ## Supplement Sections S8 and S10: elementary numbers -/

/-- **Supplement Section S8, the Monte Carlo intervals.** With `8` correct values each inside its `95%` interval with
chance `0.95`, independently, at least one falls outside with chance `1 − 0.95^8`, `0.34` to two decimals. -/
theorem worked_intervals_outside : |1 - (95 / 100 : ℝ) ^ 8 - 34 / 100| ≤ 5 / 1000 := by
  norm_num [abs_le]

/-- **Supplement Section S8, one cause and many trials.** Independent trials at `s_J = 10⁻⁴` give a lifetime chance
`1 − (1 − s_J)^1000` over `1,000` trials, `0.095` to three decimals. -/
theorem worked_thousand_trials : |1 - (1 - 1 / 10 ^ 4 : ℝ) ^ 1000 - 95 / 1000| ≤ 5 / 10000 := by
  rw [show (1000 : ℕ) = 100 * 10 by norm_num, pow_mul]
  norm_num [abs_le]

/-- **Section S10, item 4: one round is one observation (`examples/betting_null.py`).** Rounds are blind with chance
`1/100` and plants pass jointly only in them; with no failures and the largest bet the test certifies "below `1/100`"
after `866` zeros. Entered plant by plant it certifies when the first `⌈866/c⌉` rounds of `c` plants are not blind:
with chance `(99/100)^87 = 0.42` at `c = 10`, `(99/100)^9 = 0.91` at `c = 100` and `99/100 = 0.99` at `c = 866`; with
each round one observation, `(99/100)^866 = 1.7·10⁻⁴`, within `δ_s = 1/6000`. -/
theorem worked_betting_null :
    ⌈(866 : ℚ) / 10⌉ = 87 ∧ ⌈(866 : ℚ) / 100⌉ = 9 ∧ ⌈(866 : ℚ) / 866⌉ = 1 ∧
      |(99 / 100 : ℝ) ^ 87 - 42 / 100| ≤ 5 / 1000 ∧ |(99 / 100 : ℝ) ^ 9 - 91 / 100| ≤ 5 / 1000 ∧
      |(99 / 100 : ℝ) ^ 866 - 17 / 10 ^ 5| ≤ 5 / 10 ^ 6 ∧ (99 / 100 : ℝ) ^ 866 ≤ 1 / 6000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.ceil_eq_iff]; norm_num
  · rw [Int.ceil_eq_iff]; norm_num
  · rw [Int.ceil_eq_iff]; norm_num
  · rw [show (87 : ℕ) = 29 * 3 by norm_num, pow_mul, show (866 : ℕ) = 26 * 33 + 8 by norm_num, pow_add, pow_mul]
    norm_num [abs_le]


/-! ## Supplement Section S10: the least number of authorizers, the ends rounded inward -/

/-- **The least `k`'s ends as the supplement prints them (Section S10, "Which inputs move a decision";
`examples/decisions.py`).** With the closed forms of `Veil.Records.worked_least_k`: `s* = (15/1000 − ρ_A³)/(1 − ρ_A³)`
exceeds `0.01138`, `q* = (10·(1/198)^{1/3} − 1)/9` exceeds `0.0795`, `x₁ = ((1/198)^{1/2} − 6/100)/(94/100)` is below
`0.0118` and `x₂ = ((1/198)^{1/3} − 6/100)/(94/100)` exceeds `0.1186`: each printed end is rounded inward. Their exact
values are `0.0113893`, `0.0795238`, `0.0117733` and `0.118693` to the digits shown (each within `5·10⁻⁷`). -/
theorem worked_least_k_ends :
    (11380 / 10 ^ 6 : ℝ) < (15 / 1000 - (77 / 500 : ℝ) ^ 3) / (1 - (77 / 500) ^ 3) ∧
      (795 / 10000 : ℝ) < (10 * (1 / 198 : ℝ) ^ ((1 : ℝ) / 3) - 1) / 9 ∧
      ((1 / 198 : ℝ) ^ ((1 : ℝ) / 2) - 6 / 100) / (94 / 100) < 118 / 10000 ∧
      (1186 / 10000 : ℝ) < ((1 / 198 : ℝ) ^ ((1 : ℝ) / 3) - 6 / 100) / (94 / 100) ∧
      |(15 / 1000 - (77 / 500 : ℝ) ^ 3) / (1 - (77 / 500) ^ 3) - 113893 / 10 ^ 7| ≤ 5 / 10 ^ 7 ∧
      |(10 * (1 / 198 : ℝ) ^ ((1 : ℝ) / 3) - 1) / 9 - 795238 / 10 ^ 7| ≤ 5 / 10 ^ 7 ∧
      |((1 / 198 : ℝ) ^ ((1 : ℝ) / 2) - 6 / 100) / (94 / 100) - 117733 / 10 ^ 7| ≤ 5 / 10 ^ 7 ∧
      |((1 / 198 : ℝ) ^ ((1 : ℝ) / 3) - 6 / 100) / (94 / 100) - 118693 / 10 ^ 6| ≤ 5 / 10 ^ 7 := by
  have hc3 : ((1 / 198 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 1 / 198 := by
    rw [← Real.rpow_mul_natCast (by norm_num) ((1 : ℝ) / 3) 3]
    norm_num
  have hc2 : ((1 / 198 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 1 / 198 := by
    rw [← Real.rpow_mul_natCast (by norm_num) ((1 : ℝ) / 2) 2]
    norm_num
  have hc3pos : 0 < (1 / 198 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hc2pos : 0 < (1 / 198 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  generalize (1 / 198 : ℝ) ^ ((1 : ℝ) / 3) = c3 at hc3 hc3pos ⊢
  generalize (1 / 198 : ℝ) ^ ((1 : ℝ) / 2) = c2 at hc2 hc2pos ⊢
  have hc3lo : (17157140 / 10 ^ 8 : ℝ) < c3 := lt_of_pow_lt_pow_left₀ 3 hc3pos.le (by rw [hc3]; norm_num)
  have hc3hi : c3 < 17157145 / 10 ^ 8 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hc3]; norm_num)
  have hc2lo : (7106690 / 10 ^ 8 : ℝ) < c2 := lt_of_pow_lt_pow_left₀ 2 hc2pos.le (by rw [hc2]; norm_num)
  have hc2hi : c2 < 7106700 / 10 ^ 8 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hc2]; norm_num)
  refine ⟨by norm_num, by linarith, ?_, ?_, by norm_num [abs_le], abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num)]; linarith
  · rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num)]; linarith

end

end Veil.MeasuredII
