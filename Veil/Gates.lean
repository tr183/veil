/-
veil: choosing routes, mixing gates, and counting visits (Section 4). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Gates_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
The model is that of `Veil.Gate`: a route is a list of visits, each with an observation and a flag saying whether a
refusal there can stop the effect; a public gate is a function of the observation; `passes`, `minimalGate`, `passProb`
and `massPassed` are as there, and `withHistory` is from `Veil.History`. Section 4 states four things after Theorem 4.1
that this file states: the reduction from 3-SAT behind "choosing which routes to keep is then hard"; that an optimal
mixture needs at most two deterministic gates; that a gate randomizing at each visit is not a mixture of public gates;
and that counting visits helps. The NP-completeness itself (membership in NP, polynomial time) is not stated: mathlib
has no practical complexity theory. What is stated is the reduction's correctness.
-/
import Veil.Gate
import Veil.History

open scoped BigOperators

namespace Veil.Gates

/-- The prohibited route of a clause in the reduction from 3-SAT. Observations are pairs `(i, b)`: `(i, true)` is
`a_i` (variable `i` true) and `(i, false)` is `b_i` (variable `i` false). A literal `(i, b)` is true when variable `i`
has the value `b`. The clause's route visits, veto-capably, the observation that makes each of its literals false:
`(i, !b)` for the literal `(i, b)`. -/
def clauseRoute {n : ℕ} (C : List (Fin n × Bool)) : List (Visit (Fin n × Bool)) :=
  C.map fun l => ⟨(l.1, !l.2), true⟩

/-- (helper) A route of one veto-capable visit passes a gate exactly when the gate permits its observation. -/
theorem passes_single {O : Type} (g : O → Bool) (o : O) : passes g [⟨o, true⟩] = g o := by
  simp [passes]

/-- **The clause route passes the minimal gate of a choice exactly when the choice falsifies the clause (Section 4,
after Theorem 4.1).** A choice `σ` keeps, for each variable's task `i`, the route through `a_i` if `σ i` is true and the
route through `b_i` otherwise (one veto-capable visit each). The minimal gate of the kept routes passes the clause route
of `C` exactly when every literal of `C` is false under `σ`. -/
theorem clause_passes_minimal_iff {n : ℕ} (σ : Fin n → Bool) (C : List (Fin n × Bool)) :
    passes (minimalGate ((Finset.univ : Finset (Fin n)).image fun i => [⟨(i, σ i), true⟩])) (clauseRoute C) = true ↔
      ∀ l ∈ C, σ l.1 ≠ l.2 := by
  classical
  rw [passes_iff]
  constructor
  · intro h l hl hσ
    have hm := h ⟨(l.1, !l.2), true⟩ (List.mem_map.2 ⟨l, hl, rfl⟩) rfl
    rw [minimalGate_eq_true] at hm
    obtain ⟨r, hr, v, hv, -, hobs⟩ := hm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
    rw [List.mem_singleton] at hv
    subst hv
    simp only [Prod.mk.injEq] at hobs
    obtain ⟨rfl, h2⟩ := hobs
    rw [hσ] at h2
    cases hb : l.2 <;> simp [hb] at h2
  · intro h v hv _
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv
    rw [minimalGate_eq_true]
    refine ⟨[⟨(l.1, σ l.1), true⟩], Finset.mem_image.2 ⟨l.1, Finset.mem_univ _, rfl⟩, _,
      List.mem_singleton_self _, rfl, ?_⟩
    have := h l hl
    simp only [Prod.mk.injEq, true_and]
    cases hb : l.2 <;> cases hs : σ l.1 <;> simp_all

/-- **Some gate serves every task and stops every clause exactly when the formula is satisfiable (Section 4, after
Theorem 4.1).** For variables `Fin n` and a list of clauses (lists of literals): some public gate passes, for every task
`i`, one of its two routes (through `a_i` or through `b_i`) and stops every clause route, exactly when some assignment
makes a literal of every clause true. With clauses of three literals this is the reduction from 3-SAT that makes the
choice of routes NP-hard. -/
theorem gate_exists_iff_sat {n : ℕ} (clauses : List (List (Fin n × Bool))) :
    (∃ g : Fin n × Bool → Bool,
      (∀ i, passes g [⟨(i, true), true⟩] = true ∨ passes g [⟨(i, false), true⟩] = true) ∧
        ∀ C ∈ clauses, passes g (clauseRoute C) = false) ↔
      ∃ σ : Fin n → Bool, ∀ C ∈ clauses, ∃ l ∈ C, σ l.1 = l.2 := by
  constructor
  · rintro ⟨g, htask, hclause⟩
    refine ⟨fun i => g (i, true), fun C hC => ?_⟩
    obtain ⟨v, hv, -, hg⟩ := (passes_eq_false_iff g _).1 (hclause C hC)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv
    refine ⟨l, hl, ?_⟩
    have ht := htask l.1
    rw [passes_single, passes_single] at ht
    cases hb : l.2
    · simp only [hb, Bool.not_false] at hg
      exact hg
    · simp only [hb, Bool.not_true] at hg
      rcases ht with ht | ht
      · exact ht
      · rw [hg] at ht
        exact absurd ht Bool.false_ne_true
  · rintro ⟨σ, hσ⟩
    refine ⟨fun o => decide (σ o.1 = o.2), fun i => ?_, fun C hC => ?_⟩
    · rw [passes_single, passes_single]
      cases hs : σ i <;> simp [hs]
    · obtain ⟨l, hl, hl2⟩ := hσ C hC
      refine (passes_eq_false_iff _ _).2 ⟨⟨(l.1, !l.2), true⟩, List.mem_map.2 ⟨l, hl, rfl⟩, rfl, ?_⟩
      cases hb : l.2 <;> simp [hl2, hb]

/-- (helper) The mass a mixture lets through is the mixture of the masses its gates let through. -/
theorem massPassed_eq {O ι : Type} [Fintype ι] (routes : Finset (List (Visit O))) (w : List (Visit O) → ℝ)
    (μ : ι → ℝ) (gs : ι → O → Bool) :
    massPassed routes w μ gs = ∑ i, μ i * ∑ r ∈ routes, w r * (if passes (gs i) r then 1 else 0) := by
  unfold massPassed passProb
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  ring

/-- (helper) A sum of nonnegative terms that vanishes has every term zero (one index). -/
theorem term_zero {ι : Type} [Fintype ι] (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 0) (i : ι) :
    f i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 j).1 hs i (Finset.mem_univ i)

/-- (helper) **Two points suffice.** For points `(U i, H i)` and weights `μ` (nonnegative, summing to one), some
weights with at most two nonzero entries give the same `Σ μ U` and no larger `Σ μ H`: the lowest point of the convex
hull above `Σ μ U` lies on a segment between two of the points, or at one of them. -/
theorem two_point {ι : Type} [Fintype ι] [DecidableEq ι] (U H μ : ι → ℝ) (hμ0 : ∀ i, 0 ≤ μ i)
    (hμ1 : ∑ i, μ i = 1) :
    ∃ μ' : ι → ℝ, (∀ i, 0 ≤ μ' i) ∧ ∑ i, μ' i = 1 ∧ (Finset.univ.filter fun i => μ' i ≠ 0).card ≤ 2 ∧
      ∑ i, μ' i * U i = ∑ i, μ i * U i ∧ ∑ i, μ' i * H i ≤ ∑ i, μ i * H i := by
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ i, μ i * U i := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = ∑ i, μ i * H i := ⟨_, rfl⟩
  rw [← hu, ← hh]
  by_cases hE : ∃ i, U i = u ∧ H i ≤ h
  · obtain ⟨i, hi1, hi2⟩ := hE
    refine ⟨fun l => if l = i then 1 else 0, fun l => by dsimp only; split_ifs <;> norm_num, by simp, ?_,
      by simp [hi1], by simp [hi2]⟩
    calc (Finset.univ.filter fun l => (if l = i then (1 : ℝ) else 0) ≠ 0).card ≤ ({i} : Finset ι).card := by
          refine Finset.card_le_card fun l hl => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          rw [Finset.mem_singleton]
          by_contra hne
          exact hl (if_neg hne)
      _ ≤ 2 := by simp
  by_cases hPQ : ∃ i j, U i < u ∧ u < U j ∧ ((U j - u) * H i + (u - U i) * H j) / (U j - U i) ≤ h
  · obtain ⟨i, j, hi, hj, hv⟩ := hPQ
    have hden : 0 < U j - U i := by linarith
    obtain ⟨A, hAdef⟩ : ∃ A, A = (U j - u) / (U j - U i) := ⟨_, rfl⟩
    obtain ⟨B, hBdef⟩ : ∃ B, B = (u - U i) / (U j - U i) := ⟨_, rfl⟩
    have hA : 0 ≤ A := by rw [hAdef]; exact div_nonneg (by linarith) hden.le
    have hB : 0 ≤ B := by rw [hBdef]; exact div_nonneg (by linarith) hden.le
    have hAB : A + B = 1 := by
      rw [hAdef, hBdef, ← add_div, div_eq_one_iff_eq hden.ne']
      ring
    have hsum2 : ∀ X : ι → ℝ,
        ∑ l, ((if l = i then A else 0) + (if l = j then B else 0)) * X l = A * X i + B * X j := by
      intro X
      simp [add_mul, Finset.sum_add_distrib, ite_mul]
    refine ⟨fun l => (if l = i then A else 0) + (if l = j then B else 0), fun l => ?_, ?_, ?_, ?_, ?_⟩
    · exact add_nonneg (by split_ifs <;> simp [hA]) (by split_ifs <;> simp [hB])
    · have := hsum2 (fun _ => 1)
      simp only [mul_one] at this
      rw [this, hAB]
    · calc (Finset.univ.filter fun l => (if l = i then A else 0) + (if l = j then B else 0) ≠ 0).card
          ≤ ({i, j} : Finset ι).card := by
            refine Finset.card_le_card fun l hl => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hne
            push_neg at hne
            exact hl (by rw [if_neg hne.1, if_neg hne.2, add_zero])
        _ ≤ 2 := Finset.card_le_two
    · rw [hsum2, hAdef, hBdef]
      field_simp
      ring
    · rw [hsum2, hAdef, hBdef]
      calc (U j - u) / (U j - U i) * H i + (u - U i) / (U j - U i) * H j
          = ((U j - u) * H i + (u - U i) * H j) / (U j - U i) := by field_simp
        _ ≤ h := hv
  exfalso
  push_neg at hE hPQ
  have hEd : ∀ i, U i = u → 0 < H i - h := fun i hi => by linarith [hE i hi]
  have hPQd : ∀ i j, U i < u → u < U j → 0 < (U j - u) * (H i - h) - (U i - u) * (H j - h) := by
    intro i j hi hj
    have := hPQ i j hi hj
    rw [lt_div_iff₀ (by linarith)] at this
    nlinarith
  -- the weights split by the sign of `U i − u`
  let p : ι → ℝ := fun i => if U i < u then μ i else 0
  let q : ι → ℝ := fun i => if u < U i then μ i else 0
  let e : ι → ℝ := fun i => if U i = u then μ i else 0
  have hdec : ∀ i, μ i = p i + q i + e i := by
    intro i
    simp only [p, q, e]
    rcases lt_trichotomy (U i) u with h1 | h1 | h1
    · simp [h1, h1.ne, not_lt.2 h1.le]
    · simp [h1]
    · simp [h1, h1.ne', not_lt.2 h1.le]
  have hp0 : ∀ i, 0 ≤ p i := fun i => by simp only [p]; split_ifs <;> simp [hμ0 i]
  have hq0 : ∀ i, 0 ≤ q i := fun i => by simp only [q]; split_ifs <;> simp [hμ0 i]
  have he0 : ∀ i, 0 ≤ e i := fun i => by simp only [e]; split_ifs <;> simp [hμ0 i]
  have hsplit : ∀ f : ι → ℝ, ∑ i, μ i * f i = ∑ i, p i * f i + ∑ i, q i * f i + ∑ i, e i * f i := by
    intro f
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdec i]
    ring
  have hSa : ∑ i, μ i * (U i - u) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul]
    linarith
  have hSd : ∑ i, μ i * (H i - h) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul]
    linarith
  have hEa : ∑ i, e i * (U i - u) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp only [e]; split_ifs with h1 <;> simp [h1]
  have hPa : ∀ i, p i * (U i - u) ≤ 0 := fun i => by
    simp only [p]
    split_ifs with h1
    · exact mul_nonpos_of_nonneg_of_nonpos (hμ0 i) (by linarith)
    · simp
  have hQa : ∀ i, 0 ≤ q i * (U i - u) := fun i => by
    simp only [q]
    split_ifs with h1
    · exact mul_nonneg (hμ0 i) (by linarith)
    · simp
  have hEd' : ∀ i, 0 ≤ e i * (H i - h) := fun i => by
    simp only [e]
    split_ifs with h1
    · exact mul_nonneg (hμ0 i) (hEd i h1).le
    · simp
  have hAPQ : ∑ i, p i * (U i - u) + ∑ i, q i * (U i - u) = 0 := by
    have := hsplit (fun i => U i - u)
    rw [hSa, hEa] at this
    linarith
  have hDPQE : ∑ i, p i * (H i - h) + ∑ i, q i * (H i - h) + ∑ i, e i * (H i - h) = 0 := by
    rw [← hsplit (fun i => H i - h)]
    exact hSd
  have hAQ : 0 ≤ ∑ i, q i * (U i - u) := Finset.sum_nonneg fun i _ => hQa i
  have hDE : 0 ≤ ∑ i, e i * (H i - h) := Finset.sum_nonneg fun i _ => hEd' i
  -- the double sum over pairs (below, above)
  have hterm : ∀ i j, 0 ≤ p i * q j * ((U j - u) * (H i - h) - (U i - u) * (H j - h)) := by
    intro i j
    simp only [p, q]
    split_ifs with h1 h2
    · exact mul_nonneg (mul_nonneg (hμ0 i) (hμ0 j)) (hPQd i j h1 h2).le
    all_goals simp
  have hX : ∑ i, ∑ j, p i * q j * ((U j - u) * (H i - h) - (U i - u) * (H j - h)) =
      (∑ i, p i * (H i - h)) * (∑ j, q j * (U j - u)) - (∑ i, p i * (U i - u)) * (∑ j, q j * (H j - h)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hXle : ∑ i, ∑ j, p i * q j * ((U j - u) * (H i - h) - (U i - u) * (H j - h)) ≤ 0 := by
    rw [hX]
    have hAP : ∑ i, p i * (U i - u) = -∑ i, q i * (U i - u) := by linarith
    rw [hAP]
    nlinarith
  by_cases hc : ∃ i j, U i < u ∧ u < U j ∧ 0 < μ i ∧ 0 < μ j
  · obtain ⟨i, j, hi, hj, hmi, hmj⟩ := hc
    have hpos : 0 < p i * q j * ((U j - u) * (H i - h) - (U i - u) * (H j - h)) := by
      simp only [p, q, if_pos hi, if_pos hj]
      exact mul_pos (mul_pos hmi hmj) (hPQd i j hi hj)
    have h1 : p i * q j * ((U j - u) * (H i - h) - (U i - u) * (H j - h)) ≤
        ∑ j, p i * q j * ((U j - u) * (H i - h) - (U i - u) * (H j - h)) :=
      Finset.single_le_sum (f := fun j => p i * q j * ((U j - u) * (H i - h) - (U i - u) * (H j - h)))
        (fun j _ => hterm i j) (Finset.mem_univ j)
    have h2 : ∑ j, p i * q j * ((U j - u) * (H i - h) - (U i - u) * (H j - h)) ≤
        ∑ i, ∑ j, p i * q j * ((U j - u) * (H i - h) - (U i - u) * (H j - h)) :=
      Finset.single_le_sum (f := fun i => ∑ j, p i * q j * ((U j - u) * (H i - h) - (U i - u) * (H j - h)))
        (fun i _ => Finset.sum_nonneg fun j _ => hterm i j) (Finset.mem_univ i)
    linarith
  push_neg at hc
  -- no pair carries weight on both sides, so the product of the two sides' first moments vanishes
  have hpq : ∀ i j, p i * (U i - u) * (q j * (U j - u)) = 0 := by
    intro i j
    simp only [p, q]
    split_ifs with h1 h2
    · rcases eq_or_lt_of_le (hμ0 i) with h3 | h3
      · rw [← h3]
        ring
      · have := le_antisymm (hc i j h1 h2 h3) (hμ0 j)
        rw [this]
        ring
    all_goals ring
  have hprod : (∑ i, p i * (U i - u)) * (∑ j, q j * (U j - u)) = 0 := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hpq i j
  have hAQ0 : ∑ j, q j * (U j - u) = 0 := by
    have hAP : ∑ i, p i * (U i - u) = -∑ i, q i * (U i - u) := by linarith
    rw [hAP] at hprod
    nlinarith
  have hAP0 : ∑ j, p j * (U j - u) = 0 := by linarith
  have hq : ∀ j, q j = 0 := by
    intro j
    have h1 := term_zero (fun j => q j * (U j - u)) hQa hAQ0 j
    simp only [q] at h1 ⊢
    split_ifs with h2
    · rcases (by simpa [h2] using h1 : μ j = 0 ∨ U j - u = 0) with h3 | h3
      · exact h3
      · linarith
    · rfl
  have hp : ∀ i, p i = 0 := by
    intro i
    have h1 := term_zero (fun i => -(p i * (U i - u))) (fun i => by linarith [hPa i])
      (by rw [Finset.sum_neg_distrib, hAP0, neg_zero]) i
    simp only [p] at h1 ⊢
    split_ifs with h2
    · rcases (by simpa [h2] using h1 : μ i = 0 ∨ U i - u = 0) with h3 | h3
      · exact h3
      · linarith
    · rfl
  have hDE0 : ∑ i, e i * (H i - h) = 0 := by
    simp only [hp, hq, zero_mul, Finset.sum_const_zero, zero_add] at hDPQE
    exact hDPQE
  have he : ∀ i, e i = 0 := by
    intro i
    have h1 := term_zero (fun i => e i * (H i - h)) hEd' hDE0 i
    simp only [e] at h1 ⊢
    split_ifs with h2
    · rcases (by simpa [h2] using h1 : μ i = 0 ∨ H i - h = 0) with h3 | h3
      · exact h3
      · linarith [hEd i h2]
    · rfl
  have : ∑ i, μ i = 0 := Finset.sum_eq_zero fun i _ => by rw [hdec i, hp i, hq i, he i]; ring
  linarith

/-- **An optimal mixture needs at most two deterministic gates (Section 4, after Proposition 4.2).** For a finite family
of public gates `gs i` and routes carrying useful mass `wU` and harmful mass `wH`, every mixture `μ` (weights `≥ 0`
summing to one) can be replaced by a mixture with at most two gates of positive weight that serves the same useful mass
and lets through no more harmful mass. -/
theorem two_gates_suffice {O ι : Type} [Fintype ι] [DecidableEq ι] (routes : Finset (List (Visit O)))
    (wU wH : List (Visit O) → ℝ) (gs : ι → O → Bool) (μ : ι → ℝ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) :
    ∃ μ' : ι → ℝ, (∀ i, 0 ≤ μ' i) ∧ ∑ i, μ' i = 1 ∧ (Finset.univ.filter fun i => μ' i ≠ 0).card ≤ 2 ∧
      massPassed routes wU μ' gs = massPassed routes wU μ gs ∧
      massPassed routes wH μ' gs ≤ massPassed routes wH μ gs := by
  obtain ⟨μ', h0, h1, h2, h3, h4⟩ := two_point
    (fun i => ∑ r ∈ routes, wU r * (if passes (gs i) r then 1 else 0))
    (fun i => ∑ r ∈ routes, wH r * (if passes (gs i) r then 1 else 0)) μ hμ0 hμ1
  refine ⟨μ', h0, h1, h2, ?_, ?_⟩
  · rw [massPassed_eq, massPassed_eq]
    exact h3
  · rw [massPassed_eq, massPassed_eq]
    exact h4

/-- **A gate that randomizes at each visit is not a mixture of public gates (Section 4, after Proposition 4.2).** A gate
that permits each visit showing `o` independently with chance `p ∈ (0, 1)` passes a route of one veto-capable visit
showing `o` with chance `p` and a route of two such visits with chance `p^2`. No mixture of public gates does both: for
every family `gs` and weights `μ`, the two routes pass with the same chance. -/
theorem per_visit_not_mixture {O ι : Type} [Fintype ι] (o : O) (μ : ι → ℝ) (gs : ι → O → Bool) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ (passProb μ gs [⟨o, true⟩] = p ∧ passProb μ gs [⟨o, true⟩, ⟨o, true⟩] = p ^ 2) := by
  rintro ⟨h1, h2⟩
  have : passProb μ gs [⟨o, true⟩, ⟨o, true⟩] = passProb μ gs [⟨o, true⟩] := by
    unfold passProb
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [passes]
  rw [this, h1] at h2
  nlinarith

/-- **Counting visits helps (Section 4, after Proposition 4.3).** With a single kind of observation (`Unit`), no public
gate on single observations passes a required route of one veto-capable visit and stops a prohibited route that visits
twice; a public gate on histories that permits only first visits does. -/
theorem count_visits :
    (¬ ∃ g : Unit → Bool, passes g [⟨(), true⟩] = true ∧ passes g [⟨(), true⟩, ⟨(), true⟩] = false) ∧
      ∃ g' : List Unit → Bool, passes g' (withHistory [⟨(), true⟩]) = true ∧
        passes g' (withHistory [⟨(), true⟩, ⟨(), true⟩]) = false := by
  refine ⟨?_, fun h => decide (h.length ≤ 1), by decide, by decide⟩
  rintro ⟨g, h1, h2⟩
  simp [passes] at h1 h2
  simp_all

end Veil.Gates
