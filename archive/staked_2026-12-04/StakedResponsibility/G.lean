/-
Upside study, round 3: the counting core of the coalition rule, with proofs (3 December 2026).
Statements: verbatim from G_Statements.lean (written and reread against the theorem of G_ROUND3.md §1 before any
proof); G_check_statements.py checks the match. Checked with Lean 4.36.0 and Mathlib (a local checkout, commit
fc4f59e5) through tools/lean_pilot/lean41.sh. Allowed axioms: propext, Classical.choice, Quot.sound.
-/
import Mathlib

namespace GRule

open Finset

/-- A helper: established names charged to capped units hold at most (units touched) · capN. -/
theorem fiber_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (capN : ℕ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ capN)
    (S : Finset ι) (hS : ∀ i ∈ S, i ∉ ent) :
    ∑ i ∈ S, h i ≤ (S.image u).card * capN := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image u) (g := u)
        (fun i hi => Finset.mem_image_of_mem u hi) h]
  calc ∑ j ∈ S.image u, ∑ i ∈ S with u i = j, h i
      ≤ ∑ _j ∈ S.image u, capN := by
        apply Finset.sum_le_sum
        intro j _
        calc ∑ i ∈ S with u i = j, h i
            ≤ ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = j), h i := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro i hi
                rw [Finset.mem_filter] at hi ⊢
                exact ⟨Finset.mem_univ _, hS i hi.1, hi.2⟩
              · intro i _ _
                exact Nat.zero_le _
          _ ≤ capN := hcap j
    _ = (S.image u).card * capN := by rw [Finset.sum_const, smul_eq_mul]

-- (1) The coalition bound, counted by unit.
theorem coalition_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (capN roomN : ℕ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ capN)
    (hroom : ∑ i ∈ ent, h i ≤ roomN)
    (C : Finset ι) (m : ℕ) (hm : ((C.filter (fun i => i ∉ ent)).image u).card ≤ m) :
    ∑ i ∈ C, h i ≤ m * capN + roomN := by
  have hsplit : ∑ i ∈ C, h i
      = ∑ i ∈ C.filter (fun i => i ∈ ent), h i + ∑ i ∈ C.filter (fun i => i ∉ ent), h i :=
    (Finset.sum_filter_add_sum_filter_not C (fun i => i ∈ ent) h).symm
  have h1 : ∑ i ∈ C.filter (fun i => i ∈ ent), h i ≤ roomN := by
    calc ∑ i ∈ C.filter (fun i => i ∈ ent), h i ≤ ∑ i ∈ ent, h i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            exact (Finset.mem_filter.mp hi).2
          · intro i _ _
            exact Nat.zero_le _
      _ ≤ roomN := hroom
  have h2 := fiber_bound u h ent capN hcap (C.filter (fun i => i ∉ ent))
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have h3 : ((C.filter (fun i => i ∉ ent)).image u).card * capN ≤ m * capN :=
    Nat.mul_le_mul_right _ hm
  calc ∑ i ∈ C, h i
      = ∑ i ∈ C.filter (fun i => i ∈ ent), h i + ∑ i ∈ C.filter (fun i => i ∉ ent), h i := hsplit
    _ ≤ roomN + m * capN := Nat.add_le_add h1 (le_trans h2 h3)
    _ = m * capN + roomN := Nat.add_comm _ _

-- (2) The rule: with the cap and the room set from c, e and N, a coalition touching at most m established units
--     holds fewer than θN roles whenever m⌊cN⌋ + ⌊eN⌋ < θN.
theorem coalition_safe {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (N : ℕ) (c e θ : ℝ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ ⌊c * N⌋₊)
    (hroom : ∑ i ∈ ent, h i ≤ ⌊e * N⌋₊)
    (C : Finset ι) (m : ℕ) (hm : ((C.filter (fun i => i ∉ ent)).image u).card ≤ m)
    (hrule : (m * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ) < θ * N) :
    ((∑ i ∈ C, h i : ℕ) : ℝ) < θ * N := by
  have hb := coalition_bound u h ent ⌊c * N⌋₊ ⌊e * N⌋₊ hcap hroom C m hm
  calc ((∑ i ∈ C, h i : ℕ) : ℝ)
      ≤ ((m * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hb
    _ = (m * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ) := by push_cast; ring
    _ < θ * N := hrule

-- (3) The rule in fractions: m·c + e < θ is enough at every N.
theorem rule_of_fractions (N m : ℕ) (c e θ : ℝ) (hc : 0 ≤ c) (he : 0 ≤ e) (hN : 0 < N)
    (h : m * c + e < θ) :
    (m * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ) < θ * N := by
  have hcN : 0 ≤ c * N := mul_nonneg hc (Nat.cast_nonneg N)
  have heN : 0 ≤ e * N := mul_nonneg he (Nat.cast_nonneg N)
  have h1 : (⌊c * N⌋₊ : ℝ) ≤ c * N := Nat.floor_le hcN
  have h2 : (⌊e * N⌋₊ : ℝ) ≤ e * N := Nat.floor_le heN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : (m : ℝ) * ⌊c * N⌋₊ ≤ m * (c * N) := mul_le_mul_of_nonneg_left h1 hm0
  calc (m * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ)
      ≤ m * (c * N) + e * N := by linarith
    _ = (m * c + e) * N := by ring
    _ < θ * N := mul_lt_mul_of_pos_right h hNpos

-- (4) The largest cap: with hstar the fewest roles that corrupt and roomN ≤ hstar - 1, the cap
--     capN = (hstar - 1 - roomN) / m satisfies the rule, and capN + 1 does not.
theorem largest_cap (hstar roomN m : ℕ) (hm : 0 < m) (hr : roomN + 1 ≤ hstar) :
    m * ((hstar - 1 - roomN) / m) + roomN < hstar ∧
    hstar ≤ m * ((hstar - 1 - roomN) / m + 1) + roomN := by
  have ha : (hstar - 1 - roomN) / m * m ≤ hstar - 1 - roomN := Nat.div_mul_le_self _ _
  have hb : hstar - 1 - roomN < (hstar - 1 - roomN) / m * m + m := Nat.lt_div_mul_add hm
  generalize hq : (hstar - 1 - roomN) / m = q at ha hb ⊢
  have ha' : m * q ≤ hstar - 1 - roomN := by rw [Nat.mul_comm]; exact ha
  have hb' : hstar - 1 - roomN < m * (q + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]; exact hb
  generalize m * q = P at ha' ⊢
  generalize m * (q + 1) = P' at hb' ⊢
  constructor <;> omega

-- (5) Balance: if every unit holds at most capN, entrants hold at most roomN and the names and the fallback (F
--     roles) hold all N roles, then N ≤ F + roomN + capN · (established units holding a role); so, for capN > 0,
--     at least ⌈(N - F - roomN) / capN⌉ established units hold roles.
theorem balance {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (capN roomN N F : ℕ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ capN)
    (hroom : ∑ i ∈ ent, h i ≤ roomN)
    (hall : ∑ i, h i + F = N) :
    N ≤ F + roomN + capN * ((Finset.univ.filter (fun i => i ∉ ent ∧ 0 < h i)).image u).card := by
  have hsplit : ∑ i, h i
      = ∑ i ∈ Finset.univ.filter (fun i => i ∈ ent), h i
        + ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent), h i :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ ent) h).symm
  have hent : ∑ i ∈ Finset.univ.filter (fun i => i ∈ ent), h i ≤ roomN := by
    calc ∑ i ∈ Finset.univ.filter (fun i => i ∈ ent), h i ≤ ∑ i ∈ ent, h i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            exact (Finset.mem_filter.mp hi).2
          · intro i _ _
            exact Nat.zero_le _
      _ ≤ roomN := hroom
  have hfilt : Finset.univ.filter (fun i => i ∉ ent ∧ 0 < h i)
      = (Finset.univ.filter (fun i => i ∉ ent)).filter (fun i => 0 < h i) := by
    rw [Finset.filter_filter]
  have hest : ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent), h i
      = ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ 0 < h i), h i := by
    rw [hfilt]
    exact (Finset.sum_filter_of_ne (fun x _ hx => Nat.pos_of_ne_zero hx)).symm
  have hfb := fiber_bound u h ent capN hcap (Finset.univ.filter (fun i => i ∉ ent ∧ 0 < h i))
    (fun i hi => (Finset.mem_filter.mp hi).2.1)
  rw [Nat.mul_comm] at hfb
  generalize capN * ((Finset.univ.filter (fun i => i ∉ ent ∧ 0 < h i)).image u).card = P at hfb ⊢
  omega

theorem balance_ceil {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (capN roomN N F : ℕ) (hc : 0 < capN)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ capN)
    (hroom : ∑ i ∈ ent, h i ≤ roomN)
    (hall : ∑ i, h i + F = N) :
    (N - (F + roomN) + capN - 1) / capN ≤
      ((Finset.univ.filter (fun i => i ∉ ent ∧ 0 < h i)).image u).card := by
  have hb := balance u h ent capN roomN N F hcap hroom hall
  rw [Nat.div_le_iff_le_mul_add_pred hc]
  generalize capN * ((Finset.univ.filter (fun i => i ∉ ent ∧ 0 < h i)).image u).card = P at hb ⊢
  omega

-- (6) Over time: if in every step a unit's holdings either do not rise or end at most capN (allocation never takes
--     a unit above its cap; every other step only removes roles), then at every time each unit holds at most the
--     larger of its starting holdings and capN; so a start at or below the cap keeps it there for good.
theorem cap_excess {κ : Type*} (H : ℕ → κ → ℕ) (capN : ℕ)
    (step : ∀ t k, H (t + 1) k ≤ H t k ∨ H (t + 1) k ≤ capN) :
    ∀ t k, H t k ≤ max (H 0 k) capN := by
  intro t
  induction t with
  | zero =>
    intro k
    exact le_max_left _ _
  | succ n ih =>
    intro k
    rcases step n k with h1 | h1
    · exact le_trans h1 (ih k)
    · exact le_trans h1 (le_max_right _ _)

theorem cap_invariant {κ : Type*} (H : ℕ → κ → ℕ) (capN : ℕ)
    (h0 : ∀ k, H 0 k ≤ capN)
    (step : ∀ t k, H (t + 1) k ≤ H t k ∨ H (t + 1) k ≤ capN) :
    ∀ t k, H t k ≤ capN := by
  intro t k
  have hx := cap_excess H capN step t k
  rw [max_eq_right (h0 k)] at hx
  exact hx

-- (7) The bound is attained: m established units at the cap and entrants filling the room meet every premise.
theorem coalition_bound_tight (m capN roomN : ℕ) :
    ∃ (h : Fin (m + 1) → ℕ) (ent : Finset (Fin (m + 1))),
      (∀ k : Fin (m + 1), ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ i = k), h i ≤ capN) ∧
      (∑ i ∈ ent, h i ≤ roomN) ∧
      ((Finset.univ.filter (fun i => i ∉ ent)).image id).card ≤ m ∧
      ∑ i, h i = m * capN + roomN := by
  refine ⟨fun i => if i = Fin.last m then roomN else capN, {Fin.last m}, ?_, ?_, ?_, ?_⟩
  · intro k
    have hterm : ∀ i ∈ Finset.univ.filter
        (fun i => i ∉ ({Fin.last m} : Finset (Fin (m + 1))) ∧ i = k),
        (fun i => if i = Fin.last m then roomN else capN) i ≤ capN := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_singleton] at hi
      show (if i = Fin.last m then roomN else capN) ≤ capN
      split_ifs with hh
      · exact absurd hh hi.2.1
      · exact le_refl _
    have hcard : (Finset.univ.filter
        (fun i => i ∉ ({Fin.last m} : Finset (Fin (m + 1))) ∧ i = k)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact ha.2.2.trans hb.2.2.symm
    calc ∑ i ∈ Finset.univ.filter (fun i => i ∉ ({Fin.last m} : Finset (Fin (m + 1))) ∧ i = k),
          (fun i => if i = Fin.last m then roomN else capN) i
        ≤ (Finset.univ.filter
            (fun i => i ∉ ({Fin.last m} : Finset (Fin (m + 1))) ∧ i = k)).card • capN :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = (Finset.univ.filter
            (fun i => i ∉ ({Fin.last m} : Finset (Fin (m + 1))) ∧ i = k)).card * capN :=
          smul_eq_mul _ _
      _ ≤ 1 * capN := Nat.mul_le_mul_right _ hcard
      _ = capN := Nat.one_mul _
  · rw [Finset.sum_singleton]
    simp
  · rw [Finset.image_id]
    have hsub : Finset.univ.filter (fun i => i ∉ ({Fin.last m} : Finset (Fin (m + 1))))
        ⊆ Finset.univ.erase (Fin.last m) := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_singleton] at hi
      exact Finset.mem_erase.mpr ⟨hi.2, Finset.mem_univ _⟩
    calc (Finset.univ.filter (fun i => i ∉ ({Fin.last m} : Finset (Fin (m + 1))))).card
        ≤ (Finset.univ.erase (Fin.last m)).card := Finset.card_le_card hsub
      _ = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp
  · rw [Fin.sum_univ_castSucc]
    simp [Fin.castSucc_ne_last, Finset.sum_const, Finset.card_univ]

-- (8) θ from the decision rule. Roles ρ (N of them) vote; a decision passes with at least Qn approving roles; X is
--     the coalition's roles. Safety: if |X| + N < 2·Qn, any two quorums share a role outside X, so two conflicting
--     decisions cannot both pass while honest roles approve at most one. Blocking: X meets every quorum iff
--     N < |X| + Qn. Together: X is harmless iff |X| < 2Qn - N and |X| ≤ N - Qn.
theorem quorum_safety {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (X A B : Finset ρ) (Qn : ℕ)
    (hA : Qn ≤ A.card) (hB : Qn ≤ B.card) (hX : X.card + Fintype.card ρ < 2 * Qn) :
    ∃ r ∈ A ∩ B, r ∉ X := by
  by_contra hcon
  have hsub : A ∩ B ⊆ X := by
    intro r hr
    by_contra hrX
    exact hcon ⟨r, hr, hrX⟩
  have h1 : (A ∩ B).card ≤ X.card := Finset.card_le_card hsub
  have h2 := Finset.card_union_add_card_inter A B
  have h3 : (A ∪ B).card ≤ Fintype.card ρ := Finset.card_le_univ _
  omega

theorem quorum_block {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (X : Finset ρ) (Qn : ℕ) :
    (∀ A : Finset ρ, Qn ≤ A.card → (A ∩ X).Nonempty) ↔ Fintype.card ρ < X.card + Qn := by
  constructor
  · intro hall
    by_contra hlt
    have hlt' : X.card + Qn ≤ Fintype.card ρ := Nat.le_of_not_lt hlt
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ρ))
      (p := fun r => r ∈ X)
    have hX : (Finset.univ : Finset ρ).filter (fun r => r ∈ X) = X := by
      ext r
      simp
    rw [hX, Finset.card_univ] at hpart
    have hQ : Qn ≤ ((Finset.univ : Finset ρ).filter (fun r => r ∉ X)).card := by omega
    obtain ⟨r, hr⟩ := hall _ hQ
    rw [Finset.mem_inter, Finset.mem_filter] at hr
    exact hr.1.2 hr.2
  · intro hlt A hA
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h2 := Finset.card_union_add_card_inter A X
    rw [hne, Finset.card_empty] at h2
    have h3 : (A ∪ X).card ≤ Fintype.card ρ := Finset.card_le_univ _
    omega

-- (9) The deposit: an actor with budget B fields at most ⌊B/D⌋ fronts; ⌊B/D⌋ ≤ M exactly when D > B/(M + 1).
theorem deposit_bound (B D : ℝ) (M : ℕ) (hB : 0 ≤ B) (hD : 0 < D) :
    ⌊B / D⌋₊ ≤ M ↔ B / (M + 1) < D := by
  have hBD : 0 ≤ B / D := div_nonneg hB hD.le
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [← Nat.lt_add_one_iff, Nat.floor_lt hBD, div_lt_iff₀ hD, div_lt_iff₀ hM]
  push_cast
  constructor <;> intro hh <;> linarith

-- (10) Panels: if a panel holds at most one judge per controlling party, the captured judges on it number at most
--      the controlling parties that captured judges belong to; so 2·|A| < k rules out a captured majority.
theorem panel_captured_le {Jd Pt : Type*} [DecidableEq Jd] [DecidableEq Pt] (party : Jd → Pt)
    (panel captured : Finset Jd) (A : Finset Pt)
    (hinj : Set.InjOn party (panel : Set Jd)) (hA : ∀ j ∈ captured, party j ∈ A) :
    (panel ∩ captured).card ≤ A.card := by
  apply Finset.card_le_card_of_injOn party
  · intro j hj
    exact hA j (Finset.mem_inter.mp (Finset.mem_coe.mp hj)).2
  · exact Set.InjOn.mono (Finset.coe_subset.mpr Finset.inter_subset_left) hinj

theorem panel_no_captured_majority {Jd Pt : Type*} [DecidableEq Jd] [DecidableEq Pt] (party : Jd → Pt)
    (panel captured : Finset Jd) (A : Finset Pt)
    (hinj : Set.InjOn party (panel : Set Jd)) (hA : ∀ j ∈ captured, party j ∈ A)
    (hk : 2 * A.card < panel.card) :
    2 * (panel ∩ captured).card < panel.card := by
  have := panel_captured_le party panel captured A hinj hA
  omega

end GRule

#print axioms GRule.coalition_bound
#print axioms GRule.coalition_safe
#print axioms GRule.rule_of_fractions
#print axioms GRule.largest_cap
#print axioms GRule.balance
#print axioms GRule.balance_ceil
#print axioms GRule.cap_excess
#print axioms GRule.cap_invariant
#print axioms GRule.coalition_bound_tight
#print axioms GRule.quorum_safety
#print axioms GRule.quorum_block
#print axioms GRule.deposit_bound
#print axioms GRule.panel_captured_le
#print axioms GRule.panel_no_captured_majority
