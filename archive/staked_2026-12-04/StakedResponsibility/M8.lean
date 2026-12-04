/-
Upside study, milestone M8: the proofs (3 December 2026). Every definition, statement and docstring of
M8_Statements_v2.lean is repeated here word for word, with a proof in place of each `sorry`; code/M8_check_statements.py
checks that. Helper lemmas, marked as helpers, sit before the theorems that use them. The helpers `fiber_bound`,
`coalition_bound`, `coalition_safe`, `rule_of_fractions`, `balance`, `coalition_bound_tight` and `quorum_block` are
G_Rule.lean's theorems (sha256 6ff3202b481ee5cd…), copied with their proofs. Checked with Lean 4.36.0 and Mathlib
through tools/lean_pilot/lean41.sh or lean12.sh; the run is recorded in M8_RUN.txt. Allowed axioms: propext,
Classical.choice, Quot.sound. No `sorry`, no `native_decide`.
-/
import Mathlib

namespace M8

/-! ## 1. Concentration and balance under the cap on the whole unit (BLIND_READ_G.md: the HHI bound is in no
theorem, and it needs the cap on each whole unit, entrant names included, not G_Rule.lean's cap on established
names only) -/

/-! ### Helpers for sections 1 and 2 (not statements of the milestone) -/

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

/-- Helper: a cap on each whole unit caps the unit's established names. -/
theorem est_cap_of_whole {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (capN : ℕ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => u i = k), h i ≤ capN) :
    ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ capN := by
  intro k
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => Nat.zero_le _)) (hcap k)
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.2⟩

/-- Helper: holdings of at most capN each and at most N in all have squared shares of N summing to at most capN/N. -/
theorem hhi_core {κ : Type*} (T : Finset κ) (H : κ → ℕ) (capN N : ℕ) (hcap : ∀ k, H k ≤ capN)
    (hsum : ∑ k ∈ T, H k ≤ N) :
    ∑ k ∈ T, ((H k : ℝ) / N) ^ 2 ≤ (capN : ℝ) / N := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsumR : ∑ k ∈ T, (H k : ℝ) ≤ N := by exact_mod_cast hsum
    have step : ∀ k ∈ T, ((H k : ℝ) / N) ^ 2 ≤ (capN : ℝ) / N ^ 2 * (H k : ℝ) := by
      intro k _
      have h1 : (H k : ℝ) ≤ capN := by exact_mod_cast hcap k
      have h0 : (0 : ℝ) ≤ H k := Nat.cast_nonneg _
      calc ((H k : ℝ) / N) ^ 2 = (H k : ℝ) * H k / N ^ 2 := by ring
        _ ≤ (capN : ℝ) * H k / N ^ 2 := by gcongr
        _ = (capN : ℝ) / N ^ 2 * H k := by ring
    calc ∑ k ∈ T, ((H k : ℝ) / N) ^ 2 ≤ ∑ k ∈ T, (capN : ℝ) / N ^ 2 * (H k : ℝ) := Finset.sum_le_sum step
      _ = (capN : ℝ) / N ^ 2 * ∑ k ∈ T, (H k : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (capN : ℝ) / N ^ 2 * N := by
          apply mul_le_mul_of_nonneg_left hsumR
          positivity
      _ = capN / N := by
          rw [div_mul_eq_mul_div, sq, mul_div_mul_right _ _ (ne_of_gt hNr)]

/-- Helper: ⌈x⌉₊ = n from n − 1 < x ≤ n. -/
theorem ceil_eq_of (x : ℝ) (n : ℕ) (h1 : (n : ℝ) - 1 < x) (h2 : x ≤ n) : ⌈x⌉₊ = n := by
  apply le_antisymm (Nat.ceil_le.mpr h2)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn]; exact Nat.zero_le _
  · have hn1 : 1 ≤ n := hn
    have : n - 1 < ⌈x⌉₊ := by
      rw [Nat.lt_ceil, Nat.cast_sub hn1]
      push_cast
      linarith
    omega

/-- Helper: the largest whole C with m·C + R < x, from the bracket of x. -/
theorem greatest_of (m R c : ℕ) (x : ℝ) (_hm : 0 < m) (h1 : ((m * c + R : ℕ) : ℝ) < x)
    (h2 : x ≤ ((m * (c + 1) + R : ℕ) : ℝ)) : IsGreatest {C : ℕ | ((m * C + R : ℕ) : ℝ) < x} c := by
  refine ⟨h1, fun C hC => ?_⟩
  have hC' : ((m * C + R : ℕ) : ℝ) < x := hC
  have h3 : ((m * C + R : ℕ) : ℝ) < ((m * (c + 1) + R : ℕ) : ℝ) := lt_of_lt_of_le hC' h2
  have h4 : m * C + R < m * (c + 1) + R := by exact_mod_cast h3
  have h5 : m * C < m * (c + 1) := by omega
  have h6 := Nat.lt_of_mul_lt_mul_left h5
  omega

/-- **The HHI bound** (G_ROUND3.md §2.4, Corollary 3: "The HHI of roles over units (shares of N) is at most C/N";
§0 item 1: "HHI ≤ ⌊cN⌋/N"). Premise as in the paper (Paper II, §9: "After each allocation no unit holds more than
⌊cN⌋ roles"): each unit's whole holdings, its entrant names included, are at most `capN`. Names and the fallback
(F roles) hold the N roles. The HHI sums, over the units to which some name is charged, the square of the unit's share
of N; a unit to which no name is charged holds nothing and adds nothing. For N = 0 both sides are 0. -/
theorem hhi_bound {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (capN N F : ℕ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => u i = k), h i ≤ capN)
    (hall : ∑ i, h i + F = N) :
    ∑ k ∈ Finset.univ.image u,
        (((∑ i ∈ Finset.univ.filter (fun i => u i = k), h i : ℕ) : ℝ) / N) ^ 2 ≤ (capN : ℝ) / N := by
  have hsum : ∑ k ∈ Finset.univ.image u, (∑ i ∈ Finset.univ.filter (fun i => u i = k), h i) = ∑ i, h i :=
    Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem u (Finset.mem_univ i)) h
  have hsum2 : ∑ k ∈ Finset.univ.image u, (∑ i ∈ Finset.univ.filter (fun i => u i = k), h i) ≤ N := by
    rw [hsum]; omega
  exact hhi_core (Finset.univ.image u) (fun k => ∑ i ∈ Finset.univ.filter (fun i => u i = k), h i) capN N hcap hsum2

/-- **Proposition 11, last sentence** (Paper II, §9: "When no role is left to the fallback and ⌊cN⌋ ≥ 1, at least
⌈(N − ⌊τN⌋)/⌊cN⌋⌉ units hold roles, and the HHI of their shares of N is at most ⌊cN⌋/N"; its proof: "the names past
their first rounds hold at least N − ⌊τN⌋ roles, at most ⌊cN⌋ in each unit, so at least ⌈(N − ⌊τN⌋)/⌊cN⌋⌉ units hold
them"; G_ROUND3.md §2.4, Corollary 3), under the section's premises ("After each allocation no unit holds more than
⌊cN⌋ roles, and the entrants together hold at most ⌊τN⌋"). The count is of units to which a name past its first
rounds holding a role is charged, as the proof has it (change C1); units holding roles through any name are at least
as many. No premise ⌊cN⌋ ≥ 1 is needed: if ⌊cN⌋ = 0 every unit holds nothing, so N = 0, and both sides are 0 (Lean's
x / 0 = 0). -/
theorem prop11_filled {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (N : ℕ) (c τ : ℝ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => u i = k), h i ≤ ⌊c * N⌋₊)
    (hroom : ∑ i ∈ ent, h i ≤ ⌊τ * N⌋₊)
    (hfull : ∑ i, h i = N) :
    ⌈((N : ℝ) - ⌊τ * N⌋₊) / ⌊c * N⌋₊⌉₊ ≤ ((Finset.univ.filter (fun i => i ∉ ent ∧ 0 < h i)).image u).card ∧
    ∑ k ∈ Finset.univ.image u,
        (((∑ i ∈ Finset.univ.filter (fun i => u i = k), h i : ℕ) : ℝ) / N) ^ 2 ≤ (⌊c * N⌋₊ : ℝ) / N := by
  have hcap' := est_cap_of_whole u h ent ⌊c * N⌋₊ hcap
  have hb := balance u h ent ⌊c * N⌋₊ ⌊τ * N⌋₊ N 0 hcap' hroom (by omega)
  refine ⟨?_, hhi_bound u h ⌊c * N⌋₊ N 0 hcap (by omega)⟩
  rw [Nat.ceil_le]
  generalize ((Finset.univ.filter (fun i => i ∉ ent ∧ 0 < h i)).image u).card = E at hb ⊢
  rcases Nat.eq_zero_or_pos ⌊c * N⌋₊ with hc0 | hc0
  · rw [hc0]
    simp
  · have hcR : (0 : ℝ) < ⌊c * N⌋₊ := Nat.cast_pos.mpr hc0
    rw [div_le_iff₀ hcR]
    have h1 : (N : ℝ) ≤ 0 + ⌊τ * N⌋₊ + ⌊c * N⌋₊ * E := by exact_mod_cast hb
    linarith

/-! ## 2. Sharpness in shares: (θ − e)/m is the supremum (BLIND_READ_G.md: in no theorem) -/

/-- **Above the share bound the integer rule fails for large N** (G_ROUND3.md §2.2, Sharpness: "if m·c + e > θ, then
m⌊cN⌋ + ⌊eN⌋ ≥ (mc + e)N − m − 1 ≥ θN for every N ≥ (m + 1)/(mc + e − θ)"). Both inequalities. No sign premise is
needed: ⌊x⌋₊ ≥ x − 1 for every real x. -/
theorem cap_fails_large_N (m N : ℕ) (c e θ : ℝ) (h : θ < m * c + e)
    (hN : ((m : ℝ) + 1) / (m * c + e - θ) ≤ N) :
    ((m : ℝ) * c + e) * N - m - 1 ≤ (m * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ) ∧
      θ * N ≤ ((m : ℝ) * c + e) * N - m - 1 := by
  have hd : 0 < (m : ℝ) * c + e - θ := by linarith
  have h1 : c * N - 1 ≤ (⌊c * N⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (c * N); linarith
  have h2 : e * N - 1 ≤ (⌊e * N⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (e * N); linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : (m : ℝ) * (c * N - 1) ≤ m * ⌊c * N⌋₊ := mul_le_mul_of_nonneg_left h1 hm0
  have hN' : (m : ℝ) + 1 ≤ N * (m * c + e - θ) := (div_le_iff₀ hd).mp hN
  constructor
  · nlinarith
  · nlinarith

/-- Helper: at a number of roles that the reduced denominator of q divides, ⌊qN⌋ = qN. -/
theorem floor_rat_exact (q : ℚ) (hq : 0 ≤ q) (n : ℕ) (hn : q.den ∣ n) :
    ((⌊(q : ℝ) * n⌋₊ : ℕ) : ℝ) = (q : ℝ) * n := by
  obtain ⟨a, rfl⟩ := hn
  have hnum : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr hq
  have h1 : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
  have h2 : ((q.num.toNat : ℕ) : ℝ) = ((q.num : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
  have e1 : (q : ℝ) * ((q.den * a : ℕ) : ℝ) = ((q.num.toNat * a : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, h2, ← h1]
    ring
  rw [e1, Nat.floor_natCast]

/-- **At the share bound, with c and e rational** (G_ROUND3.md §2.2, Sharpness: "if m·c + e = θ with c and e
rational, equality holds at every N that clears their denominators"): m⌊cN⌋ + ⌊eN⌋ = θN, so the strict rule
m⌊cN⌋ + ⌊eN⌋ < θN fails at every such N. "N clears their denominators": the reduced denominators of c and e divide N.
Shares are at least 0. -/
theorem cap_boundary_rational (m N : ℕ) (c e : ℚ) (θ : ℝ) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hθ : (m : ℝ) * (c : ℝ) + (e : ℝ) = θ) (hcN : c.den ∣ N) (heN : e.den ∣ N) :
    ((m : ℝ) * ⌊(c : ℝ) * N⌋₊ + ⌊(e : ℝ) * N⌋₊ : ℝ) = θ * N := by
  rw [floor_rat_exact c hc N hcN, floor_rat_exact e he N heN, ← hθ]
  ring

/-- **The supremum** (G_ROUND3.md §0 item 1 and §2.2: "(θ − e)/m is the supremum of the caps that work at every N").
A cap share c ≥ 0 works at every N when m⌊cN⌋ + ⌊eN⌋ < θN for every N ≥ 1 (Corollary 1's condition, which
`rule_necessary` below shows is also necessary wherever the roles exist). `IsLUB S x`: x is an upper bound of S, and
no smaller number is. Premises: m ≥ 1, a room share e ≥ 0, and θ > e (for θ < e no cap works and the set is empty). -/
theorem cap_supremum (m : ℕ) (e θ : ℝ) (hm : 0 < m) (he : 0 ≤ e) (hθ : e < θ) :
    IsLUB {c : ℝ | 0 ≤ c ∧ ∀ N : ℕ, 0 < N → ((m : ℝ) * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ) < θ * N}
      ((θ - e) / m) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs : 0 < (θ - e) / m := div_pos (by linarith) hmR
  constructor
  · rintro c ⟨hc0, hcN⟩
    by_contra hlt
    push Not at hlt
    have h1 : θ < m * c + e := by
      have := (div_lt_iff₀ hmR).mp hlt
      linarith
    obtain ⟨M, hM⟩ := exists_nat_ge (((m : ℝ) + 1) / (m * c + e - θ))
    have hle : ((m : ℝ) + 1) / (m * c + e - θ) ≤ ((M + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hf := cap_fails_large_N m (M + 1) c e θ h1 hle
    have h2 := hcN (M + 1) (Nat.succ_pos M)
    linarith [hf.1, hf.2]
  · intro b hb
    by_contra hlt
    push Not at hlt
    have hb0 : 0 ≤ max b 0 := le_max_right _ _
    have hbs : max b 0 < (θ - e) / m := max_lt hlt hs
    have hmem : (max b 0 + (θ - e) / m) / 2 ∈
        {c : ℝ | 0 ≤ c ∧ ∀ N : ℕ, 0 < N → ((m : ℝ) * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ) < θ * N} := by
      refine ⟨by linarith, fun N hN => rule_of_fractions N m _ e θ (by linarith) he hN ?_⟩
      have h3 : (max b 0 + (θ - e) / m) / 2 < (θ - e) / m := by linarith
      have h4 := (lt_div_iff₀ hmR).mp h3
      linarith
    have h5 := hb hmem
    have h6 : b ≤ max b 0 := le_max_left _ _
    linarith

/-- **The rule is necessary at a given N when the roles exist** (G_ROUND3.md §2.2, Sharpness: "m units at the cap and
entrants filling the room meet (P1) and (P2) and hold exactly m·C + R. So at a given N, with at least m·C + R roles,
the rule is also necessary"). If m·capN + roomN ≤ N and θN ≤ m·capN + roomN, then N roles can be held, the fallback
holding F of them, so that (P1) (the established names of each unit hold at most capN) and (P2) (the entrants hold
at most roomN) hold and a coalition of count at most m, here every name, holds θN roles or more. The names are
`Fin (m + 1)`, each its own unit, as in G_Rule.lean's `coalition_bound_tight`, which has no N. Under (P1) the cap
skips entrants, so the one entrant may hold the whole room; `rule_necessary_whole` is the same under the cap on the
whole unit. -/
theorem rule_necessary (N m capN roomN : ℕ) (θ : ℝ) (hroles : m * capN + roomN ≤ N)
    (hfail : θ * N ≤ (m * capN + roomN : ℝ)) :
    ∃ (h : Fin (m + 1) → ℕ) (ent : Finset (Fin (m + 1))) (F : ℕ),
      (∀ k : Fin (m + 1), ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ i = k), h i ≤ capN) ∧
      (∑ i ∈ ent, h i ≤ roomN) ∧
      (∑ i, h i + F = N) ∧
      ((Finset.univ.filter (fun i => i ∉ ent)).image id).card ≤ m ∧
      θ * N ≤ ((∑ i, h i : ℕ) : ℝ) := by
  obtain ⟨h, ent, h1, h2, h3, h4⟩ := coalition_bound_tight m capN roomN
  refine ⟨h, ent, N - (m * capN + roomN), h1, h2, ?_, h3, ?_⟩
  · rw [h4]; exact Nat.add_sub_of_le hroles
  · rw [h4]; push_cast; exact hfail

/-- Helper: a sum over `Fin (m + r)` of one value below m and another from m on. -/
theorem fin_split_sum (m r a b : ℕ) :
    ∑ i : Fin (m + r), (if (i : ℕ) < m then a else b) = m * a + r * b := by
  have e1 : ∑ x ∈ Finset.range m, (if x < m then a else b) = m * a := by
    rw [Finset.sum_congr rfl (g := fun _ => a) (fun x hx => by simp [Finset.mem_range.mp hx])]
    simp
  have e2 : ∑ x ∈ Finset.range r, (if m + x < m then a else b) = r * b := by
    rw [Finset.sum_congr rfl (g := fun _ => b) (fun x _ => by rw [ite_eq_right_iff]; intro h; omega)]
    simp
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then a else b) (m + r), Finset.sum_range_add, e1, e2]

/-- Helper: in `Fin (m + r)`, r elements are at least m and m are below it. -/
theorem fin_split_card (m r : ℕ) :
    (Finset.univ.filter (fun i : Fin (m + r) => m ≤ (i : ℕ))).card = r ∧
    (Finset.univ.filter (fun i : Fin (m + r) => (i : ℕ) < m)).card = m := by
  constructor
  · rw [Finset.card_filter]
    have e : ∀ i : Fin (m + r), (if m ≤ (i : ℕ) then 1 else 0) = (if (i : ℕ) < m then 0 else 1) := by
      intro i; split_ifs <;> omega
    rw [Finset.sum_congr rfl (fun i _ => e i), fin_split_sum]
    ring
  · rw [Finset.card_filter, fin_split_sum]
    ring

/-- **The bound is attained under the cap on the whole unit** (Paper II, §9: "The bound of Proposition 11 is attained:
m units at the cap and entrants filling the room meet every condition", under that section's premise "After each
allocation no unit holds more than ⌊cN⌋ roles"; change C5). Names are `Fin (m + roomN)`, each its own unit, so the cap
on the whole unit is h k ≤ capN: m established names hold capN each and roomN entrants hold one role each. If
m·capN + roomN ≤ N and θN ≤ m·capN + roomN, these N roles (the fallback holding F) meet the cap on every whole unit
and the room, at most m units have established names, and all names together hold θN roles or more. The premise
capN ≥ 1 or roomN = 0 is needed: with capN = 0 no entrant may hold a role, and the room cannot be filled. -/
theorem rule_necessary_whole (N m capN roomN : ℕ) (θ : ℝ) (hC : 0 < capN ∨ roomN = 0)
    (hroles : m * capN + roomN ≤ N) (hfail : θ * N ≤ (m * capN + roomN : ℝ)) :
    ∃ (h : Fin (m + roomN) → ℕ) (ent : Finset (Fin (m + roomN))) (F : ℕ),
      (∀ k : Fin (m + roomN), h k ≤ capN) ∧
      (∑ i ∈ ent, h i ≤ roomN) ∧
      (∑ i, h i + F = N) ∧
      (Finset.univ.filter (fun i => i ∉ ent)).card ≤ m ∧
      θ * N ≤ ((∑ i, h i : ℕ) : ℝ) := by
  refine ⟨fun i => if (i : ℕ) < m then capN else 1, Finset.univ.filter (fun i => m ≤ (i : ℕ)),
    N - (m * capN + roomN), ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    show (if (k : ℕ) < m then capN else 1) ≤ capN
    split_ifs with hk
    · exact le_rfl
    · rcases hC with hC | hC
      · exact hC
      · exact absurd k.isLt (by omega)
  · have e : ∀ i ∈ Finset.univ.filter (fun i : Fin (m + roomN) => m ≤ (i : ℕ)),
        (fun i : Fin (m + roomN) => if (i : ℕ) < m then capN else 1) i = 1 := by
      intro i hi
      rw [Finset.mem_filter] at hi
      show (if (i : ℕ) < m then capN else 1) = 1
      rw [ite_eq_right_iff]
      intro h
      omega
    rw [Finset.sum_congr rfl e, Finset.sum_const, smul_eq_mul, mul_one, (fin_split_card m roomN).1]
  · show (∑ i : Fin (m + roomN), (if (i : ℕ) < m then capN else 1)) + (N - (m * capN + roomN)) = N
    rw [fin_split_sum, mul_one]
    exact Nat.add_sub_of_le hroles
  · have e : Finset.univ.filter (fun i => i ∉ Finset.univ.filter (fun i : Fin (m + roomN) => m ≤ (i : ℕ)))
        = Finset.univ.filter (fun i : Fin (m + roomN) => (i : ℕ) < m) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [e, (fin_split_card m roomN).2]
  · show θ * N ≤ ((∑ i : Fin (m + roomN), (if (i : ℕ) < m then capN else 1) : ℕ) : ℝ)
    rw [fin_split_sum, mul_one]
    push_cast
    exact hfail

/-! ## 3. θ from the quorum: at most a third (BLIND_READ_G.md: "at most a third" is by hand) -/

/-- Helper: ⌈N/3⌉ = ⌊(N + 2)/3⌋. -/
theorem ceil_third (N : ℕ) : ⌈(N : ℝ) / 3⌉ = ((N : ℤ) + 2) / 3 := by
  rw [Int.ceil_eq_iff]
  have h1 : 3 * (((N : ℤ) + 2) / 3) ≤ (N : ℤ) + 2 := Int.mul_ediv_self_le (by norm_num)
  have h2 : (N : ℤ) ≤ 3 * (((N : ℤ) + 2) / 3) := by omega
  generalize ((N : ℤ) + 2) / 3 = z at h1 h2 ⊢
  have h1' : (3 : ℝ) * z ≤ (N : ℝ) + 2 := by exact_mod_cast h1
  have h2' : (N : ℝ) ≤ 3 * z := by exact_mod_cast h2
  constructor <;> linarith

/-- **At most a third, in whole roles** (G_ROUND3.md §0 item 4: "h* = min(2Q − N, N − Q + 1), at most a third (at a
two-thirds quorum)"; §3.1: "Its largest value over q is 1/3, at q = 2/3"; Paper II, Proposition 13: "σN =
min(2⌈ωN⌉ − N, N − ⌈ωN⌉ + 1), close to min(2ω − 1, 1 − ω), which is largest, a third, at ω = 2/3"). For every N and
every quorum Q, h* ≤ ⌈N/3⌉, the harmful level of θ = 1/3. In ℤ, so that 2Q − N may be negative. -/
theorem quorum_third (N Q : ℕ) :
    min (2 * (Q : ℤ) - N) ((N : ℤ) - Q + 1) ≤ ⌈(N : ℝ) / 3⌉ := by
  rw [ceil_third, min_le_iff]
  omega

/-- Helper: ⌈2N/3⌉ = ⌊(2N + 2)/3⌋. -/
theorem ceil_two_thirds (N : ℕ) : ⌈(2 * N : ℝ) / 3⌉₊ = (2 * N + 2) / 3 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have h : 2 * N ≤ 3 * ((2 * N + 2) / 3) := by omega
    have h' : ((2 * N : ℕ) : ℝ) ≤ ((3 * ((2 * N + 2) / 3) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  · by_contra hlt
    push Not at hlt
    have h1 : ⌈(2 * N : ℝ) / 3⌉₊ ≤ (2 * N + 2) / 3 - 1 := by omega
    have h2 : (2 * N : ℝ) / 3 ≤ (((2 * N + 2) / 3 - 1 : ℕ) : ℝ) := Nat.ceil_le.mp h1
    have h3 : ((2 * N : ℕ) : ℝ) ≤ ((3 * ((2 * N + 2) / 3 - 1) : ℕ) : ℝ) := by push_cast; linarith
    have h4 : 2 * N ≤ 3 * ((2 * N + 2) / 3 - 1) := by exact_mod_cast h3
    omega

/-- **Equality at a two-thirds quorum** (the claims quoted for `quorum_third`). With Q = ⌈2N/3⌉, the fewest roles
that are at least two thirds of N, h* = ⌈N/3⌉, for every N. -/
theorem quorum_third_attained (N : ℕ) :
    min (2 * (⌈(2 * N : ℝ) / 3⌉₊ : ℤ) - N) ((N : ℤ) - ⌈(2 * N : ℝ) / 3⌉₊ + 1) = ⌈(N : ℝ) / 3⌉ := by
  rw [ceil_two_thirds, ceil_third]
  push_cast
  simp only [min_def]
  split_ifs <;> omega

/-- **θ from q, up to one role** (G_ROUND3.md §3.1: "With Q = qN, θ = min(2q − 1, 1 − q) up to one role"; Paper II,
Proposition 13: "close to min(2ω − 1, 1 − ω)"). With the quorum Q = ⌈qN⌉ for a share q ≥ 0 and θ = min(2q − 1, 1 − q):
θN ≤ h* < θN + 2, so h* is ⌈θN⌉ or ⌈θN⌉ + 1. (h* − θN can exceed 1, for example 1.8 at N = 100, q = 0.501; in whole
roles h* is at most one above ⌈θN⌉.) -/
theorem quorum_share_close (N : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    min (2 * q - 1) (1 - q) * N ≤
        ((min (2 * (⌈q * N⌉₊ : ℤ) - N) ((N : ℤ) - ⌈q * N⌉₊ + 1) : ℤ) : ℝ) ∧
      ((min (2 * (⌈q * N⌉₊ : ℤ) - N) ((N : ℤ) - ⌈q * N⌉₊ + 1) : ℤ) : ℝ) < min (2 * q - 1) (1 - q) * N + 2 ∧
      ⌈min (2 * q - 1) (1 - q) * N⌉ ≤ min (2 * (⌈q * N⌉₊ : ℤ) - N) ((N : ℤ) - ⌈q * N⌉₊ + 1) ∧
      min (2 * (⌈q * N⌉₊ : ℤ) - N) ((N : ℤ) - ⌈q * N⌉₊ + 1) ≤ ⌈min (2 * q - 1) (1 - q) * N⌉ + 1 := by
  set Q := ⌈q * N⌉₊ with hQdef
  have hqN : 0 ≤ q * N := mul_nonneg hq (Nat.cast_nonneg N)
  have hQ1 : q * N ≤ Q := Nat.le_ceil _
  have hQ2 : (Q : ℝ) < q * N + 1 := Nat.ceil_lt_add_one hqN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key1 : min (2 * q - 1) (1 - q) * N ≤ ((min (2 * (Q : ℤ) - N) ((N : ℤ) - Q + 1) : ℤ) : ℝ) := by
    rw [Int.cast_min]
    push_cast
    apply le_min
    · have := mul_le_mul_of_nonneg_right (min_le_left (2 * q - 1) (1 - q)) hN0
      nlinarith
    · have := mul_le_mul_of_nonneg_right (min_le_right (2 * q - 1) (1 - q)) hN0
      nlinarith
  have key2 : ((min (2 * (Q : ℤ) - N) ((N : ℤ) - Q + 1) : ℤ) : ℝ) < min (2 * q - 1) (1 - q) * N + 2 := by
    rw [Int.cast_min]
    push_cast
    rcases le_total (2 * q - 1) (1 - q) with hle | hle
    · rw [min_eq_left hle]
      have := min_le_left (2 * (Q : ℝ) - N) (N - Q + 1)
      nlinarith
    · rw [min_eq_right hle]
      have := min_le_right (2 * (Q : ℝ) - N) (N - Q + 1)
      nlinarith
  refine ⟨key1, key2, Int.ceil_le.mpr key1, ?_⟩
  have h3 : min (2 * q - 1) (1 - q) * N ≤ (⌈min (2 * q - 1) (1 - q) * N⌉ : ℝ) := Int.le_ceil _
  have h4 : ((min (2 * (Q : ℤ) - N) ((N : ℤ) - Q + 1) : ℤ) : ℝ) <
      ((⌈min (2 * q - 1) (1 - q) * N⌉ + 2 : ℤ) : ℝ) := by
    rw [Int.cast_add, Int.cast_two]
    linarith
  have h5 := Int.cast_lt.mp h4
  exact Int.lt_add_one_iff.mp (by linarith)

/-- **The largest share, a third, at q = 2/3** (G_ROUND3.md §3.1: "Its largest value over q is 1/3, at q = 2/3"), for
the share form min(2q − 1, 1 − q). -/
theorem quorum_share_max :
    (∀ q : ℝ, min (2 * q - 1) (1 - q) ≤ 1 / 3) ∧ min (2 * (2 / 3 : ℝ) - 1) (1 - 2 / 3) = 1 / 3 := by
  refine ⟨fun q => ?_, by norm_num⟩
  rcases le_total q (2 / 3) with h | h
  · exact le_trans (min_le_left _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)

/-! ## 4. The largest cap tied to θ (BLIND_READ_G.md: `largest_cap` says less; its h* is any whole number) -/

/-- **The harmful level** (G_ROUND3.md §2.2, Corollary 2: "An integer x is below θN exactly when x ≤ h* − 1, which
links h* to θ", with h* = ⌈θN⌉; Paper II, §9, proof of Proposition 11: "An integer is below σN exactly when it is
at most ⌈σN⌉ − 1"). For x roles and any real θ; written x + 1 ≤ ⌈θN⌉ to avoid truncated subtraction. -/
theorem harmful_level (x N : ℕ) (θ : ℝ) : (x : ℝ) < θ * N ↔ x + 1 ≤ ⌈θ * N⌉₊ := by
  rw [Nat.add_one_le_iff, Nat.lt_ceil]

/-- **The largest cap for θ** (G_ROUND3.md §2.2, Corollary 2: "Let h* = ⌈θN⌉ ... and R ≤ h* − 1. The rule holds
exactly when C ≤ C* = ⌊(h* − 1 − R)/m⌋"; §3.3: "C = ⌊(⌈θN⌉ − 1 − ⌊eN⌋)/m⌋"; Paper II, Proposition 11: "The largest
cap that does this is ⌊cN⌋ = ⌊(⌈σN⌉ − 1 − ⌊τN⌋)/m⌋"). For real θ and e, m ≥ 1, and the room alone below the level
(⌊eN⌋ < θN, which is G_ROUND3's R ≤ h* − 1; Paper II, Proposition 11: "When m ≥ 1 and ⌊τN⌋ < σN"): a cap of C roles
satisfies the rule m·C + ⌊eN⌋ < θN exactly when C ≤ ⌊(⌈θN⌉ − 1 − ⌊eN⌋)/m⌋, which is therefore the largest such cap.
The subtraction is exact under the premise. The cap ⌊cN⌋ of a share c is the case C = ⌊cN⌋. -/
theorem largest_cap_theta (N m : ℕ) (e θ : ℝ) (hm : 0 < m) (hroom : (⌊e * N⌋₊ : ℝ) < θ * N) :
    (∀ C : ℕ, ((m * C + ⌊e * N⌋₊ : ℕ) : ℝ) < θ * N ↔ C ≤ (⌈θ * N⌉₊ - 1 - ⌊e * N⌋₊) / m) ∧
    IsGreatest {C : ℕ | ((m * C + ⌊e * N⌋₊ : ℕ) : ℝ) < θ * N} ((⌈θ * N⌉₊ - 1 - ⌊e * N⌋₊) / m) := by
  have hR : ⌊e * N⌋₊ + 1 ≤ ⌈θ * N⌉₊ := (harmful_level _ N θ).mp hroom
  have key : ∀ C : ℕ, ((m * C + ⌊e * N⌋₊ : ℕ) : ℝ) < θ * N ↔ C ≤ (⌈θ * N⌉₊ - 1 - ⌊e * N⌋₊) / m := by
    intro C
    rw [harmful_level, Nat.le_div_iff_mul_le hm, Nat.mul_comm C m]
    generalize ⌈θ * N⌉₊ = H at hR ⊢
    generalize ⌊e * N⌋₊ = R at hR ⊢
    generalize m * C = P
    omega
  exact ⟨key, (key _).mpr le_rfl, fun C hC => (key C).mp hC⟩

/-! ## 5. The rule over time in full (G_ROUND3.md §2.3, Theorem 2; Paper II, Proposition 12)

BLIND_READ_G.md: `cap_excess` and `cap_invariant` prove the induction from the one-step condition; that (D1)–(D3)
give that condition, Theorem 2(b)'s sum, and "Corollary 1 holds at every round" are by hand. Here they are stated.
Paper II, Proposition 12, as it now stands: "Suppose that an allocation never takes a unit above ⌊cN⌋ or the entrants
above ⌊τN⌋; that every other event only removes roles, adds names with none, or ends a name's first rounds; and that
a name changes units only when it holds none, when it leaves for a unit of its own holding at most ⌊cN⌋, or by a
merger that sheds the roles above the cap, which includes a name newly linked to a party that already holds roles.
Then at every round each unit holds at most the larger of its first holdings and ⌊cN⌋, and the entrants at most the
larger of theirs and ⌊τN⌋. So Proposition 11 holds at every round if no unit starts above the cap and the entrants
start within the room, and from the first round at which this is so."

The model. Time counts events, one event a step; a round is a run of events that ends with its allocation, so what
holds at every step holds after every allocation. ι is every name that ever exists (finitely many): a name not yet
added holds no role, and adding it is an event on a name that holds none. κ is every counted unit that ever exists
(any type with equality): the unlinked pool is one unit, and a merged party is the unit its names are charged to.
The cap `capN` and the room `roomN` are fixed (N does not change), as in the text. -/

/-- A state of the count: the roles held by each name, the unit each name is charged to, and the entrant names. -/
structure GState (ι κ : Type*) where
  h : ι → ℕ
  u : ι → κ
  ent : Finset ι

/-- The roles held by unit `k`, its entrant names included ((D1): "the unit holds fewer than C roles (its entrants
included)"). -/
def unitHeld {ι κ : Type*} [Fintype ι] [DecidableEq κ] (s : GState ι κ) (k : κ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => s.u i = k), s.h i

/-- The roles held by all entrant names together. -/
def entHeld {ι κ : Type*} (s : GState ι κ) : ℕ :=
  ∑ i ∈ s.ent, s.h i

/-- (D1) An allocation: it only gives roles (no name loses one, and no name changes its unit or entrant phase); a unit
whose holdings rise ends at most `capN` ("never takes it above C"); and if the entrants' holdings rise, they end at
most `roomN` ("never takes them above R"). So a unit at or above the cap, or entrants at or above the room, get no
role. -/
def Allocation {ι κ : Type*} [Fintype ι] [DecidableEq κ] (capN roomN : ℕ) (s s' : GState ι κ) : Prop :=
  s'.u = s.u ∧ s'.ent = s.ent ∧ (∀ i, s.h i ≤ s'.h i) ∧
    (∀ k, unitHeld s k < unitHeld s' k → unitHeld s' k ≤ capN) ∧
    (entHeld s < entHeld s' → entHeld s' ≤ roomN)

/-- (D1) read as one grant: one role to one name `i`, given only while its unit holds fewer than `capN` roles and, if
`i` is an entrant, only while the entrants hold fewer than `roomN` ("gives a unit a role only while the unit holds
fewer than C roles ... gives entrants roles only while they hold fewer than R together"). -/
def Grant {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] (capN roomN : ℕ) (s s' : GState ι κ) : Prop :=
  s'.u = s.u ∧ s'.ent = s.ent ∧ ∃ i, s'.h = Function.update s.h i (s.h i + 1) ∧
    unitHeld s (s.u i) < capN ∧ (i ∈ s.ent → entHeld s < roomN)

/-- (D2) An event that only removes roles (rejection, finding, bar, end of term): no name gains a role, and no name
changes its unit or entrant phase. -/
def Removal {ι κ : Type*} (s s' : GState ι κ) : Prop :=
  s'.u = s.u ∧ s'.ent = s.ent ∧ ∀ i, s'.h i ≤ s.h i

/-- (D2) "adds a name holding no role", and (D3) "names are charged to units anew only when they hold no role": one
name `i` that holds no role, before and after, may change its unit and whether it is an entrant; no other name changes
its unit or entrant phase, and no holding changes. -/
def ZeroName {ι κ : Type*} (s s' : GState ι κ) : Prop :=
  s'.h = s.h ∧ ∃ i, s.h i = 0 ∧ (∀ j, j ≠ i → s'.u j = s.u j) ∧ (∀ j, j ≠ i → (j ∈ s'.ent ↔ j ∈ s.ent))

/-- (D2) An event that ends a name's entrant phase; nothing else changes. -/
def EndEntrant {ι κ : Type*} [DecidableEq ι] (s s' : GState ι κ) : Prop :=
  s'.h = s.h ∧ s'.u = s.u ∧ ∃ i, s'.ent = s.ent.erase i

/-- (D3) "a name holding at most C roles leaves a unit for a unit of its own": name `i`, holding at most `capN`, is
charged to unit `k`, in which no other name holds a role; nothing else changes. -/
def LeaveForOwn {ι κ : Type*} [DecidableEq ι] (capN : ℕ) (s s' : GState ι κ) : Prop :=
  s'.h = s.h ∧ s'.ent = s.ent ∧ ∃ (i : ι) (k : κ), s.h i ≤ capN ∧ (∀ j, j ≠ i → s.u j = k → s.h j = 0) ∧
    s'.u = Function.update s.u i k

/-- (D3) "a merger after which the merged unit holds at most C (fix c's shedding)"; Paper II, Proposition 12: "by a
merger that sheds the roles above the cap, which includes a name newly linked to a party that already holds roles".
Any set `M` of names is charged to one unit `k` (names already in `k` stay there): the names of whole units joined by
a transfer of control, or a single name newly linked to a party (change C3). Roles may be shed (no name gains one);
the merged unit ends at most `capN`; no name changes its entrant phase. -/
def Merger {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] (capN : ℕ) (s s' : GState ι κ) : Prop :=
  s'.ent = s.ent ∧ (∀ i, s'.h i ≤ s.h i) ∧ ∃ (M : Finset ι) (k : κ),
    (∀ i, s'.u i = if i ∈ M then k else s.u i) ∧ unitHeld s' k ≤ capN

/-- One event that (D1)–(D3) allow. -/
def Event {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] (capN roomN : ℕ) (s s' : GState ι κ) : Prop :=
  Allocation capN roomN s s' ∨ Removal s s' ∨ ZeroName s s' ∨ EndEntrant s s' ∨ LeaveForOwn capN s s' ∨
    Merger capN s s'

/-- Helper: adding one role to name `i` adds one to every sum over a set that contains `i`. -/
theorem sum_update_succ {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) (i : ι) :
    ∑ x ∈ S, Function.update f i (f i + 1) x = ∑ x ∈ S, f x + (if i ∈ S then 1 else 0) := by
  have e : ∀ x, Function.update f i (f i + 1) x = f x + (if x = i then 1 else 0) := by
    intro x
    rw [Function.update_apply]
    split_ifs with hx
    · rw [hx]
    · rfl
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib, Finset.sum_ite_eq']

/-- **(D1) as single grants** (G_ROUND3.md §2.3, (D1): "the allocation gives a unit a role only while the unit holds
fewer than C roles (its entrants included) and never takes it above C; it gives entrants roles only while they hold
fewer than R together and never takes them above R"). A grant under the "only while" guard is an `Allocation` step,
so an allocation made of such grants is a run of `Allocation` steps. -/
theorem grant_is_allocation {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] (capN roomN : ℕ)
    (s s' : GState ι κ) (hg : Grant capN roomN s s') : Allocation capN roomN s s' := by
  obtain ⟨hu, he, i, hh, hcap, hent⟩ := hg
  refine ⟨hu, he, ?_, ?_, ?_⟩
  · intro j
    rw [hh, Function.update_apply]
    split_ifs with hj
    · rw [hj]; omega
    · exact le_rfl
  · intro k hk
    have e : unitHeld s' k = unitHeld s k + (if s.u i = k then 1 else 0) := by
      unfold unitHeld
      rw [hu, hh, sum_update_succ]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hik : s.u i = k
    · have e1 : (if s.u i = k then 1 else 0) = 1 := by simp [hik]
      rw [e, e1, ← hik]
      omega
    · have e0 : (if s.u i = k then 1 else 0) = 0 := by simp [hik]
      rw [e, e0] at hk
      omega
  · intro hlt
    have e : entHeld s' = entHeld s + (if i ∈ s.ent then 1 else 0) := by
      unfold entHeld
      rw [he, hh, sum_update_succ]
    by_cases hi : i ∈ s.ent
    · have e1 : (if i ∈ s.ent then 1 else 0) = 1 := by simp [hi]
      rw [e, e1]
      have := hent hi
      omega
    · have e0 : (if i ∈ s.ent then 1 else 0) = 0 := by simp [hi]
      rw [e, e0] at hlt
      omega

/-- Helper: a sum over a set, as a sum over all names. -/
theorem sum_set_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι) (f : ι → ℕ) :
    ∑ j ∈ T, f j = ∑ j, if j ∈ T then f j else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Helper: a unit's holdings, as a sum over all names. -/
theorem unitHeld_univ {ι κ : Type*} [Fintype ι] [DecidableEq κ] (s : GState ι κ) (k : κ) :
    unitHeld s k = ∑ j, if s.u j = k then s.h j else 0 := by
  unfold unitHeld
  rw [Finset.sum_filter]

/-- **The one-step condition, derived from (D1)–(D3)** (G_ROUND3.md §2.3, proof of Theorem 2: "By (D1)–(D3), from one
round to the next a unit's holdings either do not rise or end at most C"; "the room is the same statement with one
unit and R for C"; Paper II, §9, proof of Proposition 12: "in each round a unit's holdings do not rise or end at most
⌊cN⌋"; as it now stands: "each event leaves a unit's holdings no higher or at most ⌊cN⌋, and the entrants' no higher
or at most ⌊τN⌋"). For every event and every unit, and for the entrants with `roomN`. -/
theorem event_step {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] (capN roomN : ℕ)
    (s s' : GState ι κ) (hev : Event capN roomN s s') :
    (∀ k, unitHeld s' k ≤ unitHeld s k ∨ unitHeld s' k ≤ capN) ∧
      (entHeld s' ≤ entHeld s ∨ entHeld s' ≤ roomN) := by
  rcases hev with hA | hR | hZ | hE | hL | hM
  · obtain ⟨hu, he, -, hcap, hroom⟩ := hA
    refine ⟨fun k => ?_, ?_⟩
    · rcases le_or_gt (unitHeld s' k) (unitHeld s k) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (hcap k h1)
    · rcases le_or_gt (entHeld s') (entHeld s) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (hroom h1)
  · obtain ⟨hu, he, hle⟩ := hR
    refine ⟨fun k => Or.inl ?_, Or.inl ?_⟩
    · unfold unitHeld
      rw [hu]
      exact Finset.sum_le_sum (fun j _ => hle j)
    · unfold entHeld
      rw [he]
      exact Finset.sum_le_sum (fun j _ => hle j)
  · obtain ⟨hh, i, hi0, hu, hent⟩ := hZ
    refine ⟨fun k => Or.inl (le_of_eq ?_), Or.inl (le_of_eq ?_)⟩
    · rw [unitHeld_univ, unitHeld_univ, hh]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j = i
      · subst hj
        simp [hi0]
      · rw [hu j hj]
    · unfold entHeld
      rw [sum_set_univ, sum_set_univ s.ent, hh]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j = i
      · subst hj
        simp [hi0]
      · simp only [hent j hj]
  · obtain ⟨hh, hu, i, he⟩ := hE
    refine ⟨fun k => Or.inl (le_of_eq ?_), Or.inl ?_⟩
    · unfold unitHeld
      rw [hh, hu]
    · unfold entHeld
      rw [hh, he]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset i s.ent)
  · obtain ⟨hh, he, i, k, hik, hzero, hu⟩ := hL
    refine ⟨fun k' => ?_, Or.inl (le_of_eq ?_)⟩
    · by_cases hk : k' = k
      · subst hk
        right
        unfold unitHeld
        rw [hh, hu]
        rw [Finset.sum_eq_single i]
        · exact hik
        · intro j hj hji
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_apply, hji,
            ↓reduceIte] at hj
          exact hzero j hji hj
        · intro hi
          exfalso
          apply hi
          simp
      · left
        unfold unitHeld
        rw [hh, hu]
        apply Finset.sum_le_sum_of_subset
        intro j hj
        rw [Finset.mem_filter, Function.update_apply] at hj
        rw [Finset.mem_filter]
        refine ⟨hj.1, ?_⟩
        have h2 := hj.2
        split_ifs at h2 with hji
        · exact absurd h2.symm hk
        · exact h2
    · unfold entHeld
      rw [hh, he]
  · obtain ⟨he, hle, M, k, hu, hk⟩ := hM
    refine ⟨fun k' => ?_, Or.inl ?_⟩
    · by_cases hkk : k' = k
      · subst hkk
        exact Or.inr hk
      · left
        unfold unitHeld
        calc ∑ j ∈ Finset.univ.filter (fun j => s'.u j = k'), s'.h j
            ≤ ∑ j ∈ Finset.univ.filter (fun j => s'.u j = k'), s.h j :=
              Finset.sum_le_sum (fun j _ => hle j)
          _ ≤ ∑ j ∈ Finset.univ.filter (fun j => s.u j = k'), s.h j := by
              apply Finset.sum_le_sum_of_subset
              intro j hj
              rw [Finset.mem_filter] at hj
              rw [Finset.mem_filter]
              refine ⟨hj.1, ?_⟩
              have h2 := hj.2
              rw [hu j] at h2
              split_ifs at h2 with hjM
              · exact absurd h2.symm hkk
              · exact h2
    · unfold entHeld
      rw [he]
      exact Finset.sum_le_sum (fun j _ => hle j)

/-- **Theorem 2, main clause** (G_ROUND3.md §2.3: "Then for every unit k and round t, H_t(k) ≤ max(H_0(k), C), and
the entrants hold at most max(R_0, R)"; Paper II, Proposition 12: "Then at every round each unit holds at most the
larger of its first holdings and ⌊cN⌋, and the entrants at most the larger of theirs and ⌊τN⌋"), from (D1)–(D3) at
every step. -/
theorem held_over_time {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (s : ℕ → GState ι κ) (capN roomN : ℕ)
    (hev : ∀ t, Event capN roomN (s t) (s (t + 1))) :
    ∀ t, (∀ k, unitHeld (s t) k ≤ max (unitHeld (s 0) k) capN) ∧
      entHeld (s t) ≤ max (entHeld (s 0)) roomN := by
  intro t
  induction t with
  | zero => exact ⟨fun k => le_max_left _ _, le_max_left _ _⟩
  | succ n ih =>
    obtain ⟨hu, he⟩ := event_step capN roomN (s n) (s (n + 1)) (hev n)
    refine ⟨fun k => ?_, ?_⟩
    · rcases hu k with h1 | h1
      · exact le_trans h1 (ih.1 k)
      · exact le_trans h1 (le_max_right _ _)
    · rcases he with h1 | h1
      · exact le_trans h1 ih.2
      · exact le_trans h1 (le_max_right _ _)

/-- Helper: in one state, the conclusions of `rule_every_round`, from the cap on each whole unit and the room. -/
theorem state_rule {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (s : GState ι κ) (N m : ℕ) (c e θ : ℝ)
    (hU : ∀ k, unitHeld s k ≤ ⌊c * N⌋₊) (hE : entHeld s ≤ ⌊e * N⌋₊)
    (hrule : (m * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ) < θ * N) :
      (∀ k, ∑ i ∈ Finset.univ.filter (fun i => i ∉ s.ent ∧ s.u i = k), s.h i ≤ ⌊c * N⌋₊) ∧
      entHeld s ≤ ⌊e * N⌋₊ ∧
      (∀ k, unitHeld s k ≤ ⌊c * N⌋₊) ∧
      (∑ i, s.h i = N →
        ⌈((N : ℝ) - ⌊e * N⌋₊) / ⌊c * N⌋₊⌉₊ ≤
          ((Finset.univ.filter (fun i => i ∉ s.ent ∧ 0 < s.h i)).image s.u).card ∧
        ∑ k ∈ Finset.univ.image s.u, (((unitHeld s k : ℕ) : ℝ) / N) ^ 2 ≤ (⌊c * N⌋₊ : ℝ) / N) ∧
      ∀ A : Finset ι, ((A.filter (fun i => i ∉ s.ent)).image s.u).card ≤ m →
        ((∑ i ∈ A, s.h i : ℕ) : ℝ) < θ * N := by
  have hW : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => s.u i = k), s.h i ≤ ⌊c * N⌋₊ := hU
  have hE' : ∑ i ∈ s.ent, s.h i ≤ ⌊e * N⌋₊ := hE
  have hP1 := est_cap_of_whole s.u s.h s.ent ⌊c * N⌋₊ hW
  refine ⟨hP1, hE, hU, fun hall => prop11_filled s.u s.h s.ent N c e hW hE' hall, fun A hA => ?_⟩
  exact coalition_safe s.u s.h s.ent N c e θ hP1 hE' A m hA hrule

/-- **Theorem 2(a)** (G_ROUND3.md §2.3: "if every unit starts at or below C and the entrants within R ..., (P1) and
(P2) hold after every allocation, and Corollary 1 holds at every round, with certainty"; Paper II, Proposition 12:
"So Proposition 11 holds at every round if no unit starts above the cap and the entrants start within the room").
With C = ⌊cN⌋ and R = ⌊eN⌋, at every step: (P1) the established names of each unit hold at most C; (P2) the entrants
hold at most R; each whole unit holds at most C; when every role is held, Proposition 11's count of units (through
names past their first rounds) and its HHI bound (change C4); and, if m⌊cN⌋ + ⌊eN⌋ < θN, every coalition of count at
most m holds fewer than θN roles. -/
theorem rule_every_round {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (s : ℕ → GState ι κ) (N m : ℕ) (c e θ : ℝ)
    (hev : ∀ t, Event ⌊c * N⌋₊ ⌊e * N⌋₊ (s t) (s (t + 1)))
    (h0 : ∀ k, unitHeld (s 0) k ≤ ⌊c * N⌋₊) (hE0 : entHeld (s 0) ≤ ⌊e * N⌋₊)
    (hrule : (m * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ) < θ * N) :
    ∀ t,
      (∀ k, ∑ i ∈ Finset.univ.filter (fun i => i ∉ (s t).ent ∧ (s t).u i = k), (s t).h i ≤ ⌊c * N⌋₊) ∧
      entHeld (s t) ≤ ⌊e * N⌋₊ ∧
      (∀ k, unitHeld (s t) k ≤ ⌊c * N⌋₊) ∧
      (∑ i, (s t).h i = N →
        ⌈((N : ℝ) - ⌊e * N⌋₊) / ⌊c * N⌋₊⌉₊ ≤
          ((Finset.univ.filter (fun i => i ∉ (s t).ent ∧ 0 < (s t).h i)).image (s t).u).card ∧
        ∑ k ∈ Finset.univ.image (s t).u, (((unitHeld (s t) k : ℕ) : ℝ) / N) ^ 2 ≤ (⌊c * N⌋₊ : ℝ) / N) ∧
      ∀ A : Finset ι, ((A.filter (fun i => i ∉ (s t).ent)).image (s t).u).card ≤ m →
        ((∑ i ∈ A, (s t).h i : ℕ) : ℝ) < θ * N := by
  intro t
  have hot := held_over_time s ⌊c * N⌋₊ ⌊e * N⌋₊ hev t
  exact state_rule (s t) N m c e θ (fun k => le_trans (hot.1 k) (max_le (h0 k) le_rfl))
    (le_trans hot.2 (max_le hE0 le_rfl)) hrule

/-- **Theorem 2(b), the bound with a starting excess** (G_ROUND3.md §2.3: "otherwise a coalition holds at most
m(A)·C + R + X(A), where X(A) = Σ (H_0(k) − C)⁺ over the units it touches"; proof: "each unit touched holds at most
C + (H_0(k) − C)⁺"). At step t, a coalition A whose established names fall in at most m units T holds at most
m·C + max(R_0, R) + Σ_{k ∈ T} (H_0(k) − C)⁺, R_0 being what the entrants held at the start; in ℕ, H_0(k) − C is
truncated at 0, which is (·)⁺. The text's "+ R" is the case R_0 ≤ R: if the entrants start above the room, the
room term is R_0, as the main clause's "max(R_0, R)" says. -/
theorem rule_with_excess {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (s : ℕ → GState ι κ) (capN roomN : ℕ)
    (hev : ∀ t, Event capN roomN (s t) (s (t + 1)))
    (t : ℕ) (A : Finset ι) (m : ℕ)
    (hm : ((A.filter (fun i => i ∉ (s t).ent)).image (s t).u).card ≤ m) :
    ∑ i ∈ A, (s t).h i ≤ m * capN + max (entHeld (s 0)) roomN +
      ∑ k ∈ (A.filter (fun i => i ∉ (s t).ent)).image (s t).u, (unitHeld (s 0) k - capN) := by
  have hot := held_over_time s capN roomN hev t
  have hsplit : ∑ i ∈ A, (s t).h i = ∑ i ∈ A.filter (fun i => i ∈ (s t).ent), (s t).h i +
      ∑ i ∈ A.filter (fun i => i ∉ (s t).ent), (s t).h i :=
    (Finset.sum_filter_add_sum_filter_not A (fun i => i ∈ (s t).ent) (s t).h).symm
  have hentA : ∑ i ∈ A.filter (fun i => i ∈ (s t).ent), (s t).h i ≤ max (entHeld (s 0)) roomN := by
    refine le_trans ?_ hot.2
    unfold entHeld
    apply Finset.sum_le_sum_of_subset
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hest : ∑ i ∈ A.filter (fun i => i ∉ (s t).ent), (s t).h i ≤
      ∑ k ∈ (A.filter (fun i => i ∉ (s t).ent)).image (s t).u, unitHeld (s t) k := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := A.filter (fun i => i ∉ (s t).ent))
      (t := (A.filter (fun i => i ∉ (s t).ent)).image (s t).u) (g := (s t).u)
      (fun i hi => Finset.mem_image_of_mem _ hi) (s t).h]
    apply Finset.sum_le_sum
    intro k _
    unfold unitHeld
    apply Finset.sum_le_sum_of_subset
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  have hunits : ∑ k ∈ (A.filter (fun i => i ∉ (s t).ent)).image (s t).u, unitHeld (s t) k ≤
      ∑ k ∈ (A.filter (fun i => i ∉ (s t).ent)).image (s t).u, (capN + (unitHeld (s 0) k - capN)) := by
    apply Finset.sum_le_sum
    intro k _
    have h1 := hot.1 k
    rcases le_total (unitHeld (s 0) k) capN with h2 | h2
    · rw [max_eq_right h2] at h1
      omega
    · rw [max_eq_left h2] at h1
      omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hunits
  have hTm : ((A.filter (fun i => i ∉ (s t).ent)).image (s t).u).card * capN ≤ m * capN :=
    Nat.mul_le_mul_right _ hm
  rw [hsplit]
  generalize ((A.filter (fun i => i ∉ (s t).ent)).image (s t).u).card * capN = P1 at hunits hTm
  generalize m * capN = P2 at hTm ⊢
  omega

/-- **Theorem 2(b), from T_0 on** (G_ROUND3.md §2.3: "and from the first round T_0 at which no unit is above C, case
(a) holds for good"; Paper II, Proposition 12: "and from the first round at which this is so"). If at step T_0 every
unit holds at most ⌊cN⌋ and the entrants at most ⌊eN⌋ (case (a)'s premises at T_0; G_ROUND3's sentence leaves out the
entrants, without which it is false), then at every later step the conclusions of `rule_every_round` hold. Theorem
2(a)'s "or if the rule starts with a one-time shedding of every unit's excess" is the case T_0 = 1, with a `Removal`
as the first event. -/
theorem rule_from_T0 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (s : ℕ → GState ι κ) (N m : ℕ) (c e θ : ℝ)
    (hev : ∀ t, Event ⌊c * N⌋₊ ⌊e * N⌋₊ (s t) (s (t + 1)))
    (T0 : ℕ) (hT0 : ∀ k, unitHeld (s T0) k ≤ ⌊c * N⌋₊) (hET0 : entHeld (s T0) ≤ ⌊e * N⌋₊)
    (hrule : (m * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ) < θ * N) :
    ∀ t, T0 ≤ t →
      (∀ k, ∑ i ∈ Finset.univ.filter (fun i => i ∉ (s t).ent ∧ (s t).u i = k), (s t).h i ≤ ⌊c * N⌋₊) ∧
      entHeld (s t) ≤ ⌊e * N⌋₊ ∧
      (∀ k, unitHeld (s t) k ≤ ⌊c * N⌋₊) ∧
      (∑ i, (s t).h i = N →
        ⌈((N : ℝ) - ⌊e * N⌋₊) / ⌊c * N⌋₊⌉₊ ≤
          ((Finset.univ.filter (fun i => i ∉ (s t).ent ∧ 0 < (s t).h i)).image (s t).u).card ∧
        ∑ k ∈ Finset.univ.image (s t).u, (((unitHeld (s t) k : ℕ) : ℝ) / N) ^ 2 ≤ (⌊c * N⌋₊ : ℝ) / N) ∧
      ∀ A : Finset ι, ((A.filter (fun i => i ∉ (s t).ent)).image (s t).u).card ≤ m →
        ((∑ i ∈ A, (s t).h i : ℕ) : ℝ) < θ * N := by
  intro t ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hot := held_over_time (fun n => s (T0 + n)) ⌊c * N⌋₊ ⌊e * N⌋₊ (fun n => hev (T0 + n)) d
  exact state_rule (s (T0 + d)) N m c e θ (fun k => le_trans (hot.1 k) (max_le (hT0 k) le_rfl))
    (le_trans hot.2 (max_le hET0 le_rfl)) hrule

/-! ## 6. θ from the quorum: both directions (BLIND_READ_G.md: `quorum_safety` is one direction of an "exactly when")

Roles ρ, N = |ρ|, each casting one vote; a decision passes when at least Qn roles approve it; X is the coalition's
roles. Two conflicting decisions pass with approving sets A and B of at least Qn roles each. A role outside X (an
honest role) approves at most one of them, so A ∩ B ⊆ X; the coalition's roles may approve both. Blocking is
G_Rule.lean's `quorum_block`: X meets every set of at least Qn roles. -/

/-- **Equivocation, both directions** (G_ROUND3.md §3.1, Proposition 4: "can make two conflicting decisions both pass,
with the honest roles split between them, if and only if x ≥ 2Q − N", and the "Proof of the converse of safety";
Paper II, Proposition 13: "a coalition can make two conflicting decisions both pass, with the honest roles split,
exactly when it holds 2⌈ωN⌉ − N roles or more"). Such A and B exist exactly when 2·Qn ≤ |X| + N. -/
theorem quorum_equivocation {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (X : Finset ρ) (Qn : ℕ) :
    (∃ A B : Finset ρ, Qn ≤ A.card ∧ Qn ≤ B.card ∧ A ∩ B ⊆ X) ↔ 2 * Qn ≤ X.card + Fintype.card ρ := by
  constructor
  · rintro ⟨A, B, hA, hB, hsub⟩
    have h1 : (A ∩ B).card ≤ X.card := Finset.card_le_card hsub
    have h2 := Finset.card_union_add_card_inter A B
    have h3 : (A ∪ B).card ≤ Fintype.card ρ := Finset.card_le_univ _
    omega
  · intro h2
    by_cases hQX : Qn ≤ X.card
    · exact ⟨X, X, hQX, hQX, by rw [Finset.inter_self]⟩
    · push Not at hQX
      have hHX : (Finset.univ.filter (fun r => r ∉ X)).card + X.card = Fintype.card ρ := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ρ)) (p := fun r => r ∈ X)
        have hX : (Finset.univ : Finset ρ).filter (fun r => r ∈ X) = X := by
          ext r
          simp
        rw [hX, Finset.card_univ] at hpart
        omega
      obtain ⟨H1, hH1, hc1⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter (fun r => r ∉ X))
        (n := Qn - X.card) (by omega)
      have hH1c : ((Finset.univ.filter (fun r => r ∉ X)).filter (fun r => r ∉ H1)).card + H1.card =
          (Finset.univ.filter (fun r => r ∉ X)).card := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter (fun r => r ∉ X)) (p := fun r => r ∈ H1)
        have hH : (Finset.univ.filter (fun r => r ∉ X)).filter (fun r => r ∈ H1) = H1 := by
          ext r
          rw [Finset.mem_filter]
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨hH1 h, h⟩
        rw [hH] at hpart
        omega
      obtain ⟨H2, hH2, hc2⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ.filter (fun r => r ∉ X)).filter (fun r => r ∉ H1)) (n := Qn - X.card) (by omega)
      have hdisj : ∀ (Y : Finset ρ), (∀ r ∈ Y, r ∉ X) → (X ∪ Y).card = X.card + Y.card := by
        intro Y hY
        have h1 := Finset.card_union_add_card_inter X Y
        have h0 : (X ∩ Y).card ≤ (∅ : Finset ρ).card := Finset.card_le_card (fun r hr =>
          absurd (Finset.mem_inter.mp hr).1 (hY r (Finset.mem_inter.mp hr).2))
        rw [Finset.card_empty] at h0
        omega
      have hY1 : ∀ r ∈ H1, r ∉ X := fun r hr => (Finset.mem_filter.mp (hH1 hr)).2
      have hY2 : ∀ r ∈ H2, r ∉ X := fun r hr => (Finset.mem_filter.mp (Finset.mem_filter.mp (hH2 hr)).1).2
      refine ⟨X ∪ H1, X ∪ H2, ?_, ?_, ?_⟩
      · rw [hdisj H1 hY1]
        omega
      · rw [hdisj H2 hY2]
        omega
      · intro r hr
        rw [Finset.mem_inter, Finset.mem_union, Finset.mem_union] at hr
        by_contra hrX
        rcases hr with ⟨h1 | h1, h2 | h2⟩
        · exact hrX h1
        · exact hrX h1
        · exact hrX h2
        · exact (Finset.mem_filter.mp (hH2 h2)).2 h1

/-- **Passing alone** (G_ROUND3.md §3.1, Proposition 4: "can pass a decision alone if and only if x ≥ Q"): a set of
at least Qn approving roles lies inside X exactly when |X| ≥ Qn. -/
theorem quorum_pass_alone {ρ : Type*} (X : Finset ρ) (Qn : ℕ) :
    (∃ A : Finset ρ, Qn ≤ A.card ∧ A ⊆ X) ↔ Qn ≤ X.card := by
  constructor
  · rintro ⟨A, hA, hAX⟩
    exact le_trans hA (Finset.card_le_card hAX)
  · intro h
    exact ⟨X, h, Finset.Subset.refl X⟩

/-- **The harmful level h*** (G_ROUND3.md §3.1: "So it can neither equivocate nor block exactly when x ≤ h* − 1 with
h* = min(2Q − N, N − Q + 1)"; Paper II, Proposition 13: "σN = min(2⌈ωN⌉ − N, N − ⌈ωN⌉ + 1)"). X can neither
equivocate nor block exactly when |X| ≤ h* − 1, written |X| + 1 ≤ h* in ℤ. For Qn > N no decision can pass; then X
blocks vacuously and both sides are false. -/
theorem quorum_harmless {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (X : Finset ρ) (Qn : ℕ) :
    (¬ (∃ A B : Finset ρ, Qn ≤ A.card ∧ Qn ≤ B.card ∧ A ∩ B ⊆ X) ∧
        ¬ (∀ A : Finset ρ, Qn ≤ A.card → (A ∩ X).Nonempty)) ↔
      (X.card : ℤ) + 1 ≤ min (2 * (Qn : ℤ) - Fintype.card ρ) ((Fintype.card ρ : ℤ) - Qn + 1) := by
  rw [quorum_equivocation, quorum_block, le_min_iff]
  constructor
  · intro h
    omega
  · intro h
    omega

/-! ## 7. The deposit with its budget premise (BLIND_READ_G.md: `deposit_bound` is the floor arithmetic only)

An actor controls a finite set K of counted units at one time. Each of them locks a deposit, at least D, and the
deposits it locks come from the actor's budget β. ("Each counted unit locks D and the deposits come from the
budget.") That the deposit stays locked while the unit holds roles and for a vesting window after, that its return
is at most r·D, and that names are linked, are what make this premise true over time (G_ROUND3.md §§3.2, 3.4); they
are not modeled. Paper II, Proposition 14, as it now stands: "Suppose that every unit but that of unlinked names is a
controlling party that has posted a deposit D, locked while it holds roles and for a window after it leaves and
earning at most its ordinary return, and that an actor with budget β must fund the deposits of the units it controls,
a bought party's included. Then it controls at most ⌊β/D⌋ of them. So a coalition of it and ξ independent parties
has count m ≤ ⌊β/D⌋ + ξ + 1, the 1 being the unit of unlinked names, and ⌊β/D⌋ ≤ m − ξ − 1 exactly when
D > β/(m − ξ)." The general forms below take U for the units outside the actor's; the paper's form is U = ξ + 1, with
the unit of unlinked names among them (`deposit_bound_pool`, `deposit_count_pool`). -/

/-! ### Helpers for section 7 (not statements of the milestone) -/

/-- Helper: ⌊β/D⌋ ≤ M exactly when β/(M + 1) < D, for every real β and D > 0. -/
theorem floor_le_iff_aux (β D : ℝ) (M : ℕ) (hD : 0 < D) : ⌊β / D⌋₊ ≤ M ↔ β / ((M : ℝ) + 1) < D := by
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rcases le_or_gt 0 β with hB | hB
  · have hBD : 0 ≤ β / D := div_nonneg hB hD.le
    rw [← Nat.lt_add_one_iff, Nat.floor_lt hBD, div_lt_iff₀ hD, div_lt_iff₀ hM]
    push_cast
    constructor <;> intro hh <;> linarith
  · have h0 : β / D < 0 := div_neg_of_neg_of_pos hB hD
    have h1 : ⌊β / D⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have h2 : β / ((M : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hB hM
    constructor
    · intro _
      linarith
    · intro _
      rw [h1]
      exact Nat.zero_le _

/-- **An actor controls at most ⌊β/D⌋ units** (G_ROUND3.md §3.2: "With a deposit D per controlling party, locked while
the party holds roles, an actor with budget B fields at most K = ⌊B/D⌋"; Paper II, Proposition 14: "an actor with
budget β must fund the deposits of the units it controls ... Then it controls at most ⌊β/D⌋ of them"; its proof:
"each unit the actor controls locks D of its budget"). The same count bounds the
fronts an actor can lose to forfeiture in all (§4.2, "an actor can lose at most ⌊B/D⌋ fronts in all"), when each loss
forfeits at least D of a budget β that does not grow. -/
theorem deposit_units {κ : Type*} (K : Finset κ) (dep : κ → ℝ) (β D : ℝ) (hD : 0 < D)
    (hlock : ∀ k ∈ K, D ≤ dep k) (hbudget : ∑ k ∈ K, dep k ≤ β) :
    K.card ≤ ⌊β / D⌋₊ := by
  have h1 : (K.card : ℝ) * D ≤ β := by
    calc (K.card : ℝ) * D = ∑ _k ∈ K, D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ K, dep k := Finset.sum_le_sum hlock
      _ ≤ β := hbudget
  apply Nat.le_floor
  rw [le_div_iff₀ hD]
  exact h1

/-- **m ≤ ⌊β/D⌋ + U** (G_ROUND3.md §3.2: "m = K + U", "K = ⌊B/D⌋"; Paper II, Proposition 14: "a coalition of it and
ξ independent parties has count m ≤ ⌊β/D⌋ + ξ + 1, the 1 being the unit of unlinked names", the case U = ξ + 1). The
coalition's units T lie among the actor's units K, funded as in `deposit_units`, and the other units V, at most U of
them. -/
theorem deposit_count {κ : Type*} [DecidableEq κ] (K V T : Finset κ) (dep : κ → ℝ) (β D : ℝ) (U : ℕ)
    (hD : 0 < D) (hlock : ∀ k ∈ K, D ≤ dep k) (hbudget : ∑ k ∈ K, dep k ≤ β) (hV : V.card ≤ U)
    (hT : T ⊆ K ∪ V) :
    T.card ≤ ⌊β / D⌋₊ + U := by
  have hK := deposit_units K dep β D hD hlock hbudget
  calc T.card ≤ (K ∪ V).card := Finset.card_le_card hT
    _ ≤ K.card + V.card := Finset.card_union_le _ _
    _ ≤ ⌊β / D⌋₊ + U := by omega

/-- **⌊β/D⌋ ≤ m − U exactly when D > β/(m − U + 1)** (G_ROUND3.md §3.4: "⌊B/D⌋ ≤ m − U exactly when
D > B/(m − U + 1)"; Paper II, Proposition 14: "⌊β/D⌋ ≤ m − ξ − 1 exactly when D > β/(m − ξ)", the case U = ξ + 1),
for U ≤ m, D > 0 and any real β (G_Rule.lean's `deposit_bound` assumed β ≥ 0, which is not needed). -/
theorem deposit_bound_mU (β D : ℝ) (m U : ℕ) (hD : 0 < D) (hU : U ≤ m) :
    ⌊β / D⌋₊ ≤ m - U ↔ β / ((m : ℝ) - U + 1) < D := by
  rw [floor_le_iff_aux β D (m - U) hD, Nat.cast_sub hU]

/-- **The count is at most m when D > β/(m − U + 1)** (G_ROUND3.md §4.2: "K = ⌊B/D⌋, and the rule holds at m when
D > B/(m − U + 1)"; Paper II, Proposition 14 as a whole). With the premises of `deposit_count`, U ≤ m, and
D > β/(m − U + 1), the coalition's units number at most m. -/
theorem deposit_rule {κ : Type*} [DecidableEq κ] (K V T : Finset κ) (dep : κ → ℝ) (β D : ℝ) (m U : ℕ)
    (hD : 0 < D) (hlock : ∀ k ∈ K, D ≤ dep k) (hbudget : ∑ k ∈ K, dep k ≤ β) (hV : V.card ≤ U)
    (hT : T ⊆ K ∪ V) (hU : U ≤ m) (hDm : β / ((m : ℝ) - U + 1) < D) :
    T.card ≤ m := by
  have h1 := deposit_count K V T dep β D U hD hlock hbudget hV hT
  have h2 := (deposit_bound_mU β D m U hD hU).mpr hDm
  omega

/-- **The deposit and the coalition bound together** (G_ROUND3.md §4.2: "the rule holds at m when D > B/(m − U + 1)";
§3.2: "m = K + U"; with Theorem 1 and Corollary 1). Holdings as in G_Rule.lean's `coalition_safe` ((P1) with cap
⌊cN⌋ on each unit's established names, (P2) with room ⌊eN⌋). A coalition whose established names are charged only to
the actor's units K, funded from its budget β, and to the units V of at most U parties acting with it, holds fewer
than θN roles when D > β/(m − U + 1) and m⌊cN⌋ + ⌊eN⌋ < θN. -/
theorem deposit_safe {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (N : ℕ) (c e θ : ℝ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ ⌊c * N⌋₊)
    (hroom : ∑ i ∈ ent, h i ≤ ⌊e * N⌋₊)
    (A : Finset ι) (K V : Finset κ) (dep : κ → ℝ) (β D : ℝ) (m U : ℕ)
    (hD : 0 < D) (hlock : ∀ k ∈ K, D ≤ dep k) (hbudget : ∑ k ∈ K, dep k ≤ β) (hV : V.card ≤ U)
    (hA : ∀ i ∈ A, i ∉ ent → u i ∈ K ∪ V) (hU : U ≤ m) (hDm : β / ((m : ℝ) - U + 1) < D)
    (hrule : (m * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ) < θ * N) :
    ((∑ i ∈ A, h i : ℕ) : ℝ) < θ * N := by
  have hT : (A.filter (fun i => i ∉ ent)).image u ⊆ K ∪ V := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_filter] at hi
    exact hA i hi.1 hi.2
  have hm := deposit_rule K V _ dep β D m U hD hlock hbudget hV hT hU hDm
  exact coalition_safe u h ent N c e θ hcap hroom A m hm hrule

/-- **Proposition 14's last clause, in the paper's own form** (Paper II, Proposition 14: "⌊β/D⌋ ≤ m − ξ − 1 exactly
when D > β/(m − ξ)"; change C6). For ξ + 1 ≤ m, D > 0 and any real β. -/
theorem deposit_bound_pool (β D : ℝ) (m ξ : ℕ) (hD : 0 < D) (hξ : ξ + 1 ≤ m) :
    ⌊β / D⌋₊ ≤ m - ξ - 1 ↔ β / ((m : ℝ) - ξ) < D := by
  have e : (((m - ξ - 1 : ℕ) : ℝ) + 1) = (m : ℝ) - ξ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [floor_le_iff_aux β D (m - ξ - 1) hD, e]

/-- **Proposition 14's count, in the paper's own form** (Paper II, Proposition 14: "So a coalition of it and ξ
independent parties has count m ≤ ⌊β/D⌋ + ξ + 1, the 1 being the unit of unlinked names"; change C6). Each established
name of the coalition is charged to one of the actor's units K, funded from its budget as in `deposit_units`, to one
of the units P of at most ξ independent parties, or to the unit of unlinked names. -/
theorem deposit_count_pool {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (u : ι → κ) (ent A : Finset ι)
    (K P : Finset κ) (pool : κ) (dep : κ → ℝ) (β D : ℝ) (ξ : ℕ)
    (hD : 0 < D) (hlock : ∀ k ∈ K, D ≤ dep k) (hbudget : ∑ k ∈ K, dep k ≤ β) (hP : P.card ≤ ξ)
    (hA : ∀ i ∈ A, i ∉ ent → u i ∈ K ∪ P ∨ u i = pool) :
    ((A.filter (fun i => i ∉ ent)).image u).card ≤ ⌊β / D⌋₊ + ξ + 1 := by
  have hsub : (A.filter (fun i => i ∉ ent)).image u ⊆ (K ∪ P) ∪ {pool} := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_filter] at hi
    rcases hA i hi.1 hi.2 with h1 | h1
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h1)
  have hK := deposit_units K dep β D hD hlock hbudget
  calc ((A.filter (fun i => i ∉ ent)).image u).card ≤ ((K ∪ P) ∪ {pool}).card := Finset.card_le_card hsub
    _ ≤ (K ∪ P).card + ({pool} : Finset κ).card := Finset.card_union_le _ _
    _ ≤ K.card + P.card + 1 := by
        rw [Finset.card_singleton]
        exact Nat.add_le_add_right (Finset.card_union_le _ _) 1
    _ ≤ ⌊β / D⌋₊ + ξ + 1 := by omega

/-! ## 8. The other claims tagged [proved] that can be counted or computed, and the paper's worked example -/

/-- **The count with fronts and the pool** (G_ROUND3.md §2.1: "With names linked, an actor with K fronts acting with U
independent parties has m(A) ≤ K + U; under the pool add one if any of its names is in the pool"; §4.1: "unlinked
names now count as one unit, so the coalition's count is at most K + U + 1 [proved, §2.2]"; Paper I, §2.3: "hold at
most m caps and the room, and one cap more if any of their names is unlinked"). Each established name of the
coalition is charged to one of the actor's front units, one of the parties' units, or the pool. -/
theorem count_with_pool {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (u : ι → κ) (ent A : Finset ι)
    (fronts parties : Finset κ) (pool : κ) (K U : ℕ) (hK : fronts.card ≤ K) (hU : parties.card ≤ U)
    (hA : ∀ i ∈ A, i ∉ ent → u i ∈ fronts ∪ parties ∨ u i = pool) :
    ((A.filter (fun i => i ∉ ent)).image u).card ≤ K + U + 1 ∧
      ((∀ i ∈ A, i ∉ ent → u i ≠ pool) → ((A.filter (fun i => i ∉ ent)).image u).card ≤ K + U) := by
  have hsub : (A.filter (fun i => i ∉ ent)).image u ⊆ (fronts ∪ parties) ∪ {pool} := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_filter] at hi
    rcases hA i hi.1 hi.2 with h1 | h1
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h1)
  refine ⟨?_, fun hnp => ?_⟩
  · calc ((A.filter (fun i => i ∉ ent)).image u).card ≤ ((fronts ∪ parties) ∪ {pool}).card :=
          Finset.card_le_card hsub
      _ ≤ (fronts ∪ parties).card + ({pool} : Finset κ).card := Finset.card_union_le _ _
      _ ≤ fronts.card + parties.card + 1 := by
          rw [Finset.card_singleton]
          exact Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ K + U + 1 := by omega
  · have hsub2 : (A.filter (fun i => i ∉ ent)).image u ⊆ fronts ∪ parties := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_filter] at hi
      rcases hA i hi.1 hi.2 with h1 | h1
      · exact h1
      · exact absurd h1 (hnp i hi.1 hi.2)
    calc ((A.filter (fun i => i ∉ ent)).image u).card ≤ (fronts ∪ parties).card := Finset.card_le_card hsub2
      _ ≤ fronts.card + parties.card := Finset.card_union_le _ _
      _ ≤ K + U := by omega

/-- **k-of-k: one silent judge decides** (G_ROUND3.md §4.6: "k-of-k to reject: the captured judge's silence decides,
so a friend's defect is never rejected [proved: the rule]"; "but a captured protector blocks every finding against its
friends [proved]"). Under a rule that acts only when every judge on the panel votes for it, a judge on the panel who
does not vote for it stops it. -/
theorem unanimous_silence {Jd : Type*} (panel : Finset Jd) (votes : Jd → Prop) (j : Jd) (hj : j ∈ panel)
    (hsilent : ¬ votes j) : ¬ (∀ i ∈ panel, votes i) := by
  exact fun hall => hsilent (hall j hj)

/-- **k-of-k to confirm: a captured accuser needs every honest judge** (G_ROUND3.md §4.6: "k-of-k to confirm a
finding: a captured accuser needs every honest judge, so S2's false findings stand only with honest error [proved]").
If every captured judge on the panel confirms, a finding stands under the unanimous rule exactly when every honest
judge on the panel confirms. -/
theorem unanimous_accuser {Jd : Type*} [DecidableEq Jd] (panel captured : Finset Jd) (votes : Jd → Prop)
    (hcap : ∀ j ∈ panel ∩ captured, votes j) :
    (∀ i ∈ panel, votes i) ↔ (∀ i ∈ panel \ captured, votes i) := by
  constructor
  · intro h i hi
    exact h i (Finset.mem_sdiff.mp hi).1
  · intro h i hi
    by_cases hc : i ∈ captured
    · exact hcap i (Finset.mem_inter.mpr ⟨hi, hc⟩)
    · exact h i (Finset.mem_sdiff.mpr ⟨hi, hc⟩)

/- The statement of `judge_pool_share` names the pool's size `hJ : Fintype.card Jd = J` without needing it; the
unused-variable linter is off from here on so that its output stays free of warnings. -/
set_option linter.unusedVariables false

/-- **The captured share bounded by the judge pool's own cap** (G_ROUND3.md §3.5: "With a cap c_J per controlling
party and an entrant room e_J, Theorem 1 gives f ≤ (m_J⌊c_J J⌋ + ⌊e_J J⌋)/J for m_J controlling parties acting
together" [arithmetic]; §0 item 4: "that share bounded by the judge pool's own cap"; Paper II, after Proposition 15:
"The share of the pool that m_J colluding parties hold is itself bounded by Proposition 11: at most m_J c_J + τ_J for
judges with a cap c_J and a room τ_J. Judges captured one by one are not bounded by it"). J judges, each holding one seat; the established judges of each controlling party
number at most ⌊c_J J⌋, the entrant judges at most ⌊e_J J⌋. A set of judges whose established members belong to at
most m_J parties is at most that share of the pool, and that share is at most m_J c_J + e_J. This bounds the share
that m_J colluding parties hold; judges captured one by one, each with its own chance, are outside it. -/
theorem judge_pool_share {Jd Pt : Type*} [Fintype Jd] [DecidableEq Jd] [DecidableEq Pt]
    (party : Jd → Pt) (ent : Finset Jd) (J mJ : ℕ) (cJ eJ : ℝ) (hJ : Fintype.card Jd = J)
    (hc : 0 ≤ cJ) (he : 0 ≤ eJ)
    (hcap : ∀ p : Pt, (Finset.univ.filter (fun j => j ∉ ent ∧ party j = p)).card ≤ ⌊cJ * J⌋₊)
    (hroom : ent.card ≤ ⌊eJ * J⌋₊)
    (captured : Finset Jd) (hm : ((captured.filter (fun j => j ∉ ent)).image party).card ≤ mJ) :
    (captured.card : ℝ) / J ≤ (mJ * ⌊cJ * J⌋₊ + ⌊eJ * J⌋₊ : ℝ) / J ∧
      (mJ * ⌊cJ * J⌋₊ + ⌊eJ * J⌋₊ : ℝ) / J ≤ mJ * cJ + eJ := by
  have hb := coalition_bound party (fun _ => (1 : ℕ)) ent ⌊cJ * J⌋₊ ⌊eJ * J⌋₊
    (fun p => by simp only [Finset.sum_const, smul_eq_mul, mul_one]; exact hcap p)
    (by simp only [Finset.sum_const, smul_eq_mul, mul_one]; exact hroom) captured mJ hm
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hb
  have hbR : (captured.card : ℝ) ≤ (mJ * ⌊cJ * J⌋₊ + ⌊eJ * J⌋₊ : ℝ) := by exact_mod_cast hb
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  refine ⟨by gcongr, ?_⟩
  rcases Nat.eq_zero_or_pos J with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) mJ) hc
    linarith
  · have hJr : (0 : ℝ) < J := Nat.cast_pos.mpr h0
    rw [div_le_iff₀ hJr]
    have h1 : (⌊cJ * J⌋₊ : ℝ) ≤ cJ * J := Nat.floor_le (mul_nonneg hc hJ0)
    have h2 : (⌊eJ * J⌋₊ : ℝ) ≤ eJ * J := Nat.floor_le (mul_nonneg he hJ0)
    have h3 : (mJ : ℝ) * ⌊cJ * J⌋₊ ≤ mJ * (cJ * J) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    nlinarith

/-- **The worked example** (Paper I, §2.3: "with a two-thirds quorum among 100 roles, five parties acting together
and a room of 2, the cap is 5 roles, since the five parties' caps, one more for the unlinked names and the room make
6 × 5 + 2 = 32, below 34. Then at least 20 counted units (parties, with the unlinked names as one) hold roles when none
is left to the fallback, and, if all five are one actor's fronts, the deposit must exceed a sixth of the largest
budget assumed"; Paper II, after Proposition 15: "At N = 100 with a two-thirds quorum (σN = 34), a room of 2 and
m = 6, the cap is 5 and at least 20 units hold roles; with ξ = 0, one of the six units being that of unlinked names,
the deposit must exceed β/6"; G_ROUND3.md §3.6, whose "B/7 (U = 0)" left out the unlinked names' unit and is
superseded). At N = 100: the two-thirds quorum is ⌈2N/3⌉ = 67 and its h* is 34, which is ⌈N/3⌉; 5 is the largest cap
C with 6·C + 2 < N/3; with every unit holding at most 5 roles (entrants included), entrants at most 2 and all 100
roles held, at least 20 units hold roles through names past their first rounds (change C2); and with m = 6 and
ξ = 0, ⌊β/D⌋ ≤ 5 exactly when D > β/6 (change C2). -/
theorem worked_example :
    ⌈(2 * 100 : ℝ) / 3⌉₊ = 67 ∧
    min (2 * (67 : ℤ) - 100) (100 - 67 + 1) = 34 ∧
    ⌈(100 : ℝ) / 3⌉ = 34 ∧
    IsGreatest {C : ℕ | ((6 * C + 2 : ℕ) : ℝ) < (1 / 3 : ℝ) * 100} 5 ∧
    (∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ] (u : ι → κ) (h : ι → ℕ) (ent : Finset ι),
      (∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => u i = k), h i ≤ 5) →
      ∑ i ∈ ent, h i ≤ 2 → ∑ i, h i = 100 →
      20 ≤ ((Finset.univ.filter (fun i => i ∉ ent ∧ 0 < h i)).image u).card) ∧
    (∀ β D : ℝ, 0 < D → (⌊β / D⌋₊ ≤ 5 ↔ β / 6 < D)) := by
  refine ⟨ceil_eq_of _ 67 (by norm_num) (by norm_num), by norm_num, ?_,
    greatest_of 6 2 5 _ (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [Int.ceil_eq_iff]
    norm_num
  · intro ι κ _ _ _ u h ent hcap hroom hall
    have hb := balance u h ent 5 2 100 0 (est_cap_of_whole u h ent 5 hcap) hroom (by omega)
    omega
  · intro β D hD
    rw [floor_le_iff_aux β D 5 hD]
    norm_num

end M8

#print axioms M8.hhi_bound
#print axioms M8.prop11_filled
#print axioms M8.cap_fails_large_N
#print axioms M8.cap_boundary_rational
#print axioms M8.cap_supremum
#print axioms M8.rule_necessary
#print axioms M8.rule_necessary_whole
#print axioms M8.quorum_third
#print axioms M8.quorum_third_attained
#print axioms M8.quorum_share_close
#print axioms M8.quorum_share_max
#print axioms M8.harmful_level
#print axioms M8.largest_cap_theta
#print axioms M8.grant_is_allocation
#print axioms M8.event_step
#print axioms M8.held_over_time
#print axioms M8.rule_every_round
#print axioms M8.rule_with_excess
#print axioms M8.rule_from_T0
#print axioms M8.quorum_equivocation
#print axioms M8.quorum_pass_alone
#print axioms M8.quorum_harmless
#print axioms M8.deposit_units
#print axioms M8.deposit_count
#print axioms M8.deposit_bound_mU
#print axioms M8.deposit_rule
#print axioms M8.deposit_safe
#print axioms M8.deposit_bound_pool
#print axioms M8.deposit_count_pool
#print axioms M8.count_with_pool
#print axioms M8.unanimous_silence
#print axioms M8.unanimous_accuser
#print axioms M8.judge_pool_share
#print axioms M8.worked_example
