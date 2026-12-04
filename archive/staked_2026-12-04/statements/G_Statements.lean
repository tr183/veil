/-
Upside study, round 3: the statements of the counting core, written before any proof (3 December 2026).
This file holds statements only, as text for the reread; it is not compiled. G_Rule.lean repeats each statement
verbatim, with its proof, and G_check_statements.py checks that the two agree character for character.

Reading guide (the theorem of G_ROUND3.md §1, in Lean's terms):
  ι      the names that hold roles, as the desk sees them (finitely many);
  κ      the counted units (controlling parties once names are linked; the unlinked pool is one unit; a merged
         party is one unit);
  u      the desk's count: the unit each name is charged to;
  h i    roles held by name i (a natural number);
  ent    the names in their entrant phase;
  capN   ⌊cN⌋, the cap per counted unit; roomN ⌊eN⌋, the entrant room;
  C      any coalition of names; the established counted units it touches are (C without entrants) mapped by u.
-/

-- (1) The coalition bound, counted by unit.
theorem coalition_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (capN roomN : ℕ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ capN)
    (hroom : ∑ i ∈ ent, h i ≤ roomN)
    (C : Finset ι) (m : ℕ) (hm : ((C.filter (fun i => i ∉ ent)).image u).card ≤ m) :
    ∑ i ∈ C, h i ≤ m * capN + roomN

-- (2) The rule: with the cap and the room set from c, e and N, a coalition touching at most m established units
--     holds fewer than θN roles whenever m⌊cN⌋ + ⌊eN⌋ < θN.
theorem coalition_safe {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (N : ℕ) (c e θ : ℝ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ ⌊c * N⌋₊)
    (hroom : ∑ i ∈ ent, h i ≤ ⌊e * N⌋₊)
    (C : Finset ι) (m : ℕ) (hm : ((C.filter (fun i => i ∉ ent)).image u).card ≤ m)
    (hrule : (m * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ) < θ * N) :
    ((∑ i ∈ C, h i : ℕ) : ℝ) < θ * N

-- (3) The rule in fractions: m·c + e < θ is enough at every N.
theorem rule_of_fractions (N m : ℕ) (c e θ : ℝ) (hc : 0 ≤ c) (he : 0 ≤ e) (hN : 0 < N)
    (h : m * c + e < θ) :
    (m * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ) < θ * N

-- (4) The largest cap: with hstar the fewest roles that corrupt and roomN ≤ hstar - 1, the cap
--     capN = (hstar - 1 - roomN) / m satisfies the rule, and capN + 1 does not.
theorem largest_cap (hstar roomN m : ℕ) (hm : 0 < m) (hr : roomN + 1 ≤ hstar) :
    m * ((hstar - 1 - roomN) / m) + roomN < hstar ∧
    hstar ≤ m * ((hstar - 1 - roomN) / m + 1) + roomN

-- (5) Balance: if every unit holds at most capN, entrants hold at most roomN and the names and the fallback (F
--     roles) hold all N roles, then N ≤ F + roomN + capN · (established units holding a role); so, for capN > 0,
--     at least ⌈(N - F - roomN) / capN⌉ established units hold roles.
theorem balance {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (capN roomN N F : ℕ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ capN)
    (hroom : ∑ i ∈ ent, h i ≤ roomN)
    (hall : ∑ i, h i + F = N) :
    N ≤ F + roomN + capN * ((Finset.univ.filter (fun i => i ∉ ent ∧ 0 < h i)).image u).card

theorem balance_ceil {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (capN roomN N F : ℕ) (hc : 0 < capN)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ capN)
    (hroom : ∑ i ∈ ent, h i ≤ roomN)
    (hall : ∑ i, h i + F = N) :
    (N - (F + roomN) + capN - 1) / capN ≤
      ((Finset.univ.filter (fun i => i ∉ ent ∧ 0 < h i)).image u).card

-- (6) Over time: if in every step a unit's holdings either do not rise or end at most capN (allocation never takes
--     a unit above its cap; every other step only removes roles), then at every time each unit holds at most the
--     larger of its starting holdings and capN; so a start at or below the cap keeps it there for good.
theorem cap_excess {κ : Type*} (H : ℕ → κ → ℕ) (capN : ℕ)
    (step : ∀ t k, H (t + 1) k ≤ H t k ∨ H (t + 1) k ≤ capN) :
    ∀ t k, H t k ≤ max (H 0 k) capN

theorem cap_invariant {κ : Type*} (H : ℕ → κ → ℕ) (capN : ℕ)
    (h0 : ∀ k, H 0 k ≤ capN)
    (step : ∀ t k, H (t + 1) k ≤ H t k ∨ H (t + 1) k ≤ capN) :
    ∀ t k, H t k ≤ capN

-- (7) The bound is attained: m established units at the cap and entrants filling the room meet every premise.
theorem coalition_bound_tight (m capN roomN : ℕ) :
    ∃ (h : Fin (m + 1) → ℕ) (ent : Finset (Fin (m + 1))),
      (∀ k : Fin (m + 1), ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ i = k), h i ≤ capN) ∧
      (∑ i ∈ ent, h i ≤ roomN) ∧
      ((Finset.univ.filter (fun i => i ∉ ent)).image id).card ≤ m ∧
      ∑ i, h i = m * capN + roomN

-- (8) θ from the decision rule. Roles ρ (N of them) vote; a decision passes with at least Qn approving roles; X is
--     the coalition's roles. Safety: if |X| + N < 2·Qn, any two quorums share a role outside X, so two conflicting
--     decisions cannot both pass while honest roles approve at most one. Blocking: X meets every quorum iff
--     N < |X| + Qn. Together: X is harmless iff |X| < 2Qn - N and |X| ≤ N - Qn.
theorem quorum_safety {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (X A B : Finset ρ) (Qn : ℕ)
    (hA : Qn ≤ A.card) (hB : Qn ≤ B.card) (hX : X.card + Fintype.card ρ < 2 * Qn) :
    ∃ r ∈ A ∩ B, r ∉ X

theorem quorum_block {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (X : Finset ρ) (Qn : ℕ) :
    (∀ A : Finset ρ, Qn ≤ A.card → (A ∩ X).Nonempty) ↔ Fintype.card ρ < X.card + Qn

-- (9) The deposit: an actor with budget B fields at most ⌊B/D⌋ fronts; ⌊B/D⌋ ≤ M exactly when D > B/(M + 1).
theorem deposit_bound (B D : ℝ) (M : ℕ) (hB : 0 ≤ B) (hD : 0 < D) :
    ⌊B / D⌋₊ ≤ M ↔ B / (M + 1) < D

-- (10) Panels: if a panel holds at most one judge per controlling party, the captured judges on it number at most
--      the controlling parties that captured judges belong to; so 2·|A| < k rules out a captured majority.
theorem panel_captured_le {Jd Pt : Type*} [DecidableEq Jd] [DecidableEq Pt] (party : Jd → Pt)
    (panel captured : Finset Jd) (A : Finset Pt)
    (hinj : Set.InjOn party (panel : Set Jd)) (hA : ∀ j ∈ captured, party j ∈ A) :
    (panel ∩ captured).card ≤ A.card

theorem panel_no_captured_majority {Jd Pt : Type*} [DecidableEq Jd] [DecidableEq Pt] (party : Jd → Pt)
    (panel captured : Finset Jd) (A : Finset Pt)
    (hinj : Set.InjOn party (panel : Set Jd)) (hA : ∀ j ∈ captured, party j ∈ A)
    (hk : 2 * A.card < panel.card) :
    2 * (panel ∩ captured).card < panel.card
