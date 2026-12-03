/-
Upside study, milestone M8: the statements, before any proof (3 December 2026). Every theorem ends in `:= by sorry`.
M8_Proofs.lean repeats every definition and statement of this file word for word, with proofs.

Version 2 (M8_Statements_v2.lean). Version 1 is M8_Statements.lean (sha256 3847feb50c97a568…). A fresh reader read
version 1 blind (lean/BLIND_READ_M8.md, Part 1) and found all 31 statements true and none vacuous. Version 2 applies
its changes C1 to C7, which it wrote out against its proposed file (scratchpad/blind_m8/M8_Statements_proposed.lean,
sha256 dd900b4f49d57d05…). The code of this file is that file's code, word for word; only docstrings differ:
* C1, `prop11_filled`: units are counted through names past their first rounds (`i ∉ ent ∧ 0 < h i`);
* C2, `worked_example`: the same count, and the papers' deposit, ⌊β/D⌋ ≤ 5 exactly when D > β/6;
* C3, `Merger`: any set of names may be charged to the merged unit, so that a name newly linked to a party that
  already holds roles is a merger, as Paper II's Proposition 12 says;
* C4, `rule_every_round` and `rule_from_T0`: the cap on the whole unit, and Proposition 11's count and HHI, at every
  step;
* C5, `rule_necessary_whole`: the bound is attained under the cap on the whole unit, when ⌊cN⌋ ≥ 1 or there is no
  room;
* C6, `deposit_bound_pool` and `deposit_count_pool`: Proposition 14 in the paper's own ξ + 1 form;
* C7: the docstrings quote the papers as they now stand, not G_TEXT_PAIRS.md.

The brief. The author asked on 3 December: "add all claims to lean if possible". M8 states in full every claim of
round 3's rule that lean/G_Rule.lean (sha256 6ff3202b481ee5cd…, 14 theorems) does not state in full: the five that
lean/BLIND_READ_G.md (b444192960f5899a…) found saying less than their claim, the three claims in no theorem, and
the other claims that G_ROUND3.md tags [proved] and that can be counted or computed.

Sources, each quoted in the docstring of the theorem that states it:
* upside_study/G_ROUND3.md (sha256 4d4d07c373a59aac…), §§2–3, and the [proved] tags of §§2.1 and 4;
* the papers as they now stand: drafts/Answering_for_Successors_II_Mathematics.md (sha256 b15d1440740179cf…), §9,
  from "Who holds the roles" through the paragraphs after Proposition 15, and
  drafts/Answering_for_Successors_I_Question_and_Design.md (1ecb290536e52a05…), §2.3.

The file stands alone: it imports Mathlib only and restates nothing from G_Rule.lean. Where a theorem uses a premise of
G_Rule.lean, the docstring says so. Notation, as in G_Rule.lean: `⌊x⌋₊` and `⌈x⌉₊` are the natural-number floor and
ceiling (0 for every x ≤ 0); `⌈x⌉` is the integer ceiling; in ℕ, `a - b` is truncated at 0 and `a / b` is floor
division. Theorems that need a negative difference are stated in ℤ.
-/
import Mathlib

namespace M8

/-! ## 1. Concentration and balance under the cap on the whole unit (BLIND_READ_G.md: the HHI bound is in no
theorem, and it needs the cap on each whole unit, entrant names included, not G_Rule.lean's cap on established
names only) -/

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
  sorry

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
  sorry

/-! ## 2. Sharpness in shares: (θ − e)/m is the supremum (BLIND_READ_G.md: in no theorem) -/

/-- **Above the share bound the integer rule fails for large N** (G_ROUND3.md §2.2, Sharpness: "if m·c + e > θ, then
m⌊cN⌋ + ⌊eN⌋ ≥ (mc + e)N − m − 1 ≥ θN for every N ≥ (m + 1)/(mc + e − θ)"). Both inequalities. No sign premise is
needed: ⌊x⌋₊ ≥ x − 1 for every real x. -/
theorem cap_fails_large_N (m N : ℕ) (c e θ : ℝ) (h : θ < m * c + e)
    (hN : ((m : ℝ) + 1) / (m * c + e - θ) ≤ N) :
    ((m : ℝ) * c + e) * N - m - 1 ≤ (m * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ) ∧
      θ * N ≤ ((m : ℝ) * c + e) * N - m - 1 := by
  sorry

/-- **At the share bound, with c and e rational** (G_ROUND3.md §2.2, Sharpness: "if m·c + e = θ with c and e
rational, equality holds at every N that clears their denominators"): m⌊cN⌋ + ⌊eN⌋ = θN, so the strict rule
m⌊cN⌋ + ⌊eN⌋ < θN fails at every such N. "N clears their denominators": the reduced denominators of c and e divide N.
Shares are at least 0. -/
theorem cap_boundary_rational (m N : ℕ) (c e : ℚ) (θ : ℝ) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hθ : (m : ℝ) * (c : ℝ) + (e : ℝ) = θ) (hcN : c.den ∣ N) (heN : e.den ∣ N) :
    ((m : ℝ) * ⌊(c : ℝ) * N⌋₊ + ⌊(e : ℝ) * N⌋₊ : ℝ) = θ * N := by
  sorry

/-- **The supremum** (G_ROUND3.md §0 item 1 and §2.2: "(θ − e)/m is the supremum of the caps that work at every N").
A cap share c ≥ 0 works at every N when m⌊cN⌋ + ⌊eN⌋ < θN for every N ≥ 1 (Corollary 1's condition, which
`rule_necessary` below shows is also necessary wherever the roles exist). `IsLUB S x`: x is an upper bound of S, and
no smaller number is. Premises: m ≥ 1, a room share e ≥ 0, and θ > e (for θ < e no cap works and the set is empty). -/
theorem cap_supremum (m : ℕ) (e θ : ℝ) (hm : 0 < m) (he : 0 ≤ e) (hθ : e < θ) :
    IsLUB {c : ℝ | 0 ≤ c ∧ ∀ N : ℕ, 0 < N → ((m : ℝ) * ⌊c * N⌋₊ + ⌊e * N⌋₊ : ℝ) < θ * N}
      ((θ - e) / m) := by
  sorry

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
  sorry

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
  sorry

/-! ## 3. θ from the quorum: at most a third (BLIND_READ_G.md: "at most a third" is by hand) -/

/-- **At most a third, in whole roles** (G_ROUND3.md §0 item 4: "h* = min(2Q − N, N − Q + 1), at most a third (at a
two-thirds quorum)"; §3.1: "Its largest value over q is 1/3, at q = 2/3"; Paper II, Proposition 13: "σN =
min(2⌈ωN⌉ − N, N − ⌈ωN⌉ + 1), close to min(2ω − 1, 1 − ω), which is largest, a third, at ω = 2/3"). For every N and
every quorum Q, h* ≤ ⌈N/3⌉, the harmful level of θ = 1/3. In ℤ, so that 2Q − N may be negative. -/
theorem quorum_third (N Q : ℕ) :
    min (2 * (Q : ℤ) - N) ((N : ℤ) - Q + 1) ≤ ⌈(N : ℝ) / 3⌉ := by
  sorry

/-- **Equality at a two-thirds quorum** (the claims quoted for `quorum_third`). With Q = ⌈2N/3⌉, the fewest roles
that are at least two thirds of N, h* = ⌈N/3⌉, for every N. -/
theorem quorum_third_attained (N : ℕ) :
    min (2 * (⌈(2 * N : ℝ) / 3⌉₊ : ℤ) - N) ((N : ℤ) - ⌈(2 * N : ℝ) / 3⌉₊ + 1) = ⌈(N : ℝ) / 3⌉ := by
  sorry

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
  sorry

/-- **The largest share, a third, at q = 2/3** (G_ROUND3.md §3.1: "Its largest value over q is 1/3, at q = 2/3"), for
the share form min(2q − 1, 1 − q). -/
theorem quorum_share_max :
    (∀ q : ℝ, min (2 * q - 1) (1 - q) ≤ 1 / 3) ∧ min (2 * (2 / 3 : ℝ) - 1) (1 - 2 / 3) = 1 / 3 := by
  sorry

/-! ## 4. The largest cap tied to θ (BLIND_READ_G.md: `largest_cap` says less; its h* is any whole number) -/

/-- **The harmful level** (G_ROUND3.md §2.2, Corollary 2: "An integer x is below θN exactly when x ≤ h* − 1, which
links h* to θ", with h* = ⌈θN⌉; Paper II, §9, proof of Proposition 11: "An integer is below σN exactly when it is
at most ⌈σN⌉ − 1"). For x roles and any real θ; written x + 1 ≤ ⌈θN⌉ to avoid truncated subtraction. -/
theorem harmful_level (x N : ℕ) (θ : ℝ) : (x : ℝ) < θ * N ↔ x + 1 ≤ ⌈θ * N⌉₊ := by
  sorry

/-- **The largest cap for θ** (G_ROUND3.md §2.2, Corollary 2: "Let h* = ⌈θN⌉ ... and R ≤ h* − 1. The rule holds
exactly when C ≤ C* = ⌊(h* − 1 − R)/m⌋"; §3.3: "C = ⌊(⌈θN⌉ − 1 − ⌊eN⌋)/m⌋"; Paper II, Proposition 11: "The largest
cap that does this is ⌊cN⌋ = ⌊(⌈σN⌉ − 1 − ⌊τN⌋)/m⌋"). For real θ and e, m ≥ 1, and the room alone below the level
(⌊eN⌋ < θN, which is G_ROUND3's R ≤ h* − 1; Paper II, Proposition 11: "When m ≥ 1 and ⌊τN⌋ < σN"): a cap of C roles
satisfies the rule m·C + ⌊eN⌋ < θN exactly when C ≤ ⌊(⌈θN⌉ − 1 − ⌊eN⌋)/m⌋, which is therefore the largest such cap.
The subtraction is exact under the premise. The cap ⌊cN⌋ of a share c is the case C = ⌊cN⌋. -/
theorem largest_cap_theta (N m : ℕ) (e θ : ℝ) (hm : 0 < m) (hroom : (⌊e * N⌋₊ : ℝ) < θ * N) :
    (∀ C : ℕ, ((m * C + ⌊e * N⌋₊ : ℕ) : ℝ) < θ * N ↔ C ≤ (⌈θ * N⌉₊ - 1 - ⌊e * N⌋₊) / m) ∧
    IsGreatest {C : ℕ | ((m * C + ⌊e * N⌋₊ : ℕ) : ℝ) < θ * N} ((⌈θ * N⌉₊ - 1 - ⌊e * N⌋₊) / m) := by
  sorry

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

/-- **(D1) as single grants** (G_ROUND3.md §2.3, (D1): "the allocation gives a unit a role only while the unit holds
fewer than C roles (its entrants included) and never takes it above C; it gives entrants roles only while they hold
fewer than R together and never takes them above R"). A grant under the "only while" guard is an `Allocation` step,
so an allocation made of such grants is a run of `Allocation` steps. -/
theorem grant_is_allocation {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] (capN roomN : ℕ)
    (s s' : GState ι κ) (hg : Grant capN roomN s s') : Allocation capN roomN s s' := by
  sorry

/-- **The one-step condition, derived from (D1)–(D3)** (G_ROUND3.md §2.3, proof of Theorem 2: "By (D1)–(D3), from one
round to the next a unit's holdings either do not rise or end at most C"; "the room is the same statement with one
unit and R for C"; Paper II, §9, proof of Proposition 12: "in each round a unit's holdings do not rise or end at most
⌊cN⌋"; as it now stands: "each event leaves a unit's holdings no higher or at most ⌊cN⌋, and the entrants' no higher
or at most ⌊τN⌋"). For every event and every unit, and for the entrants with `roomN`. -/
theorem event_step {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] (capN roomN : ℕ)
    (s s' : GState ι κ) (hev : Event capN roomN s s') :
    (∀ k, unitHeld s' k ≤ unitHeld s k ∨ unitHeld s' k ≤ capN) ∧
      (entHeld s' ≤ entHeld s ∨ entHeld s' ≤ roomN) := by
  sorry

/-- **Theorem 2, main clause** (G_ROUND3.md §2.3: "Then for every unit k and round t, H_t(k) ≤ max(H_0(k), C), and
the entrants hold at most max(R_0, R)"; Paper II, Proposition 12: "Then at every round each unit holds at most the
larger of its first holdings and ⌊cN⌋, and the entrants at most the larger of theirs and ⌊τN⌋"), from (D1)–(D3) at
every step. -/
theorem held_over_time {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (s : ℕ → GState ι κ) (capN roomN : ℕ)
    (hev : ∀ t, Event capN roomN (s t) (s (t + 1))) :
    ∀ t, (∀ k, unitHeld (s t) k ≤ max (unitHeld (s 0) k) capN) ∧
      entHeld (s t) ≤ max (entHeld (s 0)) roomN := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **Passing alone** (G_ROUND3.md §3.1, Proposition 4: "can pass a decision alone if and only if x ≥ Q"): a set of
at least Qn approving roles lies inside X exactly when |X| ≥ Qn. -/
theorem quorum_pass_alone {ρ : Type*} (X : Finset ρ) (Qn : ℕ) :
    (∃ A : Finset ρ, Qn ≤ A.card ∧ A ⊆ X) ↔ Qn ≤ X.card := by
  sorry

/-- **The harmful level h*** (G_ROUND3.md §3.1: "So it can neither equivocate nor block exactly when x ≤ h* − 1 with
h* = min(2Q − N, N − Q + 1)"; Paper II, Proposition 13: "σN = min(2⌈ωN⌉ − N, N − ⌈ωN⌉ + 1)"). X can neither
equivocate nor block exactly when |X| ≤ h* − 1, written |X| + 1 ≤ h* in ℤ. For Qn > N no decision can pass; then X
blocks vacuously and both sides are false. -/
theorem quorum_harmless {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (X : Finset ρ) (Qn : ℕ) :
    (¬ (∃ A B : Finset ρ, Qn ≤ A.card ∧ Qn ≤ B.card ∧ A ∩ B ⊆ X) ∧
        ¬ (∀ A : Finset ρ, Qn ≤ A.card → (A ∩ X).Nonempty)) ↔
      (X.card : ℤ) + 1 ≤ min (2 * (Qn : ℤ) - Fintype.card ρ) ((Fintype.card ρ : ℤ) - Qn + 1) := by
  sorry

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

/-- **An actor controls at most ⌊β/D⌋ units** (G_ROUND3.md §3.2: "With a deposit D per controlling party, locked while
the party holds roles, an actor with budget B fields at most K = ⌊B/D⌋"; Paper II, Proposition 14: "an actor with
budget β must fund the deposits of the units it controls ... Then it controls at most ⌊β/D⌋ of them"; its proof:
"each unit the actor controls locks D of its budget"). The same count bounds the
fronts an actor can lose to forfeiture in all (§4.2, "an actor can lose at most ⌊B/D⌋ fronts in all"), when each loss
forfeits at least D of a budget β that does not grow. -/
theorem deposit_units {κ : Type*} (K : Finset κ) (dep : κ → ℝ) (β D : ℝ) (hD : 0 < D)
    (hlock : ∀ k ∈ K, D ≤ dep k) (hbudget : ∑ k ∈ K, dep k ≤ β) :
    K.card ≤ ⌊β / D⌋₊ := by
  sorry

/-- **m ≤ ⌊β/D⌋ + U** (G_ROUND3.md §3.2: "m = K + U", "K = ⌊B/D⌋"; Paper II, Proposition 14: "a coalition of it and
ξ independent parties has count m ≤ ⌊β/D⌋ + ξ + 1, the 1 being the unit of unlinked names", the case U = ξ + 1). The
coalition's units T lie among the actor's units K, funded as in `deposit_units`, and the other units V, at most U of
them. -/
theorem deposit_count {κ : Type*} [DecidableEq κ] (K V T : Finset κ) (dep : κ → ℝ) (β D : ℝ) (U : ℕ)
    (hD : 0 < D) (hlock : ∀ k ∈ K, D ≤ dep k) (hbudget : ∑ k ∈ K, dep k ≤ β) (hV : V.card ≤ U)
    (hT : T ⊆ K ∪ V) :
    T.card ≤ ⌊β / D⌋₊ + U := by
  sorry

/-- **⌊β/D⌋ ≤ m − U exactly when D > β/(m − U + 1)** (G_ROUND3.md §3.4: "⌊B/D⌋ ≤ m − U exactly when
D > B/(m − U + 1)"; Paper II, Proposition 14: "⌊β/D⌋ ≤ m − ξ − 1 exactly when D > β/(m − ξ)", the case U = ξ + 1),
for U ≤ m, D > 0 and any real β (G_Rule.lean's `deposit_bound` assumed β ≥ 0, which is not needed). -/
theorem deposit_bound_mU (β D : ℝ) (m U : ℕ) (hD : 0 < D) (hU : U ≤ m) :
    ⌊β / D⌋₊ ≤ m - U ↔ β / ((m : ℝ) - U + 1) < D := by
  sorry

/-- **The count is at most m when D > β/(m − U + 1)** (G_ROUND3.md §4.2: "K = ⌊B/D⌋, and the rule holds at m when
D > B/(m − U + 1)"; Paper II, Proposition 14 as a whole). With the premises of `deposit_count`, U ≤ m, and
D > β/(m − U + 1), the coalition's units number at most m. -/
theorem deposit_rule {κ : Type*} [DecidableEq κ] (K V T : Finset κ) (dep : κ → ℝ) (β D : ℝ) (m U : ℕ)
    (hD : 0 < D) (hlock : ∀ k ∈ K, D ≤ dep k) (hbudget : ∑ k ∈ K, dep k ≤ β) (hV : V.card ≤ U)
    (hT : T ⊆ K ∪ V) (hU : U ≤ m) (hDm : β / ((m : ℝ) - U + 1) < D) :
    T.card ≤ m := by
  sorry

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
  sorry

/-- **Proposition 14's last clause, in the paper's own form** (Paper II, Proposition 14: "⌊β/D⌋ ≤ m − ξ − 1 exactly
when D > β/(m − ξ)"; change C6). For ξ + 1 ≤ m, D > 0 and any real β. -/
theorem deposit_bound_pool (β D : ℝ) (m ξ : ℕ) (hD : 0 < D) (hξ : ξ + 1 ≤ m) :
    ⌊β / D⌋₊ ≤ m - ξ - 1 ↔ β / ((m : ℝ) - ξ) < D := by
  sorry

/-- **Proposition 14's count, in the paper's own form** (Paper II, Proposition 14: "So a coalition of it and ξ
independent parties has count m ≤ ⌊β/D⌋ + ξ + 1, the 1 being the unit of unlinked names"; change C6). Each established
name of the coalition is charged to one of the actor's units K, funded from its budget as in `deposit_units`, to one
of the units P of at most ξ independent parties, or to the unit of unlinked names. -/
theorem deposit_count_pool {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (u : ι → κ) (ent A : Finset ι)
    (K P : Finset κ) (pool : κ) (dep : κ → ℝ) (β D : ℝ) (ξ : ℕ)
    (hD : 0 < D) (hlock : ∀ k ∈ K, D ≤ dep k) (hbudget : ∑ k ∈ K, dep k ≤ β) (hP : P.card ≤ ξ)
    (hA : ∀ i ∈ A, i ∉ ent → u i ∈ K ∪ P ∨ u i = pool) :
    ((A.filter (fun i => i ∉ ent)).image u).card ≤ ⌊β / D⌋₊ + ξ + 1 := by
  sorry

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
  sorry

/-- **k-of-k: one silent judge decides** (G_ROUND3.md §4.6: "k-of-k to reject: the captured judge's silence decides,
so a friend's defect is never rejected [proved: the rule]"; "but a captured protector blocks every finding against its
friends [proved]"). Under a rule that acts only when every judge on the panel votes for it, a judge on the panel who
does not vote for it stops it. -/
theorem unanimous_silence {Jd : Type*} (panel : Finset Jd) (votes : Jd → Prop) (j : Jd) (hj : j ∈ panel)
    (hsilent : ¬ votes j) : ¬ (∀ i ∈ panel, votes i) := by
  sorry

/-- **k-of-k to confirm: a captured accuser needs every honest judge** (G_ROUND3.md §4.6: "k-of-k to confirm a
finding: a captured accuser needs every honest judge, so S2's false findings stand only with honest error [proved]").
If every captured judge on the panel confirms, a finding stands under the unanimous rule exactly when every honest
judge on the panel confirms. -/
theorem unanimous_accuser {Jd : Type*} [DecidableEq Jd] (panel captured : Finset Jd) (votes : Jd → Prop)
    (hcap : ∀ j ∈ panel ∩ captured, votes j) :
    (∀ i ∈ panel, votes i) ↔ (∀ i ∈ panel \ captured, votes i) := by
  sorry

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
  sorry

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
  sorry

end M8
