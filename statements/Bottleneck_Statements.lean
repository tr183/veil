/-
veil: building the bottleneck. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Bottleneck.lean` repeats every definition and statement word for word.
Four groups. Quorums: a function held by N seats (a registry's validators, a beacon's operators, a runtime's replicas,
a pool of judges) records an entry when at least Q seats approve; how many seats a coalition needs to make two
conflicting entries pass, or to block every entry. Seats under several counts at once: each seat-holding name belongs
to a unit under each count (its controlling party, its jurisdiction, its implementation), each unit is capped, and a
coalition is bounded by the units it can hold; and how many units must then hold seats. An outsider's catch-up time.
The window for which a deposit stays locked after its party leaves. Chances are real numbers; no probability theory
is formalized.
-/
import Mathlib

open scoped BigOperators

namespace Veil

noncomputable section

/-- **Two quorums share an honest seat (B1).** Seats are the numbers below `N`. If a coalition `C` holds so few
seats that `|C| + N < 2Q`, any two sets `A` and `B` of at least `Q` seats share a seat outside the coalition. So, if
each honest seat approves at most one of two conflicting entries, the two cannot both pass. -/
theorem quorum_two_share (N Q : ℕ) (A B C : Finset ℕ) (hA : A ⊆ Finset.range N) (hB : B ⊆ Finset.range N)
    (hAQ : Q ≤ A.card) (hBQ : Q ≤ B.card) (hC : C.card + N < 2 * Q) :
    ∃ i ∈ A ∩ B, i ∉ C := by
  sorry

/-- **And a coalition at that size can split the honest seats (B1, attainment).** If `x ≤ N` and `2Q ≤ N + x`,
there are a coalition `C` of exactly `x` seats and two sets `A` and `B` of at least `Q` seats, all among the seats
below `N`, that meet only inside the coalition: with the honest seats split between them, two conflicting entries
both pass. -/
theorem quorum_split (N Q x : ℕ) (hx : x ≤ N) (hQ : 2 * Q ≤ N + x) :
    ∃ A B C : Finset ℕ, A ⊆ Finset.range N ∧ B ⊆ Finset.range N ∧ C ⊆ Finset.range N ∧
      C.card = x ∧ Q ≤ A.card ∧ Q ≤ B.card ∧ A ∩ B ⊆ C := by
  sorry

/-- **Blocking (B1).** For a coalition `C` among the seats below `N`, the seats outside it number fewer than `Q`, so
that no entry can pass without the coalition, exactly when `N + 1 ≤ |C| + Q`. -/
theorem quorum_block_iff (N Q : ℕ) (C : Finset ℕ) (hC : C ⊆ Finset.range N) :
    (Finset.range N \ C).card < Q ↔ N + 1 ≤ C.card + Q := by
  sorry

/-- The harmful level of a quorum `Q` among `N` seats: the fewest seats with which a coalition can make two
conflicting entries pass, `2Q − N`, or block every entry, `N − Q + 1` (natural subtraction). -/
def harmfulLevel (N Q : ℕ) : ℕ := min (2 * Q - N) (N - Q + 1)

/-- **No quorum's harmful level exceeds about a third (B2).** For every quorum `Q ≤ N`, three times the harmful level
is at most `N + 2`. -/
theorem harmful_level_third (N Q : ℕ) (hQ : Q ≤ N) : 3 * harmfulLevel N Q ≤ N + 2 := by
  sorry

/-- **When a quorum tolerates `f` captured seats (B2).** Some quorum `Q ≤ N` has harmful level at least `f + 1`
exactly when `3f + 1 ≤ N`. -/
theorem quorum_exists_iff (N f : ℕ) :
    (∃ Q ≤ N, f + 1 ≤ harmfulLevel N Q) ↔ 3 * f + 1 ≤ N := by
  sorry

/-- **And the quorum `N − f` attains it (B2).** If `3f + 1 ≤ N`, the quorum `N − f` has harmful level at least
`f + 1`. -/
theorem quorum_attains (N f : ℕ) (h : 3 * f + 1 ≤ N) : f + 1 ≤ harmfulLevel N (N - f) := by
  sorry

/-- **Seats under several counts at once (B3).** Names `i` hold `h i` seats of one kind. Under each count `k`
(controlling party, jurisdiction, implementation, …) each name belongs to the unit `u k i`, and the names past entry
(not in `new`) of each unit hold at most `cap k` seats; the names in `new` (newcomers) hold at most `room` seats
together. A coalition `C` each of whose names past entry belongs, under some count `k`, to one of at most `m k`
chosen units `A k` holds at most `Σ_k m k · cap k + room` seats. -/
theorem seats_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (u : Fin n → ι → κ) (h : ι → ℕ) (new : Finset ι) (cap : Fin n → ℕ) (room : ℕ)
    (hcap : ∀ k : Fin n, ∀ j : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ new ∧ u k i = j), h i ≤ cap k)
    (hroom : ∑ i ∈ new, h i ≤ room)
    (C : Finset ι) (A : Fin n → Finset κ) (m : Fin n → ℕ) (hA : ∀ k, (A k).card ≤ m k)
    (hC : ∀ i ∈ C, i ∉ new → ∃ k, u k i ∈ A k) :
    ∑ i ∈ C, h i ≤ ∑ k, m k * cap k + room := by
  sorry

/-- **How many units must hold seats (B3).** If the names in `E` hold `h i` seats each and the names of each unit
`u i = j` hold at most `c` seats together, then the seats of `E` number at most `c` times the number of units that
hold them. So if they number at least `N − R`, at least `(N − R)/c` units hold seats. -/
theorem units_needed {ι κ : Type*} [DecidableEq κ] (E : Finset ι) (u : ι → κ) (h : ι → ℕ) (c : ℕ)
    (hcap : ∀ j : κ, ∑ i ∈ E.filter (fun i => u i = j), h i ≤ c) :
    ∑ i ∈ E, h i ≤ c * (E.image u).card := by
  sorry

/-- (helper) The reading of `units_needed` in its docstring, for the units that hold at least one seat: the seats of
`E` number at most `c` times the number of units with a name in `E` that holds a seat. -/
theorem units_needed_holding {ι κ : Type*} [DecidableEq κ] (E : Finset ι) (u : ι → κ) (h : ι → ℕ) (c : ℕ)
    (hcap : ∀ j : κ, ∑ i ∈ E.filter (fun i => u i = j), h i ≤ c) :
    ∑ i ∈ E, h i ≤ c * ((E.filter (fun i => 0 < h i)).image u).card := by
  sorry

/-- **An outsider's catch-up (B4).** An outsider holds the share `φ` of capability (`0 < φ < 1`) and gains on the
insiders by the factor `1 + ζ` (`ζ > 0`) each generation. Its capability `φ(1 + ζ)^t` reaches that of the insiders,
`1 − φ`, at generation `t` exactly when `t ≥ ln((1 − φ)/φ)/ln(1 + ζ)`. -/
theorem catch_up_iff (φ ζ : ℝ) (t : ℕ) (h0 : 0 < φ) (h1 : φ < 1) (hζ : 0 < ζ) :
    1 - φ ≤ φ * (1 + ζ) ^ t ↔ Real.log ((1 - φ) / φ) / Real.log (1 + ζ) ≤ t := by
  sorry

/-- **The worked example (B4).** With `φ = 1/20` and `ζ = 3/10` the outsider has not caught up at generation 11 and
has at generation 12. -/
theorem catch_up_example :
    (1 / 20 : ℝ) * (13 / 10) ^ 11 < 1 - 1 / 20 ∧ 1 - 1 / 20 ≤ (1 / 20 : ℝ) * (13 / 10) ^ 12 := by
  sorry

/-- **The lock window, exactly (B5).** Evidence of an earlier attempt surfaces in each round, until it does, with
chance `λ` (`0 < λ < 1`); the deposit stays locked `H` rounds after its party leaves. The evidence is still unsurfaced
when the lock ends with chance at most `(1 − λ)^H`, and this is at most `z > 0` exactly when
`H ≥ ln(1/z)/(−ln(1 − λ))`. -/
theorem lock_iff (lam z : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (hz : 0 < z) (H : ℕ) :
    (1 - lam) ^ H ≤ z ↔ Real.log (1 / z) / (-Real.log (1 - lam)) ≤ H := by
  sorry

/-- **A simpler window is always enough (B5).** `H ≥ ln(1/z)/λ` gives `(1 − λ)^H ≤ z`. -/
theorem lock_simple (lam z : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (hz : 0 < z) (H : ℕ)
    (hH : Real.log (1 / z) / lam ≤ H) :
    (1 - lam) ^ H ≤ z := by
  sorry

/-- **A window set for the slowest rate covers every faster one (B5).** -/
theorem lock_anti (lam lam' : ℝ) (h0 : 0 ≤ lam) (hl : lam ≤ lam') (h1 : lam' ≤ 1) (H : ℕ) :
    (1 - lam') ^ H ≤ (1 - lam) ^ H := by
  sorry

/-- **The worked example (B5).** At `λ = 1/50` and `z = 1/20`, 149 rounds suffice and 148 do not. -/
theorem lock_example :
    ((49 : ℝ) / 50) ^ 149 ≤ 1 / 20 ∧ (1 : ℝ) / 20 < ((49 : ℝ) / 50) ^ 148 := by
  sorry

/-- **What the lock catches (B5).** An attempt made `k ≥ H` rounds before the lock ends, found at once with chance
`p₀` or later at the rate `λ`, is found while the deposit is locked with chance `p₀ + (1 − p₀)(1 − (1 − λ)^k)`,
which is at least its value at `k = H`. -/
theorem lock_catch (p0 lam : ℝ) (H k : ℕ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hk : H ≤ k) :
    p0 + (1 - p0) * (1 - (1 - lam) ^ H) ≤ p0 + (1 - p0) * (1 - (1 - lam) ^ k) := by
  sorry

end

end Veil
