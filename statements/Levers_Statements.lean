/-
veil: the levers: propositions of Sections 5 to 13 that each turn one design choice into a bound. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Levers.lean` repeats every definition and statement word for word.
The parts state, in this order: Propositions 7.21, 12.9, 13.10 and 13.11 (the race premise, the delay before closure,
offers and screening); Propositions 6.5, 7.5, 7.10 and 9.6 and claims of Section 10 (passes and freezes, unit factors,
held draws, silent blocks, lineage shares); Propositions 7.17 and 8.4 (holds, mixtures of states, the top moment, the
cost of spreading, chosen seats, waits by priority); Propositions 12.1, 5.4, 12.5 and 8.7 (a duty on the clock,
recoverable states on the ledger game of `Veil.Viability`, grants made at once, the amplification bound); and the claims
of Propositions 6.5, 7.5, 7.17 and 8.7 that those statements leave unstated. Each part keeps its own `open` lines in a
section of its own. The race itself is `Veil.race_le`; these statements give the steps the propositions add. `prob`,
defined once in the fourth part, is the chance of an event under finite weights. `Veil.topSum` and `Veil.hazard` are
those of `Veil.TopSum` and `Veil.Round`.
-/
import Mathlib
import Veil.Viability
import Veil.TopSum
import Veil.Round

/-! ## Propositions 7.21, 12.9, 13.10 and 13.11: the race premise and the delay before closure, offers, screening -/

section

namespace Veil.Levers
/-- Proposition 7.21, the premise step. If a round of use harms with chance `H ≤ η ≤ 1` and, without a
harm, ends in a finding with chance `C ≥ (1 - H) ω`, then with `κ = (1 - η) ω` the premise `κ H ≤ η C` of
Proposition 7.19 (the race) holds. -/
theorem bypass_race_premise (H C η ω : ℝ) (hH0 : 0 ≤ H) (hHη : H ≤ η) (hη1 : η ≤ 1)
    (hω : 0 ≤ ω) (hC : (1 - H) * ω ≤ C) :
    (1 - η) * ω * H ≤ η * C := by
  sorry

/-- Proposition 7.21, the delay before closure. A harm before the first finding has chance `x ≤ ρ`;
failing that, round `t` of the `ℓ` rounds of use between the finding and the closure harms with chance
`h t ≤ η` given no harm before it. A harm then has chance at most `x + (1 - x)(1 - ∏ (1 - h t))`, by the
chain rule over the rounds, and this is at most `ρ + ℓ η`. With constant chances, `x = ρ` and `h t = η`,
the left side is `ρ + (1 - ρ)(1 - (1 - η) ^ ℓ)`. -/
theorem bypass_delay_le (x ρ η : ℝ) (h : ℕ → ℝ) (ℓ : ℕ) (hx0 : 0 ≤ x) (hxρ : x ≤ ρ)
    (hh0 : ∀ t, 0 ≤ h t) (hhη : ∀ t, h t ≤ η) (hη1 : η ≤ 1) :
    x + (1 - x) * (1 - ∏ t ∈ Finset.range ℓ, (1 - h t)) ≤ ρ + ℓ * η := by
  sorry

/-- Proposition 7.21, the closed form for constant chances. A round of use harms with chance `η`,
and otherwise ends in a finding with chance `ω`; the chance `x` of a harm before the first finding
solves `x = η + (1 - η)(1 - ω) x` (first-step analysis), and the only solution is
`η / (η + (1 - η) ω)`, the race bound `η / (η + κ)` with `κ = (1 - η) ω`, which is therefore attained. -/
theorem bypass_fixed_point (η ω x : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    x = η + (1 - η) * (1 - ω) * x ↔ x = η / (η + (1 - η) * ω) := by
  sorry

/-- Proposition 12.9. A drawn seat is the adversary's with chance `a ≤ q`, and an honest seat takes the
adversary's offer with chance `b' ≤ b ≤ 1`; then it acts as the adversary's with chance at most
`q + (1 - q) b`. -/
theorem offers_turn_le (a q b b' : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (haq : a ≤ q)
    (hb'0 : 0 ≤ b') (hb'b : b' ≤ b) (hb1 : b ≤ 1) :
    a + (1 - a) * b' ≤ q + (1 - q) * b := by
  sorry

/-- Proposition 12.9, the capital bound. If each turned seat costs the adversary at least `P > 0` and
it can pay at most `β`, it turns at most `β / P` seats. -/
theorem offers_capital (n : ℕ) (P β : ℝ) (hP : 0 < P) (h : (n : ℝ) * P ≤ β) :
    (n : ℝ) ≤ β / P := by
  sorry

/-- Proposition 13.11, the product step. A candidate compromised with chance `x ≤ ε`, and passed by all
assessors, given that it is compromised, with chance `y ≤ B` (Proposition 7.3), is compromised and
admitted with chance `x y ≤ ε B`. -/
theorem screening_le (x y ε B : ℝ) (hx0 : 0 ≤ x) (hxε : x ≤ ε) (hy0 : 0 ≤ y) (hyB : y ≤ B) :
    x * y ≤ ε * B := by
  sorry

/-- Proposition 13.11 with Proposition 13.10: screening that passes a compromised candidate with chance at most `B`,
`0 < B ≤ 1`, lets the input budget `ε₂` of Proposition 13.10 grow to `ε₂ / B`: the screened product `(ε + ε₂ / B) B` is
at most the unscreened `ε + ε₂`, so a share that `ε + ε₂` meets is met with screening. -/
theorem screening_share (ε ε₂ B : ℝ) (hε : 0 ≤ ε) (hB0 : 0 < B) (hB1 : B ≤ 1) :
    (ε + ε₂ / B) * B ≤ ε + ε₂ := by
  sorry

end Veil.Levers

end

/-! ## Propositions 6.5, 7.5, 7.10 and 9.6, and Section 10: passes and freezes, unit factors, held draws, silent blocks, lineage shares -/

section

namespace Veil.Levers
open Finset BigOperators

/-! ## Proposition 7.10 (approval freeze) -/

/-- A seat compares passing, worth `(1 - P) - x P + φ`, with refusing, worth `-y + φ`; the payment `φ` for every
decision cancels, and passing is preferred exactly when `P < (1 + y) / (1 + x)`. -/
theorem pass_iff (P x y φ : ℝ) (hx : 0 < 1 + x) :
    (-y + φ < (1 - P) - x * P + φ) ↔ P < (1 + y) / (1 + x) := by
  sorry

/-- Some doubt `θ ∈ [0, 1]` is passed exactly when `p0 < (1 + y) / (1 + x)`: the freeze is `p0 ≥ (1 + y) / (1 + x)`. -/
theorem freeze_iff (p0 p1 x y : ℝ) (hx : 0 < 1 + x) (h01 : p0 ≤ p1) :
    (∃ θ ∈ Set.Icc (0 : ℝ) 1, p0 + θ * (p1 - p0) < (1 + y) / (1 + x)) ↔ p0 < (1 + y) / (1 + x) := by
  sorry

/-! ## Proposition 7.5 (one seat for a unit): the per-draw factor -/

/-- With `c ≥ 1` seats per unit, the chance factor `(m - i)/(U - i)` of drawing distinct units never exceeds the factor
`(m c - i)/(U c - i)` of drawing seats. -/
theorem unit_factor_le (m U c i : ℝ) (hc : 1 ≤ c) (hi : 0 ≤ i) (him : i < m) (hmU : m ≤ U) :
    (m - i) / (U - i) ≤ (m * c - i) / (U * c - i) := by
  sorry

/-! ## Proposition 9.6 (holds and the eligible pool) -/

/-- (1) After `i ≤ k - 1` draws from a pool of `N` seats with `h` honest seats removed, the per-draw bound
`A / (N - h - i)` is at most `A / (N - h - k + 1)`. -/
theorem held_draw_le (A N h i k : ℕ) (hik : i + 1 ≤ k) (hN : h + k ≤ N) :
    (A : ℝ) / ((N - h - i : ℕ) : ℝ) ≤ (A : ℝ) / ((N - h - k + 1 : ℕ) : ℝ) := by
  sorry

/-- (2a) With `h` honest seats silent, a withholding coalition of `C` seats leaves fewer than `Q` approvals exactly when
`C ≥ N - Q + 1 - h`. -/
theorem silent_block_iff (N Q h C : ℤ) : N - h - C < Q ↔ N - Q + 1 - h ≤ C := by
  sorry

/-- (2b) Two conflicting entries, approved by disjoint sets `a`, `b` of the `N - h - C` voting honest seats together
with the coalition, need `C ≥ 2Q - N + h`. -/
theorem silent_conflict_le (N Q h C a b : ℤ) (hab : a + b ≤ N - h - C) (ha : Q ≤ C + a) (hb : Q ≤ C + b) :
    2 * Q - N + h ≤ C := by
  sorry

/-! ## Proposition 6.5 (a class charged at every party) -/

/-- The exposure of any `m'` parties is at most the class's total, for non-negative exposures. -/
theorem subset_sum_le_total {ι : Type*} [Fintype ι] (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (s : Finset ι) :
    ∑ p ∈ s, e p ≤ ∑ p, e p := by
  sorry

/-! ## Section 10, successors (the share of each successor, counted by lineage): the sum stays below `δ_S` -/

/-- The share `δ / ((ℓ+1)(ℓ+2)(i+1)(i+2))` of the `(i+1)`-th successor of the `(ℓ+1)`-th lineage sums to at most `δ`. -/
theorem lineage_shares_le (δ : ℝ) (hδ : 0 ≤ δ) (L I : ℕ) :
    ∑ l ∈ range L, ∑ i ∈ range I,
      δ / (((l : ℝ) + 1) * ((l : ℝ) + 2) * (((i : ℝ) + 1) * ((i : ℝ) + 2))) ≤ δ := by
  sorry

end Veil.Levers

end

/-! ## Propositions 7.17 and 8.4: holds, mixtures of states, the top moment, the cost of spreading, chosen seats, waits by priority -/

section

namespace Veil.Levers
open Finset BigOperators

/-! ## Proposition 7.17 (a batch held for its plants) -/

/-- Part (b), one state: with adversarial share `q' ≤ qb` and honest pass chance `θ ∈ [0, 1]`, the chance that the
attempt passes its `k` seats while none of `P` plants passes its `kP` honest seats is at most the same expression
at `qb`. Both factors rise with the adversarial share. -/
theorem hold_state_le (q' qb θ : ℝ) (k kP P : ℕ) (hq0 : 0 ≤ q') (hqq : q' ≤ qb) (hqb : qb ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (q' + (1 - q') * θ) ^ k * (1 - ((1 - q') * θ) ^ kP) ^ P
      ≤ (qb + (1 - qb) * θ) ^ k * (1 - ((1 - qb) * θ) ^ kP) ^ P := by
  sorry

/-- Part (b), the mixture over states: states at or below `θ0` give at most `r = ρ0^k`, the others at most `G`, and
the others have chance `s' ≤ s`. Then the escape chance is at most `r + s * max (G - r) 0`. -/
theorem hold_mixture_le (s' s r G : ℝ) (hs0 : 0 ≤ s') (hss : s' ≤ s) (hs1 : s' ≤ 1) :
    s' * G + (1 - s') * r ≤ r + s * max (G - r) 0 := by
  sorry

/-- Part (a), one state: the binomial expansion of `(qb + p)^k` times the chance `N` that no other plant passes,
term by term. -/
theorem hold_expand (qb p N : ℝ) (k : ℕ) :
    (qb + p) ^ k * N = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * qb ^ (k - j) * (p ^ j * N) := by
  sorry

/-- Part (c): a batch's `P + 1` plants of a class, on a finite space `Ω` of outcomes with weights `w`; `pass i o`
says that plant `i` passes its panel in the outcome `o`. If the event "plant `i` passes and no other passes" has the
same weight for every `i` (the plants are drawn alike), then its weight for plant `0`, which is `π^(P)_k` when
`k_P = k`, is the weight of the outcomes in which exactly one plant passes, divided by `P + 1`: the `P + 1` events are
disjoint and their union is that exactly one passes. -/
theorem hold_top_moment {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool)
    (hsame : ∀ i : Fin (P + 1),
      ∑ o ∈ univ.filter (fun o => pass i o = true ∧ ∀ j, j ≠ i → pass j o = false), w o =
        ∑ o ∈ univ.filter (fun o => pass 0 o = true ∧ ∀ j, j ≠ 0 → pass j o = false), w o) :
    ∑ o ∈ univ.filter (fun o => pass 0 o = true ∧ ∀ j, j ≠ 0 → pass j o = false), w o =
      (∑ o ∈ univ.filter (fun o => (univ.filter (fun i => pass i o = true)).card = 1), w o) / (P + 1) := by
  sorry

/-! ## Proposition 8.4 (spreading the fall) -/

/-- The least cost of a product target: positive spendings `x i = κ i * y i` over `F` factors whose product is at
least `T` cost at least `F * T ^ (1 / F)` in total (arithmetic and geometric means). -/
theorem spread_cost_ge {F : ℕ} (hF : 0 < F) (x : Fin F → ℝ) (hx : ∀ i, 0 < x i) (T : ℝ) (hT : 0 < T)
    (hprod : T ≤ ∏ i, x i) :
    (F : ℝ) * T ^ ((1 : ℝ) / F) ≤ ∑ i, x i := by
  sorry

/-- Equal spending attains the bound. -/
theorem spread_cost_eq {F : ℕ} (hF : 0 < F) (T : ℝ) (hT : 0 < T) :
    ∑ _i : Fin F, T ^ ((1 : ℝ) / F) = (F : ℝ) * T ^ ((1 : ℝ) / F) ∧
      ∏ _i : Fin F, T ^ ((1 : ℝ) / F) = T := by
  sorry

/-! ## Comparators (Sections 12 and 13) -/

/-- Safeguard E7: a seat chosen by the requester passes every attempt, so the escape chance with one chosen seat among
`k` is `s + (1 - s) ρ^(k-1)`, never below the drawn `s + (1 - s) ρ^k`. -/
theorem chosen_seat_ge (s ρ : ℝ) (k : ℕ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    s + (1 - s) * ρ ^ (k + 1) ≤ s + (1 - s) * ρ ^ k := by
  sorry

/-- Safeguard G7: a class taken first waits at most `T + Y0u / Ω`; a reserve of rate `Ωr ≤ Ω` gives it
`T + Y0u / Ωr`, never less. -/
theorem priority_wait_le (T Y0u Ω Ωr : ℝ) (hY : 0 ≤ Y0u) (hr : 0 < Ωr) (hrΩ : Ωr ≤ Ω) :
    T + Y0u / Ω ≤ T + Y0u / Ωr := by
  sorry

end Veil.Levers

end

/-! ## Propositions 12.1, 5.4, 12.5 and 8.7: a duty on the clock, recoverable states, grants made at once, the amplification bound -/

section

open scoped BigOperators NNReal

namespace Veil.Levers
noncomputable section

open Classical

open Veil.Viability (LedgerGame Sustains Viable)

/-! ## A. A duty on the clock -/

/-- A trigger for an obligation's fallback. At each round it reads the round itself, from the clock outside the
holders, and one bit: whether a request to act arrived in that round from the party or from the controller. It
returns whether the fallback is called in that round. -/
abbrev Trigger := ℕ → Bool → Bool

/-- `Discharges tr R D T`: in every outage the certificate admits, the trigger discharges an obligation due by round
`T`. An outage is the round `r ≤ R` from which the fallback is ready (and stays ready), the number `d ≤ D` of rounds
a call takes to complete, and the record of requests, any sequence of bits, silence included; every combination may
occur. The trigger never calls before the fallback is ready, and some call made at a round `t ≥ r` completes by the
deadline, `t + d ≤ T`. Repeated calls are one commitment (Section 7), so only the existence of one is asked. -/
def Discharges (tr : Trigger) (R D T : ℕ) : Prop :=
  ∀ r ≤ R, ∀ d ≤ D, ∀ req : ℕ → Bool,
    (∀ t, tr t (req t) = true → r ≤ t) ∧ (∃ t, tr t (req t) = true ∧ r ≤ t ∧ t + d ≤ T)

/-- **A duty on the clock (Proposition 12.1, part 1).** Some trigger discharges the obligation in every admitted outage
exactly when the readiness bound plus the completion bound fits before the deadline, `R + D ≤ T`; calling at round `R`,
whatever the requests, attains it. -/
theorem clock_trigger_iff (R D T : ℕ) : (∃ tr, Discharges tr R D T) ↔ R + D ≤ T := by
  sorry

/-- **Silence defeats a trigger that waits for a request (Proposition 12.1, part 2).** A trigger that never calls in a
round without a request discharges nothing, whatever `R`, `D` and `T`: the silent record is admitted. -/
theorem request_only_fails (tr : Trigger) (hreq : ∀ t, tr t false = false) (R D T : ℕ) :
    ¬ Discharges tr R D T := by
  sorry

/-! ## B. Recoverable states (Proposition 5.5), on the ledger game of Proposition 5.3 -/

variable {W A : Type}

/-- `RunOf G pol w ℓ ws`: the list `ws` of (state, allowance left) pairs is a run of `n = ws.length` rounds from
`(w, ℓ)` under the policy `pol`, which picks an action from the public state and what remains; each round's hazard is
debited and the next state is one the certificate admits. -/
inductive RunOf (G : LedgerGame W A) (pol : W → ℝ≥0 → A) : W → ℝ≥0 → List (W × ℝ≥0) → Prop
  | nil (w : W) (ℓ : ℝ≥0) : RunOf G pol w ℓ []
  | cons {w : W} {ℓ : ℝ≥0} {w' : W} {rest : List (W × ℝ≥0)} :
      w' ∈ G.next w (pol w ℓ) →
      RunOf G pol w' (ℓ - G.hazard w (pol w ℓ)) rest →
      RunOf G pol w ℓ ((w', ℓ - G.hazard w (pol w ℓ)) :: rest)

/-- **A recoverable set keeps every finite run (Proposition 5.5, part 1, its last sentence).** Let the policy, at every
ledger state of `S`, pick an action on the menu whose hazard is within what remains and whose admitted next states, with
the hazard debited, all lie in `S`. Then along every finite run from a state of `S`, every state visited, the first
included, lies in `S`, and the hazard of the action the policy picks there is within what then remains (spend). This is
the runtime-assurance argument (a recoverable set and an action certified for it) in the ledger game; Proposition 5.5,
part 2, adds that the recoverable states are the largest such set. -/
theorem run_stays (G : LedgerGame W A) (S : W → ℝ≥0 → Prop) (pol : W → ℝ≥0 → A)
    (hpol : ∀ w ℓ, S w ℓ → pol w ℓ ∈ G.acts w ∧ G.hazard w (pol w ℓ) ≤ ℓ ∧
      ∀ w' ∈ G.next w (pol w ℓ), S w' (ℓ - G.hazard w (pol w ℓ)))
    {w : W} {ℓ : ℝ≥0} {ws : List (W × ℝ≥0)} (hrun : RunOf G pol w ℓ ws) (hS : S w ℓ) :
    ∀ p ∈ (w, ℓ) :: ws, S p.1 p.2 ∧ G.hazard p.1 (pol p.1 p.2) ≤ p.2 := by
  sorry

/-- The game `G` held to a condition `C` on the public state (every obligation's fallback reserved, a quorum live,
a hold not yet lapsed): an action stays on the menu at `w` only if every admitted next state, and every state `mid`
says the round passes through on its way there (a switch to a fallback, a delay before an effect), meets `C`. -/
def restrict (G : LedgerGame W A) (C : W → Prop) (mid : W → A → W → Finset W) : LedgerGame W A where
  acts w := (G.acts w).filter (fun a => ∀ w' ∈ G.next w a, C w' ∧ ∀ x ∈ mid w a w', C x)
  next := G.next
  hazard := G.hazard

/-- **Recoverable states (Proposition 5.5, parts 1 and 2).** At a state that meets `C`, a ledger state is viable in the
restricted game (recoverable) exactly when it lies in some set that sustains itself in the restricted game and meets `C`
throughout. With `C` always true and no intermediate states this is the definition of `Viable`; in general it says that
the viability kernel of Proposition 5.3, computed on the restricted menu, is the largest recoverable set for the ledger
and the condition together. -/
theorem viable_restrict_iff (G : LedgerGame W A) (C : W → Prop) (mid : W → A → W → Finset W) (w : W) (ℓ : ℝ≥0)
    (hw : C w) :
    Viable (restrict G C mid) w ℓ ↔
      ∃ S : W → ℝ≥0 → Prop, Sustains (restrict G C mid) S ∧ (∀ v m, S v m → C v) ∧ S w ℓ := by
  sorry

/-- **A step judged on its round alone can lose recovery (Proposition 5.5, part 3).** There is a game with three public
states, ready, committed and lost, and two actions, hold and commit, in which commit at ready passes the round's own
checks (it stays on the restricted menu, since its next state, committed, is not lost, and its hazard `0` is within the
allowance `0`) while every action at committed leads to lost: with `C` = "not lost", ready is viable in the restricted
game (by holding), while committed is not viable there, so taking commit at ready does not keep it viable although it
passes the round's own check. (Stated for `Fin 3` states, `0` ready, `1` committed, `2` lost, and `Bool` actions, `true`
commit.) -/
theorem local_check_insufficient :
    ∃ G : LedgerGame (Fin 3) Bool,
      (∀ a, ∀ w' ∈ G.next 1 a, w' = 2) ∧ (G.next 0 true = {1}) ∧ (G.next 0 false = {0}) ∧
      true ∈ (restrict G (fun w => w ≠ 2) (fun _ _ _ => ∅)).acts 0 ∧ G.hazard 0 true = 0 ∧
      Viable (restrict G (fun w => w ≠ 2) (fun _ _ _ => ∅)) 0 0 ∧
      ¬ Viable (restrict G (fun w => w ≠ 2) (fun _ _ _ => ∅)) 1 0 := by
  sorry

/-! ## C. Grants made at once -/

/-- The states reachable from the results of grants made separately from one recorded state, by merging two
reachable states, any number of times. -/
inductive Generated {S : Type} (leaf : S → Prop) (merge : S → S → S) : S → Prop
  | leaf {s : S} : leaf s → Generated leaf merge s
  | join {a b : S} : Generated leaf merge a → Generated leaf merge b → Generated leaf merge (merge a b)

/-- **The merge criterion (Proposition 12.5, part 1).** Every state reachable by merges keeps the condition `safe`
exactly when every separate result keeps it and the merge of any two reachable states that keep it keeps it. -/
theorem merges_safe_iff {S : Type} (leaf safe : S → Prop) (merge : S → S → S) :
    (∀ s, Generated leaf merge s → safe s) ↔
      (∀ s, leaf s → safe s) ∧
        (∀ a b, Generated leaf merge a → Generated leaf merge b → safe a → safe b → safe (merge a b)) := by
  sorry

variable {ι : Type} [Fintype ι]

/-- A separate result under a *divided* budget: one grantor `i` has consumed, since the recorded state, at most its
share `b i`; no other grantor has consumed anything. A state records, for each grantor, what it has consumed; two
states merge by taking for each grantor the larger record (a grantor's consumption seen on two paths is counted
once). -/
def leafDivided (b : ι → ℝ≥0) (s : ι → ℝ≥0) : Prop :=
  ∃ i, (∀ j, j ≠ i → s j = 0) ∧ s i ≤ b i

/-- A separate result under a *copied* budget: one grantor has consumed at most the whole free amount `B` it saw. -/
def leafCopied (B : ℝ≥0) (s : ι → ℝ≥0) : Prop :=
  ∃ i, (∀ j, j ≠ i → s j = 0) ∧ s i ≤ B

/-- **Budgets that divide keep their bound under every merge (Proposition 12.5, part 2).** If the shares sum to at most
the free amount `B`, every state reachable by merges of results under the divided budget has consumed at most `B` in
all. -/
theorem divided_merges_safe (b : ι → ℝ≥0) (B : ℝ≥0) (hb : ∑ i, b i ≤ B) (s : ι → ℝ≥0)
    (hs : Generated (leafDivided b) (· ⊔ ·) s) : ∑ i, s i ≤ B := by
  sorry

/-- **Budgets that are copied do not (Proposition 12.5, part 3).** With any two grantors `i ≠ j` and any positive free
amount `B`, two results that each consumed at most the free amount they saw merge into a state that has consumed
`2 * B`, more than the free amount. -/
theorem copied_merge_unsafe (B : ℝ≥0) (hB : 0 < B) (i j : ι) (hij : i ≠ j) :
    ∃ s t : ι → ℝ≥0, leafCopied B s ∧ leafCopied B t ∧ ∑ k, (s ⊔ t) k = 2 * B ∧ ¬ (∑ k, (s ⊔ t) k ≤ B) := by
  sorry

/-! ## D. The amplification bound, and carrying a record -/

variable {τ : Type} [Fintype τ]

/-- The chance of an event `H` (a set of traces of one unit of exposure) under the weights `P`. -/
def prob (P : τ → ℝ) (H : τ → Prop) : ℝ := ∑ t ∈ Finset.univ.filter H, P t

/-- **The amplification bound, for a finite set of traces (Proposition 8.7, part 1).** Let `P` be a law on the finite
set of traces (nonnegative, summing to one) and `P0` nonnegative weights. If `P t ≤ K * P0 t` for every trace, then
every event has chance at most `min 1 (K * prob P0 H)` under `P`. -/
theorem amplification (P P0 : τ → ℝ) (hP : ∀ t, 0 ≤ P t) (hP1 : ∑ t, P t = 1) (hP0 : ∀ t, 0 ≤ P0 t)
    (K : ℝ) (hK : ∀ t, P t ≤ K * P0 t) (H : τ → Prop) :
    prob P H ≤ min 1 (K * prob P0 H) := by
  sorry

/-- **A record carried at a certified ratio, for a finite set of traces (Proposition 8.7, part 2).** If a certified
configuration's chance of the harm per unit of exposure is at most `up` (its record), the changed configuration's law is
within `K ≥ 0` of it on every trace, and the no-record bound `u0` holds for the changed configuration, then its chance
of the harm is at most `min u0 (K * up)`. -/
theorem record_carry (P P0 : τ → ℝ) (hP : ∀ t, 0 ≤ P t) (hP0 : ∀ t, 0 ≤ P0 t)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ t, P t ≤ K * P0 t) (H : τ → Prop) (up u0 : ℝ)
    (hrec : prob P0 H ≤ up) (hnone : prob P H ≤ u0) :
    prob P H ≤ min u0 (K * up) := by
  sorry

/-- The mass of a path of steps under step weights that may depend on the history so far (most recent first). A step
weight is the chance of the configuration's action times the chance of the world's response, given the history. -/
def pathMass {α : Type} (step : List α → α → ℝ) : List α → List α → ℝ
  | _, [] => 1
  | h, a :: rest => step h a * pathMass step (a :: h) rest

/-- **Caps multiply along a path (Proposition 8.7, part 3).** If at every history each step's weight is at most `k`
times the base configuration's (the world's response being the same for both, so that the cap on actions is a cap on
steps), a path of `n` steps has at most `k ^ n` times the base mass. -/
theorem path_cap {α : Type} (step step0 : List α → α → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hs : ∀ h a, 0 ≤ step h a) (hs0 : ∀ h a, 0 ≤ step0 h a) (hcap : ∀ h a, step h a ≤ k * step0 h a)
    (h p : List α) :
    pathMass step h p ≤ k ^ p.length * pathMass step0 h p := by
  sorry

/-- **A change confined by routing (Proposition 8.7, part 4, the averaging step, for a route drawn independently of the
unit).** If the enforcement point routes a share `r` of the units of exposure to a changed part, whose chance of the
harm per unit is at most the no-record bound `u0`, and the rest to the certified configuration, whose chance on the
units the route keeps is at most its record `up` (the premise `hold ≤ up`), the chance per unit is at most
`(1 - r) * up + r * u0`. -/
theorem routed_bound (r up u0 hold hnew : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hold_le : hold ≤ up) (hnew_le : hnew ≤ u0) :
    (1 - r) * hold + r * hnew ≤ (1 - r) * up + r * u0 := by
  sorry

end

end Veil.Levers

end

/-! ## Propositions 6.5, 7.5, 7.17 and 8.7 (part 2, in the round): the claims the statements above leave unstated -/

section

open scoped BigOperators

namespace Veil.Levers

/-! ## Proposition 6.5 (a class charged at every party), in full -/

/-- **Proposition 6.5, first claim.** For a class's exposures `e ≥ 0` over the `n` parties and `c ≥ 0`, the class's
deliberate term charged with `m = n`, `c Σ_p e_p`, is at least `c Top_{m'}(e)` for every `m' ≤ n`. -/
theorem class_total_ge_top {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (c : ℝ)
    (hc : 0 ≤ c) (m' : ℕ) (hm' : m' ≤ Fintype.card ι) :
    c * Veil.topSum m' e ≤ c * ∑ p, e p := by
  sorry

/-- **Proposition 6.5, second claim.** For `e ≥ 0` and `c ≥ 0`, the class total `c Σ_p e_p` is at least the deliberate
term of Proposition 6.3, `c (1 − m_L/n_L) Top_m(e) + (c m_L/n_L) Σ_p e_p`, for every `m_L ≤ n_L` and every `m`. -/
theorem class_total_ge_lineage_term {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) (he : ∀ p, 0 ≤ e p)
    (c : ℝ) (hc : 0 ≤ c) (m mL nL : ℕ) (hmL : mL ≤ nL) :
    c * (1 - (mL : ℝ) / nL) * Veil.topSum m e + c * ((mL : ℝ) / nL) * ∑ p, e p ≤ c * ∑ p, e p := by
  sorry

/-- **Proposition 6.5, "whatever number of parties and lineages act together".** Each party's class exposure is routed
among lineages, `r p ℓ ≥ 0`, so that party `p`'s exposure is `e p = Σ_ℓ r p ℓ` (the routing of `Veil.lineage_lower`).
Any set `A` of parties, of any size, acting with any set `B` of lineages controls the work run by `A` or on `B`; for
`c ≥ 0`, `c` times it is at most the class's term charged with `m = n`, `c Σ_p e_p`. -/
theorem class_total_any_coalition {ι Λ : Type} [Fintype ι] [Fintype Λ] [DecidableEq ι] [DecidableEq Λ]
    (r : ι → Λ → ℝ) (hr : ∀ p ℓ, 0 ≤ r p ℓ) (c : ℝ) (hc : 0 ≤ c) (A : Finset ι) (B : Finset Λ) :
    c * ∑ p, ∑ ℓ, (if p ∈ A ∨ ℓ ∈ B then r p ℓ else 0) ≤ c * ∑ p, ∑ ℓ, r p ℓ := by
  sorry

/-- **Proposition 6.5, the common cap.** A class served alone from an allotment `a`, with no demand binding, so every
party is served the same `θ`: charged with `m = n`, its certified hazard `Veil.hazard n c u θ` is `(c n + U) θ` with
`U = Σ_p u_p`, so it is within the allotment exactly when `θ ≤ a/(c n + U)`. The common cap is `a/(c n + U)`. -/
theorem class_common_cap_iff {ι : Type} [Fintype ι] [DecidableEq ι] (c a θ : ℝ) (u : ι → ℝ)
    (hpos : 0 < c * Fintype.card ι + ∑ p, u p) :
    Veil.hazard (Fintype.card ι) c u (fun _ => θ) ≤ a ↔ θ ≤ a / (c * Fintype.card ι + ∑ p, u p) := by
  sorry

/-! ## Proposition 7.5 (one seat for a unit): the last claim -/

/-- **Proposition 7.5, last claim, as a product of the per-draw factors.** `U` units hold `c ≥ 1` seats each, and
`m ≤ U` of them are honest. A panel of `k ≤ U` distinct units drawn uniformly, one seat from each, holds no adversarial
seat with chance `∏_{i<k} (m − i)/(U − i)`; `k` seats drawn uniformly without replacement hold none with chance
`∏_{i<k} (m c − i)/(U c − i)`. The first is at most the second; `unit_factor_le` is one factor. -/
theorem unit_panel_clean_le (m U c k : ℕ) (hc : 1 ≤ c) (hmU : m ≤ U) (hk : k ≤ U) :
    ∏ i ∈ Finset.range k, (((m : ℝ) - i) / ((U : ℝ) - i)) ≤
      ∏ i ∈ Finset.range k, (((m : ℝ) * c - i) / ((U : ℝ) * c - i)) := by
  sorry

/-- **Proposition 7.5, last claim, on the panels themselves.** The units form a finite type `α`; each holds the `c ≥ 1`
seats `α × Fin c`; `H` is the set of honest units. Among the `k`-sets of units (`k` at most the number of units; the
panels of distinct units, drawn uniformly) the share with no adversarial unit is at most the share, among the `k`-sets
of seats (the seat draw, uniform without replacement), of those with no adversarial seat. -/
theorem unit_panel_clean_share_le {α : Type} [Fintype α] [DecidableEq α] (c : ℕ) (hc : 1 ≤ c) (H : Finset α)
    (k : ℕ) (hk : k ≤ Fintype.card α) :
    ((((Finset.univ : Finset α).powersetCard k).filter (fun S => S ⊆ H)).card : ℝ) /
        ((Finset.univ : Finset α).powersetCard k).card ≤
      ((((Finset.univ : Finset (α × Fin c)).powersetCard k).filter (fun S => S ⊆ H ×ˢ Finset.univ)).card : ℝ) /
        ((Finset.univ : Finset (α × Fin c)).powersetCard k).card := by
  sorry

/-! ## Proposition 7.17 (a batch held for its plants), (a) and (b) as statements about chances

Round states `ω` form a finite space with weights `w ω`, as in `Veil.plants_certify` (Proposition 7.2). Chances given
the state are reals; seats drawn independently given the state, and panels drawn independently given the state, are
written as products of those chances. -/

/-- **Proposition 7.17(a).** In state `ω` a drawn seat passes the deliberate attempt with chance `θr ω` and a plant with
chance `θp ω`, with `0 ≤ θr ω ≤ qbar + θp ω` (`Veil.pass_le`); `Nn ω ≥ 0` is the chance that none of the batch's `P`
further plants passes its panel, and the attempt's panel is drawn independently of the plants' panels. The attempt
takes effect (all `k` seats pass it and no plant passes) with chance `Σ_ω w ω θr ω^k Nn ω`, which is at most
`Σ_j C(k, j) qbar^(k−j) π^(P)_j`, with `π^(P)_j = Σ_ω w ω θp ω^j Nn ω` the chance that `j` seats drawn this way all
pass a plant and none of the `P` further plants passes its panel. -/
theorem held_attempt_le {Ω : Type*} [Fintype Ω] (w θr θp Nn : Ω → ℝ) (qbar : ℝ) (k : ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (hq : 0 ≤ qbar) (hp : ∀ ω, 0 ≤ θp ω) (hr0 : ∀ ω, 0 ≤ θr ω)
    (hr : ∀ ω, θr ω ≤ qbar + θp ω) (hN0 : ∀ ω, 0 ≤ Nn ω) :
    ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) * ∑ ω, w ω * (θp ω ^ j * Nn ω) := by
  sorry

/-- **Proposition 7.17(a), the hold never raises the bound of Proposition 7.2.** With weights `w ≥ 0`, `θp ≥ 0`,
`qbar ≥ 0` and `Nn ω ≤ 1`, every `π^(P)_j = Σ_ω w ω θp ω^j Nn ω` is at most `π_j = Σ_ω w ω θp ω^j`, so the bound of
(a) is at most Proposition 7.2's `Σ_j C(k, j) qbar^(k−j) π_j`. -/
theorem held_bound_le_unheld {Ω : Type*} [Fintype Ω] (w θp Nn : Ω → ℝ) (qbar : ℝ) (k : ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (hq : 0 ≤ qbar) (hp : ∀ ω, 0 ≤ θp ω) (hN1 : ∀ ω, Nn ω ≤ 1) :
    (∀ j : ℕ, ∑ ω, w ω * (θp ω ^ j * Nn ω) ≤ ∑ ω, w ω * θp ω ^ j) ∧
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) * ∑ ω, w ω * (θp ω ^ j * Nn ω) ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) * ∑ ω, w ω * θp ω ^ j := by
  sorry

/-- **Proposition 7.17(b), one state.** A drawn seat is adversarial with chance `q' ∈ [0, qbar]`, `qbar ≤ 1`, and
honest seats pass a plant and an attempt with chance `θ ∈ [0, 1]`. A drawn seat passes the attempt with chance
`θr ≤ q' + (1 − q')θ` (adversarial seats pass every attempt). A plant passes its panel of `kP` seats at least when all
are honest and pass, so the chance `Nn ≥ 0` that none of `P` plants, on panels drawn independently, passes is at most
`(1 − ((1 − q')θ)^kP)^P`. Then the attempt takes effect with chance `θr^k Nn ≤ g_P(θ)
= (qbar + (1 − qbar)θ)^k (1 − ((1 − qbar)θ)^kP)^P`. -/
theorem held_state_le_g (q' qbar θ θr Nn : ℝ) (k kP P : ℕ) (hq0 : 0 ≤ q') (hqq : q' ≤ qbar) (hqb : qbar ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr0 : 0 ≤ θr) (hr : θr ≤ q' + (1 - q') * θ) (hN0 : 0 ≤ Nn)
    (hN : Nn ≤ (1 - ((1 - q') * θ) ^ kP) ^ P) :
    θr ^ k * Nn ≤ (qbar + (1 - qbar) * θ) ^ k * (1 - ((1 - qbar) * θ) ^ kP) ^ P := by
  sorry

/-- **Proposition 7.17(b), over the states.** Round states `ω` of a finite space have weights `w ω ≥ 0` summing to `1`,
and in each the premises of `held_state_le_g` hold with `q' ω`, `θ ω`, `θr ω`, `Nn ω`. Let `ρ0 = qbar + (1 − qbar)θ0`,
let `G` bound `g_P` on `[θ0, 1]` (its largest value there, `G_P`, is such a bound), and let the states with
`θ ω > θ0` have chance at most `s`. Then the escape chance `Σ_ω w ω θr ω^k Nn ω` is at most `ρ0^k + s (G − ρ0^k)^+`. -/
theorem held_escape_le {Ω : Type*} [Fintype Ω] (w q' θ θr Nn : Ω → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hq0 : ∀ ω, 0 ≤ q' ω) (hqq : ∀ ω, q' ω ≤ qbar) (hqb : qbar ≤ 1)
    (hθ0 : ∀ ω, 0 ≤ θ ω) (hθ1 : ∀ ω, θ ω ≤ 1) (hr0 : ∀ ω, 0 ≤ θr ω)
    (hr : ∀ ω, θr ω ≤ q' ω + (1 - q' ω) * θ ω) (hN0 : ∀ ω, 0 ≤ Nn ω)
    (hN : ∀ ω, Nn ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P)
    (hG : ∀ x, θ0 ≤ x → x ≤ 1 → (qbar + (1 - qbar) * x) ^ k * (1 - ((1 - qbar) * x) ^ kP) ^ P ≤ G)
    (hs : ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω ≤ s) :
    ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
      (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
  sorry

/-- **Proposition 7.17(b), the floor's form.** When `G ≥ ρ0^k` (here `r = ρ0^k`), the bound `r + s (G − r)^+` is
`s G + (1 − s) r`: the floor `s` becomes `s G_P`. -/
theorem held_floor_form (r s G : ℝ) (hG : r ≤ G) : r + s * max (G - r) 0 = s * G + (1 - s) * r := by
  sorry

/-! ## Proposition 8.7, part 2: the carried record, in the non-deliberate term only -/

noncomputable section RecordCarry

open Classical

variable {τ : Type} [Fintype τ]

/-- **Proposition 8.7, part 2, in the round, for a finite set of traces: the carried record enters the non-deliberate
term only.** One round: parties `ι`, exposures `e ≥ 0`, and an adversary holding a set `A` of at most `m ≤ n` parties.
Each party `p` outside `A` runs a changed configuration whose law `P p` on the traces of a unit of exposure is within
`K ≥ 0` of the certified law `P0 p` on every trace; the certified configuration's chance of the harm `H` is at most its
record `u p ≥ 0`, and the no-record bound `u0 ≥ 0` holds for the changed one (the premises of `record_carry`). A party
in `A` wants harm and is not drawn from the old law: its harm per unit of exposure, `d p`, is bounded only by the
deliberate charge `c = γ ῑ ≥ 0`. Then the round's harm, `Σ_{p∈A} d p e p + Σ_{p∉A} P_p(H) e p`, is at most the certified
hazard with the carried charge `min u0 (K u p)` in the non-deliberate term and the deliberate term `c Top_m(e)`
unchanged. -/
theorem record_carry_round {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (c K u0 : ℝ) (hc : 0 ≤ c) (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d : ι → ℝ) (hu : ∀ p, 0 ≤ u p)
    (he : ∀ p, 0 ≤ e p) (A : Finset ι) (hA : A.card ≤ m) (hd : ∀ p ∈ A, d p ≤ c)
    (P P0 : ι → τ → ℝ) (H : τ → Prop) (hK : ∀ p, p ∉ A → ∀ t, P p t ≤ K * P0 p t)
    (hrec : ∀ p, p ∉ A → prob (P0 p) H ≤ u p) (hnone : ∀ p, p ∉ A → prob (P p) H ≤ u0) :
    ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, prob (P p) H * e p ≤
      Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  sorry

end RecordCarry

end Veil.Levers

end
