/-
veil: thresholds under correlated entries and under turnover (Proposition 10.21 (c) and (e)). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Turnover.lean` repeats every definition and statement word for word.
The chance of an entry in each round, taken alone, does not decide whether a threshold is ever crossed. Parts (c) and
(e) of Proposition 10.21 are stated here in the package's conventions: rounds are a process of `Veil.Ledger` (a law on
the next outcome at each history), "given every history free of capture" is "at every reachable history along which no
capture has occurred", and the chance of a capture within `T` rounds is `Veil.harmWithin`.
A. A floor given the past (the step from histories to a survival bound, which the paper's proofs of Propositions 10.8,
10.19, 10.20 and 10.21 use). B. Part (c): a batch of `m*` units with chance at least `β t` given every history free of
capture. Control: a cause drawn once gives the same chance in every round, taken alone, and captures with chance `1/10`.
C. Part (e): the finite-seat replacement kernel. Each seat's term ends with chance `τ`; a seat whose term ends is
refilled by a unit that is harmful with chance `ε t`; seats move independently. Controls: replacements that are each
harmful with chance `1/2` given the past and never two at once; a threshold above the number of seats is never reached.
-/
import Mathlib
import Veil.Ledger
import Veil.Removal

open scoped BigOperators
open Filter Topology Finset

namespace Veil.Turnover

/-! ## A. A floor given the past -/

/-- (definition) The event `ev` has not occurred along the history `h` (newest outcome first): `ev h' x` is false at
every step. With captures as the events, `h` is a history free of capture. -/
def Free {α : Type} (ev : List α → α → Bool) : List α → Prop
  | [] => True
  | x :: h => Free ev h ∧ ev h x = false

/-- **A floor given the past bounds survival (Propositions 10.8(a), 10.20 and 10.21, the step from histories).** Let
the chance of the event in the next round be at least `q t ∈ [0, 1]` at every reachable history of length `t` along
which the event has not yet occurred. Then the chance that it does not occur within `T` rounds is at most
`∏_{t<T} (1 − q t)`. The floor is asked only on histories free of the event, and given the whole past: a floor on each
round's chance taken alone does not give the bound (`marginal_chance_not_enough`). -/
theorem floor_survival {α : Type} [Fintype α] (P : Veil.Process α) (ev : List α → α → Bool) (q : ℕ → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∀ t, q t ≤ 1)
    (hfloor : ∀ h, Veil.Reach P h → Free ev h → q h.length ≤ Veil.harmNext P ev h) (T : ℕ) :
    1 - Veil.harmWithin P ev T [] ≤ ∏ t ∈ range T, (1 - q t) := by
  sorry

/-- **A floor whose sum diverges makes the event certain.** Under the premises of `floor_survival`, if `∑ q t`
diverges, the chance of the event within `T` rounds tends to one. -/
theorem floor_certain {α : Type} [Fintype α] (P : Veil.Process α) (ev : List α → α → Bool) (q : ℕ → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∀ t, q t ≤ 1)
    (hfloor : ∀ h, Veil.Reach P h → Free ev h → q h.length ≤ Veil.harmNext P ev h)
    (hdiv : ¬ Summable q) :
    Tendsto (fun T => Veil.harmWithin P ev T []) atTop (𝓝 1) := by
  sorry

/-! ## B. Proposition 10.21(c): correlated entries -/

/-- **Proposition 10.21(c), correlated entries (repaired).** Let `batch h x` say that in the round extending `h` by `x`
one cause makes `m*` harmful units at once, which captures the function whatever the state and whatever the rate at
which terms end. If, given every history free of capture, a batch arrives in round `t` with chance at least
`β t ∈ [0, 1]`, the chance of no capture within `T` rounds is at most `∏_{t<T} (1 − β t)`; and if `∑ β t` diverges, a
capture is certain. With `β t = b_t / m*` this is the paper's claim, under the premise it needs. -/
theorem correlated_entries {α : Type} [Fintype α] (P : Veil.Process α) (batch : List α → α → Bool) (β : ℕ → ℝ)
    (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    (hfloor : ∀ h, Veil.Reach P h → Free batch h → β h.length ≤ Veil.harmNext P batch h) :
    (∀ T, 1 - Veil.harmWithin P batch T [] ≤ ∏ t ∈ range T, (1 - β t)) ∧
      (¬ Summable β → Tendsto (fun T => Veil.harmWithin P batch T []) atTop (𝓝 1)) := by
  sorry

/-- **Control for Proposition 10.21(c): each round's chance, taken alone, is not enough.** There is a process on
`Bool` (`true`: a batch of `m*` units enters) in which a batch enters in every round with chance exactly `1/10`
(the expected number of batches in the first `t + 1` rounds exceeds that in the first `t` by `1/10`, so the expected
entries `∑ b_t` diverge), and the chance of a capture within `T` rounds is `1/10` for every `T ≥ 1`: the cause is
drawn once. So "`Pr(B_t = m*) = b_t/m*` and `∑ b_t = ∞`" does not make a capture certain. -/
theorem marginal_chance_not_enough :
    ∃ P : Veil.Process Bool,
      (∀ t : ℕ, Veil.expTotal P.law (fun _ x => if x = true then (1 : ℝ) else 0) (t + 1) [] -
          Veil.expTotal P.law (fun _ x => if x = true then (1 : ℝ) else 0) t [] = 1 / 10) ∧
        ∀ T : ℕ, 1 ≤ T → Veil.harmWithin P (fun _ x => x) T [] = 1 / 10 := by
  sorry

/-! ## C. Proposition 10.21(e): turnover refills, on finitely many seats -/

/-- (definition) One seat. `cur` says whether a harmful unit holds it now and `nxt` whether one holds it after the
round. The term ends with chance `τ`; a seat whose term ends is refilled by a unit that is harmful with chance `ε`. So
a seat held by a harmful unit is held by one next round with chance `1 − τ + τ ε`, and any other seat with chance
`τ ε`. -/
noncomputable def seatNext (τ ε : ℝ) (cur nxt : Bool) : ℝ :=
  if nxt = true then (if cur = true then 1 - τ + τ * ε else τ * ε)
  else (if cur = true then τ * (1 - ε) else 1 - τ * ε)

/-- (definition) The replacement kernel on `n` seats: seats move independently, each by `seatNext`. A state
`σ : Fin n → Bool` says which seats harmful units hold. -/
noncomputable def seatsNext {n : ℕ} (τ ε : ℝ) (σ σ' : Fin n → Bool) : ℝ :=
  ∏ i, seatNext τ ε (σ i) (σ' i)

/-- (definition) The number of seats that harmful units hold. -/
def harmfulCount {n : ℕ} (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => σ i = true).card

/-- (definition) The seats' state after the history `h` (newest outcome first), from the state `σ₀` at the start. -/
def cur {n : ℕ} (σ₀ : Fin n → Bool) : List (Fin n → Bool) → (Fin n → Bool)
  | [] => σ₀
  | x :: _ => x

/-- (definition) The chance that a given seat is held by a harmful unit after `t` rounds, from no harmful unit:
`p 0 = 0`, `p (t + 1) = (1 − τ) p t + τ ε t`. -/
noncomputable def seatChance (τ : ℝ) (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - τ) * seatChance τ ε t + τ * ε t

/-- **The replacement kernel is a law.** For `τ, ε ∈ [0, 1]` and every state, the chances of the next states are
nonnegative and sum to one. -/
theorem seatsNext_law {n : ℕ} (τ ε : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (σ : Fin n → Bool) :
    (∀ σ', 0 ≤ seatsNext τ ε σ σ') ∧ ∑ σ', seatsNext τ ε σ σ' = 1 := by
  sorry

/-- **A process with the replacement kernel exists.** For `τ ∈ [0, 1]`, chances `ε t ∈ [0, 1]` and any state at the
start, some process on the states of `n` seats has the kernel as its law at every history. So the premise `hlaw` of the
theorems below can hold. -/
theorem turnover_process_exists {n : ℕ} (σ₀ : Fin n → Bool) (τ : ℝ) (ε : ℕ → ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hε0 : ∀ t, 0 ≤ ε t) (hε1 : ∀ t, ε t ≤ 1) :
    ∃ P : Veil.Process (Fin n → Bool), ∀ h x, P.law h x = seatsNext τ (ε h.length) (cur σ₀ h) x := by
  sorry

/-- **Proposition 10.21(e), the floor of one round.** For `τ, ε ∈ [0, 1]`, a threshold `m ≤ n` and every state `σ` of
the `n` seats, the chance that at least `m` seats are held by harmful units after the round is at least `(τ ε)^m`:
whatever the state, `m` given seats all turn over to harmful units with at least that chance. -/
theorem capture_floor {n : ℕ} (τ ε : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (m : ℕ)
    (hm : m ≤ n) (σ : Fin n → Bool) :
    (τ * ε) ^ m ≤ ∑ σ' : Fin n → Bool, if m ≤ harmfulCount σ' then seatsNext τ ε σ σ' else 0 := by
  sorry

/-- **Proposition 10.21(e), turnover refills (repaired).** Let `n` seats follow the replacement kernel with ending
chance `τ ∈ (0, 1]` and replacements harmful with chance `ε t ∈ [0, 1]` in round `t`, from any state, and let the
function be captured once `m ≤ n` seats are held by harmful units at once. Then the chance of no capture within `T`
rounds is at most `∏_{t<T} (1 − (τ ε t)^m)`, and if `∑ (ε t)^m` diverges, as it does for a constant `ε > 0`, a capture
is certain. -/
theorem turnover_capture_certain {n : ℕ} (P : Veil.Process (Fin n → Bool)) (σ₀ : Fin n → Bool) (τ : ℝ)
    (ε : ℕ → ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hε0 : ∀ t, 0 ≤ ε t) (hε1 : ∀ t, ε t ≤ 1)
    (hlaw : ∀ h x, P.law h x = seatsNext τ (ε h.length) (cur σ₀ h) x) (m : ℕ) (hm : m ≤ n) :
    (∀ T, 1 - Veil.harmWithin P (fun _ x => decide (m ≤ harmfulCount x)) T [] ≤
        ∏ t ∈ range T, (1 - (τ * ε t) ^ m)) ∧
      (¬ Summable (fun t => ε t ^ m) →
        Tendsto (fun T => Veil.harmWithin P (fun _ x => decide (m ≤ harmfulCount x)) T []) atTop (𝓝 1)) := by
  sorry

/-- **Proposition 10.21(e), the bound from no harmful unit.** Under the replacement kernel from the state with no
harmful unit, with `τ ∈ [0, 1]` and `ε t ∈ [0, 1]`, the chance of a capture at threshold `m` within `T` rounds is at
most `C(n, m) ∑_{t<T} p_{t+1}^m`, with `p` the chance `seatChance` that a given seat is held by a harmful unit: each of
the `C(n, m)` sets of `m` seats is all harmful after round `t` with chance `p_{t+1}^m`, since seats move
independently. -/
theorem turnover_capture_le {n : ℕ} (P : Veil.Process (Fin n → Bool)) (τ : ℝ) (ε : ℕ → ℝ) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hε0 : ∀ t, 0 ≤ ε t) (hε1 : ∀ t, ε t ≤ 1)
    (hlaw : ∀ h x, P.law h x = seatsNext τ (ε h.length) (cur (fun _ => false) h) x) (m T : ℕ) :
    Veil.harmWithin P (fun _ x => decide (m ≤ harmfulCount x)) T [] ≤
      (n.choose m : ℝ) * ∑ t ∈ range T, seatChance τ ε (t + 1) ^ m := by
  sorry

/-- **Proposition 10.21(e), the closed form.** For `τ ∈ [0, 1]` and `ε t ≥ 0`,
`∑_{t<T} p_{t+1}^m ≤ ∑_{t<T} (ε t)^m`. With `turnover_capture_le`, the chance of a capture ever is at most
`C(n, m) ∑_t (ε t)^m`: finite, and small after enough rounds, exactly when the chance that a replacement is harmful
falls fast enough that `∑ (ε t)^m` converges. -/
theorem seatChance_pow_sum_le (τ : ℝ) (ε : ℕ → ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hε0 : ∀ t, 0 ≤ ε t) (m T : ℕ) :
    ∑ t ∈ range T, seatChance τ ε (t + 1) ^ m ≤ ∑ t ∈ range T, ε t ^ m := by
  sorry

/-- **Control for Proposition 10.21(e): the chance of each replacement is not enough.** There is a process on two seats
in which, given every history, each seat's new holder is harmful with chance `1/2` and the expected number of harmful
holders is `1` in every round (so `b = τ n_L ε₀ = 1` with `τ = 1`, `n_L = 2`, `ε₀ = 1/2`), and two harmful units never
hold seats at once: the chance of a capture at threshold `2` within `T` rounds is `0` for every `T`. A part (e) that
asks only for the chance of each replacement fails; the kernel above also asks that seats move independently. -/
theorem replacement_chance_not_enough :
    ∃ P : Veil.Process (Fin 2 → Bool),
      (∀ (h : List (Fin 2 → Bool)) (i : Fin 2), ∑ x, P.law h x * (if x i = true then (1 : ℝ) else 0) = 1 / 2) ∧
        (∀ h : List (Fin 2 → Bool), ∑ x, P.law h x * (harmfulCount x : ℝ) = 1) ∧
        ∀ T : ℕ, Veil.harmWithin P (fun _ x => decide (2 ≤ harmfulCount x)) T [] = 0 := by
  sorry

/-- **Control for Proposition 10.21(e): a threshold above the number of seats.** If `m > n`, no process on the states
of `n` seats ever has `m` of them held by harmful units: the chance of a capture is `0` from every history. So part
(e) needs `m* ≤ n_L`. -/
theorem no_capture_above_seats {n : ℕ} (P : Veil.Process (Fin n → Bool)) (m : ℕ) (hm : n < m) (T : ℕ)
    (h : List (Fin n → Bool)) :
    Veil.harmWithin P (fun _ x => decide (m ≤ harmfulCount x)) T h = 0 := by
  sorry

/-- **The worked turnover (Section 10, "What the lines cost the honest").** With `20` seats, terms that end with
chance `1/100` a round and replacements harmful with chance `1/10000`, the count of harmful holders moves from `0` to
`0` with chance `P00`, from `0` to `1` with `P01`, from `1` to `0` with `P10` and from `1` to `1` with `P11` below, and
otherwise two or more hold seats at once. The mean numbers of rounds `T0` (from none) and `T1` (from one) until two
harmful units hold seats at once solve `T0 = 1 + P00 T0 + P01 T1` and `T1 = 1 + P10 T0 + P11 T1`, and `T0` is
`2.65 × 10⁷` to three figures. -/
theorem worked_turnover (T0 T1 : ℝ)
    (h0 : T0 = 1 + (1 - 1 / 10 ^ 6 : ℝ) ^ 20 * T0 + 20 * (1 / 10 ^ 6) * (1 - 1 / 10 ^ 6 : ℝ) ^ 19 * T1)
    (h1 : T1 = 1 + (1 / 100 * (1 - 1 / 10 ^ 4)) * (1 - 1 / 10 ^ 6 : ℝ) ^ 19 * T0 +
      ((1 - 1 / 100 * (1 - 1 / 10 ^ 4)) * (1 - 1 / 10 ^ 6 : ℝ) ^ 19 +
        (1 / 100 * (1 - 1 / 10 ^ 4)) * (19 * (1 / 10 ^ 6) * (1 - 1 / 10 ^ 6 : ℝ) ^ 18)) * T1) :
    |T0 - 26548000| ≤ 50000 := by
  sorry

end Veil.Turnover
