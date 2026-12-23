/-
veil: release 57, negative controls for Veil.LastParts (Propositions 12.3(1), 12.21(3)(a), 12.21(5), and 12.22(1)).
STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/LastPartsControls.lean` repeats every statement word for word.
Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.LastParts
import Veil.WearOutControls

/-!
# Veil.LastPartsControls: what the premises of `Veil.LastParts` are for

- Proposition 12.3(1): `hasty_flow_misleads`, the flow must be of greatest value; `half_units`, and integral.
- Proposition 12.21(3)(a): `late_attained`, the bound with late findings is attained, over any number of lives;
  `hidden_draws_cost`, the draws whose findings are not out yet must count as past.
- Proposition 12.21(5): `without_domain_check`, a negative allotment credits the ledger; `worked_messages`, the text's
  four examples.
- Proposition 12.22(1): `stale_state_no_bound`, a gateway must refuse a state of an earlier round;
  `fork_spends_twice`, at `2Q − N` captured seats two signed states each spend the allowance; `unread_figures`, a seat
  must read; `seats_premises_met`, the premises can be met.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.LastPartsControls

/-! ### Findings that come late -/

/-- (definition) The coins of life `j` in the rounds before `t` are all `false`. -/
def quiet (j t : ℕ) : Set (ℕ × ℕ → Bool) := {ω | ∀ s < t, ω ∉ WearOutControls.heads s j}

/-- (helper) Its chance. -/
theorem quiet_chance (p : unitInterval) (j t : ℕ) :
    WearOutControls.coins p (quiet j t) = ENNReal.ofReal ((1 - (p : ℝ)) ^ t) := by
  sorry

/-- (helper) It is known once its rounds are past. -/
theorem quiet_known (j t n : ℕ) (h : t ≤ n) : MeasurableSet[WearOutControls.rounds n] (quiet j t) := by
  sorry

/-- (helper) The expected excess of a gateway that exceeds by `c` in every round, up to the round `m n`. -/
theorem quiet_total (p : unitInterval) (j : ℕ) (m : ℕ → ℕ) (c : ℝ) :
    ∫⁻ ω, ∑' n, ENNReal.ofReal ((quiet j (m n)).indicator (fun _ => c) ω) ∂(WearOutControls.coins p) =
      ENNReal.ofReal c * ∑' n, ENNReal.ofReal ((1 - (p : ℝ)) ^ m n) := by
  sorry

/-- (helper) A geometric sum in `[0, ∞]`. -/
theorem geom_total (p : unitInterval) (hp : 0 < (p : ℝ)) :
    ∑' n : ℕ, ENNReal.ofReal ((1 - (p : ℝ)) ^ n) = ENNReal.ofReal (1 / p) := by
  sorry

/-- **The bound of Proposition 12.21(3)(a) with late findings is attained, over any number `M` of lives.** Every
operator exceeds by `(g − 1) E` in every round until its gateway ends, and each round's excess is found, `d` rounds
late, by a coin of chance exactly `p` of its own. Every premise of `Veil.LastParts.late_excess_over_lives` holds, and
the expected excess is exactly `M (g − 1) E / p + M (g − 1) E d`. With `M = 1` it is the bound for one operator. -/
theorem late_attained (M : ℕ) (p : unitInterval) (hp : 0 < (p : ℝ)) (g E : ℝ) (hg : 1 ≤ g) (hE : 0 ≤ E) (d : ℕ) :
    ∃ (μ : Measure (ℕ × ℕ → Bool)) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ inferInstance)
      (up found : Fin M → ℕ → Set (ℕ × ℕ → Bool)) (x : Fin M → ℕ → (ℕ × ℕ → Bool) → ℝ),
      (∀ j, LastParts.LateAudit μ F (up j) (found j) (x j) g E p d 0) ∧
      ∫⁻ ω, ∑ j, ∑' n, ENNReal.ofReal (x j n ω) ∂μ =
        ENNReal.ofReal (M * (g - 1) * E / p + M * (g - 1) * E * d) := by
  sorry

/-- **Control: the draws whose findings are not out yet must count as past.** One coin decides the audits of `d + 1`
rounds in a row. Given all that an operator can know, which is every finding that has come out, each round's excess is
found with chance exactly `p`, and every other premise of `Veil.LastParts.late_excess` holds. The expected excess is
`(d + 1) (g − 1) E / p`, more than `(g − 1) E (1 / p + d)`. -/
theorem hidden_draws_cost (p : unitInterval) (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (g E : ℝ) (hg : 1 < g) (hE : 0 < E)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ (μ : Measure (ℕ × ℕ → Bool)) (_ : IsProbabilityMeasure μ) (K : Filtration ℕ inferInstance)
      (up found : ℕ → Set (ℕ × ℕ → Bool)) (x : ℕ → (ℕ × ℕ → Bool) → ℝ),
      LastParts.LateAudit μ K up found x g E p d d ∧
      ∫⁻ ω, ∑' n, ENNReal.ofReal (x n ω) ∂μ = ENNReal.ofReal ((d + 1) * ((g - 1) * E / p)) ∧
      (g - 1) * E / p + (g - 1) * E * d < (d + 1) * ((g - 1) * E / p) := by
  sorry

/-! ### Seats that read, and domain checks -/

/-- (definition) One party, one of the adversary's, a charge of one a unit. -/
def oneParty : Kernel.Params 1 := ⟨1, 1, fun _ => 0⟩

/-- (definition) A fresh ledger with an allowance of `1`. -/
def freshLedger : Kernel.State 1 := ⟨1, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩

/-- (definition) The round's opening: all of the allowance, at a cap of one. -/
def openAll : List (Kernel.Event 1) := [.newRound 1 1 fun _ => 1]

/-- (definition) The same round once the party has been admitted one unit. -/
def openAdmit : List (Kernel.Event 1) := [.newRound 1 1 fun _ => 1, .admit 0 1]

/-- (definition) The round opened otherwise: the same allotment at a cap of zero. -/
def openOther : List (Kernel.Event 1) := [.newRound 1 0 fun _ => 1]

/-- (helper) The kernel accepts the round. -/
theorem open_admit_run : ∃ s, Kernel.run oneParty freshLedger openAdmit = some s ∧ s.allot = 1 ∧ s.exp 0 = 1 := by
  sorry

/-- **Control: a gateway must refuse a state of an earlier round.** One seat, that reads and is not captured, has
signed one round, which spends the whole allowance `L₀ = 1/2` (one unit at a scale of `2`). Gateways act on that
signed state in every round. In every round the chance of a severe harm is within the state's allotment, and yet a
harm comes for certain. So signatures alone do not bound the chance: the state must be of the round it is used in. -/
theorem stale_state_no_bound :
    ∃ (P : Kernel.Params 1) (s₀ : Kernel.State 1) (l₀ l : List (Kernel.Event 1)) (S : ℕ → Set (ℕ × ℕ → Bool)),
      s₀.spent = 0 ∧ s₀.cap = 0 ∧ (∀ p, s₀.exp p = 0) ∧
      (∀ T, LastParts.Reads P s₀ (fun _ => l) (fun _ l' => l' = l₀ ∨ l' = l) T) ∧
      (∀ T, LastParts.Signed 1 1 (fun _ _ l' => l' = l₀ ∨ l' = l) T l₀ ∧
        LastParts.Signed 1 1 (fun _ _ l' => l' = l₀ ∨ l' = l) T l) ∧
      LastParts.opened l₀ = 1 ∧ LastParts.opened l = 1 ∧
      (∀ t, ∀ᵐ ω ∂(WearOutControls.coins WearOutControls.half),
        ((WearOutControls.coins WearOutControls.half)⟦S (t + 1)|WearOutControls.rounds t⟧) ω ≤
          LastParts.hazard P 2 (LastParts.stateOf P s₀ l) {0}) ∧
      (s₀.remaining : ℝ) / 2 = 1 / 2 ∧ WearOutControls.coins WearOutControls.half (⋃ t, S (t + 1)) = 1 := by
  sorry

/-- **Control: fewer than `2Q − N` seats captured.** For every `x ≤ N` with `x ≥ 2Q − N` there are `x` captured seats
such that, with every other seat reading, two states are signed of which neither extends the other. Each spends the
whole allowance, so together they spend it twice. -/
theorem fork_spends_twice (N Q x : ℕ) (hx : x ≤ N) (hQ : 2 * Q ≤ N + x) :
    ∃ (P : Kernel.Params 1) (s₀ : Kernel.State 1) (held : ℕ → ℕ → List (Kernel.Event 1))
      (signs : ℕ → ℕ → List (Kernel.Event 1) → Prop) (C : Finset ℕ) (l l' : List (Kernel.Event 1)),
      s₀.spent = 0 ∧ #C = x ∧ (∀ T, ∀ i, i ∉ C → LastParts.Reads P s₀ (held i) (signs i) T) ∧
      LastParts.Signed N Q signs 0 l ∧ LastParts.Signed N Q signs 0 l' ∧ ¬ l <+: l' ∧ ¬ l' <+: l ∧
      LastParts.opened l = 1 ∧ LastParts.opened l' = 1 ∧ s₀.remaining = 1 ∧
      (LastParts.stateOf P s₀ l).allot + (LastParts.stateOf P s₀ l').allot = 2 := by
  sorry

/-- **Control: a seat signs only what its own kernel accepts.** If the seats sign without it, a log is signed that
allots the allowance twice, and that the kernel refuses. -/
theorem unread_figures (N Q : ℕ) (hQ : Q ≤ N) :
    ∃ (P : Kernel.Params 1) (s₀ : Kernel.State 1) (l : List (Kernel.Event 1)),
      s₀.spent = 0 ∧ s₀.remaining = 1 ∧ LastParts.Signed N Q (fun _ _ l' => l' <+: l) 0 l ∧
      l = [.newRound 1 1 fun _ => 1, .newRound 1 1 fun _ => 1] ∧ Kernel.run P s₀ l = none := by
  sorry

/-- **Control: the check comes before the step.** A step that agrees with the kernel on every event of its domain,
here allotments of `0` or more, and computes the same formulas for a negative one, is credited by an allotment of
`−10`: from an allowance of `1` it then allots `11`. Behind the check the same sequence is refused. -/
theorem without_domain_check : ∃ (read : ℤ → Option (Kernel.Event 1))
    (impl : Kernel.State 1 → ℤ → Option (Kernel.State 1)),
    (∀ s r e, read r = some e → impl s r = Kernel.step oneParty s e) ∧
      (∃ s, LastParts.runOf impl freshLedger [-10, 11] = some s ∧ s.spent = 11) ∧ freshLedger.remaining = 1 ∧
      LastParts.runOf (LastParts.checkedStep read impl) freshLedger [-10, 11] = none := by
  sorry

/-- **The text's four examples are refused**, for three parties: a negative amount, a party out of range, a vector of
the wrong length, and a number written with a separator. -/
theorem worked_messages :
    LastParts.readMessage 3 (.admit ['1'] ['-', '5']) = none ∧
      LastParts.readMessage 3 (.admit ['3'] ['5']) = none ∧
      LastParts.readMessage 3 (.newRound ['6', '0'] ['4'] [['4'], ['4']]) = none ∧
      LastParts.readMessage 3 (.admit ['1'] ['1', ',', '0', '0', '0']) = none := by
  sorry

/-- (helper) A kernel's run goes on from the state it has reached. -/
theorem run_on {n : ℕ} (P : Kernel.Params n) : ∀ (l r : List (Kernel.Event n)) (s s₁ : Kernel.State n),
    Kernel.run P s l = some s₁ → Kernel.run P s (l ++ r) = Kernel.run P s₁ r := by
  sorry

/-- (definition) The log that opens the rounds `0` to `t`, each with its allotment `a` and a cap of zero. -/
def openings (n : ℕ) (a : ℕ → ℕ) : ℕ → List (Kernel.Event n)
  | 0 => [.newRound (a 0) 0 fun _ => 0]
  | t + 1 => openings n a t ++ [.newRound (a (t + 1)) 0 fun _ => 0]

/-- (helper) The kernel accepts it while the allotments are within the allowance. -/
theorem openings_run {n : ℕ} (P : Kernel.Params n) (s₀ : Kernel.State n) (a : ℕ → ℕ)
    (ha : ∀ T, ∑ t ∈ range T, a t ≤ s₀.remaining) (t : ℕ) : ∃ s, Kernel.run P s₀ (openings n a t) = some s ∧
      s.allot = a t ∧ s.remaining + ∑ i ∈ range (t + 1), a i = s₀.remaining ∧
      LastParts.opened (openings n a t) = t + 1 := by
  sorry

/-- **The premises of Proposition 12.22(1) on seats and gateways can be met, and the whole allowance can be spent.**
For any allotments that stay within the allowance, and any quorum `Q` of `N` seats with `N < 2Q`, there are seats that
read, and signed openings that allot exactly these. -/
theorem seats_premises_met (n N Q : ℕ) (hQ : Q ≤ N) (hN : N < 2 * Q) (P : Kernel.Params n) (s₀ : Kernel.State n)
    (a : ℕ → ℕ) (ha : ∀ T, ∑ t ∈ range T, a t ≤ s₀.remaining) :
    ∃ (held : ℕ → ℕ → List (Kernel.Event n)) (signs : ℕ → ℕ → List (Kernel.Event n) → Prop)
      (opening : ℕ → List (Kernel.Event n)), ∀ t, LastParts.ActsOnSigned P s₀ N Q held signs ∅ opening opening t ∧
        (LastParts.stateOf P s₀ (opening t)).allot = a t := by
  sorry

/-! ### Flows -/

/-- (definition) Obligation `0` can use either slot, obligation `1` only slot `0`. -/
def twoDuties : Fin 2 → Finset (Fin 2) := ![{0, 1}, {0}]

/-- (definition) The flow that gives slot `0` to obligation `0`, and stops there. -/
def hasty : LastParts.Node (Fin 2) (Fin 2) → LastParts.Node (Fin 2) (Fin 2) → ℕ
  | .inl (.inl ()), .inl (.inr i) => if i = 0 then 1 else 0
  | .inl (.inr i), .inr (.inl a) => if i = 0 ∧ a = 0 then 1 else 0
  | .inr (.inl a), .inr (.inr ()) => if a = 0 then 1 else 0
  | _, _ => 0

/-- **Control: the flow must be of greatest value.** Slot `0` is given to the obligation that could have used slot
`1`, and the flow stops at value one of two. Both obligations are reached, and they do not lack slots: an assignment
exists. -/
theorem hasty_flow_misleads : LastParts.IsFlow (LastParts.cap twoDuties) LastParts.source LastParts.sink hasty ∧
    LastParts.net hasty LastParts.source < Fintype.card (Fin 2) ∧
    (∀ i, LastParts.Reached (LastParts.cap twoDuties) hasty LastParts.source (LastParts.duty i)) ∧
    ¬ #((univ : Finset (Fin 2)).biUnion twoDuties) < #(univ : Finset (Fin 2)) ∧
    ∃ φ : Fin 2 → Fin 2, Function.Injective φ ∧ ∀ i, φ i ∈ twoDuties i := by
  sorry

/-- **Control: the flow must be integral.** Two obligations share two slots by halves. The flow has the greatest
value, two, and gives no obligation a slot of its own. -/
theorem half_units : ∃ x : Fin 2 → Fin 2 → ℝ, (∀ i a, 0 ≤ x i a ∧ x i a ≤ 1) ∧ (∀ i, ∑ a, x i a = 1) ∧
    (∀ a, ∑ i, x i a = 1) ∧ ∑ i, ∑ a, x i a = 2 ∧ ¬ ∃ i a, x i a = 1 := by
  sorry

end Veil.LastPartsControls
