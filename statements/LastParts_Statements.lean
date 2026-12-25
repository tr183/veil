/-
veil: release 57, numbered results of Section 12 that were still in part (Propositions 12.3(1), 12.21(3)(a), 12.21(5),
and 12.22(1)). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/LastParts.lean` repeats every statement word for word.
Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Bottleneck
import Veil.JointDraws
import Veil.Kernel
import Veil.KernelCases
import Veil.KernelLimits
import Veil.LedgerSpace
import Veil.Panels3
import Veil.Substitution

/-!
# Veil.LastParts: numbered results of Section 12 that were still in part

1. Proposition 12.3(1), "a maximum flow finds the assignment or a set that fails". `augment` and `greatest_flow`, for
   any finite network with whole capacities; `max_flow_finds` and `assignment_iff_value`, for obligations and slots.
2. Proposition 12.21(3)(a), an excess with a finding that comes up to `d` rounds after its round. `late_excess` (from
   `late_excess_le`), `late_excess_harm`, `late_excess_over_lives`; and `late_excess_hidden`, what is left if a draw
   counts as past only once its finding is out.
3. Proposition 12.21(5), domain checks before the step. `domain_checked`, for any step function; `checked_kernel`,
   `checked_limits`, and `checked_cases`, for the kernels of Section 12.4 with their four properties; `message_checked`
   and `event_read`, for messages whose numbers are text.
4. Proposition 12.22(1), seats that read. `signed_one_run`, `acted_within_allowance`, `acted_covered`, and
   `seats_that_read`, the bound of Theorem 5.1. Two things that the text leaves unsaid are premises here: a seat signs
   the states of one log that only grows, so it signs no two conflicting ones; and a gateway acts in a round only on
   states of that round. `extracted_one_run`, the remark after part 2: extracted openings that are steps of the kernel
   are one run of it.

`Veil.LastPartsControls` shows what the premises are for, and that the bounds of 2 are attained.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.LastParts

/-! ### 1. A maximum flow finds the assignment or a set that fails (Proposition 12.3(1)) -/

section Flow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- (definition) An integral flow from `s` to `t` within the capacities `c`: `f u v` units go from `u` to `v`. -/
structure IsFlow (c : V → V → ℕ) (s t : V) (f : V → V → ℕ) : Prop where
  within : ∀ u v, f u v ≤ c u v
  keeps : ∀ v, v ≠ s → v ≠ t → ∑ u, f u v = ∑ w, f v w

/-- (definition) What leaves `v` less what enters it. At the source it is the value of the flow. -/
def net (f : V → V → ℕ) (v : V) : ℤ := ∑ w, (f v w : ℤ) - ∑ u, (f u v : ℤ)

/-- (definition) An edge of the residual network of `f`: a further unit can go from `u` to `v`, or a unit that goes
from `v` to `u` can be taken back. -/
def Residual (c f : V → V → ℕ) (u v : V) : Prop := f u v < c u v ∨ 0 < f v u

/-- (definition) `v` is reached from `s` in the residual network in `k` steps. -/
def ReachedIn (c f : V → V → ℕ) (s : V) : ℕ → V → Prop
  | 0, v => v = s
  | k + 1, v => ∃ u, ReachedIn c f s k u ∧ Residual c f u v

/-- (definition) `v` is reached from `s` in the residual network. -/
def Reached (c f : V → V → ℕ) (s v : V) : Prop := ∃ k, ReachedIn c f s k v

/-- (helper) One more unit from `u` to `v`. -/
theorem net_add (f : V → V → ℕ) (u v : V) (w : V) :
    net (fun x y => if x = u ∧ y = v then f x y + 1 else f x y) w =
      net f w + (if w = u then 1 else 0) - (if w = v then 1 else 0) := by
  sorry

/-- (helper) One unit from `u` to `v` taken back. -/
theorem net_sub (f : V → V → ℕ) (u v : V) (hf : 0 < f u v) (w : V) :
    net (fun x y => if x = u ∧ y = v then f x y - 1 else f x y) w =
      net f w - (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
  sorry

/-- (helper) Along a shortest way from the source to `v` one more unit can be sent, and no edge is touched that has an
end the way has not reached. -/
theorem push_along (c f : V → V → ℕ) (s : V) (hf : ∀ u v, f u v ≤ c u v) : ∀ k v, ReachedIn c f s k v →
    (∀ j < k, ¬ ReachedIn c f s j v) → ∃ g : V → V → ℕ, (∀ x y, g x y ≤ c x y) ∧
      (∀ w, net g w = net f w + (if w = s then 1 else 0) - (if w = v then 1 else 0)) ∧
      ∀ x y, (∀ j ≤ k, ¬ ReachedIn c f s j x) ∨ (∀ j ≤ k, ¬ ReachedIn c f s j y) → g x y = f x y := by
  sorry

omit [DecidableEq V] in
/-- (helper) What is kept at a node, as a net of zero. -/
theorem keeps_iff (f : V → V → ℕ) (v : V) : ∑ u, f u v = ∑ w, f v w ↔ net f v = 0 := by
  sorry

/-- **A way to the sink makes the flow greater by one.** If the sink is reached from the source in the residual
network, there is an integral flow whose value is greater by one. So a flow can be improved step by step until the
sink is no longer reached. -/
theorem augment (c f : V → V → ℕ) (s t : V) (hst : s ≠ t) (hf : IsFlow c s t f) (h : Reached c f s t) :
    ∃ g, IsFlow c s t g ∧ net g s = net f s + 1 := by
  sorry

/-- **An integral flow of greatest value exists**, on every finite network with whole capacities, and in its residual
network the sink is not reached. -/
theorem greatest_flow (c : V → V → ℕ) (s t : V) (hst : s ≠ t) :
    ∃ f, IsFlow c s t f ∧ (∀ g, IsFlow c s t g → net g s ≤ net f s) ∧ ¬ Reached c f s t := by
  sorry

end Flow

section Slots

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

/-- (definition) The nodes of the network: the source and the obligations on one side, the slots and the sink on the
other. -/
abbrev Node (ι α : Type*) := (Unit ⊕ ι) ⊕ (α ⊕ Unit)

/-- (definition) The source. -/
abbrev source : Node ι α := .inl (.inl ())

/-- (definition) The obligation `i`. -/
abbrev duty (i : ι) : Node ι α := .inl (.inr i)

/-- (definition) The slot `a`. -/
abbrev slot (a : α) : Node ι α := .inr (.inl a)

/-- (definition) The sink. -/
abbrev sink : Node ι α := .inr (.inr ())

/-- (definition) The capacities: one from the source to every obligation, one from an obligation to every slot that
can serve it, one from every slot to the sink, and none elsewhere. -/
def cap (E : ι → Finset α) : Node ι α → Node ι α → ℕ
  | .inl (.inl ()), .inl (.inr _) => 1
  | .inl (.inr i), .inr (.inl a) => if a ∈ E i then 1 else 0
  | .inr (.inl _), .inr (.inr ()) => 1
  | _, _ => 0

omit [DecidableEq ι] in
/-- (helper) What a flow of this network keeps, node by node, and its value. -/
theorem flow_facts (E : ι → Finset α) (f : Node ι α → Node ι α → ℕ) (hf : IsFlow (cap E) source sink f) :
    (∀ i, f source (duty i) ≤ 1) ∧ (∀ i a, 0 < f (duty i) (slot a) → a ∈ E i) ∧ (∀ a, f (slot a) sink ≤ 1) ∧
      (∀ i, ∑ a, f (duty i) (slot a) = f source (duty i)) ∧ (∀ a, ∑ i, f (duty i) (slot a) = f (slot a) sink) ∧
      net f source = ∑ i, (f source (duty i) : ℤ) := by
  sorry

/-- **Proposition 12.3(1), "a maximum flow finds the assignment or a set that fails".** `E i` is the set of slots that
can serve the obligation `i`, and `f` an integral flow of greatest value in the network of `cap`. Either its value is
the number of obligations, and the slots it sends their units to give every obligation a slot of its own among those
that can serve it. Or its value is less, and the set `R` of the obligations reached from the source in its residual
network has fewer than `|R|` slots in all. -/
theorem max_flow_finds (E : ι → Finset α) (f : Node ι α → Node ι α → ℕ) (hf : IsFlow (cap E) source sink f)
    (hmax : ∀ g, IsFlow (cap E) source sink g → net g source ≤ net f source) (R : Finset ι)
    (hR : ∀ i, i ∈ R ↔ Reached (cap E) f source (duty i)) :
    (net f source = Fintype.card ι ∧ ∃ φ : ι → α, Function.Injective φ ∧ ∀ i, φ i ∈ E i ∧ f (duty i) (slot (φ i)) = 1) ∨
      (net f source < Fintype.card ι ∧ #(R.biUnion E) < #R) := by
  sorry

/-- **The value decides.** Every obligation can be given its own slot exactly when an integral flow of greatest value
has the number of the obligations as its value (Proposition 12.3(1), with Hall's theorem,
`Veil.Panels3.slots_assignable_iff`). -/
theorem assignment_iff_value (E : ι → Finset α) (f : Node ι α → Node ι α → ℕ) (hf : IsFlow (cap E) source sink f)
    (hmax : ∀ g, IsFlow (cap E) source sink g → net g source ≤ net f source) :
    (∃ φ : ι → α, Function.Injective φ ∧ ∀ i, φ i ∈ E i) ↔ net f source = Fintype.card ι := by
  sorry

end Slots

/-! ### 2. An excess whose finding comes late (Proposition 12.21(3)(a)) -/

section Late

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

omit mΩ in
/-- (helper) If a finding ends the gateway at most `d` rounds after its own round, then after the first round whose
excess is found the gateway runs at most `d` rounds more, each with at most `c` in excess. -/
theorem rounds_after_finding (up excess found : ℕ → Set Ω) (z : ℕ → Ω → ℝ≥0∞) (c : ℝ≥0∞) (d : ℕ)
    (hz : ∀ n ω, z n ω ≤ c)
    (hend : ∀ n k ω, ω ∈ up n → ω ∈ excess n → ω ∈ found n → n + d < k → ω ∉ up k) (ω : Ω) :
    ∑' n, (up n ∩ excess n ∩ (Substitution.clear up excess found n)ᶜ).indicator (z n) ω ≤ d * c := by
  sorry

/-- **An excess whose finding comes late.** Before round `n` stands the past `F n`, which holds the draws for all
earlier rounds. In each round the operator may exceed (`excess n`), by at most `c`. Given every past in which it does
so and no earlier excess has been drawn to be found, the round's excess is found with chance at least `r`; and a
finding ends the gateway at most `d` rounds after its own round. Then the expected excess over all time is at most
`c / r + d c`: the rounds with an excess, up to and including the first whose excess will be found, number at most
`1 / r` on average, and at most `d` rounds follow. -/
theorem late_excess_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (up excess found : ℕ → Set Ω)
    (z : ℕ → Ω → ℝ≥0∞) (hup : ∀ n, MeasurableSet[F n] (up n)) (hexc : ∀ n, MeasurableSet[F n] (excess n))
    (hfound : ∀ n, MeasurableSet[F (n + 1)] (found n)) {r : ℝ} (hr : 0 < r) (c : ℝ≥0∞) (d : ℕ)
    (hz : ∀ n ω, z n ω ≤ c) (honly : ∀ n ω, ω ∉ up n ∩ excess n → z n ω = 0)
    (hcheck : ∀ n, ∀ᵐ ω ∂μ, ω ∈ up n ∩ excess n ∩ Substitution.clear up excess found n → r ≤ (μ⟦found n|F n⟧) ω)
    (hend : ∀ n k ω, ω ∈ up n → ω ∈ excess n → ω ∈ found n → n + d < k → ω ∉ up k) :
    ∫⁻ ω, ∑' n, z n ω ∂μ ≤ c / ENNReal.ofReal r + d * c := by
  sorry

/-- (helper) In real numbers. -/
theorem late_bound_real (g E r : ℝ) (d : ℕ) (hg : 1 ≤ g) (hE : 0 ≤ E) (hr : 0 < r) :
    ENNReal.ofReal ((g - 1) * E) / ENNReal.ofReal r + d * ENNReal.ofReal ((g - 1) * E) =
      ENNReal.ofReal ((g - 1) * E / r + (g - 1) * E * d) := by
  sorry

/-- (definition) An operator that is audited, with findings that come late. Before round `n` stands the past `F n`. The
gateway still runs in the round on the event `up n`, and `x n` is the round's excess, what runs in it beyond what the
kernel admitted. Both are settled by that past, in any way: the operator may use all of it. `found n` is the event that
the audit of round `n` finds its excess, whenever the finding comes out.
- `drawn`: the past before round `n + s + 1` holds the draw for round `n`. With `s = 0` every past holds the draws for
  all rounds before it, those whose finding is not out yet included.
- `governor`: a round's excess is at most `(g − 1) E`; `down`: a gateway that has ended runs none.
- `check`: given every past in which the gateway runs an excess, it is found with chance at least `r`.
- `ends`: a finding ends the gateway at most `d` rounds after the round it is about. -/
structure LateAudit (μ : Measure Ω) (F : Filtration ℕ mΩ) (up found : ℕ → Set Ω) (x : ℕ → Ω → ℝ) (g E r : ℝ)
    (d s : ℕ) : Prop where
  ceiling : 1 ≤ g
  admitted : 0 ≤ E
  rate : 0 < r
  running : ∀ n, MeasurableSet[F n] (up n)
  chosen : ∀ n, Measurable[F n] (x n)
  drawn : ∀ n, MeasurableSet[F (n + s + 1)] (found n)
  governor : ∀ n ω, x n ω ≤ (g - 1) * E
  down : ∀ n ω, ω ∉ up n → x n ω ≤ 0
  check : ∀ n, ∀ᵐ ω ∂μ, ω ∈ up n → 0 < x n ω → r ≤ (μ⟦found n|F n⟧) ω
  ends : ∀ n k ω, ω ∈ up n → 0 < x n ω → ω ∈ found n → n + d < k → ω ∉ up k

/-- **Proposition 12.21(3)(a), whole.** Whichever rounds the operator exceeds in, its expected excess over all time is
at most `(g − 1) E / r`, and at most `(g − 1) E d` more where the finding on a round's excess can come up to `d`
rounds after that round. What is asked of a late finding is that it is decided by the draw of its own round, with
chance at least `r` given all that came before that draw, the draws for the rounds before included (`s = 0` in
`LateAudit`), and that it ends the gateway at most `d` rounds later. The operator need not know any draw, and the
bound holds even if it knows them all. The draws may themselves be made late, if they are made in the order of the
rounds: `F n` is then all that comes before the draw for round `n`. The bound is attained
(`Veil.LastPartsControls.late_attained`). -/
theorem late_excess [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (up found : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (g E r : ℝ) (d : ℕ) (h : LateAudit μ F up found x g E r d 0) :
    ∫⁻ ω, ∑' n, ENNReal.ofReal (x n ω) ∂μ ≤ ENNReal.ofReal ((g - 1) * E / r + (g - 1) * E * d) := by
  sorry

/-- **The chance of a severe harm through that excess, ever (Proposition 12.21(3), its last sentence).** If, given
every past, a round's excess does severe harm with chance at most `γ` times its size, a severe harm ever comes through
one with chance at most `γ (g − 1) E (1 / r + d)`. This is the charge that Section 12 makes once for each deposit that
backs a gateway operator's identity ("What audits buy"). -/
theorem late_excess_harm [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (up found harm : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (g E r γ : ℝ) (d : ℕ) (h : LateAudit μ F up found x g E r d 0) (hγ : 0 ≤ γ) (hharm : ∀ n, MeasurableSet (harm n))
    (hrisk : ∀ n, ∀ᵐ ω ∂μ, ω ∈ up n → 0 < x n ω → (μ⟦harm n|F n⟧) ω ≤ γ * x n ω) :
    μ (⋃ n, up n ∩ {ω | 0 < x n ω} ∩ harm n) ≤ ENNReal.ofReal (γ * ((g - 1) * E / r + (g - 1) * E * d)) := by
  sorry

/-- **Over `M` lives (Section S5.13(2)).** `M` operators' lives, each audited as in `late_excess`, that may overlap
and depend on one another in any way. The excess of all of them over all time is on average at most `M (g − 1) E / r`,
and at most `M (g − 1) E d` more where a finding can come up to `d` rounds after its round. -/
theorem late_excess_over_lives [IsProbabilityMeasure μ] (M : ℕ) (F : Fin M → Filtration ℕ mΩ)
    (up found : Fin M → ℕ → Set Ω) (x : Fin M → ℕ → Ω → ℝ) (g E r : ℝ) (d : ℕ)
    (h : ∀ j, LateAudit μ (F j) (up j) (found j) (x j) g E r d 0) :
    ∫⁻ ω, ∑ j, ∑' n, ENNReal.ofReal (x j n ω) ∂μ ≤
      ENNReal.ofReal (M * (g - 1) * E / r + M * (g - 1) * E * d) := by
  sorry

/-- **If a draw counts as past only once its finding is out, the bound is another one.** Let the chance `r` be given
only the past in which a draw shows `d` rounds late (`s = d` in `LateAudit`), which is all that an operator knows.
Then the expected excess over all time is at most `(d + 1) (g − 1) E / r`: each class of rounds `d + 1` apart keeps
the bound of a finding at once. That is attained too (`Veil.LastPartsControls.hidden_draws_cost`), and for `d ≥ 1` and
`r < 1` it is more than `(g − 1) E (1 / r + d)`. -/
theorem late_excess_hidden [IsProbabilityMeasure μ] (K : Filtration ℕ mΩ) (up found : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (g E r : ℝ) (d : ℕ) (h : LateAudit μ K up found x g E r d d) :
    ∫⁻ ω, ∑' n, ENNReal.ofReal (x n ω) ∂μ ≤ ENNReal.ofReal ((d + 1) * ((g - 1) * E / r)) := by
  sorry

end Late

/-! ### 3. Domain checks before the step (Proposition 12.21(5)) -/

section Domain

variable {σ ε R : Type*}

/-- (definition) The run of a step function over a sequence of events: it stops at the first refusal. -/
def runOf (st : σ → ε → Option σ) : σ → List ε → Option σ
  | s, [] => some s
  | s, e :: es => (st s e).bind fun s' => runOf st s' es

/-- (definition) The step behind its domain check. `read r` is the event of the kernel's domain that the message `r`
stands for, and `none` if it stands for none; such a message is refused before the step `impl` sees it. -/
def checkedStep (read : R → Option ε) (impl : σ → R → Option σ) (s : σ) (r : R) : Option σ :=
  if (read r).isSome then impl s r else none

/-- **Domain checks before the step, for any step function (Proposition 12.21(5)).** Let the step `impl` compute the
proved function `st` on every message that stands for an event of the domain; of the others nothing is asked. Behind
the check, it accepts a sequence of messages, and ends in the state `s'`, exactly when every one of them stands for an
event of the domain and the proved function accepts these events and ends in `s'`. -/
theorem domain_checked (st : σ → ε → Option σ) (read : R → Option ε) (impl : σ → R → Option σ)
    (himpl : ∀ s r e, read r = some e → impl s r = st s e) (rs : List R) (s s' : σ) :
    runOf (checkedStep read impl) s rs = some s' ↔
      ∃ es : List ε, rs.map read = es.map some ∧ runOf st s es = some s' := by
  sorry

variable {n : ℕ}

/-- (helper) The run of `Veil.Kernel`. -/
theorem run_kernel (P : Kernel.Params n) (es : List (Kernel.Event n)) (s : Kernel.State n) :
    runOf (Kernel.step P) s es = Kernel.run P s es := by
  sorry

/-- (helper) The run of `Veil.KernelLimits`. -/
theorem run_limits (P : Kernel.Params n) (es : List (KernelLimits.Event n)) (s : KernelLimits.State n) :
    runOf (KernelLimits.step P) s es = KernelLimits.run P s es := by
  sorry

/-- (helper) The run of `Veil.KernelCases`. -/
theorem run_cases (P : KernelCases.Params n) (es : List (KernelCases.Event n)) (s : KernelCases.State n) :
    runOf (KernelCases.step P) s es = KernelCases.run P s es := by
  sorry

/-- (helper) A message whose event the kernel refuses is refused. -/
theorem checked_refuses (st : σ → ε → Option σ) (read : R → Option ε) (impl : σ → R → Option σ)
    (himpl : ∀ s r e, read r = some e → impl s r = st s e) (s : σ) (r : R) (e : ε) (hr : read r = some e)
    (h : st s e = none) : checkedStep read impl s r = none := by
  sorry

/-- **Proposition 12.21(5), for the kernel of Section 12.4 (`Veil.Kernel`).** Let a step that computes the kernel's
function on the events of its domain stand behind the check, and let it accept the messages `rs` from a fresh ledger.
Then they are a sequence of events that the kernel accepts, and the four properties hold: conservation, with at most
the allowance allotted in all; the cap within the allotment; cover, for any `m` parties; and holds and exits, since
the check and the step refuse new work and exit for a held party, and new work for a party that has exited. -/
theorem checked_kernel (P : Kernel.Params n) (read : R → Option (Kernel.Event n))
    (impl : Kernel.State n → R → Option (Kernel.State n))
    (himpl : ∀ s r e, read r = some e → impl s r = Kernel.step P s e) (s₀ s : Kernel.State n) (h0 : s₀.spent = 0)
    (hcap : s₀.cap = 0) (hexp : ∀ p, s₀.exp p = 0) (rs : List R)
    (h : runOf (checkedStep read impl) s₀ rs = some s) :
    (∃ es, rs.map read = es.map some ∧ Kernel.run P s₀ es = some s) ∧
      (s.remaining + s.spent = s₀.remaining ∧ s.spent ≤ s₀.remaining) ∧
      ((∀ p, s.exp p ≤ min (s.dem p) s.cap) ∧ Kernel.capCost P s.cap s.dem ≤ s.allot) ∧
      (∀ A : Finset (Fin n), #A ≤ P.m → P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot) ∧
      (∀ p r, s.held p = true → (∃ x, read r = some (.admit p x)) ∨ read r = some (.exit p) →
        checkedStep read impl s r = none) ∧
      ∀ p r x, s.gone p = true → read r = some (.admit p x) → checkedStep read impl s r = none := by
  sorry

/-- **The same for the kernel with a limit for each party (`Veil.KernelLimits`)**, whose certificate `lpCost` stands in
place of the common cap's cost. -/
theorem checked_limits (P : Kernel.Params n) (read : R → Option (KernelLimits.Event n))
    (impl : KernelLimits.State n → R → Option (KernelLimits.State n))
    (himpl : ∀ s r e, read r = some e → impl s r = KernelLimits.step P s e) (s₀ s : KernelLimits.State n)
    (h0 : s₀.spent = 0) (hthr : s₀.thr = 0) (hlim : ∀ p, s₀.lim p = 0) (hexp : ∀ p, s₀.exp p = 0) (rs : List R)
    (h : runOf (checkedStep read impl) s₀ rs = some s) :
    (∃ es, rs.map read = es.map some ∧ KernelLimits.run P s₀ es = some s) ∧
      (s.remaining + s.spent = s₀.remaining ∧ s.spent ≤ s₀.remaining) ∧
      ((∀ p, s.exp p ≤ min (s.dem p) (s.lim p)) ∧ KernelLimits.lpCost P s.thr s.lim ≤ s.allot) ∧
      (∀ A : Finset (Fin n), #A ≤ P.m → P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot) ∧
      (∀ p r, s.held p = true → (∃ x, read r = some (.admit p x)) ∨ read r = some (.exit p) →
        checkedStep read impl s r = none) ∧
      ∀ p r x, s.gone p = true → read r = some (.admit p x) → checkedStep read impl s r = none := by
  sorry

/-- **The same for the kernel that keeps each referral by its case (`Veil.KernelCases`).** New work and exit are
refused while any case against the party is outstanding. -/
theorem checked_cases (P : KernelCases.Params n) (read : R → Option (KernelCases.Event n))
    (impl : KernelCases.State n → R → Option (KernelCases.State n))
    (himpl : ∀ s r e, read r = some e → impl s r = KernelCases.step P s e) (s₀ s : KernelCases.State n)
    (h0 : s₀.spent = 0) (hcap : s₀.cap = 0) (hexp : ∀ p, s₀.exp p = 0) (rs : List R)
    (h : runOf (checkedStep read impl) s₀ rs = some s) :
    (∃ es, rs.map read = es.map some ∧ KernelCases.run P s₀ es = some s) ∧
      (s.remaining + s.spent = s₀.remaining ∧ s.spent ≤ s₀.remaining) ∧
      ((∀ p, s.exp p ≤ min (s.dem p) s.cap) ∧ KernelCases.capCost P s.cap s.dem ≤ s.allot) ∧
      (∀ A : Finset (Fin n), #A ≤ P.m → P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot) ∧
      (∀ p r, (s.cases p).Nonempty → (∃ x, read r = some (.admit p x)) ∨ read r = some (.exit p) →
        checkedStep read impl s r = none) ∧
      ∀ p r x, s.gone p = true → read r = some (.admit p x) → checkedStep read impl s r = none := by
  sorry

/-! A reader for messages whose numbers are written as text. -/

/-- (definition) A message as it arrives: every number is text, a vector is a list of any length. -/
inductive Message where
  | newRound (a θ : List Char) (D : List (List Char))
  | admit (p x : List Char)
  | refer (p : List Char)
  | resolve (p : List Char)
  | exit (p : List Char)

/-- (definition) A number of the domain is one or more digits and nothing else: no sign, no separator, no point. -/
def IsNumber (l : List Char) : Prop := l ≠ [] ∧ ∀ c ∈ l, c.isDigit = true

/-- (helper) It can be checked. -/
instance (l : List Char) : Decidable (IsNumber l) := by unfold IsNumber; infer_instance

/-- (definition) The value of a row of digits. -/
def value (l : List Char) : ℕ := Nat.ofDigitChars 10 l 0

/-- (helper) Every natural number, written in digits, is a number of the domain and is read as itself. -/
theorem number_read (k : ℕ) : IsNumber (Nat.toDigits 10 k) ∧ value (Nat.toDigits 10 k) = k := by
  sorry

/-- (definition) What a message must be to stand for an event of the kernel's domain: every number is a number, every
party is below `n`, and a vector has one number for each of the `n` parties. -/
def InDomain (n : ℕ) : Message → Prop
  | .newRound a θ D => IsNumber a ∧ IsNumber θ ∧ D.length = n ∧ ∀ d ∈ D, IsNumber d
  | .admit p x => (IsNumber p ∧ value p < n) ∧ IsNumber x
  | .refer p => IsNumber p ∧ value p < n
  | .resolve p => IsNumber p ∧ value p < n
  | .exit p => IsNumber p ∧ value p < n

/-- (helper) It can be checked. -/
instance (n : ℕ) (m : Message) : Decidable (InDomain n m) := by cases m <;> (unfold InDomain; infer_instance)

/-- (definition) Reading a party. -/
def readParty (n : ℕ) (p : List Char) : Option (Fin n) :=
  if h : IsNumber p ∧ value p < n then some ⟨value p, h.2⟩ else none

/-- (definition) The event a message stands for, if it is in the kernel's domain. -/
def readMessage (n : ℕ) : Message → Option (Kernel.Event n)
  | .newRound a θ D =>
    if h : IsNumber a ∧ IsNumber θ ∧ D.length = n ∧ ∀ d ∈ D, IsNumber d then
      some (.newRound (value a) (value θ) fun p => value (D[(p : ℕ)]'(by have := p.2; omega)))
    else none
  | .admit p x => (readParty n p).bind fun p => if IsNumber x then some (.admit p (value x)) else none
  | .refer p => (readParty n p).map .refer
  | .resolve p => (readParty n p).map .resolve
  | .exit p => (readParty n p).map .exit

/-- (helper) A party is read exactly when it is a number below `n`. -/
theorem party_iff (n : ℕ) (p : List Char) : (readParty n p).isSome ↔ IsNumber p ∧ value p < n := by
  sorry

/-- (helper) A message is read exactly when it is in the domain. -/
theorem read_iff (n : ℕ) (m : Message) : (readMessage n m).isSome ↔ InDomain n m := by
  sorry

/-- (definition) An event, written out with its numbers in digits. -/
def written : Kernel.Event n → Message
  | .newRound a θ D => .newRound (Nat.toDigits 10 a) (Nat.toDigits 10 θ) (List.ofFn fun p => Nat.toDigits 10 (D p))
  | .admit p x => .admit (Nat.toDigits 10 p) (Nat.toDigits 10 x)
  | .refer p => .refer (Nat.toDigits 10 p)
  | .resolve p => .resolve (Nat.toDigits 10 p)
  | .exit p => .exit (Nat.toDigits 10 p)

/-- (helper) A party is read as itself. -/
theorem party_read (p : Fin n) : readParty n (Nat.toDigits 10 p) = some p := by
  sorry

/-- **Nothing of the domain is lost.** Every event of the kernel, written with its numbers in digits, is read as
itself. -/
theorem event_read (e : Kernel.Event n) : readMessage n (written e) = some e := by
  sorry

/-- **What the check refuses, and what it lets through.** A message with a sign, a separator, or anything but digits
in a number, with a party out of range, or with a vector of the wrong length is refused before the step, whatever the
step would do with it. Every other message goes to the step as it is. -/
theorem message_checked (impl : Kernel.State n → Message → Option (Kernel.State n)) (s : Kernel.State n) (m : Message) :
    (¬ InDomain n m → checkedStep (readMessage n) impl s m = none) ∧
      (InDomain n m → checkedStep (readMessage n) impl s m = impl s m) := by
  sorry

end Domain

/-! ### 4. Seats that read (Proposition 12.22(1)) -/

section Seats

variable {n : ℕ}

/-- (definition) A seat that reads, through round `T`. `held t` is the log it holds at the end of round `t`, with the
figures of every entry, and `signs t l` says that in round `t` it signs the state of the registry whose log is `l`.
- `appends`: its log only grows.
- `accepts`: its own kernel, run from the first state `s₀`, accepts the log it holds.
- `signs_held`: it signs only a state whose log is a beginning of the one it holds. So it never signs two states of
  which neither extends the other. -/
structure Reads (P : Kernel.Params n) (s₀ : Kernel.State n) (held : ℕ → List (Kernel.Event n))
    (signs : ℕ → List (Kernel.Event n) → Prop) (T : ℕ) : Prop where
  appends : ∀ t < T, held t <+: held (t + 1)
  accepts : ∀ t ≤ T, ∃ s, Kernel.run P s₀ (held t) = some s
  signs_held : ∀ t ≤ T, ∀ l, signs t l → l <+: held t

/-- (definition) By the end of round `T`, `Q` of the `N` seats have signed the state with log `l`. -/
def Signed (N Q : ℕ) (signs : ℕ → ℕ → List (Kernel.Event n) → Prop) (T : ℕ) (l : List (Kernel.Event n)) : Prop :=
  ∃ A ⊆ range N, Q ≤ #A ∧ ∀ i ∈ A, ∃ t ≤ T, signs i t l

/-- (helper) A log that the kernel accepts, cut in two. -/
theorem run_append (P : Kernel.Params n) : ∀ (l r : List (Kernel.Event n)) (s s' : Kernel.State n),
    Kernel.run P s (l ++ r) = some s' → ∃ s₁, Kernel.run P s l = some s₁ ∧ Kernel.run P s₁ r = some s' := by
  sorry

/-- (helper) The logs a seat holds are one log that grows. -/
theorem held_mono (P : Kernel.Params n) (s₀ : Kernel.State n) (held : ℕ → List (Kernel.Event n))
    (signs : ℕ → List (Kernel.Event n) → Prop) (T : ℕ) (h : Reads P s₀ held signs T) :
    ∀ t t', t ≤ t' → t' ≤ T → held t <+: held t' := by
  sorry

/-- **What `Q` seats signed is one run of the kernel (Proposition 12.22(1), with Proposition 12.6(1)).** Let fewer
than `2Q − N` of the `N` seats be captured, and let the others read. Then the kernel accepts every state that `Q`
seats have signed; of any two such states one is a beginning of the other; and so any number of them are all
beginnings of the longest one. A captured seat may sign anything at any time. -/
theorem signed_one_run (P : Kernel.Params n) (s₀ : Kernel.State n) (N Q : ℕ)
    (held : ℕ → ℕ → List (Kernel.Event n)) (signs : ℕ → ℕ → List (Kernel.Event n) → Prop) (T : ℕ) (C : Finset ℕ)
    (hC : #C + N < 2 * Q) (hread : ∀ i < N, i ∉ C → Reads P s₀ (held i) (signs i) T) :
    (∀ l, Signed N Q signs T l → ∃ s, Kernel.run P s₀ l = some s) ∧
      (∀ l l', Signed N Q signs T l → Signed N Q signs T l' → l <+: l' ∨ l' <+: l) ∧
      ∀ L : Finset (List (Kernel.Event n)), L.Nonempty → (∀ l ∈ L, Signed N Q signs T l) →
        ∃ m ∈ L, ∀ l ∈ L, l <+: m := by
  sorry

/-- (definition) The rounds that a log opens. -/
def opened (l : List (Kernel.Event n)) : ℕ :=
  l.countP fun e => match e with
    | .newRound _ _ _ => true
    | _ => false

/-- (helper) What a log allots: the allotment stands as it was, or it was drawn from the allowance in this log. -/
theorem allot_spent (P : Kernel.Params n) : ∀ (l : List (Kernel.Event n)) (s s' : Kernel.State n),
    Kernel.run P s l = some s' → (opened l = 0 ∧ s'.allot = s.allot ∧ s'.spent = s.spent) ∨
      s.spent + s'.allot ≤ s'.spent := by
  sorry

/-- (definition) The kernel's state after a log, or the first state if the kernel refuses the log. -/
def stateOf (P : Kernel.Params n) (s₀ : Kernel.State n) (l : List (Kernel.Event n)) : Kernel.State n :=
  (Kernel.run P s₀ l).getD s₀

/-- (helper) Along states of one run that each open a further round, the allotments add up to at most what is spent.
-/
theorem allots_le_spent (P : Kernel.Params n) (s₀ : Kernel.State n) (l : ℕ → List (Kernel.Event n)) (T : ℕ)
    (hacc : ∀ t ≤ T, ∃ s, Kernel.run P s₀ (l t) = some s)
    (hone : ∀ t < T, l t <+: l (t + 1) ∨ l (t + 1) <+: l t) (hround : ∀ t ≤ T, opened (l t) = t + 1) :
    ∑ t ∈ range (T + 1), (stateOf P s₀ (l t)).allot ≤ (stateOf P s₀ (l T)).spent := by
  sorry

/-- (helper) A log that opens no round leaves the allotment as it was. -/
theorem same_round (P : Kernel.Params n) (l : List (Kernel.Event n)) (hl : opened l = 0) :
    ∀ s s' : Kernel.State n, Kernel.run P s l = some s' → s'.allot = s.allot := by
  sorry

/-- (definition) What gateways act on in round `t`, with the seats `C` captured by the end of it: the state `opening t`,
which opens the round, and states of the round up to `last t`.
- `few`: fewer than `2Q − N` seats are captured (Proposition 12.6(1)).
- `reads`: every other seat reads.
- `opening_signed`, `last_signed`: a gateway acts only on a state that `Q` seats have signed.
- `opening_fresh`, `last_fresh`: and only on a state of round `t`, whose log has opened the rounds `0` to `t` and no
  later one. -/
structure ActsOnSigned (P : Kernel.Params n) (s₀ : Kernel.State n) (N Q : ℕ) (held : ℕ → ℕ → List (Kernel.Event n))
    (signs : ℕ → ℕ → List (Kernel.Event n) → Prop) (C : Finset ℕ) (opening last : ℕ → List (Kernel.Event n))
    (t : ℕ) : Prop where
  few : #C + N < 2 * Q
  reads : ∀ i < N, i ∉ C → Reads P s₀ (held i) (signs i) t
  opening_signed : Signed N Q signs t (opening t)
  last_signed : Signed N Q signs t (last t)
  opening_fresh : opened (opening t) = t + 1
  last_fresh : opened (last t) = t + 1

/-- (definition) What the round's exposures carry: `c` times what the parties `A` of the adversary were admitted, and
every party's own hazard, in units of `scale`. It is the bound of premise (H) for the round. -/
noncomputable def hazard (P : Kernel.Params n) (scale : ℝ) (s : Kernel.State n) (A : Finset (Fin n)) : ℝ :=
  ((P.c : ℝ) * ∑ p ∈ A, (s.exp p : ℝ) + ∑ p, (P.u p : ℝ) * (s.exp p : ℝ)) / scale

/-- (helper) A state signed by the end of a round is signed by the end of any later one. -/
theorem signed_later (N Q : ℕ) (signs : ℕ → ℕ → List (Kernel.Event n) → Prop) (T T' : ℕ) (h : T ≤ T')
    (l : List (Kernel.Event n)) (hl : Signed N Q signs T l) : Signed N Q signs T' l := by
  sorry

/-- **Its spend is within `L₀` (Proposition 12.22(1)).** Whatever the seats captured by each round sign, the
allotments of the states that gateways act on, one opening a round, add up to at most the allowance of the fresh
ledger. -/
theorem acted_within_allowance (P : Kernel.Params n) (s₀ : Kernel.State n) (N Q : ℕ)
    (held : ℕ → ℕ → List (Kernel.Event n)) (signs : ℕ → ℕ → List (Kernel.Event n) → Prop) (C : ℕ → Finset ℕ)
    (opening last : ℕ → List (Kernel.Event n)) (T : ℕ) (h0 : s₀.spent = 0)
    (h : ∀ t ≤ T, ActsOnSigned P s₀ N Q held signs (C t) opening last t) :
    ∑ t ∈ range (T + 1), (stateOf P s₀ (opening t)).allot ≤ s₀.remaining := by
  sorry

/-- **And its cover (Proposition 12.22(1)).** In every round, what the parties of the adversary, at most `m`, and all
parties were admitted on signed states carries at most the allotment of the round's signed opening. -/
theorem acted_covered (P : Kernel.Params n) (s₀ : Kernel.State n) (N Q : ℕ)
    (held : ℕ → ℕ → List (Kernel.Event n)) (signs : ℕ → ℕ → List (Kernel.Event n) → Prop) (C : Finset ℕ)
    (opening last : ℕ → List (Kernel.Event n)) (t : ℕ) (hcap : s₀.cap = 0) (hexp : ∀ p, s₀.exp p = 0)
    (h : ActsOnSigned P s₀ N Q held signs C opening last t) (A : Finset (Fin n)) (hA : #A ≤ P.m) (scale : ℝ)
    (hscale : 0 < scale) :
    hazard P scale (stateOf P s₀ (last t)) A ≤ (stateOf P s₀ (opening t)).allot / scale := by
  sorry

/-- (helper) Steps that the kernel accepts, one after another, are one run of it. -/
theorem steps_run (P : Kernel.Params n) (s : ℕ → Kernel.State n) (e : ℕ → Kernel.Event n) (T : ℕ)
    (h : ∀ k < T, Kernel.step P (s k) (e k) = some (s (k + 1))) :
    Kernel.run P (s 0) ((List.range T).map e) = some (s T) := by
  sorry

/-- **The remark after Proposition 12.22(2): the extracted openings are one run of the kernel, and the round's cost fits
its allotment.** Let `s 0` be a fresh ledger, and let every opening `s (k + 1)` extracted for an entry `e k`, up to the
entry `T`, be the step that the kernel accepts from the opening `s k` extracted for the entry before, which is the case
outside the event `B_t`. Then the kernel accepts the entries as one run that ends in `s T`; any parties, at most `m`,
carry there, with every party's own hazard, at most the round's allotment; and at most the allowance is spent. -/
theorem extracted_one_run (P : Kernel.Params n) (s : ℕ → Kernel.State n) (e : ℕ → Kernel.Event n) (T : ℕ)
    (h0 : (s 0).spent = 0) (hcap : (s 0).cap = 0) (hexp : ∀ p, (s 0).exp p = 0)
    (h : ∀ k < T, Kernel.step P (s k) (e k) = some (s (k + 1))) :
    Kernel.run P (s 0) ((List.range T).map e) = some (s T) ∧
      (∀ A : Finset (Fin n), #A ≤ P.m → P.c * ∑ p ∈ A, (s T).exp p + ∑ p, P.u p * (s T).exp p ≤ (s T).allot) ∧
      (s T).spent ≤ (s 0).remaining := by
  sorry

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- **Proposition 12.22(1), seats that read.** `G t`, known when round `t` begins, is the event that the certificates
hold through round `t`: then fewer than `2Q − N` seats are captured by its end, the other seats read, gateways act
only on states of the round that `Q` seats have signed (`ActsOnSigned`), and the adversary holds at most `m` parties.
The signed opening of a round is known when the round begins. Premise (H): given the history, the chance of a severe
harm through the bottleneck in the round is at most the mean of what the admitted exposures carry (`hazard`). Then the
chance of a severe harm through the bottleneck, ever, is at most `L₀ + δ`, where `L₀` is the kernel's allowance and
`δ` bounds the chance that the certificates ever fail. No premise names a commitment, a proof, or a reader of the
public log. The proof is that of Theorem 5.1 (`Veil.LedgerSpace.ledger_space_ever`), whose two premises on the
allotments, cover and spend, are derived here from the signatures. -/
theorem seats_that_read [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S G : ℕ → Set Ω)
    (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G)
    (P : Kernel.Params n) (s₀ : Kernel.State n) (h0 : s₀.spent = 0) (hcap : s₀.cap = 0) (hexp : ∀ p, s₀.exp p = 0)
    (N Q : ℕ) (held : ℕ → ℕ → Ω → List (Kernel.Event n)) (signs : ℕ → ℕ → Ω → List (Kernel.Event n) → Prop)
    (captured : ℕ → Ω → Finset ℕ) (opening last : ℕ → Ω → List (Kernel.Event n))
    (hacts : ∀ t, ∀ ω ∈ G t, ActsOnSigned P s₀ N Q (fun i k => held i k ω) (fun i k => signs i k ω) (captured t ω)
      (fun k => opening k ω) (fun k => last k ω) t)
    (hknown : ∀ t, @Measurable Ω (List (Kernel.Event n)) (F t) ⊤ (opening t)) (scale : ℝ) (hscale : 0 < scale)
    (party : ℕ → Ω → Finset (Fin n)) (hparty : ∀ t, ∀ ω ∈ G t, #(party t ω) ≤ P.m)
    (hH : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t →
      (μ⟦S (t + 1)|F t⟧) ω ≤ (μ[fun ω => hazard P scale (stateOf P s₀ (last t ω)) (party t ω) | F t]) ω)
    (δ : ℝ) (hδ : 0 ≤ δ) (hcert : μ (⋃ t, (G t)ᶜ) ≤ ENNReal.ofReal δ) :
    μ (⋃ t, S (t + 1)) ≤ ENNReal.ofReal (s₀.remaining / scale + δ) := by
  sorry

end Seats

end Veil.LastParts
