/-
veil: release 47, Sections 2 and 5 of the paper, worked numbers and the durable record, in Lean (second part of
`Veil.InBriefII`). STATEMENTS, 9 December 2026.
Every proof here is `sorry`. The proof file `Veil/InBriefIIB.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Worked figures that Sections 2 and 5 computed by script, derived here from their laws. Blind rounds (Section 2): under
forty independent rounds, each blind with chance `1/20`, at least one escape has chance `1 − (19/20)^40` and at least
eight the binomial tail (`worked_independent_spells`), which `Veil.Worked.worked_spells` prints as `0.87` and `0.0007`.
An estimated set can miss (Section 5): `69.1` and `89.1` per million, a risk of `220` per million, and a chance of
about `2 × 10⁻⁹` (`worked_estimated_set_miss`). Efficiency (Section 5): at an eight-month halving time a decision of a
year reserved at its first day's potency meets `1.76` times the charge reserved, and the year's last day's potency is
`2.82` times the first's (`worked_halving_reservation`). The durable record (Section 2, "The bottleneck"): with each
debit recorded before the action it pays for is admitted, every admitted action is paid for in the record, the
allowance recovered from the record alone is the one last recorded, and no more than the start less what the admitted
actions cost (`durable_debit`); a request delivered again is one commitment, debited once, and its action is not
admitted twice (`redelivered_once`).
-/
import Veil.InBriefII
import Veil.Levels
import Veil.Worked
import Veil.ThreeLinesII

open scoped BigOperators

namespace Veil.InBriefIIB

open Veil

/-! ## A. Blind rounds, independent (Section 2, "Blind rounds") -/

/-- (helper) Under independent rounds each blind with chance `p`, the weight of a record is `p^b·(1 − p)^(T − b)`, with
`b` its number of blind rounds. -/
theorem roundsLaw_const (T : ℕ) (p : ℝ) (ω : Fin T → Bool) :
    Levels.roundsLaw (fun _ => p) ω =
      p ^ (Finset.univ.filter (fun t => ω t = true)).card *
        (1 - p) ^ (T - (Finset.univ.filter (fun t => ω t = true)).card) := by
  sorry

/-- (helper) Under independent rounds each blind with chance `p`, a function of the number of blind rounds averages to
the binomial sum `Σ_j C(T, j)·p^j·(1 − p)^(T − j)·f j`. -/
theorem roundsLaw_const_sum (T : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ∑ ω : Fin T → Bool, Levels.roundsLaw (fun _ => p) ω * f (Finset.univ.filter (fun t => ω t = true)).card =
      ∑ j ∈ Finset.range (T + 1), (T.choose j : ℝ) * p ^ j * (1 - p) ^ (T - j) * f j := by
  sorry

/-- **Independent blind rounds, from their law (Section 2, "Blind rounds"; `examples/spells.py`).** Forty rounds, each
blind independently with chance `1/20` (`Veil.Levels.roundsLaw`), each carrying an attempt that only a blind round lets
through. At least one escape has chance `1 − (19/20)^40`, and at least eight the binomial tail
`Σ_{j ≥ 8} C(40, j)·(1/20)^j·(19/20)^(40 − j)`; these are `0.87` and `0.0007` to the printed digits
(`Veil.Worked.worked_spells`). -/
theorem worked_independent_spells :
    ∑ ω : Fin 40 → Bool, Levels.roundsLaw (fun _ => (1 / 20 : ℝ)) ω *
        (if 1 ≤ (Finset.univ.filter (fun t => ω t = true)).card then 1 else 0) = 1 - (19 / 20 : ℝ) ^ 40 ∧
      ∑ ω : Fin 40 → Bool, Levels.roundsLaw (fun _ => (1 / 20 : ℝ)) ω *
        (if 8 ≤ (Finset.univ.filter (fun t => ω t = true)).card then 1 else 0) =
        ∑ j ∈ Finset.Icc 8 40, ((40 : ℕ).choose j : ℝ) * (1 / 20) ^ j * (19 / 20) ^ (40 - j) ∧
      |1 - (19 / 20 : ℝ) ^ 40 - 87 / 100| ≤ 1 / 200 ∧
      |(∑ j ∈ Finset.Icc 8 40, ((40 : ℕ).choose j : ℝ) * (1 / 20) ^ j * (19 / 20) ^ (40 - j)) - 7 / 10000| ≤
        1 / 20000 := by
  sorry

/-! ## B. An estimated set can miss (Section 5) -/

/-- **An estimated set can miss, worked (Section 5; `examples/guarantee_routes.py`, part 7).** With no unsupported
arrival in `100,000`, the one-sided `99.9%` bound `ub = ln(1000)/100,000` on the unsupported share is `69.1` per
million to one decimal, and the debit `(1 − ub)·20·10⁻⁶ + ub` is `89.1` per million; a true share of `200` per million
gives the risk `(1 − 2·10⁻⁴)·20·10⁻⁶ + 2·10⁻⁴ = 219.996` per million, `220` to one decimal, and shows no unsupported
arrival in `100,000` with chance `(1 − 2·10⁻⁴)^100000`, between `2.0·10⁻⁹` and `2.1·10⁻⁹`. -/
theorem worked_estimated_set_miss :
    |Real.log 1000 / 100000 * 10 ^ 6 - 69.1| ≤ 0.05 ∧
      |((1 - Real.log 1000 / 100000) * (20 / 10 ^ 6) + Real.log 1000 / 100000) * 10 ^ 6 - 89.1| ≤ 0.05 ∧
      ((1 - 2 / 10 ^ 4 : ℝ) * (20 / 10 ^ 6) + 2 / 10 ^ 4) * 10 ^ 6 = 219.996 ∧
      (2 / 10 ^ 9 : ℝ) ≤ (1 - 2 / 10 ^ 4) ^ 100000 ∧ (1 - 2 / 10 ^ 4 : ℝ) ^ 100000 ≤ 21 / 10 ^ 10 := by
  sorry

/-! ## C. Potency that grows with efficiency (Section 5, "A reservation is made at a bound that holds for its whole
term") -/

/-- The daily growth of potency at an eight-month halving time: `2^(1/(8·365.25/12))`. -/
noncomputable def halvingRate : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (8 * (36525 / 1200)))

/-- (helper) The daily rate to the power `487` is `4`: `487` days are two halving times. -/
theorem halvingRate_pow : halvingRate ^ 487 = 4 := by
  sorry

set_option exponentiation.threshold 600 in
/-- (helper) The daily rate lies between `1.002850655` and `1.002850656`. -/
theorem halvingRate_bounds : (1002850655 / 10 ^ 9 : ℝ) < halvingRate ∧ halvingRate < 1002850656 / 10 ^ 9 := by
  sorry

set_option exponentiation.threshold 600 in
/-- **A year reserved at its first day's potency, at an eight-month halving time (Section 5, "A reservation is made
at a bound that holds for its whole term"; Proposition 8.8(c); `examples/efficiency.py`, part C).** With potency
growing by `ρ = 2^(1/(8·365.25/12))` a day, a decision of `365` days reserved at its first day's potency meets
`Σ_{k<365} ρ^k = (ρ^365 − 1)/(ρ − 1)` days of the first day's charge, `1.76` times the charge reserved to two
decimals (`1.7553`), and the potency of its `365`th day is `ρ^364`, `2.82` times the first day's. -/
theorem worked_halving_reservation :
    |(halvingRate ^ 365 - 1) / ((halvingRate - 1) * 365) - 1.76| ≤ 0.005 ∧
      |halvingRate ^ 364 - 2.82| ≤ 0.005 := by
  sorry

/-! ## D. A debit recorded before admission; a request delivered twice (Section 2, "The bottleneck") -/

/-- The bottleneck's book: its allowance at the start, its durable record of debits (each a request's identifier and the
debit recorded for it, the latest first), and the identifiers of the requests whose actions it has admitted. -/
structure Book where
  start : ℕ
  record : List (ℕ × ℕ)
  acted : List ℕ

/-- The allowance that remains by the durable record: the start less every recorded debit. -/
def Book.left (s : Book) : ℕ := s.start - (s.record.map Prod.snd).sum

/-- The two steps of a request: `debit r x` records the debit `x` of request `r` durably, and `act r` admits its
action. -/
inductive ReqStep where
  | debit (r x : ℕ)
  | act (r : ℕ)

/-- One step; `none` is a refusal. A debit for an identifier already recorded is the same commitment and changes
nothing; a new one is recorded if it fits in what remains. An action is admitted only under a recorded debit, and
once. -/
def reqStep (s : Book) : ReqStep → Option Book
  | .debit r x =>
      if r ∈ s.record.map Prod.fst then some s
      else if x ≤ s.left then some { s with record := (r, x) :: s.record } else none
  | .act r => if r ∈ s.record.map Prod.fst ∧ r ∉ s.acted then some { s with acted := r :: s.acted } else none

/-- A trace of steps, stopping at the first refusal. -/
def reqRun : Book → List ReqStep → Option Book
  | s, [] => some s
  | s, e :: es =>
    match reqStep s e with
    | none => none
    | some s' => reqRun s' es

/-- The book's invariant: the record holds each identifier once, the recorded debits are within the start, and every
admitted action is recorded, and admitted once. -/
def BookInv (s : Book) : Prop :=
  (s.record.map Prod.fst).Nodup ∧ (s.record.map Prod.snd).sum ≤ s.start ∧
    (∀ r ∈ s.acted, r ∈ s.record.map Prod.fst) ∧ s.acted.Nodup

/-- (helper) Every accepted step keeps the invariant and the start, only adds to the record, and never raises what
remains. -/
theorem reqStep_inv (s s' : Book) (e : ReqStep) (hI : BookInv s) (h : reqStep s e = some s') :
    BookInv s' ∧ s'.start = s.start ∧ s.record <:+ s'.record ∧ s'.left ≤ s.left := by
  sorry

/-- (helper) Along every accepted trace the invariant and the start are kept, the record only grows, and what remains
never rises. -/
theorem reqRun_inv : ∀ (es : List ReqStep) (s s' : Book), BookInv s → reqRun s es = some s' →
    BookInv s' ∧ s'.start = s.start ∧ s.record <:+ s'.record ∧ s'.left ≤ s.left := by
  sorry

/-- (helper) The debits of part of the record are at most those of the whole. -/
theorem sum_filter_le (l : List (ℕ × ℕ)) (q : ℕ × ℕ → Bool) :
    ((l.filter q).map Prod.snd).sum ≤ (l.map Prod.snd).sum := by
  sorry

/-- **A debit recorded before admission (Section 2, "The bottleneck").** From a fresh book with allowance `L`, along
every accepted trace of requests: each identifier is recorded once and the recorded debits total at most `L`; every
admitted action has its debit in the record and is admitted once; and a bottleneck that fails and recovers from its
durable record alone (the admitted actions forgotten) has a valid book whose allowance is the one last recorded, and no
more than `L` less what the admitted actions cost. -/
theorem durable_debit (L : ℕ) (es : List ReqStep) (s : Book) (h : reqRun ⟨L, [], []⟩ es = some s) :
    (s.record.map Prod.fst).Nodup ∧ (s.record.map Prod.snd).sum ≤ L ∧
      (∀ r ∈ s.acted, r ∈ s.record.map Prod.fst) ∧ s.acted.Nodup ∧
      BookInv ⟨L, s.record, []⟩ ∧ (⟨L, s.record, []⟩ : Book).left = s.left ∧
      s.left + ((s.record.filter (fun rx => rx.1 ∈ s.acted)).map Prod.snd).sum ≤ L := by
  sorry

/-- **A request delivered again is one commitment (Section 2, "The bottleneck").** From any book, a trace of debits
whose identifiers are all recorded changes nothing, whatever debits they state: the request is debited (and its
reviewers drawn) once. And an action already admitted is refused if delivered again. -/
theorem redelivered_once (s : Book) (es : List ReqStep)
    (hes : ∀ e ∈ es, ∃ r x, e = .debit r x ∧ r ∈ s.record.map Prod.fst) :
    reqRun s es = some s ∧ ∀ r ∈ s.acted, reqStep s (.act r) = none := by
  sorry

end Veil.InBriefIIB
