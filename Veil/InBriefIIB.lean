/-
veil: release 47, Sections 2 and 5 of the paper, worked numbers and the durable record, in Lean (second part of
`Veil.InBriefII`). PROOFS, 9 December 2026.
The statements are those of statements/InBriefIIB_Statements.lean, word for word. Helper lemmas carry docstrings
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
  unfold Levels.roundsLaw
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
    (fun t => ω t = true)
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- (helper) Under independent rounds each blind with chance `p`, a function of the number of blind rounds averages to
the binomial sum `Σ_j C(T, j)·p^j·(1 − p)^(T − j)·f j`. -/
theorem roundsLaw_const_sum (T : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ∑ ω : Fin T → Bool, Levels.roundsLaw (fun _ => p) ω * f (Finset.univ.filter (fun t => ω t = true)).card =
      ∑ j ∈ Finset.range (T + 1), (T.choose j : ℝ) * p ^ j * (1 - p) ^ (T - j) * f j := by
  have h1 : ∑ ω : Fin T → Bool, Levels.roundsLaw (fun _ => p) ω * f (Finset.univ.filter (fun t => ω t = true)).card =
      ∑ S ∈ (Finset.univ : Finset (Fin T)).powerset, p ^ S.card * (1 - p) ^ (T - S.card) * f S.card := by
    apply Finset.sum_nbij' (fun ω => Finset.univ.filter (fun t => ω t = true)) (fun S t => decide (t ∈ S))
    · intro ω _
      exact Finset.mem_powerset.2 (Finset.subset_univ _)
    · intro S _
      exact Finset.mem_univ _
    · intro ω _
      funext t
      simp
    · intro S _
      ext t
      simp
    · intro ω _
      rw [roundsLaw_const]
  rw [h1]
  have h2 := Finset.sum_powerset_apply_card (fun m => p ^ m * (1 - p) ^ (T - m) * f m)
    (x := (Finset.univ : Finset (Fin T)))
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  rw [h2]
  apply Finset.sum_congr rfl
  intro j _
  ring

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
  refine ⟨?_, ?_, Worked.worked_spells.1, Worked.worked_spells.2⟩
  · rw [roundsLaw_const_sum 40 (1 / 20) (fun j => if 1 ≤ j then 1 else 0)]
    have hb := add_pow (1 / 20 : ℝ) (1 - 1 / 20) 40
    rw [show (1 / 20 : ℝ) + (1 - 1 / 20) = 1 by norm_num, one_pow, Finset.sum_range_succ'] at hb
    rw [Finset.sum_range_succ']
    have hs : ∑ i ∈ Finset.range 40, ((40 : ℕ).choose (i + 1) : ℝ) * (1 / 20) ^ (i + 1) *
        (1 - 1 / 20) ^ (40 - (i + 1)) * (if 1 ≤ i + 1 then (1 : ℝ) else 0) =
        ∑ i ∈ Finset.range 40, (1 / 20 : ℝ) ^ (i + 1) * (1 - 1 / 20) ^ (40 - (i + 1)) *
          ((40 : ℕ).choose (i + 1) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : (1 : ℕ) ≤ i + 1 := by omega
      simp only [hi, ↓reduceIte]
      ring
    have h10 : ¬ (1 : ℕ) ≤ 0 := by omega
    have hq : (1 - 1 / 20 : ℝ) ^ 40 = (19 / 20) ^ 40 := by norm_num
    rw [hs]
    simp only [h10, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, mul_one,
      mul_zero, add_zero] at hb ⊢
    linarith
  · rw [roundsLaw_const_sum 40 (1 / 20) (fun j => if 8 ≤ j then 1 else 0)]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hs : (Finset.range (40 + 1)).filter (fun j => 8 ≤ j) = Finset.Icc 8 40 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hs, show (1 - 1 / 20 : ℝ) = 19 / 20 by norm_num]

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
  obtain ⟨hl1, hl2⟩ := ThreeLinesII.log1000_bounds
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith
  all_goals
    have he1 := Real.exp_one_gt_d9
    have he2 := Real.exp_one_lt_d9
    have e20 : Real.exp 20 = Real.exp 1 ^ 20 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hlo20 : (2.7182818283 : ℝ) ^ 20 < Real.exp 20 := by
      rw [e20]
      exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hhi20 : Real.exp 20 < (2.7182818286 : ℝ) ^ 20 := by
      rw [e20]
      exact pow_lt_pow_left₀ he2 (Real.exp_pos 1).le (by norm_num)
    have hE0 : 0 < Real.exp 20 := Real.exp_pos 20
  · -- the lower bound, from `ln(1 − x) ≥ 1 − 1/(1 − x)`
    have hx : (0 : ℝ) < 1 - 2 / 10 ^ 4 := by norm_num
    have hlog := Real.one_sub_inv_le_log_of_pos hx
    have h1 : Real.exp (1 - (1 - 2 / 10 ^ 4 : ℝ)⁻¹) ≤ 1 - 2 / 10 ^ 4 := by
      calc Real.exp (1 - (1 - 2 / 10 ^ 4 : ℝ)⁻¹) ≤ Real.exp (Real.log (1 - 2 / 10 ^ 4)) := Real.exp_le_exp.2 hlog
        _ = 1 - 2 / 10 ^ 4 := Real.exp_log hx
    have h2 : Real.exp (1 - (1 - 2 / 10 ^ 4 : ℝ)⁻¹) ^ 100000 ≤ (1 - 2 / 10 ^ 4 : ℝ) ^ 100000 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1 _
    rw [← Real.exp_nat_mul] at h2
    have hval : ((100000 : ℕ) : ℝ) * (1 - (1 - 2 / 10 ^ 4 : ℝ)⁻¹) = -20 + -(20 / 4999) := by norm_num
    rw [hval, Real.exp_add, Real.exp_neg] at h2
    have h3 : -(20 / 4999 : ℝ) + 1 ≤ Real.exp (-(20 / 4999)) := Real.add_one_le_exp _
    have h4 : ((2.7182818286 : ℝ) ^ 20)⁻¹ < (Real.exp 20)⁻¹ := inv_strictAnti₀ hE0 hhi20
    have h5 : (2 / 10 ^ 9 : ℝ) ≤ ((2.7182818286 : ℝ) ^ 20)⁻¹ * (-(20 / 4999) + 1) := by norm_num
    have h6 : ((2.7182818286 : ℝ) ^ 20)⁻¹ * (-(20 / 4999) + 1) ≤ (Real.exp 20)⁻¹ * Real.exp (-(20 / 4999)) :=
      mul_le_mul h4.le h3 (by norm_num) (inv_nonneg.2 hE0.le)
    generalize (1 - 2 / 10 ^ 4 : ℝ) ^ 100000 = y at h2 ⊢
    linarith
  · -- the upper bound, from `1 − x ≤ exp(−x)`
    have h1 : (1 - 2 / 10 ^ 4 : ℝ) ≤ Real.exp (-(2 / 10 ^ 4)) := Real.one_sub_le_exp_neg _
    have h2 : (1 - 2 / 10 ^ 4 : ℝ) ^ 100000 ≤ Real.exp (-(2 / 10 ^ 4)) ^ 100000 :=
      pow_le_pow_left₀ (by norm_num) h1 _
    rw [← Real.exp_nat_mul] at h2
    have hval : ((100000 : ℕ) : ℝ) * (-(2 / 10 ^ 4 : ℝ)) = -20 := by norm_num
    rw [hval, Real.exp_neg] at h2
    have h4 : (Real.exp 20)⁻¹ < ((2.7182818283 : ℝ) ^ 20)⁻¹ := inv_strictAnti₀ (by norm_num) hlo20
    have h5 : ((2.7182818283 : ℝ) ^ 20)⁻¹ ≤ 21 / 10 ^ 10 := by norm_num
    generalize (1 - 2 / 10 ^ 4 : ℝ) ^ 100000 = y at h2 ⊢
    linarith

/-! ## C. Potency that grows with efficiency (Section 5, "A reservation is made at a bound that holds for its whole
term") -/

/-- The daily growth of potency at an eight-month halving time: `2^(1/(8·365.25/12))`. -/
noncomputable def halvingRate : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (8 * (36525 / 1200)))

/-- (helper) The daily rate to the power `487` is `4`: `487` days are two halving times. -/
theorem halvingRate_pow : halvingRate ^ 487 = 4 := by
  unfold halvingRate
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

set_option exponentiation.threshold 600 in
/-- (helper) The daily rate lies between `1.002850655` and `1.002850656`. -/
theorem halvingRate_bounds : (1002850655 / 10 ^ 9 : ℝ) < halvingRate ∧ halvingRate < 1002850656 / 10 ^ 9 := by
  have hpos : 0 < halvingRate := by
    unfold halvingRate
    positivity
  constructor
  · by_contra h
    push Not at h
    have := pow_le_pow_left₀ hpos.le h 487
    rw [halvingRate_pow] at this
    norm_num at this
  · by_contra h
    push Not at h
    have := pow_le_pow_left₀ (by norm_num) h 487
    rw [halvingRate_pow] at this
    norm_num at this

set_option exponentiation.threshold 600 in
/-- **A year reserved at its first day's potency, at an eight-month halving time (Section 5, "A reservation is made
at a bound that holds for its whole term"; Proposition 8.8(c); `examples/efficiency.py`, part C).** With potency
growing by `ρ = 2^(1/(8·365.25/12))` a day, a decision of `365` days reserved at its first day's potency meets
`Σ_{k<365} ρ^k = (ρ^365 − 1)/(ρ − 1)` days of the first day's charge, `1.76` times the charge reserved to two
decimals (`1.7553`), and the potency of its `365`th day is `ρ^364`, `2.82` times the first day's. -/
theorem worked_halving_reservation :
    |(halvingRate ^ 365 - 1) / ((halvingRate - 1) * 365) - 1.76| ≤ 0.005 ∧
      |halvingRate ^ 364 - 2.82| ≤ 0.005 := by
  obtain ⟨h1, h2⟩ := halvingRate_bounds
  have hne : halvingRate ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
  have hS : (halvingRate ^ 365 - 1) / ((halvingRate - 1) * 365) =
      (∑ k ∈ Finset.range 365, halvingRate ^ k) / 365 := by
    rw [geom_sum_eq hne, div_div]
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∑ k ∈ Finset.range 365, a ^ k ≤ ∑ k ∈ Finset.range 365, b ^ k :=
    fun a b ha hab => Finset.sum_le_sum fun k _ => pow_le_pow_left₀ ha hab k
  have hlo : (((1002850655 / 10 ^ 9 : ℝ)) ^ 365 - 1) / ((1002850655 / 10 ^ 9 : ℝ) - 1) ≤
      ∑ k ∈ Finset.range 365, halvingRate ^ k := by
    rw [← geom_sum_eq (show (1002850655 / 10 ^ 9 : ℝ) ≠ 1 by norm_num)]
    exact hmono _ _ (by norm_num) h1.le
  have hhi : ∑ k ∈ Finset.range 365, halvingRate ^ k ≤
      (((1002850656 / 10 ^ 9 : ℝ)) ^ 365 - 1) / ((1002850656 / 10 ^ 9 : ℝ) - 1) := by
    rw [← geom_sum_eq (show (1002850656 / 10 ^ 9 : ℝ) ≠ 1 by norm_num)]
    exact hmono _ _ (by linarith) h2.le
  have p1 := pow_le_pow_left₀ (by norm_num) h1.le 364
  have p2 := pow_le_pow_left₀ (by linarith) h2.le 364
  rw [hS, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · norm_num at hlo ⊢
    linarith
  · norm_num at hhi ⊢
    linarith
  · norm_num at p1 ⊢
    linarith
  · norm_num at p2 ⊢
    linarith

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
  obtain ⟨h1, h2, h3, h4⟩ := hI
  cases e with
  | debit r x =>
    simp only [reqStep] at h
    split_ifs at h with ha hb
    · cases h
      exact ⟨⟨h1, h2, h3, h4⟩, rfl, List.suffix_refl _, le_rfl⟩
    · cases h
      refine ⟨⟨?_, ?_, ?_, h4⟩, rfl, List.suffix_cons _ _, ?_⟩
      · simp only [List.map_cons]
        exact List.nodup_cons.2 ⟨ha, h1⟩
      · simp only [List.map_cons, List.sum_cons]
        unfold Book.left at hb
        omega
      · intro q hq
        simp only [List.map_cons, List.mem_cons]
        exact Or.inr (h3 q hq)
      · unfold Book.left at hb ⊢
        simp only [List.map_cons, List.sum_cons]
        omega
  | act r =>
    simp only [reqStep] at h
    split_ifs at h with ha
    · cases h
      refine ⟨⟨h1, h2, ?_, List.nodup_cons.2 ⟨ha.2, h4⟩⟩, rfl, List.suffix_refl _, le_rfl⟩
      intro q hq
      rcases List.mem_cons.1 hq with hq | hq
      · rw [hq]
        exact ha.1
      · exact h3 q hq

/-- (helper) Along every accepted trace the invariant and the start are kept, the record only grows, and what remains
never rises. -/
theorem reqRun_inv : ∀ (es : List ReqStep) (s s' : Book), BookInv s → reqRun s es = some s' →
    BookInv s' ∧ s'.start = s.start ∧ s.record <:+ s'.record ∧ s'.left ≤ s.left := by
  intro es
  induction es with
  | nil =>
    intro s s' hI h
    simp only [reqRun, Option.some.injEq] at h
    subst h
    exact ⟨hI, rfl, List.suffix_refl _, le_rfl⟩
  | cons e es ih =>
    intro s s' hI h
    simp only [reqRun] at h
    cases hs : reqStep s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      obtain ⟨i1, e1, x1, l1⟩ := reqStep_inv s s1 e hI hs
      obtain ⟨i2, e2, x2, l2⟩ := ih s1 s' i1 h
      exact ⟨i2, e2.trans e1, x1.trans x2, l2.trans l1⟩

/-- (helper) The debits of part of the record are at most those of the whole. -/
theorem sum_filter_le (l : List (ℕ × ℕ)) (q : ℕ × ℕ → Bool) :
    ((l.filter q).map Prod.snd).sum ≤ (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    split <;> simp <;> omega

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
  have hI0 : BookInv ⟨L, [], []⟩ := ⟨List.nodup_nil, by simp, fun r hr => by simp at hr, List.nodup_nil⟩
  obtain ⟨⟨h1, h2, h3, h4⟩, hst, -, -⟩ := reqRun_inv es _ s hI0 h
  have hL : s.start = L := hst
  have h2' : (s.record.map Prod.snd).sum ≤ L := by rw [← hL]; exact h2
  have hf := sum_filter_le s.record (fun rx => decide (rx.1 ∈ s.acted))
  refine ⟨h1, h2', h3, h4, ⟨h1, h2', fun r hr => by simp at hr, List.nodup_nil⟩, ?_, ?_⟩
  · unfold Book.left
    rw [hL]
  · unfold Book.left
    rw [hL]
    omega

/-- **A request delivered again is one commitment (Section 2, "The bottleneck").** From any book, a trace of debits
whose identifiers are all recorded changes nothing, whatever debits they state: the request is debited (and its
reviewers drawn) once. And an action already admitted is refused if delivered again. -/
theorem redelivered_once (s : Book) (es : List ReqStep)
    (hes : ∀ e ∈ es, ∃ r x, e = .debit r x ∧ r ∈ s.record.map Prod.fst) :
    reqRun s es = some s ∧ ∀ r ∈ s.acted, reqStep s (.act r) = none := by
  constructor
  · induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨r, x, rfl, hr⟩ := hes e List.mem_cons_self
      have hstep : reqStep s (.debit r x) = some s := by simp only [reqStep, hr, ↓reduceIte]
      simp only [reqRun, hstep]
      exact ih (fun e he => hes e (List.mem_cons_of_mem _ he))
  · intro r hr
    simp only [reqStep, hr, not_true_eq_false, and_false, ↓reduceIte]

end Veil.InBriefIIB
