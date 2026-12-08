/-
veil: panels, plants and terms (Section 7). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Panels.lean` repeats every definition and statement word for word.
What is here: Propositions 7.3 (draws without replacement, in the moments of distinct seats), 7.12 (a certificate holds
at its load), 7.15 (drawing again) and 7.16 (terms); Proposition 7.22 as a statement about a process (part (b), and the
steps of (a) and (c) from chances given the past); the unnumbered claims of Section 7 that are in no other module; and
the arithmetic of Section 7's worked examples that has a closed form. Propositions 7.5, 7.10, 7.17 and 7.21 are stated in
`Veil.Levers`, and 7.19 and 7.20 in `Veil.Removal` and `Veil.Guarantee`; only the worked numbers that follow them are
stated here.
Model of a panel. Seats are `Fin N`. In a round state `ω` (of a finite type, weight `w ω ≥ 0`) the answers of all seats
on a planted item form a pattern `σ : Fin N → Bool` (`true`: passes) with law `Q ω`, any joint law: no independence or
exchangeability among seats is assumed. Honest seats pass a deliberate attempt and a plant alike, so the same law gives
the honest seats' answers on the attempt; adversarial seats (the set `Adv ω`) pass every attempt of their side and
answer plants as the pattern says, that is, as they like. A panel of `k` distinct seats is drawn uniformly,
independently of the request and of the answers. Chances are real numbers; no probability theory is formalized.
Histories and `harmWithin` (Propositions 7.16 and 7.22) are those of `Veil.Ledger`; the expected total over rounds and
the count along a history (Proposition 7.22) are `Veil.expTotal` and `Veil.catchesAlong` of `Veil.Removal`.
-/
import Veil.Ledger
import Veil.Removal

open scoped BigOperators

namespace Veil.Panels

/-! ## Definitions -/

/-- (definition) The chance that every seat of the set `S` passes a planted item whose answers have the law `Q`. -/
noncomputable def plantPass {N : ℕ} (Q : (Fin N → Bool) → ℝ) (S : Finset (Fin N)) : ℝ :=
  ∑ σ, Q σ * (if ∀ i ∈ S, σ i = true then 1 else 0)

/-- (definition) The moment `π_j`: the chance that `j` distinct seats, drawn uniformly without replacement from the `N`
seats, all pass a planted item, averaged over the round states with weights `w`. -/
noncomputable def plantMoment {Ω : Type*} [Fintype Ω] (N j : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ) : ℝ :=
  ∑ ω, w ω * ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass (Q ω) S) / (N.choose j : ℝ))

/-- (definition) The chance that a deliberate attempt passes a panel of `k` distinct seats drawn uniformly without
replacement: every honest seat on the panel (one not in `Adv ω`) passes it, its answers having the law `Q ω` as on a
plant, and every adversarial seat passes it. -/
noncomputable def attemptPass {Ω : Type*} [Fintype Ω] (N k : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) : ℝ :=
  ∑ ω, w ω * ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      ∑ σ, Q ω σ * (if ∀ i ∈ S, i ∉ Adv ω → σ i = true then 1 else 0)) / (N.choose k : ℝ))

/-- (definition) The adversary's share per seat for a panel of `k` drawn from `N'` seats, at most `A` of them the
adversary's: `q̄_k = A/(N' − k + 1)`. -/
noncomputable def qbarK (N A k : ℕ) : ℝ := (A : ℝ) / ((N : ℝ) - k + 1)

/-- (definition) The chance of the pattern `ω` of passes when `n` draws pass independently, draw `i` with chance
`p i`. -/
noncomputable def indepLaw {n : ℕ} (p : Fin n → ℝ) (ω : Fin n → Bool) : ℝ :=
  ∏ i, if ω i = true then p i else 1 - p i

/-- (definition) No harm along the history `h` (newest outcome first): `harm h' x` is false at every step. With leaks as
the harms, the configuration has not leaked. -/
def clean {α : Type} (harm : List α → α → Bool) : List α → Prop
  | [] => True
  | x :: h => clean harm h ∧ harm h x = false

/-- (definition) The escape chance of a panel of `k` drawn uniformly without replacement from `good` honest and `bad`
adversarial seats (or units): blind rounds, of chance `s`, pass everything; otherwise adversarial members pass and
honest ones pass (miss the attempt) independently with chance `miss`. -/
noncomputable def panelEscape (s miss : ℝ) (good bad k : ℕ) : ℝ :=
  s + (1 - s) * ∑ j ∈ Finset.range (k + 1),
    ((good.choose j : ℝ) * (bad.choose (k - j) : ℝ) / ((good + bad).choose k : ℝ)) * miss ^ j

/-- (definition) The chance that such a panel refuses an honest request: adversarial members refuse every honest
request, honest ones refuse independently with chance `f`. -/
noncomputable def panelRefusal (f : ℝ) (good bad k : ℕ) : ℝ :=
  1 - (good.choose k : ℝ) / ((good + bad).choose k : ℝ) * (1 - f) ^ k

/-- (definition) The escape chance of the worked example with two authorizers, `ῑ = s + (1 − s)·ρ_A^2` with
`s = 1/100` and `ρ_A = 77/500` (it is `836971/25000000`). -/
noncomputable def iota2 : ℝ := 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2

/-- (definition) The same with three authorizers, `s + (1 − s)·ρ_A^3`. -/
noncomputable def iota3 : ℝ := 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3

/-- (definition) The records of Section 10's round: `U = 90·10⁻⁷ + 10·10⁻⁵`. -/
noncomputable def recU : ℝ := 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)

/-- (definition) The common cap of Section 10's round (`n = 100`, `m = 6`, `γ = 1/1000`, allotment
`a = 9/100000`, records `recU`) when the escape chance used for the deliberate charge is `ι`: `a/(γ·ι·m + U)`. -/
noncomputable def capAt (ι : ℝ) : ℝ := (9 / 100000) / (1 / 1000 * ι * 6 + recU)

/-! ## Proposition 7.2's neighborhood: tightness, the gap Δ, and the share per seat -/

/-- **Proposition 7.2's bound is attained (Section 7).** In every state `ω` (weights `P ω`) let a drawn authorizer be
adversarial with chance exactly `qbar`, honest ones pass attempts and plants with chance `θ ω`, and adversarial ones
pass every attempt and catch every plant. Then a drawn authorizer passes the attempt with chance `qbar + (1 − qbar)·θ ω`
and a plant with chance `(1 − qbar)·θ ω`, and all `k` pass the attempt with chance exactly
`Σ_j C(k, j)·qbar^(k − j)·π_j`, `π_j = Σ_ω P ω·((1 − qbar)·θ ω)^j`: the bound of `Veil.plants_certify` holds with
equality. -/
theorem plants_certify_attained {Ω : Type*} [Fintype Ω] (P θ : Ω → ℝ) (qbar : ℝ) (k : ℕ) :
    ∑ ω, P ω * (qbar + (1 - qbar) * θ ω) ^ k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) * ∑ ω, P ω * ((1 - qbar) * θ ω) ^ j := by
  sorry

/-- **Plants that are easier than attempts (Section 7).** A drawn authorizer is adversarial with chance
`q' ∈ [0, qbar]`, `q' ≤ 1`; honest ones pass a plant with chance `θ` and a real attempt with chance `θr ≤ θ + Δ`,
`Δ ≥ 0`; adversarial ones pass every attempt and a plant with chance `a ≥ 0`. Its chance on the attempt is at most
`qbar + Δ` plus its chance on the plant: the premise of `Veil.plants_certify` holds with `qbar + Δ` in place of `qbar`.
-/
theorem pass_le_gap (q' qbar θ θr a Δ : ℝ) (hq0 : 0 ≤ q') (hq1 : q' ≤ 1) (hq : q' ≤ qbar) (ha : 0 ≤ a)
    (hΔ : 0 ≤ Δ) (hθr : θr ≤ θ + Δ) :
    q' + (1 - q') * θr ≤ (qbar + Δ) + (q' * a + (1 - q') * θ) := by
  sorry

/-- **The share per seat (Section 7).** If the adversary holds at most `bound` of the `N'` seats left after the
requester's own are excluded (by Proposition 12.8, `bound = Σ_j m_j·c_j + R_N`, `Veil.seats_le`), a seat drawn uniformly
from them is adversarial with chance at most `bound/N'`, the share `q̄`. -/
theorem seat_draw_share (N' : ℕ) (Adv : Finset (Fin N')) (bound : ℝ) (hA : (Adv.card : ℝ) ≤ bound) :
    ∑ i : Fin N', (if i ∈ Adv then (1 : ℝ) / N' else 0) ≤ bound / N' := by
  sorry

/-- **Refusals are set mostly by the adversarial share (Section 7).** With `f_A = q + (1 − q)·f`, the adversarial part
`q` exceeds the honest part `(1 − q)·f` whenever `q` exceeds `f` (`0 ≤ f`). -/
theorem refusal_mostly_adversarial (q f : ℝ) (hf0 : 0 ≤ f) (hfq : f < q) :
    (1 - q) * f < q := by
  sorry

/-! ## The draw: distinct seats against independent draws, and Proposition 7.3 -/

/-- **Distinct seats pass less often than independent draws (Section 7).** For any law `Q` of the answers of `N` seats
on a plant, the chance that `j` distinct seats drawn uniformly all pass is at most the chance that `j` seats drawn
independently and uniformly, perhaps the same seat twice, all pass. -/
theorem distinct_le_independent (N j : ℕ) (Q : (Fin N → Bool) → ℝ) (hQ : ∀ σ, 0 ≤ Q σ) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass Q S) / (N.choose j : ℝ) ≤
      (∑ t : Fin j → Fin N, ∑ σ, Q σ * (if ∀ l, σ (t l) = true then 1 else 0)) / (N : ℝ) ^ j := by
  sorry

/-- (definition) The worked example's pattern of answers on a plant: seat `0`, the adversary's, refuses it, and the
other nine seats pass it. -/
def tenSeatPattern : Fin 10 → Bool := fun i => decide (i ≠ 0)

/-- **Distinct seats can break Proposition 7.2's bound (Section 7).** Ten seats, seat `0` adversarial, one round state,
a blind round: every honest seat passes everything, and the adversarial seat catches every plant (the law of the answers
on a plant puts all its weight on `tenSeatPattern`). A panel of two distinct seats passes the attempt with chance `1`;
one seat passes a plant with chance `9/10`; two distinct seats with chance `36/45`; two independent draws with chance
`81/100`. With the share `q̄ = 1/10`, `q̄^2 + 2·q̄·π_1 + π_2` is `1` with the independent `π_2` and `99/100 < 1` with
the distinct one. -/
theorem worked_distinct_breaks :
    attemptPass 10 2 (fun _ : Unit => 1) (fun _ σ => if σ = tenSeatPattern then 1 else 0) (fun _ => {0}) = 1 ∧
      plantMoment 10 1 (fun _ : Unit => 1) (fun _ σ => if σ = tenSeatPattern then 1 else 0) = 9 / 10 ∧
      plantMoment 10 2 (fun _ : Unit => 1) (fun _ σ => if σ = tenSeatPattern then 1 else 0) = 36 / 45 ∧
      (∑ t : Fin 2 → Fin 10, ∑ σ : Fin 10 → Bool, (if σ = tenSeatPattern then (1 : ℝ) else 0) *
          (if ∀ l, σ (t l) = true then 1 else 0)) / (10 : ℝ) ^ 2 = 81 / 100 ∧
      (1 / 10 : ℝ) ^ 2 + 2 * (1 / 10) * (9 / 10) + 81 / 100 = 1 ∧
      (1 / 10 : ℝ) ^ 2 + 2 * (1 / 10) * (9 / 10) + 36 / 45 = 99 / 100 := by
  sorry

/-- **Proposition 7.3(a), draws without replacement (Section 7).** A panel of `k ≤ N` seats is drawn uniformly without
replacement from `N` seats, at most `A` of them the adversary's in every round state; honest seats pass an attempt and a
plant alike; adversarial seats pass every attempt and answer plants as they like. Then all `k` pass a deliberate attempt
with chance at most `Σ_{j ≤ k} C(k, j)·q̄_k^(k − j)·π_j`, where `π_j` is the chance that `j` distinct seats drawn the
same way all pass a plant and `q̄_k = A/(N − k + 1)`. -/
theorem draws_le {Ω : Type*} [Fintype Ω] (N A k : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ) (hA : ∀ ω, (Adv ω).card ≤ A)
    (hk : k ≤ N) :
    attemptPass N k w Q Adv ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) * plantMoment N j w Q := by
  sorry

/-- **Proposition 7.3(a), the pair form (Section 7).** Under the premises of `draws_le`, with the weights and every
state's law of answers summing to one, for every `k` with `2 ≤ k ≤ N` all `k` pass a deliberate attempt with chance at
most `q̄_2^2 + 2·q̄_2·π_1 + π_2`, `q̄_2 = A/(N − 1)`. -/
theorem draws_pair_le {Ω : Type*} [Fintype Ω] (N A k : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hQ : ∀ ω σ, 0 ≤ Q ω σ)
    (hQ1 : ∀ ω, ∑ σ, Q ω σ = 1) (hA : ∀ ω, (Adv ω).card ≤ A) (hk2 : 2 ≤ k) (hk : k ≤ N) :
    attemptPass N k w Q Adv ≤
      qbarK N A 2 ^ 2 + 2 * qbarK N A 2 * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  sorry

/-- **Proposition 7.3(b), blind rounds read from plants (Section 7).** Under the premises of `draws_le`, with every
state's law of answers summing to one, let the blind states be those in which every honest seat passes every plant
(every pattern of positive weight has every honest seat passing). If `q̄_k < 1`, the chance `s` of a blind state is at
most `π_k/(1 − q̄_k)^k`. -/
theorem from_plants {Ω : Type*} [Fintype Ω] (N A k : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (blind : Ω → Bool) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ)
    (hQ1 : ∀ ω, ∑ σ, Q ω σ = 1) (hA : ∀ ω, (Adv ω).card ≤ A) (hk : k ≤ N)
    (hblind : ∀ ω, blind ω = true → ∀ σ, Q ω σ ≠ 0 → ∀ i, i ∉ Adv ω → σ i = true)
    (hq : qbarK N A k < 1) :
    (∑ ω, if blind ω = true then w ω else 0) ≤ plantMoment N k w Q / (1 - qbarK N A k) ^ k := by
  sorry

/-- **The worked numbers after Proposition 7.3 (Section 7).** With `N' = 95` and `k = 3`, `q̄_k` exceeds `A/N'` by the
factor `95/93`. In the limit of a large pool (`q̄_k = q̄ = 6/100`), with `s = 1/100` and honest seats missing with
chance `1/10` outside blind rounds, `π_j = s·(1 − q̄)^j + (1 − s)·((1 − q̄)/10)^j`: `π_2` is `0.0176` and `π_3` is
`0.0091` (to four decimals); `π_3` is below `s`, while `π_2/(1 − q̄)^2`, `0.0199`, and `π_3/(1 − q̄)^3`, `0.0110`, bound
`s`. (The text says that `π_2` and `π_3` are each below `s`; `π_2 = 0.0176` is not: see the control
`worked_pi2_not_below_s`.) -/
theorem worked_draws :
    (∀ A : ℝ, 0 < A → (A / (95 - 3 + 1)) / (A / 95) = 95 / 93) ∧
      |(1 / 100 : ℝ) * (94 / 100) ^ 2 + 99 / 100 * (94 / 100 * (1 / 10)) ^ 2 - 176 / 10000| ≤ 1 / 20000 ∧
      |(1 / 100 : ℝ) * (94 / 100) ^ 3 + 99 / 100 * (94 / 100 * (1 / 10)) ^ 3 - 91 / 10000| ≤ 1 / 20000 ∧
      (1 / 100 : ℝ) * (94 / 100) ^ 3 + 99 / 100 * (94 / 100 * (1 / 10)) ^ 3 < 1 / 100 ∧
      |((1 / 100 : ℝ) * (94 / 100) ^ 2 + 99 / 100 * (94 / 100 * (1 / 10)) ^ 2) / (94 / 100) ^ 2 - 199 / 10000| ≤
        1 / 20000 ∧
      |((1 / 100 : ℝ) * (94 / 100) ^ 3 + 99 / 100 * (94 / 100 * (1 / 10)) ^ 3) / (94 / 100) ^ 3 - 110 / 10000| ≤
        1 / 20000 ∧
      (1 / 100 : ℝ) ≤ ((1 / 100) * (94 / 100) ^ 2 + 99 / 100 * (94 / 100 * (1 / 10)) ^ 2) / (94 / 100) ^ 2 ∧
      (1 / 100 : ℝ) ≤ ((1 / 100) * (94 / 100) ^ 3 + 99 / 100 * (94 / 100 * (1 / 10)) ^ 3) / (94 / 100) ^ 3 := by
  sorry

/-- **Equal seats per unit: the two shares agree (Section 7).** If each of `U` units holds `c > 0` seats and `a` of the
units are the adversary's, the adversary's share of seats, `a·c/(U·c)`, is its share of units, `a/U`. -/
theorem unit_share_eq (a U c : ℕ) (hc : 0 < c) :
    ((a * c : ℕ) : ℝ) / ((U * c : ℕ) : ℝ) = (a : ℝ) / U := by
  sorry

/-- **The worked numbers after Proposition 7.5 (Section 7).** Nineteen units of five seats, six of them adversarial,
`s = 1/100`, honest members missing with chance `1/10` and refusing an honest request with chance `1/100`. Drawing three
distinct units (one seat each) an attempt escapes with chance `0.0554`, against `0.0640` for three seats drawn from the
`95` (to four decimals). The target `0.015` needs five units (fewer fail) and six seats (fewer fail), and at those sizes
honest requests are refused with chance `0.895` and `0.911` (to three decimals). -/
theorem worked_units :
    |panelEscape (1 / 100) (1 / 10) 13 6 3 - 554 / 10000| ≤ 1 / 20000 ∧
      |panelEscape (1 / 100) (1 / 10) 65 30 3 - 640 / 10000| ≤ 1 / 20000 ∧
      (∀ k < 5, 15 / 1000 < panelEscape (1 / 100) (1 / 10) 13 6 k) ∧
      panelEscape (1 / 100) (1 / 10) 13 6 5 ≤ 15 / 1000 ∧
      (∀ k < 6, 15 / 1000 < panelEscape (1 / 100) (1 / 10) 65 30 k) ∧
      panelEscape (1 / 100) (1 / 10) 65 30 6 ≤ 15 / 1000 ∧
      |panelRefusal (1 / 100) 13 6 5 - 895 / 1000| ≤ 1 / 2000 ∧
      |panelRefusal (1 / 100) 65 30 6 - 911 / 1000| ≤ 1 / 2000 := by
  sorry

/-- **The worked numbers on what plants certify (Section 7).** With `q̄ = 6/100` and honest authorizers missing with
chance `1/10`, plants are passed with chance `π_1 = 47/500` (`0.094`) when the adversarial ones catch them all, and
`q̄ + π_1 = 77/500` is the `ρ_A` used. An honest miss of `2/10` on real attempts against `1/10` on plants is the gap
`Δ = 47/500`, and the escape chance at two authorizers is then `0.071` against `0.033` (to three decimals), more than
double. With the caps of Section 12's example the share is `(6·5 + 2)/100 = 32/100`. The most seats a two-thirds quorum
among `100` tolerates is `33` (`3f + 1 ≤ 100`); with one state holding them, `ρ_A ≤ 33/100 + (67/100)/10 = 397/1000`;
two authorizers give an escape chance of `0.166`; the target `0.015` needs six; and with `f = 1/100` an honest action is
then refused by at least one of six with chance up to `0.915`. -/
theorem worked_plants :
    (1 - 6 / 100 : ℝ) * (1 / 10) = 47 / 500 ∧ (6 / 100 : ℝ) + 47 / 500 = 77 / 500 ∧
      (1 - 6 / 100 : ℝ) * (2 / 10 - 1 / 10) = 47 / 500 ∧
      |(1 / 100 : ℝ) + (1 - 1 / 100) * (6 / 100 + 47 / 500 + 47 / 500) ^ 2 - 71 / 1000| ≤ 1 / 2000 ∧
      |iota2 - 33 / 1000| ≤ 1 / 2000 ∧
      2 * iota2 < (1 / 100 : ℝ) + (1 - 1 / 100) * (6 / 100 + 47 / 500 + 47 / 500) ^ 2 ∧
      ((6 * 5 + 2) / 100 : ℝ) = 32 / 100 ∧
      3 * 33 + 1 ≤ 100 ∧ ¬ 3 * 34 + 1 ≤ 100 ∧
      (33 / 100 : ℝ) + (1 - 33 / 100) * (1 / 10) = 397 / 1000 ∧
      |(1 / 100 : ℝ) + (1 - 1 / 100) * (397 / 1000) ^ 2 - 166 / 1000| ≤ 1 / 2000 ∧
      (∀ k : ℕ, (1 / 100 : ℝ) + (1 - 1 / 100) * (397 / 1000) ^ k ≤ 15 / 1000 ↔ 6 ≤ k) ∧
      |1 - (1 - (33 / 100 + (1 - 33 / 100) * (1 / 100) : ℝ)) ^ 6 - 915 / 1000| ≤ 1 / 2000 := by
  sorry

/-! ## Refusals and the approval freeze: the worked numbers -/

/-- **The doubt a seat passes (Section 7).** A seat with `x = 52`, `p_0 = 1/100` and `p_1 = 9/10` passes a request it
believes harmful with chance `ϑ` exactly when `ϑ < ((1 + y)/(1 + x) − p_0)/(p_1 − p_0)` (the condition of
`Veil.Levers.pass_iff`). That doubt is `0.0100` when refusing is free (`y = 0`) and `0.0312` when a refusal costs the
seat its gain (`y = 1`) (to four decimals): the charge more than triples it. -/
theorem worked_doubt :
    |((1 + 0) / (1 + 52) - 1 / 100) / (9 / 10 - 1 / 100 : ℝ) - 100 / 10000| ≤ 1 / 20000 ∧
      |((1 + 1) / (1 + 52) - 1 / 100) / (9 / 10 - 1 / 100 : ℝ) - 312 / 10000| ≤ 1 / 20000 ∧
      3 * (((1 + 0) / (1 + 52) - 1 / 100) / (9 / 10 - 1 / 100 : ℝ)) <
        ((1 + 1) / (1 + 52) - 1 / 100) / (9 / 10 - 1 / 100 : ℝ) := by
  sorry

/-- **The freeze in numbers (Section 7).** With `x = 52` and `y = 0` a seat freezes once `p_0 ≥ 1/53`, which is `0.0189`
to four decimals. At `p_0 = 1/100` a freeze, `p_0 ≥ (1 + y)/(1 + x)`, needs `x ≥ 99` when `y = 0` and `x ≥ 199` when
`y = 1`. In Section 10's round at two authorizers with `u° = u` and unit demands, refusing all work has the larger
hazard exactly when `λ·(m·γ + U) > m·γ·ῑ + U` (`Veil.switch_iff`), that is once `λ` exceeds `(m·γ·ῑ + U)/(m·γ + U)`,
which is `0.0507`; at `λ = 1/10` that hazard is `1.97` times the hazard of serving all. -/
theorem worked_freeze :
    |(1 / 53 : ℝ) - 189 / 10000| ≤ 1 / 20000 ∧
      (∀ x : ℝ, 0 < 1 + x → ((1 + 0) / (1 + x) ≤ (1 / 100 : ℝ) ↔ 99 ≤ x)) ∧
      (∀ x : ℝ, 0 < 1 + x → ((1 + 1) / (1 + x) ≤ (1 / 100 : ℝ) ↔ 199 ≤ x)) ∧
      (∀ lam : ℝ, (6 * (1 / 1000) * iota2 + recU < lam * (6 * (1 / 1000) + recU) ↔
        (6 * (1 / 1000) * iota2 + recU) / (6 * (1 / 1000) + recU) < lam)) ∧
      |(6 * (1 / 1000) * iota2 + recU) / (6 * (1 / 1000) + recU) - 507 / 10000| ≤ 1 / 20000 ∧
      |(1 / 10) * (6 * (1 / 1000) + recU) / (6 * (1 / 1000) * iota2 + recU) - 197 / 100| ≤ 1 / 200 := by
  sorry

/-! ## Classes and loads: the rule for classes and Proposition 7.12 -/

/-- **Bounds for two classes do not bound their intersection (Section 7).** For every level `b > 0` there are three
requests with weights and pass chances, and two classes `A` and `B`, such that the mean pass chance is at most `b` on
`A` and on `B` while on `A ∩ B`, which has positive weight, every request passes with chance one. -/
theorem class_intersection (b : ℝ) (hb0 : 0 < b) :
    ∃ (w θ : Fin 3 → ℝ) (A B : Finset (Fin 3)), (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) ∧
      ∑ i ∈ A, w i * θ i ≤ b * ∑ i ∈ A, w i ∧ ∑ i ∈ B, w i * θ i ≤ b * ∑ i ∈ B, w i ∧
      0 < ∑ i ∈ A ∩ B, w i ∧ ∀ i ∈ A ∩ B, θ i = 1 := by
  sorry

/-- **The largest bound is used (Section 7, and Proposition 7.12(2)).** The adversary chooses the class (or the band of
load) of its attempt, at random if it likes, with chances `x`; in class `i` the escape chance can reach its bound `β i`.
A number `c` bounds the escape chance against every such choice exactly when it is at least the largest bound. -/
theorem worst_choice_iff {ι : Type*} [Fintype ι] [Nonempty ι] (β : ι → ℝ) (c : ℝ) :
    (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → ∑ i, x i * β i ≤ c) ↔
      Finset.univ.sup' Finset.univ_nonempty β ≤ c := by
  sorry

open Classical in
/-- **Proposition 7.12(1), a certificate holds at its load (Section 7).** Round states `ω` have weights `w ω` and a load
`load ω`; the authorizers' behavior in each state is any admissible element of `β`, and `allPass b` is the chance that
all `k` authorizers pass under behavior `b`; behavior `b₁` (every authorizer passes) is admissible and has
`allPass b₁ = 1`. Plants run only in rounds whose load lies in `Λ`, so the law `rec θ` of every record of the plants
depends on the behaviors `θ` only through the states whose load lies in `Λ`. Let `bound` be any rule that turns the
record's law into a bound valid, for every admissible `θ`, on the chance that all `k` pass in the rounds whose load lies
in a band disjoint from `Λ` and of positive weight. Then that bound is at least `1` for every admissible `θ`: at such
loads the upper end of `ῑ` is `1`, and the certified charge `c = γ·ῑ` is at least `γ`. -/
theorem uncertified_outside {Ω R β : Type*} [Fintype Ω] (w load : Ω → ℝ) (Λ band : Set ℝ)
    (adm : β → Prop) (allPass : β → ℝ) (b₁ : β) (hb₁ : adm b₁) (hb₁1 : allPass b₁ = 1)
    (rec : (Ω → β) → R) (hrec : ∀ θ θ' : Ω → β, (∀ ω, load ω ∈ Λ → θ ω = θ' ω) → rec θ = rec θ')
    (bound : R → ℝ) (hband : ∀ ω, load ω ∈ band → load ω ∉ Λ)
    (hpos : 0 < ∑ ω, if load ω ∈ band then w ω else 0)
    (hvalid : ∀ θ : Ω → β, (∀ ω, adm (θ ω)) →
      (∑ ω, if load ω ∈ band then w ω * allPass (θ ω) else 0) / (∑ ω, if load ω ∈ band then w ω else 0) ≤
        bound (rec θ)) :
    ∀ θ : Ω → β, (∀ ω, adm (θ ω)) → 1 ≤ bound (rec θ) := by
  sorry

/-- **Proposition 7.12(3), a change moves the load of every class (Section 7).** The seats of a pool check classes
`c`; class `c` brings `n c` requests, each reviewed by `k c` seats at seat-time `τ` a review, and the seats have
seat-time `S > 0`. The load, `Σ_c n c·k c·τ/S`, is one number for all the classes. Changing the number of reviews
in class `c₀` to `k'` moves it by `n c₀·(k' − k c₀)·τ/S`, and raises it when `n c₀ > 0`, `τ > 0` and `k' > k c₀`; at the
new load `uncertified_outside` applies to every class the seats check. -/
theorem load_change {C : Type*} [Fintype C] [DecidableEq C] (n k : C → ℝ) (τ S : ℝ) (c₀ : C) (k' : ℝ)
    (hS : 0 < S) :
    (∑ c, n c * Function.update k c₀ k' c * τ) / S = (∑ c, n c * k c * τ) / S + n c₀ * (k' - k c₀) * τ / S ∧
      (0 < n c₀ → 0 < τ → k c₀ < k' → (∑ c, n c * k c * τ) / S < (∑ c, n c * Function.update k c₀ k' c * τ) / S) := by
  sorry

/-- **The worked numbers after Proposition 7.12 (Section 7).** A third authorizer on the half of every party's exposure
that lies in one class raises the reviews per unit of exposure from `2` to `(3 + 2)/2`, the load by a quarter. Until
plants have been run at the new load the certificate charges every class on those seats at `ῑ = 1`: at the common cap
`θ*` that is `γ·m·θ*·(1 − ῑ)` more than before, `1.7·10⁻³`, which is `18.7` allotments `a = 9·10⁻⁵`. -/
theorem worked_load :
    ((3 + 2) / 2 : ℝ) / 2 = 5 / 4 ∧
      |1 / 1000 * 6 * capAt iota2 * (1 - iota2) - 17 / 10000| ≤ 5 / 100000 ∧
      |1 / 1000 * 6 * capAt iota2 * (1 - iota2) / (9 / 100000) - 187 / 10| ≤ 5 / 100 := by
  sorry

/-! ## Search outside the bottleneck (Proposition 7.14): the worked numbers -/

/-- **The worked numbers of Proposition 7.14 (Section 7).** At two authorizers (`ῑ = 0.0335`) the least number of
candidates that yields one passing a copy with chance at least `0.95` is `88`, and with chance `0.99` it is `136`; at
three (`ῑ = 0.0136`), `219` and `336` (`Veil.lock_iff`). Against an exact copy the deliberate term is `1/ῑ = 29.9` times
its certified value, and six parties attempting every round at the common cap, each attempt chosen on the copy, harm
within `100` rounds with chance `1 − (1 − γ·m·θ*)^100 = 0.160`. The common cap `a/(γ·max(ῑ, τ)·m + U)` is `0.127` (work
`12.69`) at `τ = 1/10`, `0.029` (`2.89`) at `τ = 1/2` and `0.015` (`1.47`) at `τ = 1`. -/
theorem worked_search :
    (∀ Q : ℕ, (1 - iota2) ^ Q ≤ 1 / 20 ↔ 88 ≤ Q) ∧ (∀ Q : ℕ, (1 - iota2) ^ Q ≤ 1 / 100 ↔ 136 ≤ Q) ∧
      (∀ Q : ℕ, (1 - iota3) ^ Q ≤ 1 / 20 ↔ 219 ≤ Q) ∧ (∀ Q : ℕ, (1 - iota3) ^ Q ≤ 1 / 100 ↔ 336 ≤ Q) ∧
      |1 / iota2 - 299 / 10| ≤ 5 / 100 ∧
      |1 - (1 - 1 / 1000 * 1 * 6 * capAt iota2) ^ 100 - 160 / 1000| ≤ 1 / 2000 ∧
      |capAt (1 / 10) - 127 / 1000| ≤ 1 / 2000 ∧ |100 * capAt (1 / 10) - 1269 / 100| ≤ 1 / 200 ∧
      |capAt (1 / 2) - 29 / 1000| ≤ 1 / 2000 ∧ |100 * capAt (1 / 2) - 289 / 100| ≤ 1 / 200 ∧
      |capAt 1 - 15 / 1000| ≤ 1 / 2000 ∧ |100 * capAt 1 - 147 / 100| ≤ 1 / 200 := by
  sorry

/-! ## Proposition 7.15, drawing again -/

/-- **Proposition 7.15(1), the exact form (Section 7).** Let `r + 1` draws pass the checks independently, draw `i` with
chance `p i`, and let the protocol execute a passing draw whenever one passes (the least suspect of those that pass).
The attempt escapes with chance `1 − Π_i (1 − p i)`. -/
theorem redraw_escape_eq (r : ℕ) (p : Fin (r + 1) → ℝ) :
    ∑ ω, (if ∃ i, ω i = true then indepLaw p ω else 0) = 1 - ∏ i, (1 - p i) := by
  sorry

/-- **Proposition 7.15(1), the bound (Section 7).** If every draw passes with chance at most `ῑ ≤ 1`, that protocol lets
an attempt escape with chance at most `1 − (1 − ῑ)^(r + 1)`, and with exactly that chance when every draw passes with
chance `ῑ`. -/
theorem redraw_escape_le (r : ℕ) (p : Fin (r + 1) → ℝ) (ι : ℝ) (hp : ∀ i, p i ≤ ι) (hι : ι ≤ 1) :
    ∑ ω, (if ∃ i, ω i = true then indepLaw p ω else 0) ≤ 1 - (1 - ι) ^ (r + 1) ∧
      ∑ ω, (if ∃ i, ω i = true then indepLaw (fun _ : Fin (r + 1) => ι) ω else 0) = 1 - (1 - ι) ^ (r + 1) := by
  sorry

/-- **Proposition 7.15(2), redraws as evidence only (Section 7).** The passes of the first draw and of `r` redraws have
any joint law `P`. If the protocol executes the first draw when it passes and never a redraw (an escape needs the first
draw to pass), and the first draw passes with chance at most `ῑ`, an attempt escapes with chance at most `ῑ`, whatever
the redraws are. -/
theorem first_draw_le (r : ℕ) (P : (Fin (r + 1) → Bool) → ℝ) (esc : (Fin (r + 1) → Bool) → Bool) (ι : ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (hesc : ∀ ω, esc ω = true → ω 0 = true)
    (h0 : ∑ ω, (if ω 0 = true then P ω else 0) ≤ ι) :
    ∑ ω, (if esc ω = true then P ω else 0) ≤ ι := by
  sorry

/-- **The worked numbers of Proposition 7.15 (Section 7).** With `ῑ = 0.0335` (two authorizers) and two redraws,
executing the least suspect passing draw lets an attempt escape with chance `1 − (1 − ῑ)^3`, which is `0.0971`, `2.9`
times `ῑ`. -/
theorem worked_redraw :
    |1 - (1 - iota2) ^ 3 - 971 / 10000| ≤ 1 / 20000 ∧ |(1 - (1 - iota2) ^ 3) / iota2 - 29 / 10| ≤ 5 / 100 := by
  sorry

/-! ## Proposition 7.16, terms -/

/-- **Proposition 7.16(a), leaked by the end of a term (Section 7).** Rounds follow a process of `Veil.Ledger`;
`leak h x` says that the configuration leaks in the round that extends history `h` by `x`. If at every reachable history
at which it has not leaked it leaks in the next round with chance at most `ℓ ≤ 1`, then from every such history it has
leaked within `T` rounds with chance at most `p_ℓ = 1 − (1 − ℓ)^T`, and `p_ℓ ≤ ℓ·T` (Bernoulli's inequality). -/
theorem leak_by_term_le {α : Type} [Fintype α] (P : Veil.Process α) (leak : List α → α → Bool) (ℓ : ℝ)
    (hℓ1 : ℓ ≤ 1) (hℓ : ∀ h, Veil.Reach P h → clean leak h → Veil.harmNext P leak h ≤ ℓ) :
    (∀ T h, Veil.Reach P h → clean leak h → Veil.harmWithin P leak T h ≤ 1 - (1 - ℓ) ^ T) ∧
      ∀ T : ℕ, 1 - (1 - ℓ) ^ T ≤ ℓ * T := by
  sorry

/-- **Proposition 7.16(b), what a term certifies (Section 7).** Outcomes `ω` of a finite space have chances `P ω` summing
to one; `leaked ω` says that the configuration had leaked when it judged the attempt, `pass ω` that the attempt passed.
If it had leaked with chance at most `p_ℓ`, and an attempt it judged unleaked passed with chance at most `ῑ ≤ 1` given
that (a leaked one may pass with any chance up to `1`), the attempt passes with chance at most `p_ℓ + (1 − p_ℓ)·ῑ`. -/
theorem term_pass_le {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (leaked pass : Ω → Bool) (pl ι : ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1) (hι1 : ι ≤ 1)
    (hleak : ∑ ω, (if leaked ω = true then P ω else 0) ≤ pl)
    (hclean : ∑ ω, (if leaked ω = false ∧ pass ω = true then P ω else 0) ≤
      ι * ∑ ω, (if leaked ω = false then P ω else 0)) :
    ∑ ω, (if pass ω = true then P ω else 0) ≤ pl + (1 - pl) * ι := by
  sorry

/-- **The worked numbers of Proposition 7.16 (Section 7).** In Section 10's round at two authorizers the certificate uses
`ῑ' = p_ℓ + (1 − p_ℓ)·ῑ` with `p_ℓ = 1 − (1 − ℓ)^(T_c)`, and the common cap is `a/(γ·ῑ'·m + U)`. At `ℓ = 10⁻⁴` a round,
terms of `10`, `100`, `1,000` and `10,000` rounds give the caps `0.2851`, `0.2448`, `0.1044` and `0.0226` (to four
decimals); at `ℓ = 10⁻³` terms ten times shorter, `1`, `10`, `100` and `1,000`, give the same caps. -/
theorem worked_terms :
    |capAt ((1 - (1 - 1 / 10 ^ 4) ^ 10) + (1 - 1 / 10 ^ 4) ^ 10 * iota2) - 2851 / 10000| ≤ 1 / 20000 ∧
      |capAt ((1 - (1 - 1 / 10 ^ 4) ^ 100) + (1 - 1 / 10 ^ 4) ^ 100 * iota2) - 2448 / 10000| ≤ 1 / 20000 ∧
      |capAt ((1 - (1 - 1 / 10 ^ 4) ^ 1000) + (1 - 1 / 10 ^ 4) ^ 1000 * iota2) - 1044 / 10000| ≤ 1 / 20000 ∧
      |capAt ((1 - (1 - 1 / 10 ^ 4) ^ 10000) + (1 - 1 / 10 ^ 4) ^ 10000 * iota2) - 226 / 10000| ≤ 1 / 20000 ∧
      |capAt ((1 - (1 - 1 / 10 ^ 3) ^ 1) + (1 - 1 / 10 ^ 3) ^ 1 * iota2) - 2851 / 10000| ≤ 1 / 20000 ∧
      |capAt ((1 - (1 - 1 / 10 ^ 3) ^ 10) + (1 - 1 / 10 ^ 3) ^ 10 * iota2) - 2448 / 10000| ≤ 1 / 20000 ∧
      |capAt ((1 - (1 - 1 / 10 ^ 3) ^ 100) + (1 - 1 / 10 ^ 3) ^ 100 * iota2) - 1044 / 10000| ≤ 1 / 20000 ∧
      |capAt ((1 - (1 - 1 / 10 ^ 3) ^ 1000) + (1 - 1 / 10 ^ 3) ^ 1000 * iota2) - 226 / 10000| ≤ 1 / 20000 := by
  sorry

/-! ## What can be certified, and configurations re-drawn by batch -/

/-- **The blind-round chance as two bounds (Section 7).** A round is blind only if the configuration of its checks fails
(`cfg`) or a cause in the world does (`world`). If the first has chance at most `s_c` and the second at most `s_w`, a
round is blind with chance at most `s_c + s_w`. -/
theorem two_bounds {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (blind cfg world : Ω → Bool) (sc sw : ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (hcause : ∀ ω, blind ω = true → cfg ω = true ∨ world ω = true)
    (hc : ∑ ω, (if cfg ω = true then P ω else 0) ≤ sc) (hw : ∑ ω, (if world ω = true then P ω else 0) ≤ sw) :
    ∑ ω, (if blind ω = true then P ω else 0) ≤ sc + sw := by
  sorry

/-- **The worked numbers on batches (Section 7).** After `100` rounds with none blind, the least valid bound on `s̄` at
the level `1/6000` is `1 − (1/6000)^(1/100)`, which is `0.0833` (to four decimals); at that value the escape chance at
two authorizers is `0.105`, and the common cap of Section 10 is `0.122`, total work `12.17`. Nine batches a round give
`900 ≥ 866` draws in `100` rounds; at the level `δ/8 = 1/8000` a bound of `1/100` takes `895` draws with none blind (the
bound `1 − (1/8000)^(1/n)` is at most `1/100` exactly when `n ≥ 895`). -/
theorem worked_batches :
    |1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / 100) - 833 / 10000| ≤ 1 / 20000 ∧
      |(1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / 100)) + (1 / 6000 : ℝ) ^ ((1 : ℝ) / 100) * (77 / 500) ^ 2 - 105 / 1000| ≤
        1 / 2000 ∧
      |capAt ((1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / 100)) + (1 / 6000 : ℝ) ^ ((1 : ℝ) / 100) * (77 / 500) ^ 2) -
        122 / 1000| ≤ 1 / 2000 ∧
      |100 * capAt ((1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / 100)) + (1 / 6000 : ℝ) ^ ((1 : ℝ) / 100) * (77 / 500) ^ 2) -
        1217 / 100| ≤ 1 / 200 ∧
      9 * 100 = 900 ∧ 866 ≤ 900 ∧
      ∀ n : ℕ, 0 < n → (1 - (1 / 8000 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 100 ↔ 895 ≤ n) := by
  sorry

/-- **The closed-form numbers after Proposition 7.17 (Section 7).** With `q̄ = 6/100`, three plants a batch on panels of
two seats: a fully blind round escapes only when every plant's panel holds an adversarial seat, with chance
`(1 − (94/100)^2)^3 = 0.0016`; outside blind rounds (honest seats pass `1/10`) a batch halts with chance
`1 − (1 − ((1 − q̄)/10)^2)^3 = 0.026`, and up to `1 − (1 − ρ_A^2)^3 = 0.069` when adversarial seats pass plants. With
`900` draws at `δ/8 = 1/8000` the bound on the top moment, `1 − (1/8000)^(1/900)`, is `0.0099`, and divided by
`P + 1 = 4`, `0.0025` (to four decimals). -/
theorem worked_hold :
    |(1 - (94 / 100 : ℝ) ^ 2) ^ 3 - 16 / 10000| ≤ 1 / 20000 ∧
      |1 - (1 - (94 / 100 * (1 / 10) : ℝ) ^ 2) ^ 3 - 26 / 1000| ≤ 1 / 2000 ∧
      |1 - (1 - (77 / 500 : ℝ) ^ 2) ^ 3 - 69 / 1000| ≤ 1 / 2000 ∧
      |1 - (1 / 8000 : ℝ) ^ ((1 : ℝ) / 900) - 99 / 10000| ≤ 1 / 20000 ∧
      |(1 - (1 / 8000 : ℝ) ^ ((1 : ℝ) / 900)) / (3 + 1) - 25 / 10000| ≤ 1 / 20000 := by
  sorry

/-! ## Panels of judges without independence, and findings in two steps -/

/-- **Perfectly correlated judges attain `q_J` (Section 7).** Let `n` judges be all wrong together with chance
`q ∈ [0, 1]` and all right otherwise (a law on `Fin n → Bool`, `true` for a wrong vote). Each judge is wrong with chance
`q`, and for every threshold `1 ≤ τ ≤ n` the panel finds wrongly (at least `τ` wrong votes) with chance `q`: no panel
rule lowers the error below `q_J` without some independence. -/
theorem correlated_judges_attain (n τ : ℕ) (q : ℝ) (hτ : 1 ≤ τ) (hτn : τ ≤ n) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∀ i : Fin n, ∑ σ : Fin n → Bool,
        (if σ i = true then (if σ = (fun _ => true) then q else if σ = (fun _ => false) then 1 - q else 0) else 0) =
          q) ∧
      ∑ σ : Fin n → Bool, (if τ ≤ (Finset.univ.filter fun i => σ i = true).card then
        (if σ = (fun _ => true) then q else if σ = (fun _ => false) then 1 - q else 0) else 0) = q := by
  sorry

/-- **The trials a dependence-free budget allows (Section 7).** If each trial's wrongful chance is at most `n·q_J/τ`
(`Veil.panel_markov`) and the lifetime budget `ε_W` is kept by the union bound, `J` trials fit exactly when
`J ≤ ε_W·τ/(n·q_J)`: the cap of Proposition 7.18 with `n·q_J/τ` in place of `s_J`. -/
theorem markov_trials (εW n q τ : ℝ) (J : ℕ) (hn : 0 < n) (hq : 0 < q) (hτ : 0 < τ) :
    J * (n * q / τ) ≤ εW ↔ (J : ℝ) ≤ εW * τ / (n * q) := by
  sorry

/-- **Two methods with independent common causes (Section 7).** If a finding needs both steps to err, the steps err
independently, and step `i` errs with chance `e i` between its floor `s i ≥ 0` and `s i + r i`, the finding errs with
chance `e 1·e 2`, which lies between `s 1·s 2` and `(s 1 + r 1)·(s 2 + r 2)`: about the product of the two floors when
the residuals `r i` are small. -/
theorem two_step_floor (s₁ s₂ r₁ r₂ e₁ e₂ : ℝ) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (h₁ : s₁ ≤ e₁) (h₂ : s₂ ≤ e₂)
    (h₁' : e₁ ≤ s₁ + r₁) (h₂' : e₂ ≤ s₂ + r₂) :
    s₁ * s₂ ≤ e₁ * e₂ ∧ e₁ * e₂ ≤ (s₁ + r₁) * (s₂ + r₂) := by
  sorry

/-! ## Removal when the adversary can tell states apart -/

/-- **Waiting for a weak state gains nothing against the ledger (Section 7).** If in state `ω` (weight `w ω ≥ 0`) an
attempt harms with chance `η ω ≥ 0`, an adversary that attempts only in the states of a set `S` harms with chance
`Σ_{ω ∈ S} w ω·η ω` a round, at most the `Σ_ω w ω·η ω` of attempting in every round. -/
theorem ledger_selection_le {Ω : Type*} [Fintype Ω] (w η : Ω → ℝ) (S : Finset Ω) (hw : ∀ ω, 0 ≤ w ω)
    (hη : ∀ ω, 0 ≤ η ω) :
    ∑ ω ∈ S, w ω * η ω ≤ ∑ ω, w ω * η ω := by
  sorry

/-- **The worked numbers on states the adversary can tell apart (Section 7).** No blind rounds, `k = 2`, `q̄ = 6/100`,
`γ·θ = 1/1000`, every intercepted attempt referred, `g = 72/100`; honest authorizers miss with chance `0` in half the
rounds and `1/5` in the others. The escape chance is `(6/100)^2` and `(6/100 + (94/100)/5)^2` in the two states; the
certified one, their mean, is `0.0326`, and `0.0615` in the weaker rounds. With `η = γθ·ῑ` and `κ = (1 − ῑ)·g`, the
certified race bound `η/(η + κ)` is `4.67·10⁻⁵`, while an adversary attacking only in the weaker rounds harms before its
removal with chance `9.10·10⁻⁵`; with five lives, `1 − (κ/(η + κ))^5`, `4.55·10⁻⁴` against `2.34·10⁻⁴`. Against the
ledger it harms with chance `3.08·10⁻⁵` a round (half the rounds) against `3.26·10⁻⁵` for attacking in all. -/
theorem worked_states :
    let ιA : ℝ := (6 / 100) ^ 2
    let ιB : ℝ := (6 / 100 + (1 - 6 / 100) * (1 / 5)) ^ 2
    let ιc : ℝ := (ιA + ιB) / 2
    |ιc - 326 / 10000| ≤ 1 / 20000 ∧ |ιB - 615 / 10000| ≤ 1 / 20000 ∧
      |(1 / 1000 * ιc) / (1 / 1000 * ιc + (1 - ιc) * (72 / 100)) - 467 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧
      |(1 / 1000 * ιB) / (1 / 1000 * ιB + (1 - ιB) * (72 / 100)) - 910 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧
      |1 - ((1 - ιB) * (72 / 100) / (1 / 1000 * ιB + (1 - ιB) * (72 / 100))) ^ 5 - 455 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      |1 - ((1 - ιc) * (72 / 100) / (1 / 1000 * ιc + (1 - ιc) * (72 / 100))) ^ 5 - 234 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      |1 / 2 * (1 / 1000 * ιB) - 308 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧ |1 / 1000 * ιc - 326 / 10 ^ 7| ≤ 5 / 10 ^ 8 := by
  sorry

/-! ## A bypass closed when found (Proposition 7.21): the worked numbers -/

/-- **The worked numbers of Proposition 7.21 (Section 7).** Six parties use a bypass at the common cap `θ*`, so
`η_b = γ·m·θ*`, which is `1.74·10⁻³` a round. Never closed, the use harms within `100` rounds with chance `0.160` and
within `1,000` with `0.825`. With `κ_b = (1 − η_b)·ω_b` and the bound `η_b/(η_b + κ_b) + ℓ_b·η_b`: at `ω_b = 1/2`,
`ℓ_b = 1` it is `5.2·10⁻³`, `0.58` of `L = 9/1000`, and `192` times less than `1`; at `ω_b = 9/10`, `ℓ_b = 0`,
`1.9·10⁻³`; at `ω_b = 1/10`, `ℓ_b = 1`, `1.9·10⁻²`, about `2L`. With none missed, `13` planted escapes certify
`ω_b ≥ 1/2` at `δ_s = 1/6000` (the least `n` with `(1/2)^n ≤ 1/6000`) and `83` certify `9/10`. Replayed `20` times and
closed at five passes, an ordinary escape (`ῑ`) closes its class with chance `4.3·10⁻⁴`, and a bypass that passes half
its replays escapes the test with chance `5.9·10⁻³`. -/
theorem worked_bypass :
    let ηb : ℝ := 1 / 1000 * 6 * capAt iota2
    |ηb - 174 / 10 ^ 5| ≤ 5 / 10 ^ 6 ∧
      |1 - (1 - ηb) ^ 100 - 160 / 1000| ≤ 1 / 2000 ∧ |1 - (1 - ηb) ^ 1000 - 825 / 1000| ≤ 1 / 2000 ∧
      |ηb / (ηb + (1 - ηb) * (1 / 2)) + 1 * ηb - 52 / 10 ^ 4| ≤ 5 / 10 ^ 5 ∧
      |(ηb / (ηb + (1 - ηb) * (1 / 2)) + 1 * ηb) / (9 / 1000) - 58 / 100| ≤ 5 / 1000 ∧
      |1 / (ηb / (ηb + (1 - ηb) * (1 / 2)) + 1 * ηb) - 192| ≤ 1 / 2 ∧
      |ηb / (ηb + (1 - ηb) * (9 / 10)) + 0 * ηb - 19 / 10 ^ 4| ≤ 5 / 10 ^ 5 ∧
      |ηb / (ηb + (1 - ηb) * (1 / 10)) + 1 * ηb - 19 / 10 ^ 3| ≤ 5 / 10 ^ 4 ∧
      (∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ 1 / 6000 ↔ 13 ≤ n) ∧ (∀ n : ℕ, (9 / 10 : ℝ) ^ n ≤ 1 / 6000 ↔ 83 ≤ n) ∧
      |(∑ j ∈ Finset.Icc 5 20, ((20 : ℕ).choose j : ℝ) * iota2 ^ j * (1 - iota2) ^ (20 - j)) - 43 / 10 ^ 5| ≤
        5 / 10 ^ 6 ∧
      |(∑ j ∈ Finset.range 5, ((20 : ℕ).choose j : ℝ) * (1 / 2) ^ j * (1 / 2) ^ (20 - j)) - 59 / 10 ^ 4| ≤
        5 / 10 ^ 5 := by
  sorry

/-! ## Removal: the worked example and the unbounded life -/

/-- **The worked example of removal (Section 7).** Panels of twelve judges find against at ten or more; a judge is wrong
with chance `q_J = 1/4` and finds against an intercepted attempt with chance `π_J = 423/500`; the judges' common-cause
floor is `s_J = 10⁻⁴`. A trial's wrongful chance `w = s_J + (1 − s_J)·P(Bin(12, 1/4) ≥ 10)` is `1.376·10⁻⁴` and fifty
trials `0.0069 ≤ ε_W = 1/100`; the power `g = (1 − s_J)·P(Bin(12, 423/500) ≥ 10)` is `0.72`, and `g^2` is `0.52`. Every
refusal referred, at `k = 2` and `θ = 1`: `η = γ·ῑ` is `3.35·10⁻⁵` and `κ = (1 − ῑ)·g` is `0.70`; one life harms before
its removal with chance at most `η/(η + κ)`, `4.8·10⁻⁵`; five lives `5η/(η + κ)`, `2.4·10⁻⁴`, `2.7%` of `L = 9/1000`;
honest windows `J̄/ψ` with `J̄ = 50` last `2,513` rounds (`ψ = 1 − (1 − f)^2`, `f = 1/100`), or `373` when adversarial
authorizers frame (`ψ = 1 − (1 − f_A)^2`, `f_A = 694/10000`). At `k = 3`, five lives cost `9.6·10⁻⁵`, against
`γ·m·ῑ_3 = 8.2·10⁻⁵` a round without removal. Referral that reads evidence (`π_A = 9/10`, `π_H = 1/100`): five lives
cost `2.7·10⁻⁴` and honest windows last `251,256` rounds. -/
theorem worked_removal :
    let w : ℝ := 1 / 10 ^ 4 + (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (1 / 4) ^ j * (3 / 4) ^ (12 - j)
    let g : ℝ := (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j)
    let η : ℝ := 1 / 1000 * iota2
    let κ : ℝ := (1 - iota2) * g
    |w - 1376 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧ |50 * w - 69 / 10 ^ 4| ≤ 5 / 10 ^ 5 ∧ 50 * w ≤ 1 / 100 ∧
      |g - 72 / 100| ≤ 5 / 1000 ∧ |g ^ 2 - 52 / 100| ≤ 5 / 1000 ∧
      |η - 335 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧ |κ - 70 / 100| ≤ 5 / 1000 ∧
      |η / (η + κ) - 48 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      |5 * η / (η + κ) - 24 / 10 ^ 5| ≤ 5 / 10 ^ 6 ∧ |5 * η / (η + κ) / (9 / 1000) - 27 / 1000| ≤ 5 / 10 ^ 4 ∧
      |50 / (1 - (1 - 1 / 100 : ℝ) ^ 2) - 2513| ≤ 1 / 2 ∧
      |50 / (1 - (1 - 694 / 10000 : ℝ) ^ 2) - 373| ≤ 1 / 2 ∧
      |5 * (1 / 1000 * iota3) / (1 / 1000 * iota3 + (1 - iota3) * g) - 96 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      |1 / 1000 * 6 * iota3 - 82 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      |5 * η / (η + (1 - iota2) * (9 / 10 * g)) - 27 / 10 ^ 5| ≤ 5 / 10 ^ 6 ∧
      |50 / ((1 - (1 - 1 / 100 : ℝ) ^ 2) * (1 / 100)) - 251256| ≤ 1 / 2 := by
  sorry

/-- **The worked numbers of an unbounded life (Section 7).** With `w = 1.376·10⁻⁴` and an honest request refused with
chance `0.0199` a round, referring every refusal gives a rate of wrongful findings `w·0.0199`, `2.7·10⁻⁶` a round; the
chance `1 − (1 − rate)^t` reaches `1%` at `t = ln(0.99)/ln(1 − rate)`, `3,670` rounds, and `50%` at `253,136` (each the
crossing rounded to a whole round). When adversarial authorizers refuse at will an honest request is refused with chance
`1 − ((1 − 6/100)·(1 − 1/100))^2 = 0.134`, the rate is `1.8·10⁻⁵`, and `1%` comes after `545` rounds. Referral that
reads evidence (`π_H = 1/100`) divides the rate by `100`: `1%` after `367,036` rounds. -/
theorem worked_unbounded :
    let rate : ℝ := 1376 / 10 ^ 7 * (199 / 10000)
    let ψF : ℝ := 1 - ((1 - 6 / 100) * (1 - 1 / 100)) ^ 2
    |rate - 27 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧
      |Real.log (99 / 100) / Real.log (1 - rate) - 3670| ≤ 1 / 2 ∧
      |Real.log (1 / 2) / Real.log (1 - rate) - 253136| ≤ 1 / 2 ∧
      |ψF - 134 / 1000| ≤ 1 / 2000 ∧ |1376 / 10 ^ 7 * ψF - 18 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      |Real.log (99 / 100) / Real.log (1 - 1376 / 10 ^ 7 * ψF) - 545| ≤ 1 / 2 ∧
      |Real.log (99 / 100) / Real.log (1 - rate / 100) - 367036| ≤ 1 / 2 := by
  sorry

/-! ## Wrongful findings over an unbounded life (Proposition 7.22) -/

/-- (definition) The chance, from history `h`, that fewer than `J` of the next `t` rounds of the process `P` refer the
party to trial; `refer h x` says that the round extending `h` by the outcome `x` refers it. -/
noncomputable def fewerWithin {α : Type} [Fintype α] (P : Veil.Process α) (refer : List α → α → Bool) :
    ℕ → ℕ → List α → ℝ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 1
  | J + 1, t + 1, h => ∑ x, P.law h x *
      (if refer h x then fewerWithin P refer J t (x :: h) else fewerWithin P refer (J + 1) t (x :: h))

/-- **Proposition 7.22(b), wrongful findings over a life (Section 7).** Rounds follow a process of `Veil.Ledger`. In the
round that extends history `h` by `x` an honest party faces `trials h x` trials, over all the identities it holds in
turn (one that exits at its cap and returns as a newcomer is the same party), and `wrong h x` says that one of them
finds against it. If at every reachable history the chance of a wrongful finding in the next round is at most `w` times
the expected number of trials in it (as when each trial finds wrongly with chance at most `w` given the past, by the
union bound), then from every reachable history the chance of a wrongful finding within the next `t` rounds is at most
`w·E[N_t]`, with `E[N_t]` the expected number of trials in them. No cap enters the bound's form; `E[N_t]` is the
expected number of trials under the rule in force, which depends on the cap unless return is immediate. -/
theorem wrongful_le_trials {α : Type} [Fintype α] (P : Veil.Process α) (wrong : List α → α → Bool)
    (trials : List α → α → ℝ) (w : ℝ)
    (hw : ∀ h, Veil.Reach P h → Veil.harmNext P wrong h ≤ w * ∑ x, P.law h x * trials h x) :
    ∀ t h, Veil.Reach P h → Veil.harmWithin P wrong t h ≤ w * Veil.expTotal P.law trials t h := by
  sorry

/-- **Proposition 7.22(a), within one identity (Section 7).** As in `wrongful_le_trials`, for the trials of one identity
with trial cap `J`: if the trials counted along every reachable history (`Veil.catchesAlong`) are at most `J`, the
chance of a wrongful finding within the first `t` rounds is at most `w` times the expected number of trials in them
(`w·E[min(N, J)]`, the count stopping at the cap), and for `w ≥ 0` that is at most `w·J`. -/
theorem wrongful_within_cap {α : Type} [Fintype α] (P : Veil.Process α) (wrong : List α → α → Bool)
    (trials : List α → α → ℝ) (w J : ℝ) (hw0 : 0 ≤ w)
    (hw : ∀ h, Veil.Reach P h → Veil.harmNext P wrong h ≤ w * ∑ x, P.law h x * trials h x)
    (hJ : ∀ h, Veil.Reach P h → Veil.catchesAlong trials h ≤ J) (t : ℕ) :
    Veil.harmWithin P wrong t [] ≤ w * Veil.expTotal P.law trials t [] ∧
      w * Veil.expTotal P.law trials t [] ≤ w * J := by
  sorry

/-- **Proposition 7.22(c), from chances given the past to independent trials (Section 7).** If at every reachable
history the next round refers the party with chance at least `r ≥ 0`, then from every reachable history the chance that
fewer than `J` of the next `t` rounds refer it is at most the chance of fewer than `J` successes in `t` independent
trials of chance `r`, `Σ_{j < J} C(t, j)·r^j·(1 − r)^(t − j)`. -/
theorem fewer_le_binomial {α : Type} [Fintype α] (P : Veil.Process α) (refer : List α → α → Bool) (r : ℝ)
    (hr0 : 0 ≤ r) (hr : ∀ h, Veil.Reach P h → r ≤ Veil.harmNext P refer h) :
    ∀ J t h, Veil.Reach P h →
      fewerWithin P refer J t h ≤ ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j) := by
  sorry

/-- **Proposition 7.22(c), every finite cap is reached (Section 7).** If at every reachable history the next round
refers the party with chance at least `r > 0`, then for every cap `J` the chance that fewer than `J` of the first `t`
rounds refer it tends to `0` as `t` grows: the party reaches its cap with chance one. -/
theorem reaches_every_cap {α : Type} [Fintype α] (P : Veil.Process α) (refer : List α → α → Bool) (r : ℝ)
    (hr0 : 0 < r) (hr : ∀ h, Veil.Reach P h → r ≤ Veil.harmNext P refer h) (J : ℕ) :
    Filter.Tendsto (fun t : ℕ => fewerWithin P refer J t []) Filter.atTop (nhds 0) := by
  sorry

end Veil.Panels
