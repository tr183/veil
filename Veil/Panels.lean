/-
veil: panels, plants and terms (Section 7). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Panels_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
What is here: Propositions 7.3 (draws without replacement, in the moments of distinct seats), 7.6 (a certificate holds
at its load), 7.8 (drawing again) and 7.9 (terms); Proposition 7.15 as a statement about a process (part (b), and the
steps of (a) and (c) from chances given the past); the unnumbered claims of Section 7 that are in no other module; and
the arithmetic of Section 7's worked examples that has a closed form. Propositions 7.4, 7.5, 7.10 and 7.14 are stated in
`Veil.Levers`, and 7.12 and 7.13 in `Veil.Removal` and `Veil.Guarantee`; only the worked numbers that follow them are
stated here.
Model of a panel. Seats are `Fin N`. In a round state `ω` (of a finite type, weight `w ω ≥ 0`) the answers of all seats
on a planted item form a pattern `σ : Fin N → Bool` (`true`: passes) with law `Q ω`, any joint law: no independence or
exchangeability among seats is assumed. Honest seats pass a deliberate attempt and a plant alike, so the same law gives
the honest seats' answers on the attempt; adversarial seats (the set `Adv ω`) pass every attempt of their side and
answer plants as the pattern says, that is, as they like. A panel of `k` distinct seats is drawn uniformly,
independently of the request and of the answers. Chances are real numbers; no probability theory is formalized.
Histories and `harmWithin` (Propositions 7.9 and 7.15) are those of `Veil.Ledger`; the expected total over rounds and
the count along a history (Proposition 7.15) are `Veil.expTotal` and `Veil.catchesAlong` of `Veil.Removal`.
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
  have h : ∀ ω, P ω * (qbar + (1 - qbar) * θ ω) ^ k = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * qbar ^ (k - j) * (P ω * ((1 - qbar) * θ ω) ^ j) := by
    intro ω
    rw [add_comm, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Plants that are easier than attempts (Section 7).** A drawn authorizer is adversarial with chance
`q' ∈ [0, qbar]`, `q' ≤ 1`; honest ones pass a plant with chance `θ` and a real attempt with chance `θr ≤ θ + Δ`,
`Δ ≥ 0`; adversarial ones pass every attempt and a plant with chance `a ≥ 0`. Its chance on the attempt is at most
`qbar + Δ` plus its chance on the plant: the premise of `Veil.plants_certify` holds with `qbar + Δ` in place of `qbar`.
-/
theorem pass_le_gap (q' qbar θ θr a Δ : ℝ) (hq0 : 0 ≤ q') (hq1 : q' ≤ 1) (hq : q' ≤ qbar) (ha : 0 ≤ a)
    (hΔ : 0 ≤ Δ) (hθr : θr ≤ θ + Δ) :
    q' + (1 - q') * θr ≤ (qbar + Δ) + (q' * a + (1 - q') * θ) := by
  nlinarith [mul_le_mul_of_nonneg_left hθr (sub_nonneg.2 hq1), mul_nonneg hq0 hΔ, mul_nonneg hq0 ha]

/-- **The share per seat (Section 7).** If the adversary holds at most `bound` of the `N'` seats left after the
requester's own are excluded (by Proposition 13.6, `bound = Σ_j m_j·c_j + R_N`, `Veil.seats_le`), a seat drawn uniformly
from them is adversarial with chance at most `bound/N'`, the share `q̄`. -/
theorem seat_draw_share (N' : ℕ) (Adv : Finset (Fin N')) (bound : ℝ) (hA : (Adv.card : ℝ) ≤ bound) :
    ∑ i : Fin N', (if i ∈ Adv then (1 : ℝ) / N' else 0) ≤ bound / N' := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  exact div_le_div_of_nonneg_right hA (Nat.cast_nonneg _)

/-- **Refusals are set mostly by the adversarial share (Section 7).** With `f_A = q + (1 − q)·f`, the adversarial part
`q` exceeds the honest part `(1 − q)·f` whenever `q` exceeds `f` (`0 ≤ f`). -/
theorem refusal_mostly_adversarial (q f : ℝ) (hf0 : 0 ≤ f) (hfq : f < q) :
    (1 - q) * f < q := by
  nlinarith [mul_nonneg (le_of_lt (lt_of_le_of_lt hf0 hfq)) hf0]

/-! ## The draw: distinct seats against independent draws, and Proposition 7.3 -/

/-- (helper) For `m ≤ N`: `m(m − 1)⋯(m − j + 1)·N^j ≤ m^j·N(N − 1)⋯(N − j + 1)`. -/
theorem desc_le (m N : ℕ) (hmN : m ≤ N) : ∀ j : ℕ, m.descFactorial j * N ^ j ≤ m ^ j * N.descFactorial j
  | 0 => by simp
  | j + 1 => by
    have ih := desc_le m N hmN j
    have hk : (m - j) * N ≤ m * (N - j) := by
      rcases Nat.lt_or_ge m j with h | h
      · rw [Nat.sub_eq_zero_of_le h.le, zero_mul]
        exact Nat.zero_le _
      · have h2 : j ≤ N := h.trans hmN
        have h3 := Nat.mul_le_mul_left j hmN
        zify [h, h2] at h3 ⊢
        nlinarith
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc (m - j) * m.descFactorial j * (N ^ j * N) = ((m - j) * N) * (m.descFactorial j * N ^ j) := by ring
      _ ≤ (m * (N - j)) * (m ^ j * N.descFactorial j) := Nat.mul_le_mul hk ih
      _ = m ^ j * m * ((N - j) * N.descFactorial j) := by ring

/-- (helper) For `m ≤ N`: `C(m, j)/C(N, j) ≤ m^j/N^j`. -/
theorem choose_ratio_le (m N j : ℕ) (hmN : m ≤ N) :
    (m.choose j : ℝ) / (N.choose j : ℝ) ≤ (m : ℝ) ^ j / (N : ℝ) ^ j := by
  rcases Nat.lt_or_ge N j with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, div_zero]
    positivity
  · have hC : (0 : ℝ) < N.choose j := by exact_mod_cast Nat.choose_pos h
    have hN : (0 : ℝ) < (N : ℝ) ^ j := by
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        simp
      · exact pow_pos (by exact_mod_cast (lt_of_lt_of_le hj h)) j
    rw [div_le_div_iff₀ hC hN]
    have key := desc_le m N hmN j
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at key
    have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    refine le_of_mul_le_mul_left ?_ hf
    calc (j.factorial : ℝ) * ((m.choose j : ℝ) * (N : ℝ) ^ j) = ((j.factorial * m.choose j * N ^ j : ℕ) : ℝ) := by
          push_cast
          ring
      _ ≤ ((m ^ j * (j.factorial * N.choose j) : ℕ) : ℝ) := by exact_mod_cast key
      _ = (j.factorial : ℝ) * ((m : ℝ) ^ j * (N.choose j : ℝ)) := by
          push_cast
          ring

/-- (helper) The sets of `j` seats that all pass under the pattern `σ` number `C(m, j)`, `m` the seats passing. -/
theorem count_subsets {N : ℕ} (σ : Fin N → Bool) (j : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, (if ∀ i ∈ S, σ i = true then (1 : ℝ) else 0) =
      (((Finset.univ.filter fun i => σ i = true).card.choose j : ℕ) : ℝ) := by
  rw [Finset.sum_boole, ← Finset.card_powersetCard]
  congr 2
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, true_and, Finset.subset_iff, Finset.mem_univ]
  tauto

/-- (helper) The tuples of `j` seats drawn independently that all pass under `σ` number `m^j`. -/
theorem count_tuples {N : ℕ} (σ : Fin N → Bool) (j : ℕ) :
    ∑ t : Fin j → Fin N, (if ∀ l, σ (t l) = true then (1 : ℝ) else 0) =
      (((Finset.univ.filter fun i => σ i = true).card : ℕ) : ℝ) ^ j := by
  rw [← Finset.sum_boole, Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.prod_boole]
  by_cases h : ∀ l, σ (t l) = true <;> simp [h]

/-- **Distinct seats pass less often than independent draws (Section 7).** For any law `Q` of the answers of `N` seats
on a plant, the chance that `j` distinct seats drawn uniformly all pass is at most the chance that `j` seats drawn
independently and uniformly, perhaps the same seat twice, all pass. -/
theorem distinct_le_independent (N j : ℕ) (Q : (Fin N → Bool) → ℝ) (hQ : ∀ σ, 0 ≤ Q σ) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass Q S) / (N.choose j : ℝ) ≤
      (∑ t : Fin j → Fin N, ∑ σ, Q σ * (if ∀ l, σ (t l) = true then 1 else 0)) / (N : ℝ) ^ j := by
  have hL : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass Q S =
      ∑ σ, Q σ * (((Finset.univ.filter fun i => σ i = true).card.choose j : ℕ) : ℝ) := by
    unfold plantPass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.mul_sum, count_subsets]
  have hR : ∑ t : Fin j → Fin N, ∑ σ, Q σ * (if ∀ l, σ (t l) = true then 1 else 0) =
      ∑ σ, Q σ * (((Finset.univ.filter fun i => σ i = true).card : ℕ) : ℝ) ^ j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.mul_sum, count_tuples]
  rw [hL, hR, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_le_sum
  intro σ _
  rw [mul_div_assoc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (hQ σ)
  exact choose_ratio_le _ N j ((Finset.card_filter_le _ _).trans (by simp))

/-- (definition) The worked example's pattern of answers on a plant: seat `0`, the adversary's, refuses it, and the
other nine seats pass it. -/
def tenSeatPattern : Fin 10 → Bool := fun i => decide (i ≠ 0)

/-- (helper) Under a law of answers with all its weight on the pattern `τ`, the sets of `j` seats that all pass number
`C(m, j)`, `m` the seats passing under `τ`. -/
theorem point_subsets {N : ℕ} (τ : Fin N → Bool) (j : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass (fun σ => if σ = τ then (1 : ℝ) else 0) S =
      (((Finset.univ.filter fun i => τ i = true).card.choose j : ℕ) : ℝ) := by
  unfold plantPass
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact count_subsets τ j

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
  have hc9 : (Finset.univ.filter fun i : Fin 10 => tenSeatPattern i = true).card = 9 := by decide
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · unfold attemptPass
    have h1 : ∀ S : Finset (Fin 10), (∑ σ : Fin 10 → Bool, (if σ = tenSeatPattern then (1 : ℝ) else 0) *
        (if ∀ i ∈ S, i ∉ ({0} : Finset (Fin 10)) → σ i = true then 1 else 0)) = 1 := by
      intro S
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact ite_eq_left (fun i _ hi => by simpa [tenSeatPattern] using hi)
    simp only [h1, one_mul, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num [Nat.choose]
  · unfold plantMoment
    simp only [Fintype.sum_unique, one_mul, point_subsets, hc9]
    norm_num [Nat.choose]
  · unfold plantMoment
    simp only [Fintype.sum_unique, one_mul, point_subsets, hc9]
    norm_num [Nat.choose]
  · have h2 : ∀ t : Fin 2 → Fin 10, (∑ σ : Fin 10 → Bool, (if σ = tenSeatPattern then (1 : ℝ) else 0) *
        (if ∀ l, σ (t l) = true then 1 else 0)) = if ∀ l, tenSeatPattern (t l) = true then 1 else 0 := by
      intro t
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl (fun t _ => h2 t), count_tuples, hc9]
    norm_num

/-- (helper) For `m + c ≤ M + 1`: `a(a − 1)⋯(a − m + 1)·c^m ≤ a^m·M(M − 1)⋯(M − m + 1)`. -/
theorem desc_pow_le (a M c : ℕ) : ∀ m : ℕ, m + c ≤ M + 1 →
    a.descFactorial m * c ^ m ≤ a ^ m * M.descFactorial m
  | 0, _ => by simp
  | m + 1, h => by
    have ih := desc_pow_le a M c m (by omega)
    have h1 : (a - m) * c ≤ a * (M - m) := Nat.mul_le_mul (Nat.sub_le a m) (by omega)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc (a - m) * a.descFactorial m * (c ^ m * c) = ((a - m) * c) * (a.descFactorial m * c ^ m) := by ring
      _ ≤ (a * (M - m)) * (a ^ m * M.descFactorial m) := Nat.mul_le_mul h1 ih
      _ = a ^ m * a * ((M - m) * M.descFactorial m) := by ring

/-- (helper) The weights of `draws_le`: for `j ≤ k ≤ N` and `b ≤ A`,
`C(b, k − j)·C(N, j) ≤ C(k, j)·q̄_k^(k − j)·C(N, k)`. -/
theorem weight_le (N A k j b : ℕ) (hb : b ≤ A) (hjk : j ≤ k) (hk : k ≤ N) :
    (b.choose (k - j) : ℝ) * (N.choose j : ℝ) ≤ (k.choose j : ℝ) * qbarK N A k ^ (k - j) * (N.choose k : ℝ) := by
  have hmul : (N.choose k : ℝ) * (k.choose j : ℝ) = (N.choose j : ℝ) * ((N - j).choose (k - j) : ℝ) := by
    exact_mod_cast Nat.choose_mul hjk
  have hc : ((N : ℝ) - k + 1) = ((N - k + 1 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one]
  have hdesc := desc_pow_le b (N - j) (N - k + 1) (k - j) (by omega)
  have hcpos : 0 < N - k + 1 := Nat.succ_pos _
  unfold qbarK
  rw [hc]
  generalize N - k + 1 = c at hdesc hcpos ⊢
  generalize k - j = m at hdesc hmul ⊢
  generalize N - j = M at hdesc hmul ⊢
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hdesc' : (m.factorial : ℝ) * ((b.choose m : ℝ) * (c : ℝ) ^ m) ≤
      (m.factorial : ℝ) * ((b : ℝ) ^ m * (M.choose m : ℝ)) := by
    have := (Nat.cast_le (α := ℝ)).2 hdesc
    push_cast at this
    linarith
  have hkey1 := le_of_mul_le_mul_left hdesc' hf
  have hbA : (b : ℝ) ^ m ≤ (A : ℝ) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb) _
  have hkey : (b.choose m : ℝ) * (c : ℝ) ^ m ≤ (A : ℝ) ^ m * (M.choose m : ℝ) :=
    hkey1.trans (mul_le_mul_of_nonneg_right hbA (Nat.cast_nonneg _))
  have hcm : (0 : ℝ) < (c : ℝ) ^ m := pow_pos (by exact_mod_cast hcpos) m
  rw [div_pow, show (k.choose j : ℝ) * ((A : ℝ) ^ m / (c : ℝ) ^ m) * (N.choose k : ℝ) =
      ((N.choose k : ℝ) * (k.choose j : ℝ)) * (A : ℝ) ^ m / (c : ℝ) ^ m by ring, hmul, le_div_iff₀ hcm]
  have hNj : (0 : ℝ) ≤ (N.choose j : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hkey hNj]

/-- (helper) Grouping the panels `S` of `k` seats by their part `S \ B` outside a set `B`: for `F ≥ 0`,
`Σ_S F(S \ B) ≤ Σ_{j ≤ k} C(|B|, k − j)·Σ_{|T| = j} F(T)`. -/
theorem sum_sdiff_le {N : ℕ} (F : Finset (Fin N) → ℝ) (hF : ∀ T, 0 ≤ F T) (B : Finset (Fin N)) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, F (S \ B) ≤
      ∑ j ∈ Finset.range (k + 1), (B.card.choose (k - j) : ℝ) *
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, F T := by
  have hA : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (S \ B).card ∈ Finset.range (k + 1) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.mem_range]
    have := Finset.card_sdiff_add_card_inter S B
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hA]
  apply Finset.sum_le_sum
  intro j _
  have hB : ∀ S ∈ ((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S => (S \ B).card = j),
      S \ B ∈ (Finset.univ : Finset (Fin N)).powersetCard j := by
    intro S hS
    rw [Finset.mem_filter] at hS
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hS.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hB, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  refine le_trans (Finset.sum_le_sum (g := fun _ => F T) fun S hS => le_of_eq ?_) ?_
  · rw [(Finset.mem_filter.1 hS).2]
  · rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hF T)
    rw [← Finset.card_powersetCard]
    norm_cast
    apply Finset.card_le_card_of_injOn (fun S => S ∩ B)
    · intro S hS
      have hS' := Finset.mem_coe.1 hS
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hS'
      dsimp only
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.inter_subset_right, ?_⟩
      have := Finset.card_sdiff_add_card_inter S B
      omega
    · intro S₁ h₁ S₂ h₂ he
      have h₁' := Finset.mem_coe.1 h₁
      have h₂' := Finset.mem_coe.1 h₂
      rw [Finset.mem_filter] at h₁' h₂'
      have he' : S₁ ∩ B = S₂ ∩ B := he
      calc S₁ = S₁ \ B ∪ S₁ ∩ B := (Finset.sdiff_union_inter S₁ B).symm
        _ = S₂ \ B ∪ S₂ ∩ B := by rw [h₁'.2, h₂'.2, he']
        _ = S₂ := Finset.sdiff_union_inter S₂ B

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
  have hCk : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hstate : ∀ ω, (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      ∑ σ, Q ω σ * (if ∀ i ∈ S, i ∉ Adv ω → σ i = true then 1 else 0)) / (N.choose k : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) *
        ((∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass (Q ω) T) / (N.choose j : ℝ)) := by
    intro ω
    have hcond : ∀ S : Finset (Fin N), ∑ σ, Q ω σ * (if ∀ i ∈ S, i ∉ Adv ω → σ i = true then 1 else 0) =
        plantPass (Q ω) (S \ Adv ω) := by
      intro S
      unfold plantPass
      apply Finset.sum_congr rfl
      intro σ _
      have hiff : (∀ i ∈ S, i ∉ Adv ω → σ i = true) ↔ ∀ i ∈ S \ Adv ω, σ i = true := by
        simp only [Finset.mem_sdiff, and_imp]
      rw [if_congr hiff rfl rfl]
    rw [Finset.sum_congr rfl (fun S _ => hcond S)]
    have hF : ∀ T, 0 ≤ plantPass (Q ω) T := fun T =>
      Finset.sum_nonneg fun σ _ => mul_nonneg (hQ ω σ) (by split_ifs <;> norm_num)
    have h1 := sum_sdiff_le (plantPass (Q ω)) hF (Adv ω) k
    refine le_trans (div_le_div_of_nonneg_right h1 hCk.le) ?_
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hCj : (0 : ℝ) < (N.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (hjk.trans hk)
    have hG : 0 ≤ ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass (Q ω) T :=
      Finset.sum_nonneg fun T _ => hF T
    have hwt := weight_le N A k j (Adv ω).card (hA ω) hjk hk
    have hr : ((Adv ω).card.choose (k - j) : ℝ) / (N.choose k : ℝ) ≤
        (k.choose j : ℝ) * qbarK N A k ^ (k - j) / (N.choose j : ℝ) := by
      rw [div_le_div_iff₀ hCk hCj]
      exact hwt
    calc ((Adv ω).card.choose (k - j) : ℝ) *
          (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass (Q ω) T) / (N.choose k : ℝ)
        = ((Adv ω).card.choose (k - j) : ℝ) / (N.choose k : ℝ) *
          ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass (Q ω) T := by ring
      _ ≤ (k.choose j : ℝ) * qbarK N A k ^ (k - j) / (N.choose j : ℝ) *
          ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass (Q ω) T := mul_le_mul_of_nonneg_right hr hG
      _ = (k.choose j : ℝ) * qbarK N A k ^ (k - j) *
          ((∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass (Q ω) T) / (N.choose j : ℝ)) := by ring
  unfold attemptPass plantMoment
  refine le_trans (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hstate ω) (hw ω)) (le_of_eq ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- (helper) For `f ≥ 0` that can only fall as the set grows, the average of `f` over the sets of `k` seats is at most
its average over the sets of `j ≤ k` seats. -/
theorem avg_antitone {N : ℕ} (f : Finset (Fin N) → ℝ) (hf0 : ∀ S, 0 ≤ f S)
    (hmono : ∀ S T, T ⊆ S → f S ≤ f T) (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ N) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, f S) / (N.choose k : ℝ) ≤
      (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, f T) / (N.choose j : ℝ) := by
  have hCk : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hCj : (0 : ℝ) < (N.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (hjk.trans hk)
  have hCkj : (0 : ℝ) < (k.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjk
  have hmul : (N.choose k : ℝ) * (k.choose j : ℝ) = (N.choose j : ℝ) * ((N - j).choose (k - j) : ℝ) := by
    exact_mod_cast Nat.choose_mul hjk
  have h1 : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      (k.choose j : ℝ) * f S ≤ ∑ T ∈ S.powersetCard j, f T := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have : ∑ T ∈ S.powersetCard j, f S ≤ ∑ T ∈ S.powersetCard j, f T :=
      Finset.sum_le_sum fun T hT => hmono S T (Finset.mem_powersetCard.1 hT).1
    rw [Finset.sum_const, Finset.card_powersetCard, hS.2, nsmul_eq_mul] at this
    exact this
  have h2 : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∑ T ∈ S.powersetCard j, f T =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
        ∑ S ∈ ((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S => T ⊆ S), f T := by
    apply Finset.sum_comm'
    intro S T
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
    tauto
  have h3 : ∀ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
      ∑ S ∈ ((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S => T ⊆ S), f T ≤
        ((N - j).choose (k - j) : ℝ) * f T := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hf0 T)
    have hc : (((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S => T ⊆ S)).card ≤
        ((Finset.univ \ T).powersetCard (k - j)).card := by
      apply Finset.card_le_card_of_injOn (fun S => S \ T)
      · intro S hS
        have hS' := Finset.mem_coe.1 hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS'
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _), ?_⟩
        rw [Finset.card_sdiff_of_subset hS'.2, hS'.1.2, hT.2]
      · intro S₁ h₁ S₂ h₂ he
        have h₁' := Finset.mem_coe.1 h₁
        have h₂' := Finset.mem_coe.1 h₂
        rw [Finset.mem_filter] at h₁' h₂'
        have he' : S₁ \ T = S₂ \ T := he
        calc S₁ = S₁ \ T ∪ T := (Finset.sdiff_union_of_subset h₁'.2).symm
          _ = S₂ \ T ∪ T := by rw [he']
          _ = S₂ := Finset.sdiff_union_of_subset h₂'.2
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
      Fintype.card_fin, hT.2] at hc
    exact_mod_cast hc
  have h4 : (k.choose j : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, f S ≤
      ((N - j).choose (k - j) : ℝ) * ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, f T := by
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (k.choose j : ℝ) * f S
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∑ T ∈ S.powersetCard j, f T := Finset.sum_le_sum h1
      _ = _ := h2
      _ ≤ _ := Finset.sum_le_sum h3
  rw [div_le_div_iff₀ hCk hCj]
  refine le_of_mul_le_mul_left ?_ hCkj
  calc (k.choose j : ℝ) * ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, f S) * (N.choose j : ℝ))
      = ((k.choose j : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, f S) * (N.choose j : ℝ) := by
        ring
    _ ≤ (((N - j).choose (k - j) : ℝ) * ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, f T) *
        (N.choose j : ℝ) := mul_le_mul_of_nonneg_right h4 hCj.le
    _ = (k.choose j : ℝ) * ((∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, f T) * (N.choose k : ℝ)) := by
        linear_combination (-(∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, f T)) * hmul

/-- **Proposition 7.3(a), the pair form (Section 7).** Under the premises of `draws_le`, with the weights and every
state's law of answers summing to one, for every `k` with `2 ≤ k ≤ N` all `k` pass a deliberate attempt with chance at
most `q̄_2^2 + 2·q̄_2·π_1 + π_2`, `q̄_2 = A/(N − 1)`. -/
theorem draws_pair_le {Ω : Type*} [Fintype Ω] (N A k : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hQ : ∀ ω σ, 0 ≤ Q ω σ)
    (hQ1 : ∀ ω, ∑ σ, Q ω σ = 1) (hA : ∀ ω, (Adv ω).card ≤ A) (hk2 : 2 ≤ k) (hk : k ≤ N) :
    attemptPass N k w Q Adv ≤
      qbarK N A 2 ^ 2 + 2 * qbarK N A 2 * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  have hN2 : 2 ≤ N := hk2.trans hk
  have hmono : attemptPass N k w Q Adv ≤ attemptPass N 2 w Q Adv := by
    unfold attemptPass
    apply Finset.sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_left _ (hw ω)
    refine avg_antitone (fun S => ∑ σ, Q ω σ * (if ∀ i ∈ S, i ∉ Adv ω → σ i = true then 1 else 0))
      ?_ ?_ 2 k hk2 hk
    · intro S
      exact Finset.sum_nonneg fun σ _ => mul_nonneg (hQ ω σ) (by split_ifs <;> norm_num)
    · intro S T hTS
      apply Finset.sum_le_sum
      intro σ _
      apply mul_le_mul_of_nonneg_left _ (hQ ω σ)
      by_cases h : ∀ i ∈ S, i ∉ Adv ω → σ i = true
      · rw [ite_eq_left h, ite_eq_left (fun i hi => h i (hTS hi))]
      · rw [ite_eq_right h]
        split_ifs <;> norm_num
  have h2 := draws_le N A 2 w Q Adv hw hQ hA hN2
  have hπ0 : plantMoment N 0 w Q = 1 := by
    unfold plantMoment plantPass
    simp [Finset.powersetCard_zero, hQ1, hw1]
  refine hmono.trans (h2.trans (le_of_eq ?_))
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hπ0]
  norm_num

/-- (helper) For `a ≤ A < c` and `m + c ≤ N + 1`: `(c − A)^m·N(N − 1)⋯(N − m + 1) ≤ (N − a)⋯(N − a − m + 1)·c^m`. -/
theorem desc_lower (N a A c : ℕ) (haA : a ≤ A) (hAc : A < c) : ∀ m : ℕ, m + c ≤ N + 1 →
    ((c : ℝ) - A) ^ m * (N.descFactorial m : ℝ) ≤ ((N - a).descFactorial m : ℝ) * (c : ℝ) ^ m
  | 0, _ => by simp
  | m + 1, h => by
    have ih := desc_lower N a A c haA hAc m (by omega)
    have hm : m ≤ N := by omega
    have ham : m ≤ N - a := by omega
    have e1 : ((N - m : ℕ) : ℝ) = (N : ℝ) - m := by rw [Nat.cast_sub hm]
    have e2 : ((N - a - m : ℕ) : ℝ) = (N : ℝ) - a - m := by
      rw [Nat.cast_sub ham, Nat.cast_sub (by omega : a ≤ N)]
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, e1, e2, pow_succ, pow_succ]
    have hAc' : (A : ℝ) < c := by exact_mod_cast hAc
    have hcN : (c : ℝ) + m ≤ N := by
      have : c + m ≤ N := by omega
      exact_mod_cast this
    have haA' : (a : ℝ) ≤ A := by exact_mod_cast haA
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    have hfac : ((c : ℝ) - A) * ((N : ℝ) - m) ≤ ((N : ℝ) - a - m) * c := by
      nlinarith [mul_le_mul haA' (show (c : ℝ) ≤ (N : ℝ) - m by linarith) hc0 hA0]
    have hL : 0 ≤ ((c : ℝ) - A) ^ m * (N.descFactorial m : ℝ) :=
      mul_nonneg (pow_nonneg (by linarith) m) (Nat.cast_nonneg _)
    have hR : 0 ≤ ((N : ℝ) - a - m) * c := mul_nonneg (by linarith) hc0
    calc ((c : ℝ) - A) ^ m * ((c : ℝ) - A) * (((N : ℝ) - m) * (N.descFactorial m : ℝ))
        = (((c : ℝ) - A) * ((N : ℝ) - m)) * (((c : ℝ) - A) ^ m * (N.descFactorial m : ℝ)) := by ring
      _ ≤ (((N : ℝ) - a - m) * c) * (((N - a).descFactorial m : ℝ) * (c : ℝ) ^ m) :=
          mul_le_mul hfac ih hL hR
      _ = ((N : ℝ) - a - m) * ((N - a).descFactorial m : ℝ) * ((c : ℝ) ^ m * c) := by ring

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
  have hcpos : (0 : ℝ) < (N : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ N := by exact_mod_cast hk
    linarith
  have hc : ((N : ℝ) - k + 1) = ((N - k + 1 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one]
  have hq1 : 0 < 1 - qbarK N A k := by linarith
  have hAc : A < N - k + 1 := by
    have : (A : ℝ) < (N : ℝ) - k + 1 := by
      unfold qbarK at hq
      rwa [div_lt_one hcpos] at hq
    rw [hc] at this
    exact_mod_cast this
  have hpow : 0 < (1 - qbarK N A k) ^ k := pow_pos hq1 k
  have hCk : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hF : ∀ ω T, 0 ≤ plantPass (Q ω) T := fun ω T =>
    Finset.sum_nonneg fun σ _ => mul_nonneg (hQ ω σ) (by split_ifs <;> norm_num)
  have hkc : k + (N - k + 1) ≤ N + 1 := by omega
  have hqc : 1 - qbarK N A k = (((N - k + 1 : ℕ) : ℝ) - A) / ((N - k + 1 : ℕ) : ℝ) := by
    have hc0 : ((N - k + 1 : ℕ) : ℝ) ≠ 0 := by rw [← hc]; exact hcpos.ne'
    unfold qbarK
    rw [hc, sub_div, div_self hc0]
  have hcp' : (0 : ℝ) < ((N - k + 1 : ℕ) : ℝ) := by rw [← hc]; exact hcpos
  generalize N - k + 1 = c at hAc hkc hqc hcp'
  have hstate : ∀ ω, blind ω = true → (1 - qbarK N A k) ^ k ≤
      (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, plantPass (Q ω) S) / (N.choose k : ℝ) := by
    intro ω hb
    have hone : ∀ S ∈ (Finset.univ \ Adv ω).powersetCard k, plantPass (Q ω) S = 1 := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      unfold plantPass
      calc ∑ σ, Q ω σ * (if ∀ i ∈ S, σ i = true then 1 else 0) = ∑ σ, Q ω σ := by
            apply Finset.sum_congr rfl
            intro σ _
            by_cases h0 : Q ω σ = 0
            · rw [h0, zero_mul]
            · have : ∀ i ∈ S, σ i = true := fun i hi => hblind ω hb σ h0 i (Finset.mem_sdiff.1 (hS.1 hi)).2
              rw [ite_eq_left this, mul_one]
        _ = 1 := hQ1 ω
    have hsub : (Finset.univ \ Adv ω).powersetCard k ⊆ (Finset.univ : Finset (Fin N)).powersetCard k :=
      Finset.powersetCard_mono (Finset.subset_univ _)
    have hlow : ((N - (Adv ω).card).choose k : ℝ) ≤
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, plantPass (Q ω) S := by
      calc ((N - (Adv ω).card).choose k : ℝ) = ∑ S ∈ (Finset.univ \ Adv ω).powersetCard k, plantPass (Q ω) S := by
            rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hF ω S
    have hd := desc_lower N (Adv ω).card A c (hA ω) hAc k hkc
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hd
    push_cast at hd
    have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hd' : ((c : ℝ) - A) ^ k * (N.choose k : ℝ) ≤ ((N - (Adv ω).card).choose k : ℝ) * (c : ℝ) ^ k := by
      refine le_of_mul_le_mul_left ?_ hf
      linarith
    have hcp : (0 : ℝ) < (c : ℝ) ^ k := pow_pos hcp' k
    rw [hqc, div_pow]
    calc ((c : ℝ) - A) ^ k / (c : ℝ) ^ k ≤ ((N - (Adv ω).card).choose k : ℝ) / (N.choose k : ℝ) := by
          rw [div_le_div_iff₀ hcp hCk]
          exact hd'
      _ ≤ _ := div_le_div_of_nonneg_right hlow hCk.le
  unfold plantMoment
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hb : blind ω = true
  · rw [ite_eq_left hb, mul_div_assoc]
    exact le_mul_of_one_le_right (hw ω) ((one_le_div hpow).2 (hstate ω hb))
  · rw [ite_eq_right hb]
    exact div_nonneg (mul_nonneg (hw ω) (div_nonneg (Finset.sum_nonneg fun S _ => hF ω S) hCk.le)) hpow.le

/-- (helper) `|a/D − v| ≤ t` from `(v − t)·D ≤ a ≤ (v + t)·D`, `D > 0`. -/
theorem abs_div {a D v t : ℝ} (hD : 0 < D) (h1 : (v - t) * D ≤ a) (h2 : a ≤ (v + t) * D) :
    |a / D - v| ≤ t := by
  rw [abs_le]
  constructor
  · have : v - t ≤ a / D := (le_div_iff₀ hD).2 h1
    linarith
  · have : a / D ≤ v + t := (div_le_iff₀ hD).2 h2
    linarith

/-- (helper) Bounds on the common cap `capAt((1 − y) + y·ι)` from bounds `lo ≤ y ≤ hi` (the cap rises with `y` when
`ι ≤ 1`). -/
theorem cap_bound (ι y lo hi v t : ℝ) (hι : ι ≤ 1) (hlo : lo ≤ y) (hhi : y ≤ hi) (hvt : 0 ≤ v - t)
    (hvt' : 0 ≤ v + t) (hD : 0 < 1 / 1000 * ((1 - hi) + hi * ι) * 6 + recU)
    (h1 : (v - t) * (1 / 1000 * ((1 - lo) + lo * ι) * 6 + recU) ≤ 9 / 100000)
    (h2 : 9 / 100000 ≤ (v + t) * (1 / 1000 * ((1 - hi) + hi * ι) * 6 + recU)) :
    |capAt ((1 - y) + y * ι) - v| ≤ t := by
  unfold capAt
  have e1 := mul_nonneg (sub_nonneg.2 hhi) (sub_nonneg.2 hι)
  have e2 := mul_nonneg (sub_nonneg.2 hlo) (sub_nonneg.2 hι)
  apply abs_div
  · nlinarith
  · nlinarith [mul_nonneg hvt e2]
  · nlinarith [mul_nonneg hvt' e1]

/-- (helper) The least exponent: for `0 ≤ r ≤ 1` with `r^(n + 1) ≤ b < r^n`, `r^k ≤ b` exactly when `n + 1 ≤ k`. -/
theorem pow_le_iff (r b : ℝ) (n : ℕ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hn : r ^ (n + 1) ≤ b) (hb : b < r ^ n)
    (k : ℕ) : r ^ k ≤ b ↔ n + 1 ≤ k := by
  constructor
  · intro hk
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · have : r ^ n ≤ r ^ k := pow_le_pow_of_le_one h0 h1 (by omega)
      linarith
    · exact hge
  · intro hk
    exact (pow_le_pow_of_le_one h0 h1 hk).trans hn

/-- (helper) `a ≤ x^(1/r)` exactly when `a^n ≤ x`, for `a, x ≥ 0` and `r = n ≥ 1`. -/
theorem le_rpow_iff (a x : ℝ) (n : ℕ) (r : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hn : n ≠ 0) (hr : (n : ℝ) = r) :
    a ≤ x ^ ((1 : ℝ) / r) ↔ a ^ n ≤ x := by
  rw [← hr]
  have hpos : 0 ≤ x ^ ((1 : ℝ) / n) := Real.rpow_nonneg hx _
  have hpow : (x ^ ((1 : ℝ) / n)) ^ n = x := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hx hn
  rw [← pow_le_pow_iff_left₀ ha hpos hn, hpow]

/-- (helper) `x^(1/r) ≤ a` exactly when `x ≤ a^n`, for `a, x ≥ 0` and `r = n ≥ 1`. -/
theorem rpow_le_iff (a x : ℝ) (n : ℕ) (r : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hn : n ≠ 0) (hr : (n : ℝ) = r) :
    x ^ ((1 : ℝ) / r) ≤ a ↔ x ≤ a ^ n := by
  rw [← hr]
  have hpos : 0 ≤ x ^ ((1 : ℝ) / n) := Real.rpow_nonneg hx _
  have hpow : (x ^ ((1 : ℝ) / n)) ^ n = x := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hx hn
  rw [← pow_le_pow_iff_left₀ hpos ha hn, hpow]

/-- (helper) Bounds on `log y`, `y = 1 − x`, `0 ≤ x < 1`, from the first `n` terms of its series. -/
theorem log_bounds (y x : ℝ) (n : ℕ) (hxy : y = 1 - x) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) ≤ Real.log y ∧
      Real.log y ≤ -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  subst hxy
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg hx0]; exact hx1) n
  rw [abs_of_nonneg hx0, abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- (helper) Bounds on a ratio `p/q` of two negative numbers from bounds on each. -/
theorem ratio_bound {p q pl pu ql qu v t : ℝ} (hp1 : pl ≤ p) (hp2 : p ≤ pu) (hq1 : ql ≤ q) (hq2 : q ≤ qu)
    (hpu : pu < 0) (hqu : qu < 0) (hvt : 0 ≤ v - t) (h1 : v - t ≤ pu / ql) (h2 : pl / qu ≤ v + t) :
    |p / q - v| ≤ t := by
  have hq : q < 0 := lt_of_le_of_lt hq2 hqu
  have hql : ql < 0 := lt_of_le_of_lt hq1 hq
  rw [le_div_iff_of_neg hql] at h1
  rw [div_le_iff_of_neg hqu] at h2
  rw [abs_le]
  constructor
  · have : v - t ≤ p / q := by
      rw [le_div_iff_of_neg hq]
      nlinarith [mul_le_mul_of_nonneg_left hq1 hvt]
    linarith
  · have : p / q ≤ v + t := by
      rw [div_le_iff_of_neg hq]
      nlinarith [mul_le_mul_of_nonneg_left hq2 (show 0 ≤ v + t by nlinarith)]
    linarith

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
  refine ⟨fun A hA => ?_, by norm_num [abs_le]⟩
  rw [div_div_div_eq, div_eq_div_iff (by norm_num [hA.ne']) (by norm_num)]
  ring

/-- **Equal seats per unit: the two shares agree (Section 7).** If each of `U` units holds `c > 0` seats and `a` of the
units are the adversary's, the adversary's share of seats, `a·c/(U·c)`, is its share of units, `a/U`. -/
theorem unit_share_eq (a U c : ℕ) (hc : 0 < c) :
    ((a * c : ℕ) : ℝ) / ((U * c : ℕ) : ℝ) = (a : ℝ) / U := by
  have hc' : (c : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hc']

/-- **The worked numbers after Proposition 7.4 (Section 7).** Nineteen units of five seats, six of them adversarial,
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
  refine ⟨?_, ?_, fun k hk => ?_, ?_, fun k hk => ?_, ?_, ?_, ?_⟩
  · simp only [panelEscape, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
    norm_num [abs_le]
  · simp only [panelEscape, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
    norm_num [abs_le]
  · interval_cases k <;>
    simp only [panelEscape, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.choose_eq_descFactorial_div_factorial] <;> norm_num
  · simp only [panelEscape, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
    norm_num
  · interval_cases k <;>
    simp only [panelEscape, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.choose_eq_descFactorial_div_factorial] <;> norm_num
  · simp only [panelEscape, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
    norm_num
  · simp only [panelRefusal, Nat.choose_eq_descFactorial_div_factorial]
    norm_num [abs_le]
  · simp only [panelRefusal, Nat.choose_eq_descFactorial_div_factorial]
    norm_num [abs_le]

/-- **The worked numbers on what plants certify (Section 7).** With `q̄ = 6/100` and honest authorizers missing with
chance `1/10`, plants are passed with chance `π_1 = 47/500` (`0.094`) when the adversarial ones catch them all, and
`q̄ + π_1 = 77/500` is the `ρ_A` used. An honest miss of `2/10` on real attempts against `1/10` on plants is the gap
`Δ = 47/500`, and the escape chance at two authorizers is then `0.071` against `0.033` (to three decimals), more than
double. With the caps of Section 13's example the share is `(6·5 + 2)/100 = 32/100`. The most seats a two-thirds quorum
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
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num [abs_le], by norm_num [iota2, abs_le],
    by norm_num [iota2], by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [abs_le], fun k => ?_,
    by norm_num [abs_le]⟩
  have e : (1 / 100 : ℝ) + (1 - 1 / 100) * (397 / 1000) ^ k ≤ 15 / 1000 ↔ (397 / 1000 : ℝ) ^ k ≤ 1 / 198 := by
    constructor <;> intro h <;> linarith
  rw [e]
  exact pow_le_iff (397 / 1000) (1 / 198) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k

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
  norm_num [abs_le]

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
  have hb : (0 : ℝ) < 6 * (1 / 1000) + recU := by norm_num [recU]
  refine ⟨by norm_num [abs_le], fun x hx => ?_, fun x hx => ?_, fun lam => ?_, by norm_num [iota2, recU, abs_le],
    by norm_num [iota2, recU, abs_le]⟩
  · rw [div_le_iff₀ hx]
    constructor <;> intro h <;> linarith
  · rw [div_le_iff₀ hx]
    constructor <;> intro h <;> linarith
  · rw [div_lt_iff₀ hb]

/-! ## Classes and loads: the rule for classes and Proposition 7.6 -/

/-- **Bounds for two classes do not bound their intersection (Section 7).** For every level `b > 0` there are three
requests with weights and pass chances, and two classes `A` and `B`, such that the mean pass chance is at most `b` on
`A` and on `B` while on `A ∩ B`, which has positive weight, every request passes with chance one. -/
theorem class_intersection (b : ℝ) (hb0 : 0 < b) :
    ∃ (w θ : Fin 3 → ℝ) (A B : Finset (Fin 3)), (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) ∧
      ∑ i ∈ A, w i * θ i ≤ b * ∑ i ∈ A, w i ∧ ∑ i ∈ B, w i * θ i ≤ b * ∑ i ∈ B, w i ∧
      0 < ∑ i ∈ A ∩ B, w i ∧ ∀ i ∈ A ∩ B, θ i = 1 := by
  have hAB : ({0, 2} ∩ {1, 2} : Finset (Fin 3)) = {2} := by decide
  refine ⟨![1, 1, b], ![0, 0, 1], {0, 2}, {1, 2}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hb0.le]
  · intro i
    fin_cases i <;> norm_num
  · simp
    nlinarith
  · simp
    nlinarith
  · rw [hAB]
    simpa using hb0
  · rw [hAB]
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    simp

/-- **The largest bound is used (Section 7, and Proposition 7.6(2)).** The adversary chooses the class (or the band of
load) of its attempt, at random if it likes, with chances `x`; in class `i` the escape chance can reach its bound `β i`.
A number `c` bounds the escape chance against every such choice exactly when it is at least the largest bound. -/
theorem worst_choice_iff {ι : Type*} [Fintype ι] [Nonempty ι] (β : ι → ℝ) (c : ℝ) :
    (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → ∑ i, x i * β i ≤ c) ↔
      Finset.univ.sup' Finset.univ_nonempty β ≤ c := by
  classical
  constructor
  · intro h
    apply Finset.sup'_le
    intro i _
    have := h (fun j => if j = i then 1 else 0) (fun j => by split_ifs <;> norm_num) (by simp)
    simpa using this
  · intro hc x hx0 hx1
    calc ∑ i, x i * β i ≤ ∑ i, x i * Finset.univ.sup' Finset.univ_nonempty β :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' β (Finset.mem_univ i)) (hx0 i)
      _ = Finset.univ.sup' Finset.univ_nonempty β := by rw [← Finset.sum_mul, hx1, one_mul]
      _ ≤ c := hc

open Classical in
/-- **Proposition 7.6(1), a certificate holds at its load (Section 7).** Round states `ω` have weights `w ω` and a load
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
  intro θ hθ
  have key := hvalid (fun ω => if load ω ∈ Λ then θ ω else b₁) (fun ω => by
    split_ifs
    exacts [hθ ω, hb₁])
  have hr : rec (fun ω => if load ω ∈ Λ then θ ω else b₁) = rec θ :=
    hrec _ θ (fun ω hω => by simp [hω])
  have hnum : (∑ ω, if load ω ∈ band then w ω * allPass ((fun ω => if load ω ∈ Λ then θ ω else b₁) ω) else 0) =
      ∑ ω, if load ω ∈ band then w ω else 0 := by
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hb : load ω ∈ band
    · have hn := hband ω hb
      simp [hb, hn, hb₁1]
    · simp [hb]
  rw [hnum, div_self (ne_of_gt hpos), hr] at key
  exact key

/-- **Proposition 7.6(3), a change moves the load of every class (Section 7).** The seats of a pool check classes
`c`; class `c` brings `n c` requests, each reviewed by `k c` seats at seat-time `τ` a review, and the seats have
seat-time `S > 0`. The load, `Σ_c n c·k c·τ/S`, is one number for all the classes. Changing the number of reviews
in class `c₀` to `k'` moves it by `n c₀·(k' − k c₀)·τ/S`, and raises it when `n c₀ > 0`, `τ > 0` and `k' > k c₀`; at the
new load `uncertified_outside` applies to every class the seats check. -/
theorem load_change {C : Type*} [Fintype C] [DecidableEq C] (n k : C → ℝ) (τ S : ℝ) (c₀ : C) (k' : ℝ)
    (hS : 0 < S) :
    (∑ c, n c * Function.update k c₀ k' c * τ) / S = (∑ c, n c * k c * τ) / S + n c₀ * (k' - k c₀) * τ / S ∧
      (0 < n c₀ → 0 < τ → k c₀ < k' → (∑ c, n c * k c * τ) / S < (∑ c, n c * Function.update k c₀ k' c * τ) / S) := by
  have h : ∀ c, n c * Function.update k c₀ k' c * τ =
      n c * k c * τ + (if c = c₀ then n c₀ * (k' - k c₀) * τ else 0) := by
    intro c
    by_cases hc : c = c₀
    · subst hc
      simp
      ring
    · simp [hc]
  have hsum : ∑ c, n c * Function.update k c₀ k' c * τ = ∑ c, n c * k c * τ + n c₀ * (k' - k c₀) * τ := by
    rw [Finset.sum_congr rfl (fun c _ => h c), Finset.sum_add_distrib]
    simp
  have h1 : (∑ c, n c * Function.update k c₀ k' c * τ) / S =
      (∑ c, n c * k c * τ) / S + n c₀ * (k' - k c₀) * τ / S := by
    rw [hsum, add_div]
  refine ⟨h1, fun hn hτ hk => ?_⟩
  rw [h1]
  have : 0 < n c₀ * (k' - k c₀) * τ / S := div_pos (mul_pos (mul_pos hn (sub_pos.2 hk)) hτ) hS
  linarith

/-- **The worked numbers after Proposition 7.6 (Section 7).** A third authorizer on the half of every party's exposure
that lies in one class raises the reviews per unit of exposure from `2` to `(3 + 2)/2`, the load by a quarter. Until
plants have been run at the new load the certificate charges every class on those seats at `ῑ = 1`: at the common cap
`θ*` that is `γ·m·θ*·(1 − ῑ)` more than before, `1.7·10⁻³`, which is `18.7` allotments `a = 9·10⁻⁵`. -/
theorem worked_load :
    ((3 + 2) / 2 : ℝ) / 2 = 5 / 4 ∧
      |1 / 1000 * 6 * capAt iota2 * (1 - iota2) - 17 / 10000| ≤ 5 / 100000 ∧
      |1 / 1000 * 6 * capAt iota2 * (1 - iota2) / (9 / 100000) - 187 / 10| ≤ 5 / 100 := by
  norm_num [capAt, iota2, recU, abs_le]

/-! ## Search outside the bottleneck (Proposition 7.7): the worked numbers -/

/-- **The worked numbers of Proposition 7.7 (Section 7).** At two authorizers (`ῑ = 0.0335`) the least number of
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
  have h2a : (0 : ℝ) ≤ 1 - iota2 := by norm_num [iota2]
  have h2b : 1 - iota2 ≤ (1 : ℝ) := by norm_num [iota2]
  have h3a : (0 : ℝ) ≤ 1 - iota3 := by norm_num [iota3]
  have h3b : 1 - iota3 ≤ (1 : ℝ) := by norm_num [iota3]
  refine ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, fun Q => ?_, by norm_num [iota2, abs_le],
    by norm_num [capAt, iota2, recU, abs_le], by norm_num [capAt, recU, abs_le], by norm_num [capAt, recU, abs_le],
    by norm_num [capAt, recU, abs_le], by norm_num [capAt, recU, abs_le], by norm_num [capAt, recU, abs_le],
    by norm_num [capAt, recU, abs_le]⟩
  · exact pow_le_iff _ _ 87 h2a h2b (by norm_num [iota2]) (by norm_num [iota2]) Q
  · exact pow_le_iff _ _ 135 h2a h2b (by norm_num [iota2]) (by norm_num [iota2]) Q
  · refine pow_le_iff _ _ 218 h3a h3b ?_ ?_ Q
    · rw [show 218 + 1 = 73 * 3 by norm_num, pow_mul]
      norm_num [iota3]
    · rw [show 218 = 109 * 2 by norm_num, pow_mul]
      norm_num [iota3]
  · refine pow_le_iff _ _ 335 h3a h3b ?_ ?_ Q
    · rw [show 335 + 1 = 112 * 3 by norm_num, pow_mul]
      norm_num [iota3]
    · rw [show 335 = 67 * 5 by norm_num, pow_mul]
      norm_num [iota3]

/-! ## Proposition 7.8, drawing again -/

/-- **Proposition 7.8(1), the exact form (Section 7).** Let `r + 1` draws pass the checks independently, draw `i` with
chance `p i`, and let the protocol execute a passing draw whenever one passes (the least suspect of those that pass).
The attempt escapes with chance `1 − Π_i (1 − p i)`. -/
theorem redraw_escape_eq (r : ℕ) (p : Fin (r + 1) → ℝ) :
    ∑ ω, (if ∃ i, ω i = true then indepLaw p ω else 0) = 1 - ∏ i, (1 - p i) := by
  have htot : ∑ ω, indepLaw p ω = 1 := by
    unfold indepLaw
    rw [← Fintype.prod_sum (fun i (b : Bool) => if b = true then p i else 1 - p i)]
    simp
  have hnone : ∑ ω, (if ∃ i, ω i = true then 0 else indepLaw p ω) = ∏ i, (1 - p i) := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [indepLaw]
    · intro ω _ hω
      have : ∃ i, ω i = true := by
        by_contra hc
        apply hω
        funext i
        cases hi : ω i
        · rfl
        · exact absurd ⟨i, hi⟩ hc
      simp [this]
    · simp
  have hsplit : ∀ ω : Fin (r + 1) → Bool, (if ∃ i, ω i = true then indepLaw p ω else 0) =
      indepLaw p ω - (if ∃ i, ω i = true then 0 else indepLaw p ω) := fun ω => by split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun ω _ => hsplit ω), Finset.sum_sub_distrib, htot, hnone]

/-- **Proposition 7.8(1), the bound (Section 7).** If every draw passes with chance at most `ῑ ≤ 1`, that protocol lets
an attempt escape with chance at most `1 − (1 − ῑ)^(r + 1)`, and with exactly that chance when every draw passes with
chance `ῑ`. -/
theorem redraw_escape_le (r : ℕ) (p : Fin (r + 1) → ℝ) (ι : ℝ) (hp : ∀ i, p i ≤ ι) (hι : ι ≤ 1) :
    ∑ ω, (if ∃ i, ω i = true then indepLaw p ω else 0) ≤ 1 - (1 - ι) ^ (r + 1) ∧
      ∑ ω, (if ∃ i, ω i = true then indepLaw (fun _ : Fin (r + 1) => ι) ω else 0) = 1 - (1 - ι) ^ (r + 1) := by
  constructor
  · rw [redraw_escape_eq]
    have : ∏ _i : Fin (r + 1), (1 - ι) ≤ ∏ i, (1 - p i) :=
      Finset.prod_le_prod₀ (fun i _ => sub_nonneg.2 hι) (fun i _ => by linarith [hp i])
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    linarith
  · rw [redraw_escape_eq]
    simp

/-- **Proposition 7.8(2), redraws as evidence only (Section 7).** The passes of the first draw and of `r` redraws have
any joint law `P`. If the protocol executes the first draw when it passes and never a redraw (an escape needs the first
draw to pass), and the first draw passes with chance at most `ῑ`, an attempt escapes with chance at most `ῑ`, whatever
the redraws are. -/
theorem first_draw_le (r : ℕ) (P : (Fin (r + 1) → Bool) → ℝ) (esc : (Fin (r + 1) → Bool) → Bool) (ι : ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (hesc : ∀ ω, esc ω = true → ω 0 = true)
    (h0 : ∑ ω, (if ω 0 = true then P ω else 0) ≤ ι) :
    ∑ ω, (if esc ω = true then P ω else 0) ≤ ι := by
  refine le_trans (Finset.sum_le_sum fun ω _ => ?_) h0
  by_cases he : esc ω = true
  · rw [ite_eq_left he, ite_eq_left (hesc ω he)]
  · rw [ite_eq_right he]
    split_ifs
    · exact hP ω
    · exact le_rfl

/-- **The worked numbers of Proposition 7.8 (Section 7).** With `ῑ = 0.0335` (two authorizers) and two redraws,
executing the least suspect passing draw lets an attempt escape with chance `1 − (1 − ῑ)^3`, which is `0.0971`, `2.9`
times `ῑ`. -/
theorem worked_redraw :
    |1 - (1 - iota2) ^ 3 - 971 / 10000| ≤ 1 / 20000 ∧ |(1 - (1 - iota2) ^ 3) / iota2 - 29 / 10| ≤ 5 / 100 := by
  norm_num [iota2, abs_le]

/-! ## Proposition 7.9, terms -/

/-- **Proposition 7.9(a), leaked by the end of a term (Section 7).** Rounds follow a process of `Veil.Ledger`;
`leak h x` says that the configuration leaks in the round that extends history `h` by `x`. If at every reachable history
at which it has not leaked it leaks in the next round with chance at most `ℓ ≤ 1`, then from every such history it has
leaked within `T` rounds with chance at most `p_ℓ = 1 − (1 − ℓ)^T`, and `p_ℓ ≤ ℓ·T` (Bernoulli's inequality). -/
theorem leak_by_term_le {α : Type} [Fintype α] (P : Veil.Process α) (leak : List α → α → Bool) (ℓ : ℝ)
    (hℓ1 : ℓ ≤ 1) (hℓ : ∀ h, Veil.Reach P h → clean leak h → Veil.harmNext P leak h ≤ ℓ) :
    (∀ T h, Veil.Reach P h → clean leak h → Veil.harmWithin P leak T h ≤ 1 - (1 - ℓ) ^ T) ∧
      ∀ T : ℕ, 1 - (1 - ℓ) ^ T ≤ ℓ * T := by
  have hpow : ∀ T : ℕ, 0 ≤ (1 - ℓ) ^ T := fun T => pow_nonneg (sub_nonneg.2 hℓ1) T
  refine ⟨fun T => ?_, fun T => ?_⟩
  · induction T with
    | zero =>
      intro h _ _
      simp [Veil.harmWithin]
    | succ T ih =>
      intro h hR hc
      have hstep : Veil.harmWithin P leak (T + 1) h ≤ ∑ x, (P.law h x * (if leak h x then 1 else 0) +
          (1 - (1 - ℓ) ^ T) * (P.law h x * (if leak h x then 0 else 1))) := by
        show ∑ x, P.law h x * (if leak h x then 1 else Veil.harmWithin P leak T (x :: h)) ≤ _
        apply Finset.sum_le_sum
        intro x _
        rcases (P.nonneg h x).eq_or_lt with h0 | hpos
        · rw [← h0]
          simp
        · cases hl : leak h x
          · have h1 := ih (x :: h) ⟨hR, hpos⟩ ⟨hc, hl⟩
            simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one]
            nlinarith [P.nonneg h x]
          · simp
      have hsum : ∑ x, (P.law h x * (if leak h x then 0 else 1)) = 1 - Veil.harmNext P leak h := by
        have e : ∀ x, P.law h x * (if leak h x then 0 else 1) =
            P.law h x - P.law h x * (if leak h x then 1 else 0) := by
          intro x
          cases leak h x <;> simp
        rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_sub_distrib, P.total h]
        rfl
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum] at hstep
      have hH := hℓ h hR hc
      have hH' : ∑ x, P.law h x * (if leak h x then 1 else 0) = Veil.harmNext P leak h := rfl
      rw [hH'] at hstep
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hH (hpow T)]
  · have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ℓ by linarith) T
    rw [← sub_eq_add_neg] at this
    linarith

/-- **Proposition 7.9(b), what a term certifies (Section 7).** Outcomes `ω` of a finite space have chances `P ω` summing
to one; `leaked ω` says that the configuration had leaked when it judged the attempt, `pass ω` that the attempt passed.
If it had leaked with chance at most `p_ℓ`, and an attempt it judged unleaked passed with chance at most `ῑ ≤ 1` given
that (a leaked one may pass with any chance up to `1`), the attempt passes with chance at most `p_ℓ + (1 − p_ℓ)·ῑ`. -/
theorem term_pass_le {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (leaked pass : Ω → Bool) (pl ι : ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1) (hι1 : ι ≤ 1)
    (hleak : ∑ ω, (if leaked ω = true then P ω else 0) ≤ pl)
    (hclean : ∑ ω, (if leaked ω = false ∧ pass ω = true then P ω else 0) ≤
      ι * ∑ ω, (if leaked ω = false then P ω else 0)) :
    ∑ ω, (if pass ω = true then P ω else 0) ≤ pl + (1 - pl) * ι := by
  have hc : ∑ ω, (if leaked ω = false then P ω else 0) = 1 - ∑ ω, (if leaked ω = true then P ω else 0) := by
    rw [← hP1, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    cases leaked ω <;> simp
  have h1 : ∑ ω, (if pass ω = true then P ω else 0) ≤ ∑ ω, (if leaked ω = true then P ω else 0) +
      ∑ ω, (if leaked ω = false ∧ pass ω = true then P ω else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    have := hP ω
    cases leaked ω <;> cases pass ω <;> simp [this]
  rw [hc] at hclean
  nlinarith [mul_le_mul_of_nonneg_right hleak (sub_nonneg.2 hι1)]

/-- **The worked numbers of Proposition 7.9 (Section 7).** In Section 10's round at two authorizers the certificate uses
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
  have hι : iota2 ≤ 1 := by norm_num [iota2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cap_bound iota2 _ (999000449 / 1000000000) (19980009 / 20000000) (2851 / 10000) (1 / 20000) hι
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [iota2, recU]) (by norm_num [iota2, recU])
      (by norm_num [iota2, recU])
  · exact cap_bound iota2 _ (495024669 / 500000000) (990049339 / 1000000000) (2448 / 10000) (1 / 20000) hι
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [iota2, recU]) (by norm_num [iota2, recU])
      (by norm_num [iota2, recU])
  · exact cap_bound iota2 _ (904832893 / 1000000000) (452416447 / 500000000) (1044 / 10000) (1 / 20000) hι
      (by rw [show (1000 : ℕ) = 200 * 5 by norm_num, pow_mul]; norm_num)
      (by rw [show (1000 : ℕ) = 200 * 5 by norm_num, pow_mul]; norm_num) (by norm_num) (by norm_num)
      (by norm_num [iota2, recU]) (by norm_num [iota2, recU]) (by norm_num [iota2, recU])
  · exact cap_bound iota2 _ (183930523 / 500000000) (367861047 / 1000000000) (226 / 10000) (1 / 20000) hι
      (by rw [show (10000 : ℕ) = 100 * 100 by norm_num, pow_mul]; norm_num)
      (by rw [show (10000 : ℕ) = 100 * 100 by norm_num, pow_mul]; norm_num) (by norm_num) (by norm_num)
      (by norm_num [iota2, recU]) (by norm_num [iota2, recU]) (by norm_num [iota2, recU])
  · exact cap_bound iota2 _ (999 / 1000) (999000001 / 1000000000) (2851 / 10000) (1 / 20000) hι
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [iota2, recU]) (by norm_num [iota2, recU])
      (by norm_num [iota2, recU])
  · exact cap_bound iota2 _ (12375561 / 12500000) (990044881 / 1000000000) (2448 / 10000) (1 / 20000) hι
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [iota2, recU]) (by norm_num [iota2, recU])
      (by norm_num [iota2, recU])
  · exact cap_bound iota2 _ (904792147 / 1000000000) (226198037 / 250000000) (1044 / 10000) (1 / 20000) hι
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [iota2, recU]) (by norm_num [iota2, recU])
      (by norm_num [iota2, recU])
  · exact cap_bound iota2 _ (5745241 / 15625000) (14707817 / 40000000) (226 / 10000) (1 / 20000) hι
      (by rw [show (1000 : ℕ) = 200 * 5 by norm_num, pow_mul]; norm_num)
      (by rw [show (1000 : ℕ) = 200 * 5 by norm_num, pow_mul]; norm_num) (by norm_num) (by norm_num)
      (by norm_num [iota2, recU]) (by norm_num [iota2, recU]) (by norm_num [iota2, recU])

/-! ## What can be certified, and configurations re-drawn by batch -/

/-- **The blind-round chance as two bounds (Section 7).** A round is blind only if the configuration of its checks fails
(`cfg`) or a cause in the world does (`world`). If the first has chance at most `s_c` and the second at most `s_w`, a
round is blind with chance at most `s_c + s_w`. -/
theorem two_bounds {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (blind cfg world : Ω → Bool) (sc sw : ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (hcause : ∀ ω, blind ω = true → cfg ω = true ∨ world ω = true)
    (hc : ∑ ω, (if cfg ω = true then P ω else 0) ≤ sc) (hw : ∑ ω, (if world ω = true then P ω else 0) ≤ sw) :
    ∑ ω, (if blind ω = true then P ω else 0) ≤ sc + sw := by
  calc ∑ ω, (if blind ω = true then P ω else 0) ≤
        ∑ ω, ((if cfg ω = true then P ω else 0) + (if world ω = true then P ω else 0)) := by
        apply Finset.sum_le_sum
        intro ω _
        have hp := hP ω
        by_cases hb : blind ω = true
        · rw [ite_eq_left hb]
          rcases hcause ω hb with h | h
          · rw [ite_eq_left h]
            split_ifs <;> linarith
          · rw [ite_eq_left h]
            split_ifs <;> linarith
        · rw [ite_eq_right hb]
          split_ifs <;> linarith
    _ = ∑ ω, (if cfg ω = true then P ω else 0) + ∑ ω, (if world ω = true then P ω else 0) :=
        Finset.sum_add_distrib
    _ ≤ sc + sw := add_le_add hc hw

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
  have hlo : (916681543 / 1000000000 : ℝ) ≤ (1 / 6000 : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [le_rpow_iff _ _ 100 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hhi : (1 / 6000 : ℝ) ^ ((1 : ℝ) / 100) ≤ 114585193 / 125000000 := by
    rw [rpow_le_iff _ _ 100 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hρ : (77 / 500 : ℝ) ^ 2 ≤ 1 := by norm_num
  have hc := cap_bound ((77 / 500 : ℝ) ^ 2) _ _ _ (1217 / 10000) (1 / 20000) hρ hlo hhi (by norm_num)
    (by norm_num) (by norm_num [recU]) (by norm_num [recU]) (by norm_num [recU])
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, fun n hn => ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> nlinarith
  · rw [abs_le] at hc ⊢
    constructor <;> linarith [hc.1, hc.2]
  · rw [abs_le] at hc ⊢
    constructor <;> linarith [hc.1, hc.2]
  · have e : 1 - (1 / 8000 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 100 ↔ (99 / 100 : ℝ) ≤ (1 / 8000 : ℝ) ^ ((1 : ℝ) / n) := by
      constructor <;> intro h <;> linarith
    rw [e, le_rpow_iff (99 / 100) (1 / 8000) n n (by norm_num) (by norm_num) hn.ne' rfl]
    refine pow_le_iff (99 / 100) (1 / 8000) 894 (by norm_num) (by norm_num) ?_ ?_ n
    · rw [show 894 + 1 = 179 * 5 by norm_num, pow_mul]
      norm_num
    · rw [show 894 = 149 * 6 by norm_num, pow_mul]
      norm_num

/-- **The closed-form numbers after Proposition 7.10 (Section 7).** With `q̄ = 6/100`, three plants a batch on panels of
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
  have hlo : (495031959 / 500000000 : ℝ) ≤ (1 / 8000 : ℝ) ^ ((1 : ℝ) / 900) := by
    rw [le_rpow_iff _ _ 900 900 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      show (900 : ℕ) = 180 * 5 by norm_num, pow_mul]
    norm_num
  have hhi : (1 / 8000 : ℝ) ^ ((1 : ℝ) / 900) ≤ 990063919 / 1000000000 := by
    rw [rpow_le_iff _ _ 900 900 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      show (900 : ℕ) = 180 * 5 by norm_num, pow_mul]
    norm_num
  refine ⟨by norm_num [abs_le], by norm_num [abs_le], by norm_num [abs_le], ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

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
  constructor
  · intro i
    rw [Finset.sum_eq_single (fun _ => true)]
    · simp
    · intro σ _ hσ
      by_cases hF : σ = fun _ => false
      · subst hF
        simp
      · simp [hσ, hF]
    · simp
  · rw [Finset.sum_eq_single (fun _ => true)]
    · simp [hτn]
    · intro σ _ hσ
      by_cases hF : σ = fun _ => false
      · subst hF
        have h0 : τ ≠ 0 := by omega
        simp [h0]
      · simp [hσ, hF]
    · simp

/-- **The trials a dependence-free budget allows (Section 7).** If each trial's wrongful chance is at most `n·q_J/τ`
(`Veil.panel_markov`) and the lifetime budget `ε_W` is kept by the union bound, `J` trials fit exactly when
`J ≤ ε_W·τ/(n·q_J)`: the cap of Proposition 7.11 with `n·q_J/τ` in place of `s_J`. -/
theorem markov_trials (εW n q τ : ℝ) (J : ℕ) (hn : 0 < n) (hq : 0 < q) (hτ : 0 < τ) :
    J * (n * q / τ) ≤ εW ↔ (J : ℝ) ≤ εW * τ / (n * q) := by
  rw [← mul_div_assoc, div_le_iff₀ hτ, le_div_iff₀ (mul_pos hn hq)]

/-- **Two methods with independent common causes (Section 7).** If a finding needs both steps to err, the steps err
independently, and step `i` errs with chance `e i` between its floor `s i ≥ 0` and `s i + r i`, the finding errs with
chance `e 1·e 2`, which lies between `s 1·s 2` and `(s 1 + r 1)·(s 2 + r 2)`: about the product of the two floors when
the residuals `r i` are small. -/
theorem two_step_floor (s₁ s₂ r₁ r₂ e₁ e₂ : ℝ) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (h₁ : s₁ ≤ e₁) (h₂ : s₂ ≤ e₂)
    (h₁' : e₁ ≤ s₁ + r₁) (h₂' : e₂ ≤ s₂ + r₂) :
    s₁ * s₂ ≤ e₁ * e₂ ∧ e₁ * e₂ ≤ (s₁ + r₁) * (s₂ + r₂) := by
  exact ⟨mul_le_mul h₁ h₂ hs₂ (hs₁.trans h₁), mul_le_mul h₁' h₂' (hs₂.trans h₂) ((hs₁.trans h₁).trans h₁')⟩

/-! ## Removal when the adversary can tell states apart -/

/-- **Waiting for a weak state gains nothing against the ledger (Section 7).** If in state `ω` (weight `w ω ≥ 0`) an
attempt harms with chance `η ω ≥ 0`, an adversary that attempts only in the states of a set `S` harms with chance
`Σ_{ω ∈ S} w ω·η ω` a round, at most the `Σ_ω w ω·η ω` of attempting in every round. -/
theorem ledger_selection_le {Ω : Type*} [Fintype Ω] (w η : Ω → ℝ) (S : Finset Ω) (hw : ∀ ω, 0 ≤ w ω)
    (hη : ∀ ω, 0 ≤ η ω) :
    ∑ ω ∈ S, w ω * η ω ≤ ∑ ω, w ω * η ω := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun ω _ _ => mul_nonneg (hw ω) (hη ω)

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
  dsimp only
  norm_num [abs_le]

/-! ## A bypass closed when found (Proposition 7.14): the worked numbers -/

/-- **The worked numbers of Proposition 7.14 (Section 7).** Six parties use a bypass at the common cap `θ*`, so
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
  intro ηb
  have hη : ηb = 6750 / 3873413 := by
    show 1 / 1000 * 6 * capAt iota2 = 6750 / 3873413
    norm_num [capAt, iota2, recU]
  rw [hη]
  have hIcc : Finset.Icc 5 20 = Finset.Ico 5 21 := by decide
  refine ⟨by norm_num [abs_le], by norm_num [abs_le], ?_, by norm_num [abs_le], by norm_num [abs_le],
    by norm_num [abs_le], by norm_num [abs_le], by norm_num [abs_le],
    fun n => pow_le_iff (1 / 2) (1 / 6000) 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) n,
    fun n => pow_le_iff (9 / 10) (1 / 6000) 82 (by norm_num) (by norm_num) (by norm_num) (by norm_num) n,
    ?_, ?_⟩
  · rw [show (1000 : ℕ) = 250 * 4 by norm_num, pow_mul]
    norm_num [abs_le]
  · rw [hIcc, Finset.sum_Ico_eq_sum_range]
    norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial, iota2, abs_le]
  · norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial, abs_le]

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
  intro w g η κ
  have hIcc : Finset.Icc 10 12 = {10, 11, 12} := by decide
  have hw : w = 4617317 / 33554432000 := by
    show 1 / 10 ^ 4 + (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (1 / 4) ^ j * (3 / 4) ^ (12 - j) = 4617317 / 33554432000
    rw [hIcc]
    norm_num [Nat.choose_eq_descFactorial_div_factorial]
  have hg : g = 352497917568077544568419774128524869 / 488281250000000000000000000000000000 := by
    show (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j) =
        352497917568077544568419774128524869 / 488281250000000000000000000000000000
    rw [hIcc]
    norm_num [Nat.choose_eq_descFactorial_div_factorial]
  have hηv : η = 1 / 1000 * iota2 := rfl
  have hκv : κ = (1 - iota2) * g := rfl
  rw [hκv, hηv, hw, hg]
  norm_num [iota2, iota3, abs_le]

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
  intro rate ψF
  have hA := log_bounds (99 / 100) (1 / 100) 6 (by norm_num) (by norm_num) (by norm_num)
  have hB := log_bounds (1 - rate) rate 2 rfl (by norm_num [rate]) (by norm_num [rate])
  have hC := log_bounds (1 - 1376 / 10 ^ 7 * ψF) (1376 / 10 ^ 7 * ψF) 2 rfl (by norm_num [ψF])
    (by norm_num [ψF])
  have hD := log_bounds (1 - rate / 100) (rate / 100) 2 rfl (by norm_num [rate]) (by norm_num [rate])
  have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  refine ⟨by norm_num [rate, abs_le], ?_, ?_, by norm_num [ψF, abs_le], by norm_num [ψF, abs_le], ?_, ?_⟩
  · exact ratio_bound hA.1 hA.2 hB.1 hB.2 (by norm_num [Finset.sum_range_succ])
      (by norm_num [rate, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [rate, Finset.sum_range_succ]) (by norm_num [rate, Finset.sum_range_succ])
  · rw [h2]
    exact ratio_bound (pl := -(6931471808 / 10 ^ 10)) (pu := -(6931471803 / 10 ^ 10))
      (by norm_num at h2b ⊢; linarith) (by norm_num at h2a ⊢; linarith) hB.1 hB.2 (by norm_num)
      (by norm_num [rate, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [rate, Finset.sum_range_succ]) (by norm_num [rate, Finset.sum_range_succ])
  · exact ratio_bound hA.1 hA.2 hC.1 hC.2 (by norm_num [Finset.sum_range_succ])
      (by norm_num [ψF, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [ψF, Finset.sum_range_succ]) (by norm_num [ψF, Finset.sum_range_succ])
  · exact ratio_bound hA.1 hA.2 hD.1 hD.2 (by norm_num [Finset.sum_range_succ])
      (by norm_num [rate, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [rate, Finset.sum_range_succ]) (by norm_num [rate, Finset.sum_range_succ])

/-! ## Wrongful findings over an unbounded life (Proposition 7.15) -/

/-- (definition) The chance, from history `h`, that fewer than `J` of the next `t` rounds of the process `P` refer the
party to trial; `refer h x` says that the round extending `h` by the outcome `x` refers it. -/
noncomputable def fewerWithin {α : Type} [Fintype α] (P : Veil.Process α) (refer : List α → α → Bool) :
    ℕ → ℕ → List α → ℝ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 1
  | J + 1, t + 1, h => ∑ x, P.law h x *
      (if refer h x then fewerWithin P refer J t (x :: h) else fewerWithin P refer (J + 1) t (x :: h))

/-- (helper) A chance of harm within `n` rounds is nonnegative. -/
theorem blind_harmWithin_nonneg {α : Type} [Fintype α] (P : Veil.Process α) (harm : List α → α → Bool) :
    ∀ n h, 0 ≤ Veil.harmWithin P harm n h := by
  intro n
  induction n with
  | zero => intro h; simp [Veil.harmWithin]
  | succ n ih =>
    intro h
    exact Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs; exacts [zero_le_one, ih _])

/-- (helper) A history reachable under the law of a process (`Veil.raceReach`) is reachable in it (`Veil.Reach`). -/
theorem raceReach_reach {α : Type} [Fintype α] (P : Veil.Process α) :
    ∀ h, Veil.raceReach P.law h → Veil.Reach P h
  | [] => fun _ => trivial
  | _ :: h => fun hh => ⟨raceReach_reach P h hh.1, hh.2⟩

/-- (helper) Pascal's rule for the binomial lower tail: `B(J + 1, t + 1) = r·B(J, t) + (1 − r)·B(J + 1, t)`, with
`B(J, t) = Σ_{j < J} C(t, j)·r^j·(1 − r)^(t − j)`. -/
theorem tail_succ (r : ℝ) (t : ℕ) : ∀ J : ℕ,
    ∑ j ∈ Finset.range (J + 1), ((t + 1).choose j : ℝ) * r ^ j * (1 - r) ^ (t + 1 - j) =
      r * ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j) +
        (1 - r) * ∑ j ∈ Finset.range (J + 1), (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j)
  | 0 => by
    rw [zero_add, Finset.sum_range_one, Finset.sum_range_one, Finset.sum_range_zero]
    simp only [Nat.choose_zero_right, pow_zero, Nat.sub_zero, Nat.cast_one]
    ring
  | J + 1 => by
    rw [Finset.sum_range_succ (fun j => ((t + 1).choose j : ℝ) * r ^ j * (1 - r) ^ (t + 1 - j)) (J + 1),
      tail_succ r t J,
      Finset.sum_range_succ (fun j => (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j)) (J + 1),
      Finset.sum_range_succ (fun j => (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j)) J]
    have hc : ((t + 1).choose (J + 1) : ℝ) = (t.choose J : ℝ) + (t.choose (J + 1) : ℝ) := by
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    have e1 : t + 1 - (J + 1) = t - J := by omega
    rw [hc, e1]
    by_cases hJ : J + 1 ≤ t
    · have e2 : t - J = t - (J + 1) + 1 := by omega
      rw [e2]
      ring
    · have h0 : t.choose (J + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0]
      push_cast
      ring

/-- (helper) The chance of fewer than `J` referrals is nonnegative. -/
theorem fewerWithin_nonneg {α : Type} [Fintype α] (P : Veil.Process α) (refer : List α → α → Bool) :
    ∀ J t h, 0 ≤ fewerWithin P refer J t h := by
  intro J t
  induction t generalizing J with
  | zero =>
    intro h
    cases J with
    | zero => simp [fewerWithin]
    | succ J => simp [fewerWithin]
  | succ t ih =>
    intro h
    cases J with
    | zero => simp [fewerWithin]
    | succ J =>
      rw [fewerWithin]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs; exacts [ih _ _, ih _ _])

/-- (helper) One term of the binomial lower tail tends to `0` (copied from `Veil.binomial_term_tendsto_zero` of the
package's `Veil.Horizon`, which this module does not import). -/
theorem blind_binomial_term_tendsto_zero (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (j : ℕ) :
    Filter.Tendsto (fun t : ℕ => (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j)) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hr1 with hr | hr
  · subst hr
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_gt_atTop j] with t ht
    have htj : t - j ≠ 0 := by omega
    show (0 : ℝ) = (t.choose j : ℝ) * 1 ^ j * (1 - 1) ^ (t - j)
    rw [sub_self, zero_pow htj, mul_zero]
  · have hc0 : 0 < 1 - r := by linarith
    have hc1 : |1 - r| < 1 := by rw [abs_of_pos hc0]; linarith
    have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one j hc1).mul_const (r ^ j / (1 - r) ^ j)
    rw [zero_mul] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · exact Filter.Eventually.of_forall fun t =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0.le _)) (pow_nonneg hc0.le _)
    · filter_upwards [Filter.eventually_ge_atTop j] with t ht
      have hpow : (1 - r) ^ (t - j) = (1 - r) ^ t / (1 - r) ^ j := by
        rw [pow_sub₀ _ hc0.ne' ht, div_eq_mul_inv]
      have hch : (t.choose j : ℝ) ≤ (t : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow t j
      calc (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j)
          = (t.choose j : ℝ) * (1 - r) ^ t * (r ^ j / (1 - r) ^ j) := by rw [hpow]; ring
        _ ≤ (t : ℝ) ^ j * (1 - r) ^ t * (r ^ j / (1 - r) ^ j) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (pow_nonneg hr0.le _) (pow_nonneg hc0.le _))
          exact mul_le_mul_of_nonneg_right hch (pow_nonneg hc0.le _)

/-- (helper) The binomial lower tail tends to `0` (copied from `Veil.binomial_lower_tail_tendsto_zero` of
`Veil.Horizon`). -/
theorem blind_binomial_lower_tail_tendsto_zero (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (J : ℕ) :
    Filter.Tendsto (fun t : ℕ => ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j))
      Filter.atTop (nhds 0) := by
  have hsum : Filter.Tendsto (fun t : ℕ => ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j))
      Filter.atTop (nhds (∑ j ∈ Finset.range J, (0 : ℝ))) :=
    tendsto_finsetSum (Finset.range J) (fun j _ => blind_binomial_term_tendsto_zero r hr0 hr1 j)
  simpa only [Finset.sum_const_zero] using hsum

/-- **Proposition 7.15(b), wrongful findings over a life (Section 7).** Rounds follow a process of `Veil.Ledger`. In the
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
  intro t
  induction t with
  | zero =>
    intro h _
    simp [Veil.harmWithin, Veil.expTotal]
  | succ t ih =>
    intro h hR
    have e1 : w * Veil.expTotal P.law trials (t + 1) h =
        w * ∑ x, P.law h x * trials h x + ∑ x, P.law h x * (w * Veil.expTotal P.law trials t (x :: h)) := by
      rw [Veil.expTotal, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1]
    calc Veil.harmWithin P wrong (t + 1) h
        = ∑ x, P.law h x * (if wrong h x then 1 else Veil.harmWithin P wrong t (x :: h)) := rfl
      _ ≤ ∑ x, (P.law h x * (if wrong h x then 1 else 0) +
          P.law h x * (w * Veil.expTotal P.law trials t (x :: h))) := by
          apply Finset.sum_le_sum
          intro x _
          rcases (P.nonneg h x).eq_or_lt with h0 | hpos
          · rw [← h0]
            simp
          · rw [← mul_add]
            apply mul_le_mul_of_nonneg_left _ (P.nonneg h x)
            have h1 := ih (x :: h) ⟨hR, hpos⟩
            have h2 := blind_harmWithin_nonneg P wrong t (x :: h)
            split_ifs <;> linarith
      _ = Veil.harmNext P wrong h + ∑ x, P.law h x * (w * Veil.expTotal P.law trials t (x :: h)) := by
          rw [Finset.sum_add_distrib]
          rfl
      _ ≤ _ := by linarith [hw h hR]

/-- **Proposition 7.15(a), within one identity (Section 7).** As in `wrongful_le_trials`, for the trials of one identity
with trial cap `J`: if the trials counted along every reachable history (`Veil.catchesAlong`) are at most `J`, the
chance of a wrongful finding within the first `t` rounds is at most `w` times the expected number of trials in them
(`w·E[min(N, J)]`, the count stopping at the cap), and for `w ≥ 0` that is at most `w·J`. -/
theorem wrongful_within_cap {α : Type} [Fintype α] (P : Veil.Process α) (wrong : List α → α → Bool)
    (trials : List α → α → ℝ) (w J : ℝ) (hw0 : 0 ≤ w)
    (hw : ∀ h, Veil.Reach P h → Veil.harmNext P wrong h ≤ w * ∑ x, P.law h x * trials h x)
    (hJ : ∀ h, Veil.Reach P h → Veil.catchesAlong trials h ≤ J) (t : ℕ) :
    Veil.harmWithin P wrong t [] ≤ w * Veil.expTotal P.law trials t [] ∧
      w * Veil.expTotal P.law trials t [] ≤ w * J := by
  refine ⟨wrongful_le_trials P wrong trials w hw t [] trivial, ?_⟩
  have hE := Veil.catches_le_lives P.law trials J P.nonneg P.total
    (fun h hh => hJ h (raceReach_reach P h hh)) t [] trivial
  simp only [Veil.catchesAlong, sub_zero] at hE
  exact mul_le_mul_of_nonneg_left hE hw0

/-- **Proposition 7.15(c), from chances given the past to independent trials (Section 7).** If at every reachable
history the next round refers the party with chance at least `r ≥ 0`, then from every reachable history the chance that
fewer than `J` of the next `t` rounds refer it is at most the chance of fewer than `J` successes in `t` independent
trials of chance `r`, `Σ_{j < J} C(t, j)·r^j·(1 − r)^(t − j)`. -/
theorem fewer_le_binomial {α : Type} [Fintype α] (P : Veil.Process α) (refer : List α → α → Bool) (r : ℝ)
    (hr0 : 0 ≤ r) (hr : ∀ h, Veil.Reach P h → r ≤ Veil.harmNext P refer h) :
    ∀ J t h, Veil.Reach P h →
      fewerWithin P refer J t h ≤ ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j) := by
  have hr1 : r ≤ 1 := by
    refine (hr [] trivial).trans ?_
    calc Veil.harmNext P refer [] = ∑ x, P.law [] x * (if refer [] x then 1 else 0) := rfl
      _ ≤ ∑ x, P.law [] x * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (P.nonneg [] x)
      _ = 1 := by simp [P.total]
  have hmono : ∀ J t : ℕ, ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j) ≤
      ∑ j ∈ Finset.range (J + 1), (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j) := by
    intro J t
    rw [Finset.sum_range_succ]
    have h1r := sub_nonneg.2 hr1
    have : 0 ≤ (t.choose J : ℝ) * r ^ J * (1 - r) ^ (t - J) := by positivity
    linarith
  intro J t
  induction t generalizing J with
  | zero =>
    intro h _
    cases J with
    | zero => simp [fewerWithin]
    | succ J =>
      rw [Finset.sum_range_succ']
      simp [fewerWithin]
  | succ t ih =>
    intro h hR
    cases J with
    | zero => simp [fewerWithin]
    | succ J =>
      have hR' := hr h hR
      have hab := hmono J t
      have hpas := tail_succ r t J
      have hstep : fewerWithin P refer (J + 1) (t + 1) h ≤ ∑ x, P.law h x *
          (if refer h x then ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j)
            else ∑ j ∈ Finset.range (J + 1), (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j)) := by
        rw [fewerWithin]
        apply Finset.sum_le_sum
        intro x _
        rcases (P.nonneg h x).eq_or_lt with h0 | hpos
        · rw [← h0]
          simp
        · apply mul_le_mul_of_nonneg_left _ (P.nonneg h x)
          split_ifs
          · exact ih J (x :: h) ⟨hR, hpos⟩
          · exact ih (J + 1) (x :: h) ⟨hR, hpos⟩
      set a := ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j) with ha
      set b := ∑ j ∈ Finset.range (J + 1), (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j) with hb
      have hsplit : ∑ x, P.law h x * (if refer h x then a else b) = b - (b - a) * Veil.harmNext P refer h := by
        have e : ∀ x, P.law h x * (if refer h x then a else b) =
            P.law h x * b - (b - a) * (P.law h x * (if refer h x then 1 else 0)) := by
          intro x
          split_ifs <;> ring
        rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_sub_distrib, ← Finset.sum_mul, P.total h, one_mul,
          ← Finset.mul_sum]
        rfl
      rw [hsplit] at hstep
      rw [hpas]
      nlinarith [mul_le_mul_of_nonneg_left hR' (sub_nonneg.2 hab)]

/-- **Proposition 7.15(c), every finite cap is reached (Section 7).** If at every reachable history the next round
refers the party with chance at least `r > 0`, then for every cap `J` the chance that fewer than `J` of the first `t`
rounds refer it tends to `0` as `t` grows: the party reaches its cap with chance one. -/
theorem reaches_every_cap {α : Type} [Fintype α] (P : Veil.Process α) (refer : List α → α → Bool) (r : ℝ)
    (hr0 : 0 < r) (hr : ∀ h, Veil.Reach P h → r ≤ Veil.harmNext P refer h) (J : ℕ) :
    Filter.Tendsto (fun t : ℕ => fewerWithin P refer J t []) Filter.atTop (nhds 0) := by
  have hr1 : r ≤ 1 := by
    refine (hr [] trivial).trans ?_
    calc Veil.harmNext P refer [] = ∑ x, P.law [] x * (if refer [] x then 1 else 0) := rfl
      _ ≤ ∑ x, P.law [] x * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (P.nonneg [] x)
      _ = 1 := by simp [P.total]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (blind_binomial_lower_tail_tendsto_zero r hr0 hr1 J)
    (fun t => fewerWithin_nonneg P refer J t [])
    (fun t => fewer_le_binomial P refer r hr0.le hr J t [] trivial)

end Veil.Panels
