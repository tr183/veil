/-
veil: spillover: a step judged by what it leaves, an added review, order of service and the exchange rule (Propositions 5.3, 14.2, 14.3 and 14.4). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Spillover_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Four parts. The first states Proposition 5.4 (a step judged by what it leaves), the first form of Proposition 14.2,
Proposition 14.3 with reviews that cannot be left, and Proposition 14.4 (the exchange rule), on its own `topSum` and
`botSum` (`Top_m` and the least sum of `m` entries, on `Fin n`). The second states Proposition 14.2 with each delayed
unit of the reviewed class charged from its own bound: the change `Δ` cell by cell, the two bounds of part (b), part (a)
and the own hazard of delayed honest work, and part (c). It uses the package's `Veil.topSum` (`Veil.TopSum`), which is
always written in full here, since `Veil.Spillover.topSum` is the first part's (the controls prove the two equal on
`Fin n`). The third states Proposition 14.3 at the queue, in the model of `Veil.backlog_le` and `Veil.wait_le`
(Proposition 14.1): part 1 for any class and for the first, the premise from a strict service guarantee, and part 2. The
fourth states Proposition 14.4 when one more review costs a number of slots, and part 4 when the comparison of separate
ends agrees with the comparison at every point, with the worked numbers at a ratio of 9; its `layerSaving` has the body
of the first part's `saving`.
-/
import Mathlib
import Veil.TopSum

/-! ## Propositions 5.3, 14.2, 14.3 and 14.4: a step judged by what it leaves, an added review, order of service, the exchange rule -/

section

namespace Veil.Spillover
open Finset

/-- `Top_m`: the largest sum of `v` over sets of `m` parties. -/
noncomputable def topSum {n : ℕ} (m : ℕ) (v : Fin n → ℝ) : ℝ :=
  ⨆ s : {s : Finset (Fin n) // s.card = m}, ∑ i ∈ s.1, v i

/-- `B_m` (the paper's $\mathrm{Bot}_m$): the least sum of `v` over sets of `m` parties (the `m` smallest entries). -/
noncomputable def botSum {n : ℕ} (m : ℕ) (v : Fin n → ℝ) : ℝ :=
  ⨅ s : {s : Finset (Fin n) // s.card = m}, ∑ i ∈ s.1, v i

/-! ## Proposition 5.4: a step judged by what it leaves

Along one admitted path, `μ t` is the round's certified hazard, `g t` the margin by which the step taken at round `t`
passes against the plan in force, and `V t` that plan's worst-case allowance at the state reached at round `t`.
Passing at the state reached gives `μ t + g t + V (t + 1) ≤ V t`, since the test takes the largest `V` over the next
states admitted and the one reached is among them. -/

theorem step_judged {μ g V : ℕ → ℝ} {τ : ℕ}
    (hpass : ∀ t < τ, μ t + g t + V (t + 1) ≤ V t) :
    ∀ t ≤ τ, (∑ i ∈ range t, (μ i + g i)) + V t ≤ V 0 := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := ih (by omega)
    have h2 := hpass t (by omega)
    rw [Finset.sum_range_succ]
    linarith

/-- The plan in force stays funded: what remains of the allowance covers its worst case at every round reached. -/
theorem fallback_funded {μ g V : ℕ → ℝ} {τ : ℕ} {L : ℝ}
    (hg : ∀ t, 0 ≤ g t) (hL : V 0 ≤ L)
    (hpass : ∀ t < τ, μ t + g t + V (t + 1) ≤ V t) :
    ∀ t ≤ τ, V t ≤ L - ∑ i ∈ range t, μ i := by
  intro t ht
  have h := step_judged hpass t ht
  rw [Finset.sum_add_distrib] at h
  have hg' : 0 ≤ ∑ i ∈ Finset.range t, g i := Finset.sum_nonneg fun i _ => hg i
  linarith

theorem margins_le {μ g V : ℕ → ℝ} {τ : ℕ}
    (hμ : ∀ t, 0 ≤ μ t) (hV : ∀ t, 0 ≤ V t)
    (hpass : ∀ t < τ, μ t + g t + V (t + 1) ≤ V t) :
    ∑ i ∈ range τ, g i ≤ V 0 := by
  have h := step_judged hpass τ le_rfl
  rw [Finset.sum_add_distrib] at h
  have h1 : 0 ≤ ∑ i ∈ Finset.range τ, μ i := Finset.sum_nonneg fun i _ => hμ i
  have h2 := hV τ
  linarith

/-- Steps that each claim a margin of at least `g₀` pass at most `V 0 / g₀` times. -/
theorem fixed_margin_count {μ g V : ℕ → ℝ} {τ : ℕ} {g₀ : ℝ}
    (hμ : ∀ t, 0 ≤ μ t) (hV : ∀ t, 0 ≤ V t) (hg : ∀ t < τ, g₀ ≤ g t)
    (hpass : ∀ t < τ, μ t + g t + V (t + 1) ≤ V t) :
    (τ : ℝ) * g₀ ≤ V 0 := by
  have h := margins_le hμ hV hpass
  have h1 : (Finset.range τ).card • g₀ ≤ ∑ i ∈ Finset.range τ, g i :=
    Finset.card_nsmul_le_sum _ _ _ fun i hi => hg i (Finset.mem_range.mp hi)
  rw [Finset.card_range, nsmul_eq_mul] at h1
  linarith

/-! ## Proposition 14.2: what an added review must beat -/

/-- (helper) Every set of `m` parties sums to at most `Top_m`. -/
theorem blind_le_topSum {n : ℕ} (m : ℕ) (v : Fin n → ℝ) (s : Finset (Fin n)) (hs : s.card = m) :
    ∑ i ∈ s, v i ≤ topSum m v := by
  unfold topSum
  exact le_ciSup (f := fun s : {s : Finset (Fin n) // s.card = m} => ∑ i ∈ s.1, v i)
    (Set.finite_range _).bddAbove ⟨s, hs⟩

/-- (helper) With `m ≤ n`, a bound on every set of `m` parties bounds `Top_m`. -/
theorem topSum_le {n m : ℕ} (hm : m ≤ n) (v : Fin n → ℝ) (X : ℝ)
    (h : ∀ s : Finset (Fin n), s.card = m → ∑ i ∈ s, v i ≤ X) : topSum m v ≤ X := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hm)
  have : Nonempty {s : Finset (Fin n) // s.card = m} := ⟨⟨s, hs⟩⟩
  unfold topSum
  exact ciSup_le fun s => h s.1 s.2

/-- (helper) With `m > n` there is no set of `m` parties, and `Top_m = 0`. -/
theorem blind_topSum_of_lt {n m : ℕ} (hm : n < m) (v : Fin n → ℝ) : topSum m v = 0 := by
  have : IsEmpty {s : Finset (Fin n) // s.card = m} :=
    ⟨fun s => by
      have h1 := s.1.card_le_univ
      have h2 := s.2
      simp only [Fintype.card_fin] at h1
      omega⟩
  unfold topSum
  exact Real.iSup_of_isEmpty _

/-- (helper) `B_m` is at most the sum over every set of `m` parties. -/
theorem botSum_le {n : ℕ} (m : ℕ) (v : Fin n → ℝ) (s : Finset (Fin n)) (hs : s.card = m) :
    botSum m v ≤ ∑ i ∈ s, v i := by
  unfold botSum
  exact ciInf_le (f := fun s : {s : Finset (Fin n) // s.card = m} => ∑ i ∈ s.1, v i)
    (Set.finite_range _).bddBelow ⟨s, hs⟩

/-- (helper) With `m ≤ n`, a lower bound on every set of `m` parties bounds `B_m` from below. -/
theorem le_botSum {n m : ℕ} (hm : m ≤ n) (v : Fin n → ℝ) (X : ℝ)
    (h : ∀ s : Finset (Fin n), s.card = m → X ≤ ∑ i ∈ s, v i) : X ≤ botSum m v := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hm)
  have : Nonempty {s : Finset (Fin n) // s.card = m} := ⟨⟨s, hs⟩⟩
  unfold botSum
  exact le_ciInf fun s => h s.1 s.2

/-- (helper) With `m > n`, `B_m = 0`. -/
theorem botSum_of_lt {n m : ℕ} (hm : n < m) (v : Fin n → ℝ) : botSum m v = 0 := by
  have : IsEmpty {s : Finset (Fin n) // s.card = m} :=
    ⟨fun s => by
      have h1 := s.1.card_le_univ
      have h2 := s.2
      simp only [Fintype.card_fin] at h1
      omega⟩
  unfold botSum
  exact Real.iInf_of_isEmpty _

theorem topSum_add_le {n m : ℕ} (hm : m ≤ n) (v y : Fin n → ℝ) :
    topSum m (v + y) ≤ topSum m v + topSum m y := by
  clear hm
  rcases le_or_gt m n with hm' | hm'
  · apply topSum_le hm'
    intro s hs
    have h1 := blind_le_topSum m v s hs
    have h2 := blind_le_topSum m y s hs
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    linarith
  · simp [blind_topSum_of_lt hm']

theorem topSum_sub_le {n m : ℕ} (hm : m ≤ n) (v y : Fin n → ℝ) (hy : 0 ≤ y) :
    topSum m (v - y) ≤ topSum m v - botSum m y := by
  clear hm hy
  rcases le_or_gt m n with hm' | hm'
  · apply topSum_le hm'
    intro s hs
    have h1 := blind_le_topSum m v s hs
    have h2 := botSum_le m y s hs
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    linarith
  · simp [blind_topSum_of_lt hm', botSum_of_lt hm']

/-- The adversarial term after the saving `g`, the delay `y₁` and the load `y₂` is at most the term before, less
`B_m(g)`, plus `Top_m(y₁) + Top_m(y₂)`. -/
theorem added_review_le {n m : ℕ} (hm : m ≤ n) (v g y₁ y₂ : Fin n → ℝ) (hg : 0 ≤ g) :
    topSum m (v - g + y₁ + y₂) ≤ topSum m v - botSum m g + topSum m y₁ + topSum m y₂ := by
  clear hm hg
  rcases le_or_gt m n with hm' | hm'
  · apply topSum_le hm'
    intro s hs
    have h1 := blind_le_topSum m v s hs
    have h2 := botSum_le m g s hs
    have h3 := blind_le_topSum m y₁ s hs
    have h4 := blind_le_topSum m y₂ s hs
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  · simp [blind_topSum_of_lt hm', botSum_of_lt hm']

/-- At a common cap every party holds the same class exposure `c`, and `B_m` is `m c`. -/
theorem botSum_const {n m : ℕ} (hm : m ≤ n) (c : ℝ) :
    botSum m (fun _ : Fin n => c) = m * c := by
  apply le_antisymm
  · obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hm)
    have h := botSum_le m (fun _ : Fin n => c) s hs
    simpa [Finset.sum_const, hs, nsmul_eq_mul] using h
  · apply le_botSum hm
    intro s hs
    simp [Finset.sum_const, hs, nsmul_eq_mul]

/-- The own-hazard part of a delay is exact: if a share `dl p` of the delayed honest work `z p` leaves and runs at
`uo p` in place of `u p`, the sum of own hazards changes by `∑ (uo p - u p) * dl p * z p`. -/
theorem own_delay_eq {n : ℕ} (u uo dl z e : Fin n → ℝ) :
    (∑ p, (u p * (e p - dl p * z p) + uo p * (dl p * z p))) - ∑ p, u p * e p
      = ∑ p, (uo p - u p) * dl p * z p := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-! ## Proposition 14.3: order of service with reviews that cannot be left -/

/-- What a class receives, after earlier classes (burst `Y0`, rate `Y1`) and blocking work `b`, is a rate-latency
service with rate `Ω - Y1` and latency `(Ω T + b + Y0) / (Ω - Y1)`. -/
theorem residual_rate_latency (Ω T b Y0 Y1 x : ℝ) (h : Ω - Y1 ≠ 0) :
    Ω * (x - T) - b - (Y0 + Y1 * x) = (Ω - Y1) * (x - (Ω * T + b + Y0) / (Ω - Y1)) := by
  rw [mul_sub (Ω - Y1), mul_div_cancel₀ _ h]
  ring

/-- Through a rate-latency service `R (x - T')`, affine arrivals `Y0 + Y1 x` with `Y1 ≤ R` wait at most
`T' + Y0 / R`. -/
theorem wait_rate_latency (R T' Y0 Y1 : ℝ) (hR : 0 < R) (hY1 : 0 ≤ Y1) (hY1R : Y1 ≤ R) :
    ∀ x ≥ (0 : ℝ), ∀ w ≥ T' + Y0 / R, Y0 + Y1 * x ≤ R * (x + w - T') := by
  clear hY1
  intro x hx w hw
  have h1 : Y0 / R ≤ w - T' := by linarith
  rw [div_le_iff₀ hR] at h1
  nlinarith [mul_nonneg (sub_nonneg.mpr hY1R) hx]

/-- Seats of rate `Ωr` that start no review they cannot leave, beside the rest (blocking work `b'`): the first
class waits at most `T + min (Y0 / Ωr) (b' / Ω + Y0 / Ω)`. -/
theorem urgent_wait_mixed (Ω Ωr T b' Y0 Y1 : ℝ) (hΩr : 0 < Ωr) (hΩ : Ωr ≤ Ω) (hY1 : 0 ≤ Y1)
    (hY1r : Y1 ≤ Ωr) :
    ∀ x ≥ (0 : ℝ), ∀ w ≥ T + min (Y0 / Ωr) (b' / Ω + Y0 / Ω),
      Y0 + Y1 * x ≤ max (Ωr * (x + w - T)) (Ω * (x + w - T) - b') := by
  clear hY1
  intro x hx w hw
  have hΩpos : 0 < Ω := lt_of_lt_of_le hΩr hΩ
  rcases min_cases (Y0 / Ωr) (b' / Ω + Y0 / Ω) with ⟨hmin, -⟩ | ⟨hmin, -⟩
  · rw [hmin] at hw
    have h1 : Y0 / Ωr ≤ w - T := by linarith
    rw [div_le_iff₀ hΩr] at h1
    apply le_max_of_le_left
    nlinarith [mul_nonneg (sub_nonneg.mpr hY1r) hx]
  · rw [hmin] at hw
    have h1 : (b' + Y0) / Ω ≤ w - T := by rw [add_div]; linarith
    rw [div_le_iff₀ hΩpos] at h1
    apply le_max_of_le_right
    nlinarith [mul_nonneg (sub_nonneg.mpr (hY1r.trans hΩ)) hx]

/-! ## Proposition 14.4: the exchange rule -/

/-- Saving of an allocation: class `j`, given `k j` reviews, saves its first `k j` steps. -/
def saving {J : ℕ} (δ : Fin J → ℕ → ℝ) (k : Fin J → ℕ) : ℝ :=
  ∑ j, ∑ i ∈ range (k j), δ j i

/-- (helper) One class: if the step at `a` is at most `c` and, when `a > 0`, the step at `a − 1` is at least `c`,
then going from `a` reviews to `b` changes the class's saving by at most `c (b − a)`. -/
theorem class_step {f : ℕ → ℝ} (hf : Antitone f) {a b : ℕ} {c : ℝ} (hup : f a ≤ c)
    (hdown : 0 < a → c ≤ f (a - 1)) :
    ∑ i ∈ Finset.range b, f i - ∑ i ∈ Finset.range a, f i ≤ c * ((b : ℝ) - a) := by
  rcases le_total a b with hab | hba
  · rw [← Finset.sum_range_add_sum_Ico f hab]
    have h := Finset.sum_le_card_nsmul (Finset.Ico a b) f c fun i hi =>
      (hf (Finset.mem_Ico.mp hi).1).trans hup
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab] at h
    linarith
  · rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have hb : b = 0 := by omega
      subst hb
      simp
    · rw [← Finset.sum_range_add_sum_Ico f hba]
      have h := Finset.card_nsmul_le_sum (Finset.Ico b a) f c fun i hi =>
        (hdown ha).trans (hf (by have := (Finset.mem_Ico.mp hi).2; omega))
      rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hba] at h
      linarith

/-- (helper) Summed over the classes: with a threshold `c` at least every step `k` leaves unused and at most every
step it uses, `saving δ k' − saving δ k ≤ c (Σ k' − Σ k)`. -/
theorem saving_diff {J : ℕ} (δ : Fin J → ℕ → ℝ) (hanti : ∀ j, Antitone (δ j)) (k k' : Fin J → ℕ)
    (c : ℝ) (hup : ∀ j, δ j (k j) ≤ c) (hdown : ∀ j, 0 < k j → c ≤ δ j (k j - 1)) :
    saving δ k' - saving δ k ≤ c * (((∑ j, k' j : ℕ) : ℝ) - ((∑ j, k j : ℕ) : ℝ)) := by
  unfold saving
  rw [← Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => class_step (hanti j) (hup j) (hdown j)

/-- (helper) When no move of one review improves `k`, some `c` is at least every step `k` leaves unused and at most
every step it uses (the largest unused step), and `c ≥ 0` when every step is. -/
theorem blind_threshold {J : ℕ} (δ : Fin J → ℕ → ℝ) (k : Fin J → ℕ)
    (hswap : ∀ j j', 0 < k j' → δ j (k j) ≤ δ j' (k j' - 1)) :
    ∃ c : ℝ, (∀ j, δ j (k j) ≤ c) ∧ (∀ j, 0 < k j → c ≤ δ j (k j - 1)) ∧
      ((∀ j i, 0 ≤ δ j i) → 0 ≤ c) := by
  rcases isEmpty_or_nonempty (Fin J) with hJ | hJ
  · exact ⟨0, fun j => isEmptyElim j, fun j => isEmptyElim j, fun _ => le_rfl⟩
  · refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun j => δ j (k j)), ?_, ?_, ?_⟩
    · intro j
      exact Finset.le_sup' (fun j => δ j (k j)) (Finset.mem_univ j)
    · intro j hj
      exact Finset.sup'_le _ _ fun j' _ => hswap j' j hj
    · intro hpos
      obtain ⟨j⟩ := hJ
      exact (hpos j (k j)).trans (Finset.le_sup' (fun j => δ j (k j)) (Finset.mem_univ j))

/-- With steps that never rise, an allocation of `K` reviews that no move of one review improves saves at least as
much as every allocation of at most `K`. -/
theorem exchange_optimal {J : ℕ} (δ : Fin J → ℕ → ℝ) (hanti : ∀ j, Antitone (δ j))
    (hpos : ∀ j i, 0 ≤ δ j i) (k : Fin J → ℕ) (K : ℕ) (hk : ∑ j, k j = K)
    (hswap : ∀ j j', 0 < k j' → δ j (k j) ≤ δ j' (k j' - 1)) :
    ∀ k' : Fin J → ℕ, ∑ j, k' j ≤ K → saving δ k' ≤ saving δ k := by
  intro k' hk'
  obtain ⟨c, hup, hdown, hc0⟩ := blind_threshold δ k hswap
  have hd := saving_diff δ hanti k k' c hup hdown
  have hc := hc0 hpos
  have hK : ((∑ j, k' j : ℕ) : ℝ) ≤ ((∑ j, k j : ℕ) : ℝ) := by
    rw [hk]
    exact_mod_cast hk'
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hK)]

/-- Diminishing returns: `E[θ^k] - E[θ^(k+1)] = E[θ^k (1 - θ)]` never rises with `k`, for every finite law of
`θ ∈ [0, 1]`. -/
theorem moment_steps_antitone {ι : Type*} (s : Finset ι) (w θ : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hθ : ∀ i ∈ s, 0 ≤ θ i ∧ θ i ≤ 1) (k : ℕ) :
    ∑ i ∈ s, w i * (θ i ^ (k + 1) - θ i ^ (k + 2)) ≤ ∑ i ∈ s, w i * (θ i ^ k - θ i ^ (k + 1)) := by
  have hθ0 : ∀ i ∈ s, 0 ≤ θ i := fun i hi => (hθ i hi).1
  clear hθ
  apply Finset.sum_le_sum
  intro i hi
  refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
  have hk : 0 ≤ θ i ^ k * (1 - θ i) ^ 2 := mul_nonneg (pow_nonneg (hθ0 i hi) k) (sq_nonneg _)
  have e : θ i ^ k - θ i ^ (k + 1) - (θ i ^ (k + 1) - θ i ^ (k + 2)) = θ i ^ k * (1 - θ i) ^ 2 := by ring
  linarith

/-- When the two savings depend on separate inputs of a box, the move lowers the hazard at every point of the box
exactly when the least saving after the move exceeds the largest saving where the review is. -/
theorem box_dominance_iff {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A → ℝ) (g : B → ℝ) :
    (∀ a b, g b < f a) ↔
      (Finset.univ.sup' Finset.univ_nonempty g < Finset.univ.inf' Finset.univ_nonempty f) := by
  constructor
  · intro h
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    rw [hb, ha]
    exact h a b
  · intro h a b
    exact lt_of_le_of_lt (Finset.le_sup' g (Finset.mem_univ b))
      (lt_of_lt_of_le h (Finset.inf'_le f (Finset.mem_univ a)))

end Veil.Spillover

end

/-! ## Proposition 14.2: what an added review must beat, with each delayed unit charged from its own bound -/

section

open scoped BigOperators

namespace Veil.Spillover

/-- **The adversarial vector, class by class** (Proposition 10.7 with one escape bound per class). Party `p` holds
the exposure `e i p` in class `i`, checked at the escape bound `io i`; `r p` is its refused demand (`D p` less its
exposure), which runs elsewhere with chance `lam`; `g` is the potency. -/
def advVec {ι C : Type} [Fintype C] (g : ℝ) (io : C → ℝ) (lam : ℝ) (e : C → ι → ℝ) (r : ι → ℝ) : ι → ℝ :=
  fun p => g * (∑ i, io i * e i p + lam * r p)

/-- **The escape bounds after the review.** Class `j` is checked at `ij'`; every other class `i` at `i2 i`. -/
def newBound {C : Type} [DecidableEq C] (j : C) (ij' : ℝ) (i2 : C → ℝ) : C → ℝ :=
  fun i => if i = j then ij' else i2 i

/-- **The change `Δ` of Proposition 14.2.** The work of class `j` that still runs, `e j p − z j p`, gains
`io j − ij'`; the work of every other class that still runs loses `i2 i − io i` to the load; the delayed work
`z i p` of every class moves from its old bound `io i` to the outside's `lam`. -/
def reviewDelta {ι C : Type} [Fintype C] [DecidableEq C] (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ)
    (lam : ℝ) (e z : C → ι → ℝ) : ι → ℝ :=
  fun p => g * (-(io j - ij') * (e j p - z j p)
    + ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * (e i p - z i p)
    + ∑ i, (lam - io i) * z i p)

/-- **Part (b), the first bound, as a number.** `Top_m(v) − G`, with the gain `G` on the work of class `j` that
still runs, plus the delay at the price `(lam − iz)^+` per unit counted by `Top_m`, plus the load on the whole
exposure of the other classes. -/
noncomputable def retainedBound {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] (m : ℕ)
    (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam iz : ℝ) (e z : C → ι → ℝ) (r : ι → ℝ) : ℝ :=
  Veil.topSum m (fun p => advVec g io lam e r p - g * (io j - ij') * (e j p - z j p))
    + g * max (lam - iz) 0 * Veil.topSum m (fun p => ∑ i, z i p)
    + g * Veil.topSum m (fun p => ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p)

/-- **Part (c), the bound with the gain on the whole class, as a number.** As `retainedBound`, with the gain
counted on all of `e j p`. Whether it bounds the hazard depends on the price `iz` of the delay. -/
noncomputable def wholeClassBound {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] (m : ℕ)
    (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam iz : ℝ) (e z : C → ι → ℝ) (r : ι → ℝ) : ℝ :=
  Veil.topSum m (fun p => advVec g io lam e r p - g * (io j - ij') * e j p)
    + g * max (lam - iz) 0 * Veil.topSum m (fun p => ∑ i, z i p)
    + g * Veil.topSum m (fun p => ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p)

/-! ## The change, cell by cell -/

/-- **Proposition 14.2, one cell.** Of the exposure `e` of one party in the reviewed class, `e − z` still runs, at
the new bound `inew`, and `z` is delayed and counts at the outside's `lam`. The cell's hazard changes by the gain on
the work that still runs plus the move of the delayed work from its OLD bound to the outside's. -/
theorem retained_cell_eq (g io inew lam e z : ℝ) :
    g * (inew * (e - z) + lam * z) - g * (io * e) = g * (-(io - inew) * (e - z) + (lam - io) * z) := by
  ring

/-- **Proposition 14.2, the identity for `Δ`.** The adversarial vector of the plan with the review (work that still
runs checked at the new bounds, delayed work added to the refused) is the vector of the plan without it plus `Δ`,
party by party. -/
theorem retained_delta_eq {ι C : Type} [Fintype C] [DecidableEq C] (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ)
    (i2 : C → ℝ) (lam : ℝ) (e z : C → ι → ℝ) (r : ι → ℝ) (p : ι) :
    advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q) p
      = advVec g io lam e r p + reviewDelta g io j ij' i2 lam e z p := by
  have hnb : ∀ i, newBound j ij' i2 i * (e i p - z i p)
      = i2 i * (e i p - z i p) + (if i = j then (ij' - i2 j) * (e j p - z j p) else 0) := by
    intro i
    unfold newBound
    by_cases h : i = j
    · subst h
      simp only [ite_true]
      ring
    · simp only [h, ite_false, add_zero]
  simp only [advVec, reviewDelta]
  rw [Finset.sum_congr rfl (fun i _ => hnb i), Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ j), Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-! ## Part (b): two sufficient bounds -/

/-- (helper) The delay, cell by cell: where the price floor `iz` is at most the bound `b` of every cell with delayed
work, `(lam − b)·z ≤ (lam − iz)^+·z` for `z ≥ 0`. -/
theorem delay_price (lam iz b z : ℝ) (hz : 0 ≤ z) (hb : 0 < z → iz ≤ b) :
    (lam - b) * z ≤ max (lam - iz) 0 * z := by
  rcases hz.lt_or_eq with hpos | h0
  · exact mul_le_mul_of_nonneg_right ((by linarith [hb hpos] : lam - b ≤ lam - iz).trans (le_max_left _ _)) hz
  · rw [← h0]
    simp

/-- (helper) The load, cell by cell: `(i2 − io)·(e − z) ≤ (i2 − io)·e` when `io ≤ i2` and `z ≥ 0`. -/
theorem load_cell (i2 io e z : ℝ) (hz : 0 ≤ z) (h : io ≤ i2) : (i2 - io) * (e - z) ≤ (i2 - io) * e := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) hz]

/-- **Proposition 14.2(b), the first bound.** With potency `g ≥ 0`, delayed work never negative, the load never
lowering another class's bound, and `iz` at most the old bound of every class with delayed work, the adversarial
term of the plan with the review is at most `Top_m(v) − G + γ(λ̄_A − ῑ_z)^+ Top_m(z) + γ Top_m(load)`, with the gain
`G` on the work of class `j` that still runs. -/
theorem retained_review_le {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] (m : ℕ) (g : ℝ)
    (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam iz : ℝ) (e z : C → ι → ℝ) (r : ι → ℝ)
    (hg : 0 ≤ g) (hz : ∀ i p, 0 ≤ z i p) (hload : ∀ i, i ≠ j → io i ≤ i2 i)
    (hiz : ∀ i p, 0 < z i p → iz ≤ io i) :
    Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
      ≤ retainedBound m g io j ij' i2 lam iz e z r := by
  have hpt : ∀ p, advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q) p
      ≤ (advVec g io lam e r p - g * (io j - ij') * (e j p - z j p))
        + g * max (lam - iz) 0 * ∑ i, z i p
        + g * ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p := by
    intro p
    rw [retained_delta_eq g io j ij' i2 lam e z r p]
    simp only [reviewDelta]
    have h1 : ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * (e i p - z i p)
        ≤ ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p :=
      Finset.sum_le_sum fun i hi => load_cell _ _ _ _ (hz i p) (hload i (Finset.ne_of_mem_erase hi))
    have h2 : ∑ i, (lam - io i) * z i p ≤ max (lam - iz) 0 * ∑ i, z i p := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => delay_price lam iz (io i) (z i p) (hz i p) (hiz i p)
    linarith [mul_le_mul_of_nonneg_left h1 hg, mul_le_mul_of_nonneg_left h2 hg]
  have hA := Veil.topSum_mono m _ _ hpt
  have hB := Veil.topSum_add_le m
    (fun p => (advVec g io lam e r p - g * (io j - ij') * (e j p - z j p)) + g * max (lam - iz) 0 * ∑ i, z i p)
    (fun p => g * ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p)
  have hC := Veil.topSum_add_le m (fun p => advVec g io lam e r p - g * (io j - ij') * (e j p - z j p))
    (fun p => g * max (lam - iz) 0 * ∑ i, z i p)
  have e1 := Veil.topSum_smul m (fun p => ∑ i, z i p) (g * max (lam - iz) 0) (mul_nonneg hg (le_max_right _ _))
  have e2 := Veil.topSum_smul m (fun p => ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p) g hg
  unfold retainedBound
  linarith

/-- **Proposition 14.2(b), the second bound.** The adversarial term changes by at most `Top_m(Δ)`: the largest
change over one set of `m` parties counted before and after. -/
theorem retained_delta_le {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] (m : ℕ) (g : ℝ)
    (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam : ℝ) (e z : C → ι → ℝ) (r : ι → ℝ) :
    Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
      - Veil.topSum m (advVec g io lam e r) ≤ Veil.topSum m (reviewDelta g io j ij' i2 lam e z) := by
  have hf : advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q)
      = fun p => advVec g io lam e r p + reviewDelta g io j ij' i2 lam e z p :=
    funext fun p => retained_delta_eq g io j ij' i2 lam e z r p
  rw [hf]
  have h := Veil.topSum_add_le m (advVec g io lam e r) (reviewDelta g io j ij' i2 lam e z)
  linarith

/-- **Proposition 14.2(a) and `HD`, the own hazard of delayed honest work.** A share `dl p`, between `0` and its
upper end `dlbar p`, of the delayed work `z p ≥ 0` leaves and runs at `uo p` in place of `u p`. The change of the
own hazards, `Σ (uo p − u p)·dl p·z p` (`own_delay_eq`), is at most `Σ (uo p − u p)^+·dlbar p·z p`. -/
theorem own_delay_le {ι : Type} [Fintype ι] (u uo dl dlbar z : ι → ℝ) (hz : ∀ p, 0 ≤ z p)
    (hdl0 : ∀ p, 0 ≤ dl p) (hdl : ∀ p, dl p ≤ dlbar p) :
    ∑ p, (uo p - u p) * dl p * z p ≤ ∑ p, max (uo p - u p) 0 * dlbar p * z p := by
  apply Finset.sum_le_sum
  intro p _
  have hdz : 0 ≤ dl p * z p := mul_nonneg (hdl0 p) (hz p)
  have hgap : 0 ≤ (dlbar p - dl p) * z p := mul_nonneg (sub_nonneg.2 (hdl p)) (hz p)
  have hm : 0 ≤ max (uo p - u p) 0 := le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left (uo p - u p) 0) hdz, mul_nonneg hm hgap]

/-! ## Part (c): the gain on the whole class -/

/-- **Proposition 14.2(c), the sound form.** The gain may be counted on the whole class if the price of the delay
counts class `j` at its NEW bound: `iz ≤ ij'` wherever work of class `j` is delayed, and `iz` at most the old bound
of every other class with delayed work. -/
theorem whole_class_review_le {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] (m : ℕ)
    (g : ℝ) (io : C → ℝ) (j : C) (ij' : ℝ) (i2 : C → ℝ) (lam iz : ℝ) (e z : C → ι → ℝ) (r : ι → ℝ)
    (hg : 0 ≤ g) (hz : ∀ i p, 0 ≤ z i p) (hload : ∀ i, i ≠ j → io i ≤ i2 i)
    (hizj : ∀ p, 0 < z j p → iz ≤ ij') (hiz : ∀ i p, i ≠ j → 0 < z i p → iz ≤ io i) :
    Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
      ≤ wholeClassBound m g io j ij' i2 lam iz e z r := by
  have hpt : ∀ p, advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q) p
      ≤ (advVec g io lam e r p - g * (io j - ij') * e j p)
        + g * max (lam - iz) 0 * ∑ i, z i p
        + g * ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p := by
    intro p
    rw [retained_delta_eq g io j ij' i2 lam e z r p]
    simp only [reviewDelta]
    have h1 : ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * (e i p - z i p)
        ≤ ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p :=
      Finset.sum_le_sum fun i hi => load_cell _ _ _ _ (hz i p) (hload i (Finset.ne_of_mem_erase hi))
    have h2 : ∑ i ∈ Finset.univ.erase j, (lam - io i) * z i p
        ≤ max (lam - iz) 0 * ∑ i ∈ Finset.univ.erase j, z i p := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi =>
        delay_price lam iz (io i) (z i p) (hz i p) (hiz i p (Finset.ne_of_mem_erase hi))
    have h3 : (lam - ij') * z j p ≤ max (lam - iz) 0 * z j p := delay_price lam iz ij' (z j p) (hz j p) (hizj p)
    have s1 := Finset.add_sum_erase Finset.univ (fun i => (lam - io i) * z i p) (Finset.mem_univ j)
    have s2 := Finset.add_sum_erase Finset.univ (fun i => z i p) (Finset.mem_univ j)
    rw [← s1, ← s2]
    linarith [mul_le_mul_of_nonneg_left h1 hg, mul_le_mul_of_nonneg_left h2 hg, mul_le_mul_of_nonneg_left h3 hg]
  have hA := Veil.topSum_mono m _ _ hpt
  have hB := Veil.topSum_add_le m
    (fun p => (advVec g io lam e r p - g * (io j - ij') * e j p) + g * max (lam - iz) 0 * ∑ i, z i p)
    (fun p => g * ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p)
  have hC := Veil.topSum_add_le m (fun p => advVec g io lam e r p - g * (io j - ij') * e j p)
    (fun p => g * max (lam - iz) 0 * ∑ i, z i p)
  have e1 := Veil.topSum_smul m (fun p => ∑ i, z i p) (g * max (lam - iz) 0) (mul_nonneg hg (le_max_right _ _))
  have e2 := Veil.topSum_smul m (fun p => ∑ i ∈ Finset.univ.erase j, (i2 i - io i) * e i p) g hg
  unfold wholeClassBound
  linarith

/-! ## Controls -/

/-- (helper) `Top_1` on one party is that party's entry. -/
theorem topSum_one_fin_one (f : Fin 1 → ℝ) : Veil.topSum 1 f = f 0 := by
  apply le_antisymm
  · have h := Veil.topSum_le_of_cap 1 f (f 0) (by simp) (fun p => by fin_cases p; exact le_refl _)
    simpa using h
  · have h := Veil.le_topSum 1 f {0} (by simp)
    simpa using h

/-- (helper) `Top_1` on two parties is the larger entry. -/
theorem topSum_one_fin_two (f : Fin 2 → ℝ) : Veil.topSum 1 f = max (f 0) (f 1) := by
  apply le_antisymm
  · have h := Veil.topSum_le_of_cap 1 f (max (f 0) (f 1)) (by simp)
      (fun p => by fin_cases p; exacts [le_max_left _ _, le_max_right _ _])
    simpa using h
  · have h0 := Veil.le_topSum 1 f {0} (by simp)
    have h1 := Veil.le_topSum 1 f {1} (by simp)
    simp only [Finset.sum_singleton] at h0 h1
    exact max_le h0 h1

/-- **Control for part (c): the gain on the whole class with the delay charged from the OLD bound is not a bound.**
The least case: one party, one class, two units served, one of them delayed by the review; potency `1/10`, bound
`1/2` before and `1/10` after, outside `19/20`. The certified hazard goes from `1/10` to `21/200`, and the claimed
bound is `13/200`. -/
theorem whole_class_old_charge_false :
    ¬ ∀ (m : ℕ) (g : ℝ) (io : Fin 1 → ℝ) (j : Fin 1) (ij' : ℝ) (i2 : Fin 1 → ℝ) (lam iz : ℝ)
        (e z : Fin 1 → Fin 1 → ℝ) (r : Fin 1 → ℝ),
        0 ≤ g → (∀ i p, 0 ≤ z i p) → (∀ i p, z i p ≤ e i p) → ij' ≤ io j → (∀ i, i ≠ j → io i ≤ i2 i) →
        (∀ i p, 0 < z i p → iz ≤ io i) →
        Veil.topSum m (advVec g (newBound j ij' i2) lam (fun i q => e i q - z i q) (fun q => r q + ∑ i, z i q))
          ≤ wholeClassBound m g io j ij' i2 lam iz e z r := by
  intro h
  have := h 1 (1 / 10) (fun _ => 1 / 2) 0 (1 / 10) (fun _ => 1 / 2) (19 / 20) (1 / 2) (fun _ _ => 2) (fun _ _ => 1)
    (fun _ => 0) (by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num) (by norm_num)
    (fun i hi => absurd (Subsingleton.elim i 0) hi) (fun _ _ _ => le_refl _)
  simp only [wholeClassBound, advVec, newBound, topSum_one_fin_one, Fin.sum_univ_one,
    Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 1)), ite_true] at this
  norm_num at this

/-- **Control for part (b): the first bound can be strictly below the second.** Two parties, `m = 1`, one class,
nothing delayed: the review lowers the larger party's entry, the gain `G` counts it, and `Top_m(Δ)` does not. -/
theorem retained_lt_coalition_exists :
    ∃ (g : ℝ) (io : Fin 1 → ℝ) (ij' lam iz : ℝ) (e z : Fin 1 → Fin 2 → ℝ) (r : Fin 2 → ℝ),
      0 ≤ g ∧ (∀ i p, 0 ≤ z i p) ∧ (∀ i p, z i p ≤ e i p) ∧ ij' ≤ io 0 ∧ (∀ i p, 0 < z i p → iz ≤ io i) ∧
      retainedBound 1 g io 0 ij' io lam iz e z r
        < Veil.topSum 1 (advVec g io lam e r) + Veil.topSum 1 (reviewDelta g io 0 ij' io lam e z) := by
  refine ⟨1, fun _ => 1 / 2, 1 / 4, 1, 1 / 2, fun _ p => if p = 0 then 4 else 0, fun _ _ => 0, fun _ => 0,
    by norm_num, fun _ _ => le_refl _, fun _ p => by dsimp only; split_ifs <;> norm_num, by norm_num,
    fun _ _ h => absurd h (lt_irrefl _), ?_⟩
  simp only [retainedBound, reviewDelta, advVec, topSum_one_fin_two, Fin.sum_univ_one,
    Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 1))]
  norm_num

/-- **Control for part (b): the second bound can be strictly below the first.** One party, one class, one of two
units delayed, and the outside's chance below the old bound: `Top_m(Δ)` counts the fall of the delayed unit, and
the first bound charges it nothing and credits it nothing. -/
theorem coalition_lt_retained_exists :
    ∃ (g : ℝ) (io : Fin 1 → ℝ) (ij' lam iz : ℝ) (e z : Fin 1 → Fin 1 → ℝ) (r : Fin 1 → ℝ),
      0 ≤ g ∧ (∀ i p, 0 ≤ z i p) ∧ (∀ i p, z i p ≤ e i p) ∧ ij' ≤ io 0 ∧ (∀ i p, 0 < z i p → iz ≤ io i) ∧
      Veil.topSum 1 (advVec g io lam e r) + Veil.topSum 1 (reviewDelta g io 0 ij' io lam e z)
        < retainedBound 1 g io 0 ij' io lam iz e z r := by
  refine ⟨1, fun _ => 1 / 2, 1 / 4, 0, 1 / 2, fun _ _ => 2, fun _ _ => 1, fun _ => 0,
    by norm_num, fun _ _ => by norm_num, fun _ _ => by norm_num, by norm_num, fun _ _ _ => le_refl _, ?_⟩
  simp only [retainedBound, reviewDelta, advVec, topSum_one_fin_one, Fin.sum_univ_one,
    Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 1))]
  norm_num

/-- **Control for `own_delay_le`: without the positive part the upper end of the leave chance can understate.**
Where the work's own hazard outside is below its hazard inside, the change is largest at the lower end. -/
theorem own_delay_upper_end_false :
    ∃ (u uo dl dlbar z : Fin 1 → ℝ), (∀ p, 0 ≤ z p) ∧ (∀ p, 0 ≤ dl p) ∧ (∀ p, dl p ≤ dlbar p) ∧
      ∑ p, (uo p - u p) * dlbar p * z p < ∑ p, (uo p - u p) * dl p * z p := by
  refine ⟨fun _ => 3 / 100, fun _ => 1 / 100, fun _ => 0, fun _ => 1 / 10, fun _ => 5,
    fun _ => by norm_num, fun _ => le_refl _, fun _ => by norm_num, ?_⟩
  simp only [Fin.sum_univ_one]
  norm_num

end Veil.Spillover

end

/-! ## Proposition 14.3: order of service with reviews that cannot be left, at the queue -/

section

open scoped BigOperators

namespace Veil.Spillover

/-- (helper) The backlog moves by what is admitted less what is completed: `Q t − Q s = Σ_{s ≤ j < t} (a j − c j)`. -/
theorem backlog_eq (a c Q : ℕ → ℝ) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (s t : ℕ) (hst : s ≤ t) :
    Q t - Q s = ∑ j ∈ Finset.Ico s t, (a j - c j) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ n hsn ih =>
    rw [Finset.sum_Ico_succ_top hsn, ← ih, hQ n]
    ring

/-- (helper) The wait bound for one group of work. `E s` says the stretch may start at `s` (it holds at `0`, and
the group's backlog is empty wherever it holds). If, over every stretch `s, …, t − 1` that starts where `E` holds and
throughout whose later rounds `E` fails, the group's completions are at least `Rt·((t − s) − L)`, with `Rt > 0`,
arrivals at most `Y0 + Y1·(t − s)` and `Y1 ≤ Rt`, then by every round `t ≥ u + 1 + L + Y0/Rt` the group has completed
at least what it admitted in rounds `0, …, u`. -/
theorem wait_core (a c Q : ℕ → ℝ) (E : ℕ → Prop) (Y0 Y1 L Rt : ℝ)
    (hE0 : E 0) (hEQ : ∀ s, E s → Q s = 0) (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j)
    (ha : ∀ j, 0 ≤ a j) (hc : ∀ j, 0 ≤ c j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → E s → (∀ j, s < j → j ≤ t → ¬ E j) →
      Rt * (((t : ℝ) - s) - L) ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hRt : 0 < Rt) (hY1 : Y1 ≤ Rt) :
    ∀ u t : ℕ, (u : ℝ) + 1 + L + Y0 / Rt ≤ t →
      ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  classical
  intro u t ht
  have hst : Nat.findGreatest E t ≤ t := Nat.findGreatest_le t
  have hEs : E (Nat.findGreatest E t) := Nat.findGreatest_spec (Nat.zero_le t) hE0
  have hbusy : ∀ j, Nat.findGreatest E t < j → j ≤ t → ¬ E j :=
    fun j hj hjt => Nat.findGreatest_is_greatest hj hjt
  generalize Nat.findGreatest E t = s at hst hEs hbusy
  have hQs : Q s = 0 := hEQ s hEs
  have hback := backlog_eq a c Q hQ 0 s (Nat.zero_le s)
  rw [hQ0, hQs, Finset.sum_sub_distrib, ← Finset.range_eq_Ico] at hback
  rw [← Finset.sum_range_add_sum_Ico c hst]
  rcases le_or_gt (u + 1) s with hus | hsu
  · have h1 : ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range s, a j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hus) (fun j _ _ => ha j)
    have h2 : 0 ≤ ∑ j ∈ Finset.Ico s t, c j := Finset.sum_nonneg fun j _ => hc j
    linarith
  · rw [← Finset.sum_range_add_sum_Ico a hsu.le]
    have hsv := hserv s t hst hEs hbusy
    have harr' := harr s (u + 1) hsu.le
    have hsu' : (s : ℝ) < (u : ℝ) + 1 := by exact_mod_cast hsu
    have e1 : Rt * (Y0 / Rt) = Y0 := mul_div_cancel₀ _ hRt.ne'
    have hmul := mul_le_mul_of_nonneg_left ht hRt.le
    have hY := mul_le_mul_of_nonneg_right hY1 (le_of_lt (sub_pos.2 hsu'))
    push_cast at harr'
    linarith

/-- **Proposition 14.3, part 1, at the queue.** `H` is the classes served before class `c`, `M` class `c`, `L` the
classes after it. Over every stretch of rounds `s, …, t − 1` that starts with no work of `H` or `M` waiting and
throughout which such work waits, review completes at least `Ω·max(0, t − s − T)` in all (`hserv`), and at most `b`
of it is work of `L` (`hblock`: the reviews in progress that cannot be left). Work of `H` admitted over any rounds
`s, …, t − 1` is at most `Y0H + Y1H·(t − s)`, work of `M` at most `Y0 + Y1·(t − s)`, and `Y1 ≤ R = Ω − Y1H`, `R > 0`.
Then by every round `t ≥ u + 1 + T_c + Y0/R`, with `T_c = (Ω·T + b + Y0H)/R`, review has completed at least all
the work of class `c` admitted in rounds `0, …, u`. Taken first in, first out within the class, the work of class
`c` admitted in round `u` is then done. -/
theorem class_wait_le (aH aM cH cM cL QH QM : ℕ → ℝ) (Y0H Y1H Y0 Y1 Ω T b : ℝ)
    (hQH0 : QH 0 = 0) (hQM0 : QM 0 = 0)
    (hQH : ∀ j, QH (j + 1) = QH j + aH j - cH j) (hQM : ∀ j, QM (j + 1) = QM j + aM j - cM j)
    (hQHnn : ∀ j, 0 ≤ QH j) (hQMnn : ∀ j, 0 ≤ QM j)
    (haM : ∀ j, 0 ≤ aM j) (hcM : ∀ j, 0 ≤ cM j)
    (harrH : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aH j ≤ Y0H + Y1H * ((t : ℝ) - s))
    (harrM : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, aM j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (cH j + cM j + cL j))
    (hblock : ∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
      ∑ j ∈ Finset.Ico s t, cL j ≤ b)
    (hΩ0 : 0 < Ω) (hR : 0 < Ω - Y1H) (hY1 : Y1 ≤ Ω - Y1H) :
    ∀ u t : ℕ, (u : ℝ) + 1 + (Ω * T + b + Y0H) / (Ω - Y1H) + Y0 / (Ω - Y1H) ≤ t →
      ∑ j ∈ Finset.range (u + 1), aM j ≤ ∑ j ∈ Finset.range t, cM j := by
  intro u t ht
  refine wait_core aM cM QM (fun s => QH s + QM s = 0) Y0 Y1 ((Ω * T + b + Y0H) / (Ω - Y1H)) (Ω - Y1H)
    (by simp [hQH0, hQM0]) (fun s h => by linarith [hQHnn s, hQMnn s, (h : QH s + QM s = 0)]) hQM0 hQM haM hcM harrM ?_
    hR hY1 u t ht
  intro s t hst hs hbusy
  have hs' : QH s + QM s = 0 := hs
  have hpos : ∀ j, s < j → j ≤ t → 0 < QH j + QM j := fun j h1 h2 =>
    lt_of_le_of_ne (add_nonneg (hQHnn j) (hQMnn j)) (Ne.symm (hbusy j h1 h2))
  have h1 := hserv s t hst hs' hpos
  have h2 := hblock s t hst hs' hpos
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
  have hQHs : QH s = 0 := by linarith [hQHnn s, hQMnn s]
  have hH := backlog_eq aH cH QH hQH s t hst
  rw [hQHs, Finset.sum_sub_distrib] at hH
  have hA := harrH s t hst
  have h3 : Ω * (((t : ℝ) - s) - T) ≤ Ω * max 0 (((t : ℝ) - s) - T) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hΩ0.le
  have e : (Ω - Y1H) * ((Ω * T + b + Y0H) / (Ω - Y1H)) = Ω * T + b + Y0H := mul_div_cancel₀ _ hR.ne'
  linarith [hQHnn t]

/-- **Proposition 14.3, part 1, the first class.** With no class before it: over every stretch that starts with no
first-class work waiting and throughout which first-class work waits, review completes at least `Ω·max(0, t − s − T)`
in all, of which at most `b` is later work. Then by every round `t ≥ u + 1 + T + (b + Y0)/Ω` review has completed at
least all the first-class work admitted in rounds `0, …, u`. -/
theorem first_class_wait_le (a c cL Q : ℕ → ℝ) (Y0 Y1 Ω T b : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j)
    (ha : ∀ j, 0 ≤ a j) (hc : ∀ j, 0 ≤ c j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (c j + cL j))
    (hblock : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      ∑ j ∈ Finset.Ico s t, cL j ≤ b)
    (hΩ0 : 0 < Ω) (hY1 : Y1 ≤ Ω) :
    ∀ u t : ℕ, (u : ℝ) + 1 + T + (b + Y0) / Ω ≤ t →
      ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro u t ht
  refine wait_core a c Q (fun s => Q s = 0) Y0 Y1 (T + b / Ω) Ω hQ0 (fun s h => h) hQ0 hQ ha hc harr ?_
    hΩ0 hY1 u t (by rw [add_div] at ht; linarith)
  intro s t hst hs hbusy
  have hpos : ∀ j, s < j → j ≤ t → 0 < Q j := fun j h1 h2 => lt_of_le_of_ne (hQnn j) (Ne.symm (hbusy j h1 h2))
  have h1 := hserv s t hst hs hpos
  have h2 := hblock s t hst hs hpos
  rw [Finset.sum_add_distrib] at h1
  have h3 : Ω * (((t : ℝ) - s) - T) ≤ Ω * max 0 (((t : ℝ) - s) - T) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hΩ0.le
  have e : Ω * (b / Ω) = b := mul_div_cancel₀ _ hΩ0.ne'
  linarith

/-- **A strict service guarantee gives the premise of part 1 for every class.** If review completes at least
`Ω·max(0, t − s − T)` over every stretch throughout which any work waits, wherever in a busy period the stretch
begins, then it does so over every stretch throughout which work of `H` or `M` waits. -/
theorem strict_gives_class_service (cH cM cL QH QM QL : ℕ → ℝ) (Ω T : ℝ) (hQL : ∀ j, 0 ≤ QL j)
    (hstrict : ∀ s t, s ≤ t → (∀ j, s < j → j ≤ t → 0 < QH j + QM j + QL j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (cH j + cM j + cL j)) :
    ∀ s t, s ≤ t → QH s + QM s = 0 → (∀ j, s < j → j ≤ t → 0 < QH j + QM j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (cH j + cM j + cL j) := by
  intro s t hst _ hpos
  exact hstrict s t hst fun j h1 h2 => by linarith [hpos j h1 h2, hQL j]

/-- **Proposition 14.3, part 2, at the queue.** Over every stretch that starts with no first-class work waiting and
throughout which it waits, the first class is completed at least `Ωr·max(0, t − s − T)` by the seats that start
nothing they cannot leave, and at least `Ω·max(0, t − s − T) − b'` by all seats. With `0 < Ωr ≤ Ω` and `Y1 ≤ Ωr`, by
every round `t ≥ u + 1 + T + min(Y0/Ωr, (b' + Y0)/Ω)` review has completed at least all the first-class work
admitted in rounds `0, …, u`. -/
theorem urgent_wait_two_le (a c Q : ℕ → ℝ) (Y0 Y1 Ω Ωr T b' : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j)
    (ha : ∀ j, 0 ≤ a j) (hc : ∀ j, 0 ≤ c j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      max (Ωr * max 0 (((t : ℝ) - s) - T)) (Ω * max 0 (((t : ℝ) - s) - T) - b')
        ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hΩr : 0 < Ωr) (hΩ : Ωr ≤ Ω) (hY1 : Y1 ≤ Ωr) :
    ∀ u t : ℕ, (u : ℝ) + 1 + T + min (Y0 / Ωr) ((b' + Y0) / Ω) ≤ t →
      ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro u t ht
  rcases min_choice (Y0 / Ωr) ((b' + Y0) / Ω) with hm | hm
  · rw [hm] at ht
    refine wait_core a c Q (fun s => Q s = 0) Y0 Y1 T Ωr hQ0 (fun s h => h) hQ0 hQ ha hc harr ?_ hΩr hY1 u t ht
    intro s t hst hs hbusy
    have hpos : ∀ j, s < j → j ≤ t → 0 < Q j := fun j h1 h2 => lt_of_le_of_ne (hQnn j) (Ne.symm (hbusy j h1 h2))
    have h1 := hserv s t hst hs hpos
    have h3 : Ωr * (((t : ℝ) - s) - T) ≤ Ωr * max 0 (((t : ℝ) - s) - T) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hΩr.le
    linarith [le_max_left (Ωr * max 0 (((t : ℝ) - s) - T)) (Ω * max 0 (((t : ℝ) - s) - T) - b')]
  · rw [hm] at ht
    have hΩ0 : 0 < Ω := lt_of_lt_of_le hΩr hΩ
    refine wait_core a c Q (fun s => Q s = 0) Y0 Y1 (T + b' / Ω) Ω hQ0 (fun s h => h) hQ0 hQ ha hc harr ?_
      hΩ0 (hY1.trans hΩ) u t (by rw [add_div] at ht; linarith)
    intro s t hst hs hbusy
    have hpos : ∀ j, s < j → j ≤ t → 0 < Q j := fun j h1 h2 => lt_of_le_of_ne (hQnn j) (Ne.symm (hbusy j h1 h2))
    have h1 := hserv s t hst hs hpos
    have h3 : Ω * (((t : ℝ) - s) - T) ≤ Ω * max 0 (((t : ℝ) - s) - T) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hΩ0.le
    have e : Ω * (b' / Ω) = b' := mul_div_cancel₀ _ hΩ0.ne'
    linarith [le_max_right (Ωr * max 0 (((t : ℝ) - s) - T)) (Ω * max 0 (((t : ℝ) - s) - T) - b')]

/-- **Control: service over stretches that start with nothing waiting does not give part 1.** The premise of
Proposition 14.1 on the whole queue (`Q + QL` empty at the start of the stretch) in place of `hserv`. Twelve
ordinary units are admitted in round `0`; review completes two a round in rounds `0–3`, nothing in rounds `4–7`, and
one a round after; an urgent unit admitted in round `4` is completed in round `8`. With `Ω = 1`, `T = 0`, `b = 1`,
`Y0 = 1`, `Y1 = 0` every premise holds, the bound is `2` rounds, and at `u = 4`, `t = 7` the conclusion fails. -/
theorem first_class_wait_from_empty_false :
    ¬ ∀ (a c aL cL Q QL : ℕ → ℝ) (Y0 Y1 Ω T b : ℝ),
        Q 0 = 0 → QL 0 = 0 →
        (∀ j, Q (j + 1) = Q j + a j - c j) → (∀ j, QL (j + 1) = QL j + aL j - cL j) →
        (∀ j, 0 ≤ Q j) → (∀ j, 0 ≤ QL j) →
        (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ c j) → (∀ j, 0 ≤ aL j) → (∀ j, 0 ≤ cL j) →
        (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
        (∀ s t, s ≤ t → Q s + QL s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j + QL j) →
          Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, (c j + cL j)) →
        (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) → ∑ j ∈ Finset.Ico s t, cL j ≤ b) →
        0 < Ω → 0 ≤ Y1 → Y1 ≤ Ω → 0 ≤ T → 0 ≤ b →
        ∀ u t : ℕ, (u : ℝ) + 1 + T + (b + Y0) / Ω ≤ t →
          ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  intro h
  have key := h (fun j => if j = 4 then 1 else 0) (fun j => if j = 8 then 1 else 0)
    (fun j => if j = 0 then 12 else 0)
    (fun j => if j < 4 then 2 else if j < 9 then 0 else if j < 13 then 1 else 0)
    (fun j => if 5 ≤ j ∧ j ≤ 8 then 1 else 0)
    (fun j => ((if j = 0 then 0 else if j ≤ 4 then 12 - 2 * j else if j ≤ 9 then 4 else if j ≤ 13 then 13 - j
      else 0 : ℕ) : ℝ))
    1 0 1 0 1 (by norm_num) (by norm_num) ?_ ?_ ?_ (fun j => Nat.cast_nonneg _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by norm_num) (le_refl _) (by norm_num) (le_refl _) (by norm_num) 4 7 (by norm_num)
  · norm_num [Finset.sum_range_succ] at key
  · intro j
    rcases Nat.lt_or_ge j 14 with hj | hj
    · interval_cases j <;> norm_num
    · split_ifs <;> first | omega | norm_num
  · intro j
    rcases Nat.lt_or_ge j 14 with hj | hj
    · interval_cases j <;> norm_num
    · split_ifs <;> first | omega | norm_num
  · intro j
    split_ifs <;> norm_num
  · intro j
    split_ifs <;> norm_num
  · intro j
    split_ifs <;> norm_num
  · intro j
    split_ifs <;> norm_num
  · intro j
    split_ifs <;> norm_num
  · intro s t _
    simp only [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  · intro s t hst h0 hpos
    have hs : s = 0 ∨ 13 ≤ s := by
      by_contra hne
      have h1 : 1 ≤ s := by omega
      have h2 : s < 13 := by omega
      interval_cases s <;> norm_num at h0
    rcases hs with rfl | hs
    · have ht : t ≤ 12 := by
        by_contra hne
        have h13 := hpos 13 (by omega) (by omega)
        norm_num at h13
      interval_cases t <;> norm_num [Finset.sum_range_succ, ← Finset.range_eq_Ico]
    · have ht : t = s := by
        by_contra hne
        have h1 := hpos (s + 1) (by omega) (by omega)
        split_ifs at h1 <;> first | omega | norm_num at h1
      subst ht
      simp
  · intro s t hst h0 hpos
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · simp
    · have h1 := hpos (s + 1) (by omega) (by omega)
      have hs4 : s = 4 := by
        split_ifs at h0 h1 <;> first | omega | (norm_num at h0 <;> done) | (norm_num at h1 <;> done)
      subst hs4
      have ht8 : t ≤ 8 := by
        by_contra hne
        have h9 := hpos 9 (by omega) (by omega)
        norm_num at h9
      interval_cases t <;> norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

end Veil.Spillover

end

/-! ## Proposition 14.4: the exchange rule, priced reviews and the box of inputs -/

section

open scoped BigOperators

namespace Veil.Spillover

/-- Saving of an allocation by layers: class `j`, given `k j` reviews, saves its first `k j` steps `δ j 0, …`. -/
def layerSaving {J : ℕ} (δ : Fin J → ℕ → ℝ) (k : Fin J → ℕ) : ℝ :=
  ∑ j, ∑ i ∈ Finset.range (k j), δ j i

/-- Saving of an allocation by slots: `x j` slots given to class `j`, whose layer costs `w j` slots, buy
`x j / w j` whole layers. -/
def slotSaving {J : ℕ} (δ : Fin J → ℕ → ℝ) (w x : Fin J → ℕ) : ℝ :=
  layerSaving δ (fun j => x j / w j)

/-- (helper) One class: if every step before `a` is at least `c` and every step from `a` on is at most `c`, then going
from `a` layers to `b` changes the class's saving by at most `c·(b − a)`. -/
theorem class_change (f : ℕ → ℝ) (a b : ℕ) (c : ℝ) (hused : ∀ i, i < a → c ≤ f i)
    (hleft : ∀ i, a ≤ i → f i ≤ c) :
    ∑ i ∈ Finset.range b, f i - ∑ i ∈ Finset.range a, f i ≤ c * ((b : ℝ) - a) := by
  rcases le_total a b with hab | hab
  · rw [← Finset.sum_range_add_sum_Ico f hab]
    have h1 : ∑ i ∈ Finset.Ico a b, f i ≤ ∑ i ∈ Finset.Ico a b, c :=
      Finset.sum_le_sum fun i hi => hleft i (Finset.mem_Ico.mp hi).1
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab] at h1
    linarith
  · rw [← Finset.sum_range_add_sum_Ico f hab]
    have h1 : ∑ i ∈ Finset.Ico b a, c ≤ ∑ i ∈ Finset.Ico b a, f i :=
      Finset.sum_le_sum fun i hi => hused i (Finset.mem_Ico.mp hi).2
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab] at h1
    linarith

/-- **Proposition 14.4, part 1, with layers of unequal cost.** One more review of class `j` costs `w j` slots. If a
price `lam ≥ 0` per slot separates the steps an allocation `k` uses (each saves at least `lam·w j`) from those it
leaves (each saves at most `lam·w j`), then every allocation of cost at most `K` saves at most `lam` times the
slots `k` leaves idle more than `k`. (The inequality holds whatever `k` costs; it is of use when `k` costs at most
`K`.) -/
theorem priced_allocation_le {J : ℕ} (δ : Fin J → ℕ → ℝ) (w k : Fin J → ℕ) (K : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hused : ∀ j i, i < k j → lam * (w j : ℝ) ≤ δ j i)
    (hleft : ∀ j i, k j ≤ i → δ j i ≤ lam * (w j : ℝ)) :
    ∀ k' : Fin J → ℕ, ∑ j, w j * k' j ≤ K →
      layerSaving δ k' ≤ layerSaving δ k + lam * ((K : ℝ) - ∑ j, (w j : ℝ) * (k j : ℝ)) := by
  intro k' hk'
  have hstep : ∀ j, ∑ i ∈ Finset.range (k' j), δ j i - ∑ i ∈ Finset.range (k j), δ j i
      ≤ lam * (w j : ℝ) * ((k' j : ℝ) - k j) :=
    fun j => class_change (δ j) (k j) (k' j) _ (hused j) (hleft j)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin J))) => hstep j
  rw [Finset.sum_sub_distrib] at hsum
  have hcost : (∑ j, (w j : ℝ) * (k' j : ℝ)) ≤ K := by exact_mod_cast hk'
  have e : ∑ j, lam * (w j : ℝ) * ((k' j : ℝ) - k j)
      = lam * (∑ j, (w j : ℝ) * (k' j : ℝ) - ∑ j, (w j : ℝ) * (k j : ℝ)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e] at hsum
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hcost (∑ j, (w j : ℝ) * (k j : ℝ))) hlam
  unfold layerSaving
  linarith

/-- **Proposition 14.4, part 1, with layers of unequal cost: a priced allocation that uses all `K` slots is
least.** -/
theorem priced_allocation_least {J : ℕ} (δ : Fin J → ℕ → ℝ) (w k : Fin J → ℕ) (K : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hK : ∑ j, w j * k j = K) (hused : ∀ j i, i < k j → lam * (w j : ℝ) ≤ δ j i)
    (hleft : ∀ j i, k j ≤ i → δ j i ≤ lam * (w j : ℝ)) :
    ∀ k' : Fin J → ℕ, ∑ j, w j * k' j ≤ K → layerSaving δ k' ≤ layerSaving δ k := by
  intro k' hk'
  have h := priced_allocation_le δ w k K lam hlam hused hleft k' hk'
  have hc : (∑ j, (w j : ℝ) * (k j : ℝ)) = K := by exact_mod_cast hK
  rw [hc, sub_self, mul_zero, add_zero] at h
  exact h

/-- **Control: a review bought for a whole class.** Two slots; class `0` has one request, and a review of it saves
`3/10`; class `1` has two requests, and a review of both, which costs two slots, saves `8/10`; steps never rise and
are never negative. The allocation with both slots on class `0` is not improved by any move of one slot, and saves
`3/10`; both slots on class `1` save `8/10`. -/
theorem bundled_exchange_fails :
    ∃ (δ : Fin 2 → ℕ → ℝ) (w x x' : Fin 2 → ℕ),
      (∀ j, Antitone (δ j)) ∧ (∀ j i, 0 ≤ δ j i) ∧ (∀ j, 0 < w j) ∧ ∑ j, x j = 2 ∧ ∑ j, x' j = 2 ∧
      (∀ j j', 0 < x j' →
        slotSaving δ w (fun l => x l - (if l = j' then 1 else 0) + (if l = j then 1 else 0)) ≤ slotSaving δ w x) ∧
      slotSaving δ w x < slotSaving δ w x' := by
  refine ⟨fun j i => if i = 0 then (if j = 0 then 3 / 10 else 8 / 10) else 0, ![1, 2], ![2, 0], ![0, 2],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j a b hab
    by_cases hb : b = 0
    · have ha : a = 0 := by omega
      subst ha; subst hb
      exact le_refl _
    · simp only [hb, ite_false]
      split_ifs <;> norm_num
  · intro j i
    dsimp only
    split_ifs <;> norm_num
  · intro j
    fin_cases j <;> simp
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · intro j j' hj'
    fin_cases j' <;> fin_cases j <;> simp_all [slotSaving, layerSaving, Fin.sum_univ_two]
  · simp [slotSaving, layerSaving, Fin.sum_univ_two]
    norm_num

/-- **Proposition 14.4, part 4, when the two tests agree.** `va x` is the saving displaced and `vb x` the new
saving at the point `x` of a finite box. If one point `x₀` gives `vb` its least and `va` its largest value, the move
gains at every point exactly when the least `vb` exceeds the largest `va`. Savings that depend on separate inputs
have such a point; the savings need not depend on separate inputs to have one. -/
theorem box_dominance_common_point {X : Type*} [Fintype X] [Nonempty X] (va vb : X → ℝ) (x₀ : X)
    (hb : ∀ x, vb x₀ ≤ vb x) (ha : ∀ x, va x ≤ va x₀) :
    (∀ x, va x < vb x) ↔
      Finset.univ.sup' Finset.univ_nonempty va < Finset.univ.inf' Finset.univ_nonempty vb := by
  have e1 : Finset.univ.sup' Finset.univ_nonempty va = va x₀ :=
    le_antisymm (Finset.sup'_le _ _ fun x _ => ha x) (Finset.le_sup' va (Finset.mem_univ x₀))
  have e2 : Finset.univ.inf' Finset.univ_nonempty vb = vb x₀ :=
    le_antisymm (Finset.inf'_le vb (Finset.mem_univ x₀)) (Finset.le_inf' _ _ fun x _ => hb x)
  constructor
  · intro h
    rw [e1, e2]
    exact h x₀
  · intro h x
    rw [e1, e2] at h
    linarith [ha x, hb x]

/-- **Proposition 14.4, part 4, the comparison of separate ends is the stronger test.** The least gain over the
box is at least the least new saving less the largest saving displaced. -/
theorem box_gap_ge {X : Type*} [Fintype X] [Nonempty X] (va vb : X → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty vb - Finset.univ.sup' Finset.univ_nonempty va
      ≤ Finset.univ.inf' Finset.univ_nonempty (fun x => vb x - va x) := by
  apply Finset.le_inf'
  intro x _
  have h1 : va x ≤ Finset.univ.sup' Finset.univ_nonempty va := Finset.le_sup' va (Finset.mem_univ x)
  have h2 : Finset.univ.inf' Finset.univ_nonempty vb ≤ vb x := Finset.inf'_le vb (Finset.mem_univ x)
  linarith

/-- (helper) On two points, the least value is the smaller of the two. -/
theorem inf'_fin_two (f : Fin 2 → ℝ) : Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1))
  · apply Finset.le_inf'
    intro x _
    fin_cases x
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- (helper) On two points, the largest value is the larger of the two. -/
theorem sup'_fin_two (f : Fin 2 → ℝ) : Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro x _
    fin_cases x
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

/-- **Control: separate inputs are not needed for the two tests to agree.** On the two-point box `x ∈ {0, 1}` the
savings `va = 1 + x` and `vb = 4 − x` depend on the same input, and the least gain equals the least `vb` less the
largest `va` (both are `1`). -/
theorem separate_inputs_not_needed :
    Finset.univ.inf' Finset.univ_nonempty (fun x : Fin 2 => (4 - (x : ℝ)) - (1 + (x : ℝ)))
      = Finset.univ.inf' Finset.univ_nonempty (fun x : Fin 2 => 4 - (x : ℝ))
        - Finset.univ.sup' Finset.univ_nonempty (fun x : Fin 2 => 1 + (x : ℝ)) := by
  rw [inf'_fin_two, inf'_fin_two, sup'_fin_two]
  norm_num

/-- **Proposition 14.4, the worked box at a ratio of 9, every point.** With `ρ ∈ [0.12, 0.154]` and
`s ∈ [0, 0.01]` shared by the two classes, a third authorizer on nine times the exposure saves more than the second
authorizer it displaces, at every point of the box. -/
theorem ratio_nine_pointwise (ρ s : ℝ) (hρ0 : 12 / 100 ≤ ρ) (hρ1 : ρ ≤ 154 / 1000) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1 / 100) :
    (1 - s) * ρ * (1 - ρ) < 9 * ((1 - s) * ρ ^ 2 * (1 - ρ)) := by
  have hA : 0 < (1 - s) * ρ * (1 - ρ) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have h9 : 0 < 9 * ρ - 1 := by linarith
  nlinarith [mul_pos hA h9]

/-- The largest saving displaced on the worked box is at `ρ = 0.154`, `s = 0`. -/
theorem displaced_end_le (ρ s : ℝ) (hρ0 : 12 / 100 ≤ ρ) (hρ1 : ρ ≤ 154 / 1000) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1 / 100) :
    (1 - s) * ρ * (1 - ρ) ≤ (1 - 0) * (154 / 1000) * (1 - 154 / 1000) := by
  have h1 : 0 ≤ (154 / 1000 - ρ) * (846 / 1000 - ρ) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ ρ * (1 - ρ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hs0 h2]

/-- The least new saving on the worked box is at `ρ = 0.12`, `s = 0.01`. -/
theorem new_end_ge (ρ s : ℝ) (hρ0 : 12 / 100 ≤ ρ) (hρ1 : ρ ≤ 154 / 1000) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 100) :
    (1 - 1 / 100) * (12 / 100) ^ 2 * (1 - 12 / 100) ≤ (1 - s) * ρ ^ 2 * (1 - ρ) := by
  have hd : 0 ≤ ρ - 12 / 100 := by linarith
  have key : (12 / 100 : ℝ) ^ 2 * (1 - 12 / 100) ≤ ρ ^ 2 * (1 - ρ) := by
    nlinarith [mul_nonneg hd hd, mul_nonneg (mul_nonneg hd hd) hd, mul_nonneg hd (by linarith : (0 : ℝ) ≤ 154 / 1000 - ρ)]
  have hX : 0 ≤ ρ ^ 2 * (1 - ρ) := mul_nonneg (sq_nonneg ρ) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left key (by norm_num : (0 : ℝ) ≤ 1 - 1 / 100),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 100 - s) hX]

/-- **Proposition 14.4, the worked box at a ratio of 9, separate ends.** The least new saving, times nine, does not
exceed the largest saving displaced: the comparison of separate ends fails where the comparison at every point
holds. -/
theorem ratio_nine_ends_fail :
    ¬ ((1 - 0) * (154 / 1000 : ℝ) * (1 - 154 / 1000)
        < 9 * ((1 - 1 / 100) * (12 / 100 : ℝ) ^ 2 * (1 - 12 / 100))) := by
  norm_num

end Veil.Spillover

end
