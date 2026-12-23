/-
veil: Section 7's newer propositions, Sections 12 and 13's relief, fallbacks and attacks (wave 2, package W10).
STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Panels3.lean` repeats every definition and statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each
proof with `sorry`.
What is here: Propositions 7.6 (seats drawn by weight, one for a unit), 7.13 (authorizers who know the panel),
7.11 (a seat that fears loss), 7.4 (plants passed on command: certificates on `π⁰`, the anytime-valid bound, the
closing test, the doubled share), 7.7 (a panel that acts on `k − r` of `k`), 7.8 (a seat's rate on planted legitimate
requests), 7.9 (a pool after suspensions), Proposition 7.5's main claim for every panel size, the hold's feasibility
condition; Propositions 12.2, 12.3 and 12.12 to 12.15 (relief owed by a date, a fallback chosen on what the outage shows, reviewer
slots matched to deadlines); Propositions 13.9, 13.12 and 13.3, 13.13 and 13.15 to 13.17; Group K's count of double signers and
Group J's Appendix D slack; and the worked numbers that follow each.
Model. Panels as in `Veil.Panels` (any joint law of the seats' answers in each round state, finitely many states);
streams of plants, requests and members as processes of `Veil.Ledger` (histories newest first, laws given the past),
on which Ville's inequality is `Veil.Guarantee.ville_first_crossing`; one result (Proposition 13.13) on a probability
measure. Chances are real numbers; numbers needing exp, log or real powers are pinned by interval bounds.
-/
import Veil.Panels
import Veil.Guarantee
import Veil.Levers
import Veil.Defenses
import Veil.Bottleneck
import Veil.Round

open scoped BigOperators

/-! ## Part P719 -/

namespace Veil.Panels3

open Veil.Panels (plantPass plantMoment attemptPass qbarK weight_le count_subsets)

/-! ## Propositions 7.4 and 7.9: certificates on what conduct on plants cannot move -/

/-- (definition) The chance that every seat of the set `S` is honest (outside `Adv`) and passes a planted item whose
answers have the law `Q`: the per-state quantity behind `π⁰_j` of Proposition 7.4. -/
noncomputable def plantPass0 {N : ℕ} (Q : (Fin N → Bool) → ℝ) (Adv S : Finset (Fin N)) : ℝ :=
  if Disjoint S Adv then plantPass Q S else 0

/-- (definition) The moment `π⁰_j` of Proposition 7.4: the chance that `j` distinct seats, drawn uniformly without
replacement from the `N` seats, are all honest and all pass a planted item, averaged over the round states. -/
noncomputable def plantMoment0 {Ω : Type*} [Fintype Ω] (N j : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) : ℝ :=
  ∑ ω, w ω * ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass0 (Q ω) (Adv ω) S) /
    (N.choose j : ℝ))

/-- (definition) The envelope `V_j(x) = Σ_{i ≤ j} C(j, i)·q̄^(j − i)·x_i` of Proposition 7.4. -/
noncomputable def envV (qb : ℝ) (j : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * qb ^ (j - i) * x i

/-- (definition) The moment `π_j` on a sub-pool `R` of the seats (Proposition 7.9): the chance that `j` distinct
seats drawn uniformly without replacement from `R` all pass a planted item, averaged over the round states. -/
noncomputable def poolMoment {Ω : Type*} [Fintype Ω] {N : ℕ} (R : Finset (Fin N)) (j : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) : ℝ :=
  ∑ ω, w ω * ((∑ S ∈ R.powersetCard j, plantPass (Q ω) S) / (R.card.choose j : ℝ))

/-- (definition) The moment `π⁰_j` on a sub-pool `R`: `j` distinct seats of `R`, all honest and all passing. -/
noncomputable def poolMoment0 {Ω : Type*} [Fintype Ω] {N : ℕ} (R : Finset (Fin N)) (j : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) : ℝ :=
  ∑ ω, w ω * ((∑ S ∈ R.powersetCard j, plantPass0 (Q ω) (Adv ω) S) / (R.card.choose j : ℝ))

/-- (definition) The chance that a deliberate attempt passes a panel of `k` distinct seats drawn uniformly without
replacement from the sub-pool `R`, as `Veil.Panels.attemptPass` for the whole pool. -/
noncomputable def poolAttempt {Ω : Type*} [Fintype Ω] {N : ℕ} (R : Finset (Fin N)) (k : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) : ℝ :=
  ∑ ω, w ω * ((∑ S ∈ R.powersetCard k,
      ∑ σ, Q ω σ * (if ∀ i ∈ S, i ∉ Adv ω → σ i = true then 1 else 0)) / (R.card.choose k : ℝ))

/-- **Proposition 7.4(a), first inequality.** Seats that are all honest and all pass all pass: `π⁰_j ≤ π_j`, whatever
the adversarial seats answer on plants (their answers are coordinates of the arbitrary law `Q`). -/
theorem p719_pi0_le_pi {Ω : Type*} [Fintype Ω] (N j : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ) :
    plantMoment0 N j w Q Adv ≤ plantMoment N j w Q := by
  sorry

/-- **Proposition 7.4(a), second inequality.** Under the premises of Proposition 7.3 (`Veil.Panels.draws_le`: any
joint law of the seats' answers in each state, at most `A` adversarial seats, `j ≤ N`), and whatever the adversarial
seats do on plants, `π_j ≤ V_j(π⁰) = Σ_{i ≤ j} C(j, i)·q̄_j^(j − i)·π⁰_i` with `q̄_j = A/(N − j + 1)`. -/
theorem p719_pi_le_env {Ω : Type*} [Fintype Ω] (N A j : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ) (hA : ∀ ω, (Adv ω).card ≤ A)
    (hj : j ≤ N) :
    plantMoment N j w Q ≤ envV (qbarK N A j) j (fun i => plantMoment0 N i w Q Adv) := by
  sorry

/-- **Proposition 7.4(a), the bound of Proposition 7.3(a) with `π⁰_j`.** Under the premises of
`Veil.Panels.draws_le`, all `k` seats of the panel pass a deliberate attempt with chance at most
`Σ_{j ≤ k} C(k, j)·q̄_k^(k − j)·π⁰_j`, whatever the adversarial seats do on plants. -/
theorem p719_attempt_le_pi0 {Ω : Type*} [Fintype Ω] (N A k : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ) (hA : ∀ ω, (Adv ω).card ≤ A)
    (hk : k ≤ N) :
    attemptPass N k w Q Adv ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) * plantMoment0 N j w Q Adv := by
  sorry

/-- **Proposition 7.4, what no conduct on plants moves.** `π⁰_j` depends only on the honest seats' answers: two laws
that give every set of honest seats the same chance of all passing (however the adversarial seats answer) have the
same `π⁰_j`. -/
theorem p719_pi0_conduct_free {Ω : Type*} [Fintype Ω] (N j : ℕ) (w : Ω → ℝ) (Q Q' : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N))
    (h : ∀ ω (S : Finset (Fin N)), Disjoint S (Adv ω) → plantPass (Q ω) S = plantPass (Q' ω) S) :
    plantMoment0 N j w Q Adv = plantMoment0 N j w Q' Adv := by
  sorry

/-- **Proposition 7.4(c), the step "since `V_j` has nonnegative coefficients".** `V_j` rises with each `x_i`: valid
bounds `U ≥ π⁰` give `V_j(π⁰) ≤ V_j(U)`. -/
theorem p719_envV_mono_x (qb : ℝ) (hq : 0 ≤ qb) (j : ℕ) (x x' : ℕ → ℝ) (h : ∀ i, x i ≤ x' i) :
    envV qb j x ≤ envV qb j x' := by
  sorry

/-- **Proposition 7.4(d), the identity.** `Σ_{j ≤ k} C(k, j)·a^(k − j)·V_j^a(x) = Σ_{i ≤ k} C(k, i)·(2a)^(k − i)·x_i`,
`V^a` the envelope at the share `a`. -/
theorem p719_env_identity (k : ℕ) (a : ℝ) (x : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a ^ (k - j) * envV a j x =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * a) ^ (k - i) * x i := by
  sorry

/-- **Proposition 7.4(d).** For `x ≥ 0` and shares `q_j` with `0 ≤ q_j ≤ b` for `j ≤ k` (in the paper
`q_j = q̄_j ≤ q̄_k = b`, `p719_qbarK_mono`):
`Σ_{j ≤ k} C(k, j)·b^(k − j)·V_j(x) ≤ Σ_{i ≤ k} C(k, i)·(2b)^(k − i)·x_i`, `V_j` taken at `q_j`. -/
theorem p719_env_double (k : ℕ) (q : ℕ → ℝ) (b : ℝ) (hq0 : ∀ j ≤ k, 0 ≤ q j) (hqb : ∀ j ≤ k, q j ≤ b)
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * b ^ (k - j) * envV (q j) j x ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * b) ^ (k - i) * x i := by
  sorry

/-- **Proposition 7.4(d), at the paper's shares.** With `q̄_j = A/(N − j + 1)` and `k ≤ N`, the class charged at
`Σ_i C(k, i)·(2q̄_k)^(k − i)·U_i` covers `Σ_j C(k, j)·q̄_k^(k − j)·V_j(U)` for `U ≥ 0`. -/
theorem p719_env_double_qbar (N A k : ℕ) (hk : k ≤ N) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) * envV (qbarK N A j) j x ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * qbarK N A k) ^ (k - i) * x i := by
  sorry

/-! ### Proposition 7.4(b) and (c): the anytime-valid bound and the closing test, on the tree of `Veil.Ledger` -/

section Bet

variable {α : Type}

/-- (definition) The betting process of Proposition 7.4(b): `M_n(x) = Π_{i ≤ n} (1 + λ_i·(x − Y_i))` along a history
(newest plant first), the score `Y h y` of the plant that extends `h` by `y`, and `λ h` chosen on the past `h`. -/
noncomputable def betM (Y : List α → α → ℝ) (lam : List α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 1
  | y :: h => betM Y lam x h * (1 + lam h * (x - Y h y))

/-- (definition) The bound `U_n = min(1, inf{x : M_i(x) ≥ 1/δ for some i ≤ n})` of Proposition 7.4(b), the infimum
taken over `x ∈ [0, 1]` and over the prefixes in time (suffixes of the list) of the history; the `1` stands for the
infimum of the empty set. -/
noncomputable def betU (Y : List α → α → ℝ) (lam : List α → ℝ) (δ : ℝ) (h : List α) : ℝ :=
  sInf ({1} ∪ {x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ ∃ h', h' <:+ h ∧ 1 / δ ≤ betM Y lam x h'})

/-- **Proposition 7.4(b), Ville's inequality.** Let each plant's score `Y ∈ [0, 1]` have, given the past, mean at
least `π⁰ ∈ [0, 1]` (the chance that `j` distinct seats among those drawn all pass is at least the chance that they are
all honest and all pass, which is `π⁰_j` under the premise of (b)), and let each `λ ∈ [0, 1]` be chosen on the past.
Then `M_n(π⁰)` reaches `1/δ` within any number of plants with chance at most `δ`. -/
theorem p719_bet_ville [Fintype α] (P : Veil.Process α) (Y : List α → α → ℝ) (lam : List α → ℝ) (p0 δ : ℝ)
    (hδ : 0 < δ) (hY : ∀ h y, 0 ≤ Y h y ∧ Y h y ≤ 1) (hlam : ∀ h, 0 ≤ lam h ∧ lam h ≤ 1) (hp0 : 0 ≤ p0)
    (hmean : ∀ h, Veil.Reach P h → p0 ≤ ∑ y, P.law h y * Y h y) (n : ℕ) :
    Veil.harmWithin P (fun h y => decide (1 / δ ≤ betM Y lam p0 (y :: h))) n [] ≤ δ := by
  sorry

/-- **Proposition 7.4(b), the deterministic part: off the event.** If `M_i(π⁰) < 1/δ` at every prefix of the history,
`U ≥ π⁰`: every value rejected exceeds `π⁰`, since `M(x)` rises with `x`. -/
theorem p719_betU_ge (Y : List α → α → ℝ) (lam : List α → ℝ) (hY : ∀ h y, 0 ≤ Y h y ∧ Y h y ≤ 1)
    (hlam : ∀ h, 0 ≤ lam h ∧ lam h ≤ 1) (δ p0 : ℝ) (hp1 : p0 ≤ 1) (h : List α)
    (hclean : ∀ h', h' <:+ h → betM Y lam p0 h' < 1 / δ) :
    p0 ≤ betU Y lam δ h := by
  sorry

/-- **Proposition 7.4(b), the deterministic part: `U_n` never rises.** The values rejected only accumulate along the
history. -/
theorem p719_betU_anti (Y : List α → α → ℝ) (lam : List α → ℝ) (δ : ℝ) (h h₂ : List α) (hsuf : h <:+ h₂) :
    betU Y lam δ h₂ ≤ betU Y lam δ h := by
  sorry

/-- (helper) An event each of whose occurrences follows a crossing of `c` by `M` at some nonempty prefix has, from a
history with no crossing yet, at most the chance of a crossing. -/
theorem p719_harm_le_cross [Fintype α] (P : Veil.Process α) (M : List α → ℝ) (c : ℝ)
    (harm : List α → α → Bool)
    (himp : ∀ h y, harm h y = true → ∃ h', h' <:+ (y :: h) ∧ h' ≠ [] ∧ c ≤ M h') :
    ∀ n h, (∀ h', h' <:+ h → h' ≠ [] → M h' < c) →
      Veil.harmWithin P harm n h ≤ Veil.harmWithin P (fun h y => decide (c ≤ M (y :: h))) n h := by
  sorry

/-- **Proposition 7.4(b).** Under the premises of `p719_bet_ville`, with `0 < δ`, the bound `U_n` falls below `π⁰` at
some plant within any horizon with chance at most `δ`: `U_n ≥ π⁰` for every `n` except with chance at most `δ`. -/
theorem p719_cert_valid [Fintype α] (P : Veil.Process α) (Y : List α → α → ℝ) (lam : List α → ℝ) (p0 δ : ℝ)
    (hδ : 0 < δ) (hY : ∀ h y, 0 ≤ Y h y ∧ Y h y ≤ 1) (hlam : ∀ h, 0 ≤ lam h ∧ lam h ≤ 1) (hp0 : 0 ≤ p0)
    (hp1 : p0 ≤ 1) (hmean : ∀ h, Veil.Reach P h → p0 ≤ ∑ y, P.law h y * Y h y) (n : ℕ) :
    Veil.harmWithin P (fun h y => decide (betU Y lam δ (y :: h) < p0)) n [] ≤ δ := by
  sorry

/-- (definition) The closing test of Proposition 7.4(c): `Π_i (1 + λ'_i·(Y_i − v_i))`, `v_i = V_j(U)` before plant
`i`, stopped (factor `1`) from the first plant before which the held bounds are not valid (`valid h = false`). -/
noncomputable def closeM (Y : List α → α → ℝ) (lam v : List α → ℝ) (valid : List α → Bool) : List α → ℝ
  | [] => 1
  | y :: h => closeM Y lam v valid h * (if valid h then 1 + lam h * (Y h y - v h) else 1)

/-- **Proposition 7.4(c).** Let scores `Y ≥ 0`, values `v` and `λ'` with `λ' ≥ 0` and `λ'·v ≤ 1` (`λ' ∈ [0, 1/v]`) be chosen on the past, and let each
plant's mean score be at most `v` whenever the bounds held before it are valid (by (a) and
`p719_envV_mono_x`, its chance is at most `V_j(π⁰) ≤ V_j(U)`). Then the test reaches `1/α` while the bounds hold, within
any number of plants, with chance at most `α`. -/
theorem p719_close_ville [Fintype α] (P : Veil.Process α) (Y : List α → α → ℝ) (lam v : List α → ℝ)
    (valid : List α → Bool) (al : ℝ) (hal : 0 < al) (hY : ∀ h y, 0 ≤ Y h y)
    (hlam : ∀ h, 0 ≤ lam h ∧ lam h * v h ≤ 1)
    (hmean : ∀ h, Veil.Reach P h → valid h = true → ∑ y, P.law h y * Y h y ≤ v h) (n : ℕ) :
    Veil.harmWithin P (fun h y => decide (1 / al ≤ closeM Y lam v valid (y :: h))) n [] ≤ al := by
  sorry

end Bet

/-! ### Proposition 7.9: a pool after suspensions -/

/-- **Proposition 7.9, the moments.** For seats `R` left after suspensions (any set, fixed before the round's state
is drawn, so that the state's law `w` is the one the plants were certified under), the chance that `j` distinct seats
of `R` all pass a plant is at most `π_j·C(N, j)/C(|R|, j)`. -/
theorem p722_pool_le {Ω : Type*} [Fintype Ω] (N j : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (R : Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ) (hj : j ≤ R.card) :
    poolMoment R j w Q ≤ plantMoment N j w Q * ((N.choose j : ℝ) / (R.card.choose j : ℝ)) := by
  sorry

/-- **Proposition 7.9, the moments with `π⁰`.** The same with `π⁰_j` of Proposition 7.4. -/
theorem p722_pool0_le {Ω : Type*} [Fintype Ω] (N j : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (R : Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ)
    (hj : j ≤ R.card) :
    poolMoment0 R j w Q Adv ≤ plantMoment0 N j w Q Adv * ((N.choose j : ℝ) / (R.card.choose j : ℝ)) := by
  sorry

/-- **Proposition 7.9, the escape bound.** Under the premises of Proposition 7.3, with the weights and each state's law
summing to one, at most `A` adversarial seats, panels of `k ≤ |R|` drawn from the seats `R` left after suspensions:
an attempt passes with chance at most
`Σ_{j ≤ k} C(k, j)·q̄'_k^(k − j)·min(1, π_j·C(N, j)/C(|R|, j))`, `q̄'_k = A/(|R| − k + 1)`. -/
theorem p722_escape_le {Ω : Type*} [Fintype Ω] (N A k : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (R : Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (hQ : ∀ ω σ, 0 ≤ Q ω σ) (hQ1 : ∀ ω, ∑ σ, Q ω σ = 1) (hA : ∀ ω, (Adv ω).card ≤ A) (hk : k ≤ R.card) :
    poolAttempt R k w Q Adv ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK R.card A k ^ (k - j) *
        min 1 (plantMoment N j w Q * ((N.choose j : ℝ) / (R.card.choose j : ℝ))) := by
  sorry

/-! ### Proposition 7.6: seats drawn by weight, one for a unit -/

/-- **Proposition 7.6(a), the seats left.** If the units already drawn (`D`) each hold at most `c` seats, at least
`N' − |D|·c` seats belong to units not yet on the panel. -/
theorem p716_remaining_card {N' : ℕ} {ι : Type*} [DecidableEq ι] (unit : Fin N' → ι) (c : ℕ) (D : Finset ι)
    (hc : ∀ u ∈ D, (Finset.univ.filter (fun i => unit i = u)).card ≤ c) :
    N' - D.card * c ≤ (Finset.univ.filter (fun i => unit i ∉ D)).card := by
  sorry

/-- **Proposition 7.6(a).** Let the pool hold `N'` seats in units of at most `c` seats, at most `A` of the seats the
adversary's, and let `j − 1 = |D|` units be on the panel with `(j − 1)·c < N'`. A seat drawn uniformly among the seats of
units not yet on the panel, whatever was drawn or decided before, is the adversary's with chance at most
`q_j = min(1, A/(N' − (j − 1)·c))`. -/
theorem p716_member_share {N' : ℕ} {ι : Type*} [DecidableEq ι] (unit : Fin N' → ι) (c A : ℕ) (D : Finset ι)
    (Adv : Finset (Fin N')) (hc : ∀ u ∈ D, (Finset.univ.filter (fun i => unit i = u)).card ≤ c)
    (hA : Adv.card ≤ A) (hD : D.card * c < N') :
    (((Finset.univ.filter (fun i => unit i ∉ D)) ∩ Adv).card : ℝ) /
        ((Finset.univ.filter (fun i => unit i ∉ D)).card : ℝ) ≤
      min 1 ((A : ℝ) / ((N' : ℝ) - D.card * c)) := by
  sorry

section Seq

variable {α : Type}

/-- (definition) The chance, from history `h`, that each of the next `n` members passes: the panel's members drawn
one at a time, `pass h x` the verdict of the member that extends `h` by `x`. -/
noncomputable def allPass [Fintype α] (P : Veil.Process α) (pass : List α → α → Bool) : ℕ → List α → ℝ
  | 0, _ => 1
  | n + 1, h => ∑ x, P.law h x * (if pass h x then allPass P pass n (x :: h) else 0)

/-- **Proposition 7.6(b), multiplying the conditional chances.** If, given every history of `j` members, the next
member passes with chance at most `b_j ≥ 0`, all `n` pass with chance at most the product. -/
theorem p716_allPass_le [Fintype α] (P : Veil.Process α) (pass : List α → α → Bool) (b : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hstep : ∀ h, ∑ x, P.law h x * (if pass h x then 1 else 0) ≤ b h.length) :
    ∀ n h, allPass P pass n h ≤ ∏ i ∈ Finset.range n, b (h.length + i) := by
  sorry

/-- **Proposition 7.6(b), one member.** If a member is the adversary's with chance at most `q` given the past, and an
honest one passes with chance at most `t ≤ 1` given the past (and given that it is honest), the member passes with
chance at most `q + (1 − q)·t`. -/
theorem p716_step_le [Fintype α] (P : Veil.Process α) (adv pass : List α → α → Bool) (h : List α) (q t : ℝ)
    (ht1 : t ≤ 1) (hadv : ∑ x, P.law h x * (if adv h x then 1 else 0) ≤ q)
    (hhon : ∑ x, P.law h x * (if pass h x && !adv h x then 1 else 0) ≤
      t * ∑ x, P.law h x * (if adv h x then 0 else 1)) :
    ∑ x, P.law h x * (if pass h x then 1 else 0) ≤ q + (1 - q) * t := by
  sorry

end Seq

/-- (definition) The bound of Proposition 7.6(b) without blind rounds: `Π_{j=1}^{k} (q_j + (1 − q_j)·t)` with
`q_j = min(1, A/(N' − (j − 1)·c))`. -/
noncomputable def p716Bound (N' A c : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (min 1 ((A : ℝ) / ((N' : ℝ) - j * c)) + (1 - min 1 ((A : ℝ) / ((N' : ℝ) - j * c))) * t)

/-- **Proposition 7.6(b).** Let a panel of `k` members be drawn one at a time (a `Veil.Process` whose outcomes are the
member drawn and its verdict), with `q_j` of (a) bounding, given the past, the chance that the `j`-th member is the
adversary's (as `p716_member_share` gives for the draw by weight with units of at most `c` seats), adversarial units
passing every attempt, and honest units passing with chance at most `t ∈ [0, 1]` given the past. With blind rounds of
chance `s ≤ 1` passing every member, and `(k − 1)·c < N'`, all `k` pass with chance at most
`s + (1 − s)·Π_{j=1}^{k} [q_j + (1 − q_j)·t]`. -/
theorem p716_escape_le {α : Type} [Fintype α] (P : Veil.Process α) (adv pass : List α → α → Bool) (N' A c k : ℕ)
    (s t : ℝ) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hkc : (k - 1) * c < N')
    (hadv : ∀ h, ∑ x, P.law h x * (if adv h x then 1 else 0) ≤ min 1 ((A : ℝ) / ((N' : ℝ) - h.length * c)))
    (hhon : ∀ h, ∑ x, P.law h x * (if pass h x && !adv h x then 1 else 0) ≤
      t * ∑ x, P.law h x * (if adv h x then 0 else 1)) :
    s + (1 - s) * allPass P pass k [] ≤ s + (1 - s) * p716Bound N' A c t k := by
  sorry

/-! ### The hold's feasibility condition (Section 7, after Proposition 7.17) -/

/-- (definition) The chance that a batch of `P` plants, each passing its panel of `k_P` seats independently with chance
`x^(k_P)`, halts: `1 − (1 − x^(k_P))^P`. -/
noncomputable def haltChance (x : ℝ) (kP P : ℕ) : ℝ := 1 - (1 - x ^ kP) ^ P

/-- **The hold's halts, the bound.** If, given the round's state, the plants of a batch pass their panels
independently, each with chance at most `r ≤ 1` (`r = ρ_A^(k_P)` when the adversarial seats pass plants), the batch
halts with chance at most `1 − (1 − r)^P`. -/
theorem p719_halt_le (P : ℕ) (p : Fin P → ℝ) (r : ℝ) (hp : ∀ i, p i ≤ r) (hr1 : r ≤ 1) :
    1 - ∏ i, (1 - p i) ≤ 1 - (1 - r) ^ P := by
  sorry

/-- **The hold's feasibility condition: more plants, more halts.** `1 − (1 − x)^P` rises with `P` for `x ∈ [0, 1]`, so
the plants a batch can carry within a halt rate `h̄` are the `P` up to the first that exceeds it. -/
theorem p719_halt_mono (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (P P' : ℕ) (h : P ≤ P') :
    1 - (1 - x) ^ P ≤ 1 - (1 - x) ^ P' := by
  sorry

/-! ### Worked numbers -/

/-- **Proposition 7.4, the switch attains the envelope (independent draws, Proposition 7.2).** With blind rounds of
chance `s` in which honest seats pass, a share `q` of adversarial seats and honest seats passing with chance `θ`
otherwise, `π⁰_i = s(1 − q)^i + (1 − s)((1 − q)θ)^i`; adversarial seats that pass every plant make
`π_j = s + (1 − s)(q + (1 − q)θ)^j`, which is exactly `V_j(π⁰)` at the share `q`, for every `j`. -/
theorem p719_switch_attains (s q θ : ℝ) (j : ℕ) :
    envV q j (fun i => s * (1 - q) ^ i + (1 - s) * ((1 - q) * θ) ^ i) =
      s + (1 - s) * (q + (1 - q) * θ) ^ j := by
  sorry

/-- **Proposition 7.4, the worked numbers** (`examples/plants_on_command.py`; `s = 1/100`, `q = 6/100`, honest seats
passing `1/10` outside blind rounds, independent draws): `π_2 = 0.0176` while the adversarial seats catch every plant
and `0.0335 = V_2` once they pass every plant; the bound from `π⁰` meets `0.015` at three authorizers (`0.013616`) and
not at two; at twice the share it meets it at four (`0.0147`) and not at three. -/
theorem p719_worked :
    (0.01755 : ℝ) ≤ 1 / 100 * (1 - 6 / 100) ^ 2 + (1 - 1 / 100) * ((1 - 6 / 100) * (1 / 10)) ^ 2 ∧
    1 / 100 * (1 - 6 / 100) ^ 2 + (1 - 1 / 100) * ((1 - 6 / 100) * (1 / 10)) ^ 2 < (0.01765 : ℝ) ∧
    (0.03345 : ℝ) ≤ 1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 2 ∧
    1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 2 < (0.03355 : ℝ) ∧
    (0.0136155 : ℝ) ≤ 1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3 ∧
    1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3 < (0.0136165 : ℝ) ∧
    (15 / 1000 : ℝ) < 1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 2 ∧
    (0.01465 : ℝ) ≤ 1 / 100 * (2 * (6 / 100) + (1 - 6 / 100)) ^ 4 +
        (1 - 1 / 100) * (2 * (6 / 100) + (1 - 6 / 100) * (1 / 10)) ^ 4 ∧
    1 / 100 * (2 * (6 / 100) + (1 - 6 / 100)) ^ 4 + (1 - 1 / 100) * (2 * (6 / 100) + (1 - 6 / 100) * (1 / 10)) ^ 4 <
      (0.01475 : ℝ) ∧
    (15 / 1000 : ℝ) < 1 / 100 * (2 * (6 / 100) + (1 - 6 / 100)) ^ 3 +
        (1 - 1 / 100) * (2 * (6 / 100) + (1 - 6 / 100) * (1 / 10)) ^ 3 := by
  sorry

/-- (definition) The bound of Proposition 7.9 in Section 12's model of `examples/seat_tests.py`: `π_j` of the pool of
`N` seats, `A` adversarial, honest seats passing `1/10` outside blind rounds of chance `1/100`, is
`C(N − A, j)/C(N, j)·(s + (1 − s)t^j)`; after `x` suspensions the bound is
`Σ_j C(k, j)·(A/(N − x − k + 1))^(k − j)·min(1, π_j·C(N, j)/C(N − x, j))`. -/
noncomputable def p722Worked (N A k x : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ((A : ℝ) / ((N : ℝ) - x - k + 1)) ^ (k - j) *
    min 1 (((N - A).choose j : ℝ) / (N.choose j : ℝ) * (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ j) *
      ((N.choose j : ℝ) / ((N - x).choose j : ℝ)))

/-- **Proposition 7.9, the worked numbers** (`examples/seat_tests.py`). At seven seats in Section 12's pool
(`32` of `95` adversarial) the bound is `0.0137` before suspensions, `0.01475` after one (printed `0.0148`: it is
`0.014747`, which rounds to `0.0147`) and `0.0220` after six; with `6` of `100` adversarial and panels of three,
`0.0137` before and `0.0166` after six. -/
theorem p722_worked :
    ((0.01365 : ℝ) ≤ p722Worked 95 32 7 0 ∧ p722Worked 95 32 7 0 < 0.01375) ∧
    ((0.01474 : ℝ) ≤ p722Worked 95 32 7 1 ∧ p722Worked 95 32 7 1 < 0.01475) ∧
    ((0.02195 : ℝ) ≤ p722Worked 95 32 7 6 ∧ p722Worked 95 32 7 6 < 0.02205) ∧
    ((0.01365 : ℝ) ≤ p722Worked 100 6 3 0 ∧ p722Worked 100 6 3 0 < 0.01375) ∧
    ((0.01655 : ℝ) ≤ p722Worked 100 6 3 6 ∧ p722Worked 100 6 3 6 < 0.01665) := by
  sorry

/-- **Proposition 7.6, the worked numbers** (`examples/weighted_units.py`). Section 12's caps (`100` seats, `32` the
adversary's, units of at most `5`, honest units passing `1/10`, `s = 0`): the bound (b) is `0.0133` at five members,
below the target `0.015`, and above it at four. Eleven honest units of `7476` seats and `89` adversarial units of `176`
(`N' = 97900`, `A = 15664`, `c = 7476`), `t = 2/5`, `k = 10`: independent draws at the share `0.16` give `9.0×10⁻⁴`,
below `10⁻³`, and the bound (b) gives `3.2×10⁻³`. -/
theorem p716_worked :
    ((0.01325 : ℝ) ≤ p716Bound 100 32 5 (1 / 10) 5 ∧ p716Bound 100 32 5 (1 / 10) 5 < 0.01335) ∧
    p716Bound 100 32 5 (1 / 10) 5 < 15 / 1000 ∧ (15 / 1000 : ℝ) < p716Bound 100 32 5 (1 / 10) 4 ∧
    ((0.000895 : ℝ) ≤ (16 / 100 + (1 - 16 / 100) * (2 / 5)) ^ 10 ∧
      (16 / 100 + (1 - 16 / 100) * (2 / 5) : ℝ) ^ 10 < 0.000905) ∧
    (16 / 100 + (1 - 16 / 100) * (2 / 5) : ℝ) ^ 10 < 1 / 1000 ∧
    ((15664 : ℝ) / 97900 = 16 / 100) ∧
    ((0.00315 : ℝ) ≤ p716Bound 97900 15664 7476 (2 / 5) 10 ∧ p716Bound 97900 15664 7476 (2 / 5) 10 < 0.00325) := by
  sorry

/-- **The hold's feasibility condition, the worked numbers** (`examples/hold_griefing.py`, `examples/hold_rival.py`).
In the worked round (`q̄ = 6/100`, honest seats passing `1/10`, `ρ_A = 77/500`): three plants on panels of two halt a
batch through honest seats with chance `0.026`, and through adversarial seats that pass plants with chance up to
`0.069`; `126` plants on panels of three keep honest halts below one in ten, and adversarial seats can raise them to
`0.37`. In Section 12's pool (`ρ_A = 383/950 = 0.4032`, `32` of `95` adversarial): `126` plants on panels of three let
the adversary halt all but `2×10⁻⁴` of batches; at `h̄ = 1/10` panels of three carry one plant and panels of six carry
`24`, and a blind round then gives itself away with chance `0.29` and `0.88`; with plant panels drawn without
replacement, adversarial seats alone halt `0.99` of batches of `126` at panels of three and `0.76` at four. -/
theorem p719_hold_worked :
    ((0.0255 : ℝ) ≤ haltChance ((1 - 6 / 100) * (1 / 10)) 2 3 ∧ haltChance ((1 - 6 / 100) * (1 / 10)) 2 3 < 0.0265) ∧
    ((0.0685 : ℝ) ≤ haltChance (77 / 500) 2 3 ∧ haltChance (77 / 500) 2 3 < 0.0695) ∧
    haltChance ((1 - 6 / 100) * (1 / 10)) 3 126 < 1 / 10 ∧
    ((0.365 : ℝ) ≤ haltChance (77 / 500) 3 126 ∧ haltChance (77 / 500) 3 126 < 0.375) ∧
    ((32 : ℝ) / 95 + (1 - 32 / 95) * (1 / 10) = 383 / 950) ∧
    ((0.00015 : ℝ) ≤ 1 - haltChance (383 / 950) 3 126 ∧ 1 - haltChance (383 / 950) 3 126 < 0.00025) ∧
    (haltChance (383 / 950) 3 1 ≤ 1 / 10 ∧ 1 / 10 < haltChance (383 / 950) 3 2) ∧
    (haltChance (383 / 950) 6 24 ≤ 1 / 10 ∧ 1 / 10 < haltChance (383 / 950) 6 25) ∧
    ((0.285 : ℝ) ≤ haltChance (63 / 95) 3 1 ∧ haltChance (63 / 95) 3 1 < 0.295) ∧
    ((0.875 : ℝ) ≤ haltChance (63 / 95) 6 24 ∧ haltChance (63 / 95) 6 24 < 0.885) ∧
    ((0.985 : ℝ) ≤ 1 - (1 - (32 * 31 * 30 : ℝ) / (95 * 94 * 93)) ^ 126 ∧
      1 - (1 - (32 * 31 * 30 : ℝ) / (95 * 94 * 93)) ^ 126 < 0.995) ∧
    ((0.755 : ℝ) ≤ 1 - (1 - (32 * 31 * 30 * 29 : ℝ) / (95 * 94 * 93 * 92)) ^ 126 ∧
      1 - (1 - (32 * 31 * 30 * 29 : ℝ) / (95 * 94 * 93 * 92)) ^ 126 < 0.765) := by
  sorry

end Veil.Panels3

/-! ## Part P74 -/

namespace Veil.Panels3
open Finset

/-! ## Proposition 7.5 for every panel size: distinct units against seats

Seats are `Fin U × Fin c`: `U` units of `c` seats each (the premise of equal units, as in
`Veil.PanelsII.unit_pair_le_seat_pair`, whose statement this generalizes from `k = 2` to every `k ≤ U`). -/

/-- (helper) The units met by a set of seats. -/
def unitkUnits {U c : ℕ} (X : Finset (Fin U × Fin c)) : Finset (Fin U) := X.image Prod.fst

/-- (helper) The number of seats of the set `X` that belong to unit `u` (its multiplicity on the panel). -/
def unitkMult {U c : ℕ} (X : Finset (Fin U × Fin c)) (u : Fin U) : ℕ := (X.filter (fun x => x.1 = u)).card

/-- (helper) The weight `1/C(U − j, k − j)` of a seat panel meeting `j` units: one over the number of `k`-sets of
units that contain the units it meets. -/
noncomputable def unitkW (U k j : ℕ) : ℝ := 1 / (((U - j).choose (k - j) : ℕ) : ℝ)

/-- (helper) The swap of two units of `S` acting on seats. -/
def unitkSwap {U c : ℕ} (u u' : Fin U) : Fin U × Fin c ↪ Fin U × Fin c :=
  (Equiv.swap u u').toEmbedding.prodMap (Function.Embedding.refl (Fin c))

/-- **Proposition 7.5, the main claim, for every panel size `k ≤ U` (Section 7).** Let each of `U` units hold
`c ≥ 1` seats (`Fin U × Fin c`), and let honest unit `u` miss an attempt with chance `t u ≥ 0`, independently of other
units, so that a panel of distinct units `S` lets the attempt escape (outside blind rounds) with chance
`Π_{u ∈ S} t u`, while on a panel of seats `S` the seats of one unit all miss with chance at least `t_u^r` when `r` of
them sit: the panel of seats lets it escape with chance `esc S ≥ Π_{s ∈ S} t (s.1)`. Then a panel of `k` distinct units
drawn uniformly lets the attempt escape with chance at most that of `k` seats drawn uniformly without replacement.
(Adversarial units are those with `t u = 1`; the generalization of `Veil.PanelsII.unit_pair_le_seat_pair` from
`k = 2`.) -/
theorem unitk_le_seat {U c k : ℕ} (hk : k ≤ U) (hc : 1 ≤ c) (t : Fin U → ℝ) (ht : ∀ u, 0 ≤ t u)
    (esc : Finset (Fin U × Fin c) → ℝ) (hesc : ∀ S, ∏ s ∈ S, t s.1 ≤ esc S) :
    (∑ S ∈ (univ : Finset (Fin U)).powersetCard k, ∏ u ∈ S, t u) / (U.choose k : ℝ) ≤
      (∑ S ∈ (univ : Finset (Fin U × Fin c)).powersetCard k, esc S) / ((U * c).choose k : ℝ) := by
  sorry

/-- **Proposition 7.5 with blind rounds (Section 7).** With blind rounds of chance `s ≤ 1` passing both panels, the
unit panel's escape chance `s + (1 − s)·(average over unit panels)` is at most the seat panel's
`s + (1 − s)·(average over seat panels)`. -/
theorem unitk_escape_le {U c k : ℕ} (hk : k ≤ U) (hc : 1 ≤ c) (t : Fin U → ℝ) (ht : ∀ u, 0 ≤ t u)
    (esc : Finset (Fin U × Fin c) → ℝ) (hesc : ∀ S, ∏ s ∈ S, t s.1 ≤ esc S) (s : ℝ) (hs : s ≤ 1) :
    s + (1 - s) * ((∑ S ∈ (univ : Finset (Fin U)).powersetCard k, ∏ u ∈ S, t u) / (U.choose k : ℝ)) ≤
      s + (1 - s) * ((∑ S ∈ (univ : Finset (Fin U × Fin c)).powersetCard k, esc S) / ((U * c).choose k : ℝ)) := by
  sorry

end Veil.Panels3

/-! ## Part P720 -/

namespace Veil.Panels3

open Veil.Panels (indepLaw)

/-! ## Proposition 7.7 (a panel that acts on `k − r` of `k`) -/

/-- (definition) The number of draws that succeed in the pattern `ω`, as an integer. -/
def thrCount {n : ℕ} (ω : Fin n → Bool) : ℤ := ∑ i, if ω i = true then 1 else 0

/-- (definition) The chance that at least `x` of `n` independent trials succeed, trial `i` with chance `p i`:
defined by conditioning on the first trial (`thrTail_eq_indep` shows it is the chance under `indepLaw p`). -/
noncomputable def thrTail : (n : ℕ) → (Fin n → ℝ) → ℤ → ℝ
  | 0, _, x => if x ≤ 0 then 1 else 0
  | n + 1, p, x => p 0 * thrTail n (Fin.tail p) (x - 1) + (1 - p 0) * thrTail n (Fin.tail p) x

/-- (definition) `B_n(t, x)`: the chance that at least `x` of `n` independent trials succeed, each with chance `t`;
it is `1` for `x ≤ 0`. -/
noncomputable def binTail (n : ℕ) (t : ℝ) (x : ℤ) : ℝ := thrTail n (fun _ => t) x

/-- **`B` is a chance (Proposition 7.7, the definition of `B_n(p, x)`).** `thrTail n p x` is the chance, under the law
`indepLaw p` of `n` independent draws, that at least `x` of them succeed. -/
theorem thrTail_eq_indep : ∀ (n : ℕ) (p : Fin n → ℝ) (x : ℤ),
    thrTail n p x = ∑ ω, indepLaw p ω * (if x ≤ thrCount ω then 1 else 0) := by
  sorry

/-- **Raising any one chance cannot lower the chance that at least a given number succeed (Proposition 7.7, proof
of (a)).** For chances `p ≤ p'` in `[0, 1]`, `thrTail n p x ≤ thrTail n p' x`. -/
theorem thrTail_mono : ∀ (n : ℕ) (p p' : Fin n → ℝ) (x : ℤ), (∀ i, 0 ≤ p i) → (∀ i, p i ≤ p' i) →
    (∀ i, p' i ≤ 1) → thrTail n p x ≤ thrTail n p' x := by
  sorry

/-- **A binomial count of `n + 1` trials is at most one more than a count of `n` (Proposition 7.7, proof of (a)).**
`B_{n+1}(t, x + 1) ≤ B_n(t, x)` for `t ∈ [0, 1]`. -/
theorem binTail_step (n : ℕ) (t : ℝ) (x : ℤ) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    binTail (n + 1) t (x + 1) ≤ binTail n t x := by
  sorry

/-- **(c)'s identity: `B_n(t, n) = t^n`.** -/
theorem binTail_self (t : ℝ) : ∀ n : ℕ, binTail n t n = t ^ n := by
  sorry

/-- **The bound per panel rises with the adversary's seats on it (Proposition 7.7, proof of (a): `g(a) ≤ g(a+1)`).**
For `t ∈ [0, 1]` and any integer `m`, `a ↦ B_{k − a}(t, m − a)` does not fall on `a ≤ k`. -/
theorem binTail_shift_mono (k : ℕ) (t : ℝ) (m : ℤ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (a : ℕ) :
    ∀ b : ℕ, a ≤ b → b ≤ k → binTail (k - a) t (m - a) ≤ binTail (k - b) t (m - b) := by
  sorry

/-- (definition) `h(a)`, the chance that a panel of `k` drawn uniformly without replacement from `N` seats holds `a`
of the adversary's seats when exactly `A` of the `N` are: `C(A, a)·C(N − A, k − a)/C(N, k)`
(`thr_card_inter_eq` shows it is the share of the `k`-sets of seats meeting a set of `A` seats in `a`). -/
noncomputable def hyp (N A k a : ℕ) : ℝ := ((A.choose a : ℝ) * ((N - A).choose (k - a) : ℝ)) / (N.choose k : ℝ)

/-- (helper) The `k`-sets of `N` seats that meet a set `B` in exactly `a ≤ k` seats number `C(|B|, a)·C(N − |B|, k − a)`. -/
theorem thr_card_inter_eq {N : ℕ} (B : Finset (Fin N)) (k a : ℕ) (hak : a ≤ k) :
    (((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S => (S ∩ B).card = a)).card =
      B.card.choose a * (N - B.card).choose (k - a) := by
  sorry

/-- **The panel's adversarial count is hypergeometric (Proposition 7.7, `h(a)`).** Averaged over the `k`-sets of
`N` seats drawn uniformly, a function `G` of the number of seats of `B` on the panel has mean
`Σ_{a ≤ k} h(a)·G(a)`, with `h` taken at `A = |B|`. -/
theorem thr_avg_eq {N : ℕ} (B : Finset (Fin N)) (k : ℕ) (hk : k ≤ N) (G : ℕ → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, G (S ∩ B).card) / (N.choose k : ℝ) =
      ∑ a ∈ Finset.range (k + 1), hyp N B.card k a * G a := by
  sorry

/-- **Relabelling raises the count (Proposition 7.7, proof of (a)).** With `A' ≤ A` adversarial seats in the pool,
the mean over the uniform draw of a function `G` of the adversarial count, `G` not falling on `[0, k]`, is at most
its mean `Σ_a h(a)·G(a)` when exactly `A` of the `N` seats are the adversary's. -/
theorem thr_avg_le {N : ℕ} (Adv : Finset (Fin N)) (A k : ℕ) (hA : Adv.card ≤ A) (hAN : A ≤ N) (hk : k ≤ N)
    (G : ℕ → ℝ) (hG : ∀ a b, a ≤ b → b ≤ k → G a ≤ G b) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, G (S ∩ Adv).card) / (N.choose k : ℝ) ≤
      ∑ a ∈ Finset.range (k + 1), hyp N A k a * G a := by
  sorry

/-- (definition) The chance that a panel `S` acts on an attempt outside a blind round when it acts on `k − r` passes:
its adversarial seats `S ∩ Adv` all pass, and its honest seats `S \ Adv` pass independently, the `i`-th with chance
`p i`, so at least `k − r − |S ∩ Adv|` of them must pass (`thrTail_eq_indep`: the chance under `indepLaw`). -/
noncomputable def thrPanelPass {N : ℕ} (k r : ℕ) (Adv S : Finset (Fin N)) (p : Fin N → ℝ) : ℝ :=
  thrTail (S \ Adv).card (fun i => p ((S \ Adv).equivFin.symm i)) ((k : ℤ) - r - (S ∩ Adv).card)

/-- (definition) The chance that an attempt passes a panel of `k` drawn uniformly without replacement that acts on
`k − r` passes: round states `ω` with weights `w ω`, a blind round passing every attempt, and otherwise the panel
`S` acting with chance `thrPanelPass`, honest seats passing with chances `p ω S` given the state and the panel. -/
noncomputable def thrEscape {Ω : Type*} [Fintype Ω] (N k r : ℕ) (w : Ω → ℝ) (blind : Ω → Bool)
    (Adv : Ω → Finset (Fin N)) (p : Ω → Finset (Fin N) → Fin N → ℝ) : ℝ :=
  ∑ ω, w ω * (if blind ω = true then 1 else
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, thrPanelPass k r (Adv ω) S (p ω S)) / (N.choose k : ℝ))

/-- **Proposition 7.7(a) (a panel that acts on `k − r` of `k`).** Let a panel of `k ≤ N` seats be drawn uniformly
without replacement from `N` eligible seats, independently of the request, at most `A ≤ N` of them the adversary's in
every round state, and let it act when at least `k − r` of its seats pass. Adversarial seats pass every attempt of
their side; a round is blind (every seat passes) with chance at most `s`; outside blind rounds, given the state and
the panel, honest seats pass independently, each with chance at most `t ≤ 1`. Then an attempt passes with chance at
most `s + (1 − s)·Σ_{a ≤ k} h(a)·B_{k − a}(t, k − r − a)`. -/
theorem thr_escape_le {Ω : Type*} [Fintype Ω] (N A k r : ℕ) (w : Ω → ℝ) (blind : Ω → Bool)
    (Adv : Ω → Finset (Fin N)) (p : Ω → Finset (Fin N) → Fin N → ℝ) (s t : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hs : ∑ ω, w ω * (if blind ω = true then 1 else 0) ≤ s)
    (hA : ∀ ω, (Adv ω).card ≤ A) (hAN : A ≤ N) (hk : k ≤ N)
    (hp0 : ∀ ω S i, 0 ≤ p ω S i) (hpt : ∀ ω S i, p ω S i ≤ t) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    thrEscape N k r w blind Adv p ≤
      s + (1 - s) * ∑ a ∈ Finset.range (k + 1), hyp N A k a * binTail (k - a) t ((k : ℤ) - r - a) := by
  sorry

/-- (definition) The chance that a panel `S` refuses an honest request when it acts on `k − r` passes: its honest seats
`S \ Adv` refuse independently, the `i`-th with chance `q i`, and its adversarial seats refuse as they choose, `adv ω`
of them when the honest refusals are `ω` (any rule, even one that sees the honest votes); the request is refused when
at least `r + 1` seats refuse. -/
noncomputable def thrPanelRefuse {N : ℕ} (r : ℕ) (Adv S : Finset (Fin N)) (q : Fin N → ℝ)
    (adv : (Fin (S \ Adv).card → Bool) → ℕ) : ℝ :=
  ∑ ω, indepLaw (fun i => q ((S \ Adv).equivFin.symm i)) ω *
    (if (r : ℤ) + 1 ≤ thrCount ω + (adv ω : ℤ) then 1 else 0)

/-- **Proposition 7.7(b), first bound.** Under the premises of (a), with honest seats refusing an honest request
independently, each with chance at most `f ≤ 1`, and adversarial seats refusing as they choose (at most all of
them), an honest request is refused with chance at most `Σ_{a ≤ k} h(a)·B_{k − a}(f, r + 1 − a)`. -/
theorem thr_refusal_le {Ω : Type*} [Fintype Ω] (N A k r : ℕ) (w : Ω → ℝ) (Adv : Ω → Finset (Fin N))
    (q : Ω → Finset (Fin N) → Fin N → ℝ)
    (adv : ∀ (ω : Ω) (S : Finset (Fin N)), (Fin (S \ Adv ω).card → Bool) → ℕ) (f : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (hA : ∀ ω, (Adv ω).card ≤ A) (hAN : A ≤ N) (hk : k ≤ N)
    (hq0 : ∀ ω S i, 0 ≤ q ω S i) (hqf : ∀ ω S i, q ω S i ≤ f) (f0 : 0 ≤ f) (f1 : f ≤ 1)
    (hadv : ∀ ω S v, adv ω S v ≤ (S ∩ Adv ω).card) :
    ∑ ω, w ω * ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        thrPanelRefuse r (Adv ω) S (q ω S) (adv ω S)) / (N.choose k : ℝ)) ≤
      ∑ a ∈ Finset.range (k + 1), hyp N A k a * binTail (k - a) f ((r : ℤ) + 1 - a) := by
  sorry

/-- **Proposition 7.7(c).** At `r = 0` the bound of (a) is `s + (1 − s)·Σ_{a ≤ k} h(a)·t^(k − a)`, the chance for a
unanimous panel under the same premise: `B_{k − a}(t, k − a) = t^(k − a)`. -/
theorem thr_unanimous (N A k : ℕ) (s t : ℝ) :
    s + (1 - s) * ∑ a ∈ Finset.range (k + 1), hyp N A k a * binTail (k - a) t ((k : ℤ) - ((0 : ℕ) : ℤ) - a) =
      s + (1 - s) * ∑ a ∈ Finset.range (k + 1), hyp N A k a * t ^ (k - a) := by
  sorry

/-- **Proposition 7.7(b), Markov's bound.** Let the refusals of all `N` seats on an honest request have any joint
law `μ` (no independence), each seat outside `Adv` refusing with chance at most `f ≤ 1` and the seats of `Adv`, at most
`A ≤ N` of them, as they choose, and let a panel of `1 ≤ k ≤ N` seats be drawn uniformly without replacement,
independently of the refusals. Then the panel has at least `r + 1` refusals with chance at most `k·f_A/(r + 1)`,
`f_A = A/N + (1 − A/N)·f`. -/
theorem thr_refusal_markov (N A k r : ℕ) (Adv : Finset (Fin N)) (μ : (Fin N → Bool) → ℝ) (f : ℝ)
    (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (hf : ∀ i ∉ Adv, ∑ σ, μ σ * (if σ i = true then 1 else 0) ≤ f) (f1 : f ≤ 1)
    (hA : Adv.card ≤ A) (hAN : A ≤ N) (hk1 : 1 ≤ k) (hk : k ≤ N) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∑ σ, μ σ *
        (if r + 1 ≤ (S.filter (fun i => σ i = true)).card then 1 else 0)) / (N.choose k : ℝ) ≤
      (k : ℝ) * ((A : ℝ) / N + (1 - (A : ℝ) / N) * f) / (r + 1) := by
  sorry

/-! ### Closed forms and the worked numbers of Section 12's pool -/

/-- (definition) The binomial point chance `C(n, j)·t^j·(1 − t)^(n − j)`. -/
noncomputable def binPt (n : ℕ) (t : ℝ) (j : ℕ) : ℝ := (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j)

/-- (definition) The closed form `Σ_{x ≤ j ≤ n} C(n, j)·t^j·(1 − t)^(n − j)`. -/
noncomputable def btC (n : ℕ) (t : ℝ) (x : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), if x ≤ (j : ℤ) then binPt n t j else 0

/-- **The closed form of `B_n(t, x)`.** `B_n(t, x) = Σ_{x ≤ j ≤ n} C(n, j)·t^j·(1 − t)^(n − j)`. -/
theorem binTail_eq_btC (t : ℝ) : ∀ (n : ℕ) (x : ℤ), binTail n t x = btC n t x := by
  sorry

/-- (definition) The numerator, in whole numbers, of `Σ_{a ≤ k} h(a)·B_{k − a}(1/d, m(a))` over
`C(N, k)·d^k`. -/
def thrNum (N A k d : ℕ) (m : ℕ → ℤ) : ℕ :=
  ∑ a ∈ Finset.range (k + 1), A.choose a * (N - A).choose (k - a) * d ^ a *
    ∑ j ∈ Finset.range (k - a + 1), if m a ≤ (j : ℤ) then (k - a).choose j * (d - 1) ^ (k - a - j) else 0

/-- (definition) The bound of Proposition 7.7(a): `s + (1 − s)·Σ_{a ≤ k} h(a)·B_{k − a}(t, k − r − a)`. -/
noncomputable def thrBound (N A k r : ℕ) (s t : ℝ) : ℝ :=
  s + (1 - s) * ∑ a ∈ Finset.range (k + 1), hyp N A k a * binTail (k - a) t ((k : ℤ) - r - a)

/-- (definition) The first bound of Proposition 7.7(b): `Σ_{a ≤ k} h(a)·B_{k − a}(f, r + 1 − a)`. -/
noncomputable def thrRefBound (N A k r : ℕ) (f : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (k + 1), hyp N A k a * binTail (k - a) f ((r : ℤ) + 1 - a)

/-- (helper) A sum over `0, …, n − 1` by plain recursion, for evaluation in the kernel. -/
def thrSumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => thrSumTo f n + f n

/-- (helper) `C(n, k)` as `n(n − 1)⋯(n − k + 1)/k!`, for evaluation in the kernel. -/
def thrChoose (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- (helper) `thrNum` written for evaluation in the kernel. -/
def thrNumC (N A k d : ℕ) (m : ℕ → ℤ) : ℕ :=
  thrSumTo (fun a => thrChoose A a * thrChoose (N - A) (k - a) * d ^ a *
    thrSumTo (fun j => if m a ≤ (j : ℤ) then thrChoose (k - a) j * (d - 1) ^ (k - a - j) else 0) (k - a + 1))
    (k + 1)

/-- **Worked numbers after Proposition 7.7, a panel of `50` acting when `28` pass (escape, from below).** In Section
12's pool (`32` of `95` seats the adversary's, `t = 1/10`, `s = 1/100`), the bound of (a) at `k = 50`, `r = 22` is at
least `0.01355`. -/
theorem worked_thr_fifty_escape_ge : (1355 / 100000 : ℝ) ≤ thrBound 95 32 50 22 (1 / 100) (1 / 10) := by
  sorry

set_option maxRecDepth 100000 in
/-- **The same, from above: below `0.01365`** (the paper prints `0.0136`; the value is `0.013628…`). -/
theorem worked_thr_fifty_escape_lt : thrBound 95 32 50 22 (1 / 100) (1 / 10) < 1365 / 100000 := by
  sorry

/-- **The panel of `50` acting when `28` pass refuses about `1.1%` (Proposition 7.7(b), first bound):** with
`f = 1/100`, the bound lies in `[0.0105, 0.0115)` (the value is `0.011443…`). -/
theorem worked_thr_fifty_refusal : (105 / 10000 : ℝ) ≤ thrRefBound 95 32 50 22 (1 / 100) ∧
    thrRefBound 95 32 50 22 (1 / 100) < 115 / 10000 := by
  sorry

/-- **A panel of `60` acting when `32` pass (escape):** the bound of (a) at `k = 60`, `r = 28` lies in
`[0.01455, 0.01465)` (printed `0.0146`; the value is `0.014585…`). -/
theorem worked_thr_sixty_escape : (1455 / 100000 : ℝ) ≤ thrBound 95 32 60 28 (1 / 100) (1 / 10) ∧
    thrBound 95 32 60 28 (1 / 100) (1 / 10) < 1465 / 100000 := by
  sorry

/-- **A panel of `60` acting when `32` pass refuses about `0.02%`:** the first bound of (b) lies in
`[0.00015, 0.00025)` (the value is `0.000214…`). -/
theorem worked_thr_sixty_refusal : (15 / 100000 : ℝ) ≤ thrRefBound 95 32 60 28 (1 / 100) ∧
    thrRefBound 95 32 60 28 (1 / 100) < 25 / 100000 := by
  sorry

/-- **The unanimous panel needs six seats (Proposition 7.7(c) in Section 12's pool):** at `r = 0` the bound is below
the target `0.015` at `k = 6` and above it at every `k` from `1` to `5`. -/
theorem worked_thr_unanimous_six : thrBound 95 32 6 0 (1 / 100) (1 / 10) < 15 / 1000 ∧
    (∀ k ∈ Finset.Icc 1 5, (15 / 1000 : ℝ) < thrBound 95 32 k 0 (1 / 100) (1 / 10)) := by
  sorry

/-- **The unanimous panel of six refuses `92.6%` of honest requests (Proposition 7.7(b) at `r = 0`):** the bound
lies in `[0.9255, 0.9265)` (the value is `0.926397…`). -/
theorem worked_thr_unanimous_refusal : (9255 / 10000 : ℝ) ≤ thrRefBound 95 32 6 0 (1 / 100) ∧
    thrRefBound 95 32 6 0 (1 / 100) < 9265 / 10000 := by
  sorry

/-- **Markov's bound at the panel of `50` (Proposition 7.7(b), second bound):** `k·f_A/(r + 1)` with `k = 50`,
`r = 22`, `f_A = 32/95 + (1 − 32/95)/100` lies in `[0.745, 0.755)` (printed `0.75`). -/
theorem worked_thr_markov_fifty :
    (745 / 1000 : ℝ) ≤ (50 : ℝ) * ((32 : ℝ) / 95 + (1 - (32 : ℝ) / 95) * (1 / 100)) / (22 + 1) ∧
      (50 : ℝ) * ((32 : ℝ) / 95 + (1 - (32 : ℝ) / 95) * (1 / 100)) / (22 + 1) < 755 / 1000 := by
  sorry

/-- **The blind part of the simple moment bound (after Proposition 7.7).** For `r ≤ k`,
`Σ_{a ≤ k − r} C(k, a)·q^a·C(k − a, r)·(1 − q)^(k − r − a) = C(k, r)`: with `π_m ≥ s(1 − q)^m` the moment bound
`C(h, m)·θ_m` charges blind rounds `s·C(k, r)`. -/
theorem thr_blind_identity (k r : ℕ) (q : ℝ) (hr : r ≤ k) :
    ∑ a ∈ Finset.range (k - r + 1), (k.choose a : ℝ) * q ^ a * ((k - a).choose r : ℝ) * (1 - q) ^ (k - r - a) =
      (k.choose r : ℝ) := by
  sorry

/-- **No `k − r` of `k` panel is certified by the simple moment bound at `s = 1/100` (after Proposition 7.7).**
For `1 ≤ r < k`, `C(k, r) ≥ 2`, so the blind part `s·C(k, r) ≥ 2/100` exceeds the target `15/1000`. -/
theorem thr_blind_part_above (k r : ℕ) (h1 : 1 ≤ r) (hrk : r < k) :
    (15 / 1000 : ℝ) < (1 / 100) * (k.choose r : ℝ) := by
  sorry

end Veil.Panels3

/-! ## Part P721 -/

namespace Veil.Panels3

open Veil

/-! ### Proposition 7.8 (a seat's rate on planted legitimate requests)

Model. A seat sees a stream of requests, a process `P : Process α` of `Veil.Ledger` on a finite alphabet of outcomes,
a history listing the outcomes newest first. `plant h x` says that the request extending `h` by `x` is a planted
legitimate request; `refuse h x` that the seat refuses it. The test process `seatM` moves only on plants, by the factor
`1 + λ(X − f̄)` with `X = 1` for a refusal. In part (c) the outcome is a pair `(z, o)`: `z` whether the request is a
plant, `o` everything the seat observes before it decides, and the seat's decision `W h o` reads only the past and `o`. -/

section Seat

variable {α : Type}

/-- (definition) The seat's test process along a history (newest outcome first): it starts at `1` and is multiplied,
at each plant, by `1 + λ(X − f̄)`, with `X = 1` if the seat refuses the plant and `0` otherwise; a request that is not a
plant leaves it unchanged. -/
noncomputable def seatM (lam fbar : ℝ) (plant refuse : List α → α → Bool) : List α → ℝ
  | [] => 1
  | x :: h => seatM lam fbar plant refuse h *
      (if plant h x then 1 + lam * ((if refuse h x then 1 else 0) - fbar) else 1)

/-- (definition) The number of plants along a history. -/
def seatPlants (plant : List α → α → Bool) : List α → ℕ
  | [] => 0
  | x :: h => seatPlants plant h + (if plant h x then 1 else 0)

/-- (definition) The number of plants the seat refused along a history. -/
def seatPlantsRefused (plant refuse : List α → α → Bool) : List α → ℕ
  | [] => 0
  | x :: h => seatPlantsRefused plant refuse h + (if plant h x && refuse h x then 1 else 0)

/-- (definition) The number of requests, plants or not, the seat refused along a history. -/
def seatRefused (refuse : List α → α → Bool) : List α → ℕ
  | [] => 0
  | x :: h => seatRefused refuse h + (if refuse h x then 1 else 0)

/-- (definition) `ℓ₀ = −ln(1 − λf̄)`. -/
noncomputable def seatL0 (lam fbar : ℝ) : ℝ := -Real.log (1 - lam * fbar)

/-- (definition) `ℓ₁ = ln((1 + λ(1 − f̄))/(1 − λf̄))`. -/
noncomputable def seatL1 (lam fbar : ℝ) : ℝ := Real.log ((1 + lam * (1 - fbar)) / (1 - lam * fbar))

/-- **Proposition 7.8(a) (a seat's rate on planted legitimate requests).** Let `λ ≥ 0` with `λf̄ < 1` and
`0 < ε_S`, and let the seat, given the past, refuse a plant with chance at most `f̄`: at every reachable history the
chance of a plant that it refuses is at most `f̄` times the chance of a plant. Then the chance that its test process
`M` reaches `1/ε_S` within `n` requests, that is, that it fails, is at most `ε_S`, for every `n`. -/
theorem seat_fail_le [Fintype α] (P : Process α) (plant refuse : List α → α → Bool) (lam fbar eps : ℝ) (hlam : 0 ≤ lam)
    (hlf : lam * fbar < 1) (heps : 0 < eps)
    (hrate : ∀ h, Reach P h → ∑ x, P.law h x * (if plant h x && refuse h x then 1 else 0) ≤
      fbar * ∑ x, P.law h x * (if plant h x then 1 else 0)) (n : ℕ) :
    harmWithin P (fun h x => decide (1 / eps ≤ seatM lam fbar plant refuse (x :: h))) n [] ≤ eps := by
  sorry

/-- **Proposition 7.8(b), the count.** Let `λ > 0` and `λf̄ < 1`. If, after `n` plants of which it refused
`R`, the seat's test process `(1 + λ(1 − f̄))^R·(1 − λf̄)^(n − R)` is below `1/ε_S`, then
`R ≤ (ln(1/ε_S) + n·ℓ₀)/ℓ₁`. -/
theorem seat_refusals_le (lam fbar eps : ℝ) (hlam : 0 < lam) (hlf : lam * fbar < 1) (n R : ℕ)
    (hR : R ≤ n) (hM : (1 + lam * (1 - fbar)) ^ R * (1 - lam * fbar) ^ (n - R) < 1 / eps) :
    (R : ℝ) ≤ (Real.log (1 / eps) + n * seatL0 lam fbar) / seatL1 lam fbar := by
  sorry

/-- **Proposition 7.8(b), on the stream.** Whatever the seat's conduct, at a history at which it has not failed
(its test process is below `1/ε_S`) the plants it refused are at most `(ln(1/ε_S) + n·ℓ₀)/ℓ₁`, `n` the plants seen. -/
theorem seat_unfailed_le (plant refuse : List α → α → Bool) (lam fbar eps : ℝ) (hlam : 0 < lam)
    (hlf : lam * fbar < 1) (h : List α) (hM : seatM lam fbar plant refuse h < 1 / eps) :
    (seatPlantsRefused plant refuse h : ℝ) ≤
      (Real.log (1 / eps) + seatPlants plant h * seatL0 lam fbar) / seatL1 lam fbar := by
  sorry

/-! #### Part (c): optional stopping on the tree -/

/-- (definition) The expected value of `F` at the time the seat stops being counted: from history `h`, the process
runs until `stop` holds or `n` more requests have been seen, and `F` is read at that history. `stop` is fixed by what
has happened, as a stopping time is. -/
noncomputable def seatTerm [Fintype α] (P : Process α) (stop : List α → Bool) (F : List α → ℝ) : ℕ → List α → ℝ
  | 0, h => F h
  | n + 1, h => if stop h then F h else ∑ x, P.law h x * seatTerm P stop F n (x :: h)

end Seat

section SeatStream

variable {β : Type} [Fintype β]

/-- (definition) In part (c) an outcome is `(z, o)`: `z` says the request is a plant. -/
def reqPlant : List (Bool × β) → Bool × β → Bool := fun _ x => x.1

/-- (definition) The seat's decision reads only the past and what it observes, `o`: `W h o = true` is a refusal. -/
def reqRefuse (W : List (Bool × β) → β → Bool) : List (Bool × β) → Bool × β → Bool := fun h x => W h x.2

/-- **Proposition 7.8(c), the ratio.** Let each request be a plant with chance `ψ ∈ (0, 1]` given the past,
independently of what the seat observes before it decides (`hind`), and let the seat decide on the past and what it
observes. Up to any stopping rule `stop` within a horizon of `n` requests, the expected number of honest requests it
refuses is `(1 − ψ)/ψ` times the expected number of plants it refuses. -/
theorem seat_honest_ratio (P : Process (Bool × β)) (W : List (Bool × β) → β → Bool) (ψ : ℝ) (hψ : 0 < ψ)
    (hind : ∀ h o, P.law h (true, o) = ψ * (P.law h (true, o) + P.law h (false, o)))
    (stop : List (Bool × β) → Bool) (n : ℕ) :
    seatTerm P stop (fun h => 1 * (seatRefused (reqRefuse W) h : ℝ) + (-1) * (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ)) n [] =
      (1 - ψ) / ψ * seatTerm P stop (fun h => (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ)) n [] := by
  sorry

/-- **Proposition 7.8(c), the bound.** Under the premises of `seat_honest_ratio`, let `λ > 0`, `0 ≤ f̄`, `λf̄ < 1`,
`0 < ε_S ≤ 1`, `ψ ≤ 1`, and let the count stop no later than the seat's failure: `stop` holds at every history at
which the test process has reached `1/ε_S`. Then within a horizon of `n` requests the expected number of honest
requests the seat refuses is at most `(1 − ψ)(ℓ₀/ℓ₁)n + ((1 − ψ)/ψ)(1 + ln(1/ε_S)/ℓ₁)`. -/
theorem seat_honest_le (P : Process (Bool × β)) (W : List (Bool × β) → β → Bool) (ψ lam fbar eps : ℝ)
    (hψ0 : 0 < ψ) (hψ1 : ψ ≤ 1) (hlam : 0 < lam) (hf0 : 0 ≤ fbar) (hlf : lam * fbar < 1) (heps0 : 0 < eps)
    (heps1 : eps ≤ 1) (hind : ∀ h o, P.law h (true, o) = ψ * (P.law h (true, o) + P.law h (false, o)))
    (stop : List (Bool × β) → Bool)
    (hstop : ∀ h, 1 / eps ≤ seatM lam fbar reqPlant (reqRefuse W) h → stop h = true) (n : ℕ) :
    seatTerm P stop (fun h => 1 * (seatRefused (reqRefuse W) h : ℝ) + (-1) * (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ)) n [] ≤
      (1 - ψ) * (seatL0 lam fbar / seatL1 lam fbar) * n +
        (1 - ψ) / ψ * (1 + Real.log (1 / eps) / seatL1 lam fbar) := by
  sorry

end SeatStream

/-! ### Worked numbers around Proposition 7.8 (`examples/seat_tests.py`) -/

/-- **Worked numbers, "A seat's own rate" (Section 7).** In Section 12's pool, `32` of `95` seats the adversary's, an
adversarial seat sits on a panel of six with chance `1 − C(63,6)/C(95,6)`, printed `0.922`, and `1 − (63/95)^6`,
printed `0.915`, for independent draws. At seven seats, with honest seats refusing `1/100` independently, an honest
request is refused with chance `1 − (C(63,7)/C(95,7))·(99/100)^7`, printed `0.953`. -/
theorem worked_seat_vetoes :
    (0.9215 : ℝ) ≤ 1 - (Nat.choose 63 6 : ℝ) / Nat.choose 95 6 ∧ 1 - (Nat.choose 63 6 : ℝ) / Nat.choose 95 6 < 0.9225 ∧
    (0.9145 : ℝ) ≤ 1 - (63 / 95 : ℝ) ^ 6 ∧ 1 - (63 / 95 : ℝ) ^ 6 < 0.9155 ∧
    (0.9525 : ℝ) ≤ 1 - (Nat.choose 63 7 : ℝ) / Nat.choose 95 7 * (1 - 1 / 100) ^ 7 ∧
    1 - (Nat.choose 63 7 : ℝ) / Nat.choose 95 7 * (1 - 1 / 100) ^ 7 < 0.9535 := by
  sorry

/-- **Worked numbers after Proposition 7.8.** With `f̄ = 2/100`, `λ = 1`, `ε_S = 1/1000`: the long-run rate
`ℓ₀/ℓ₁` (printed `2.9%`) lies in `[0.02872, 0.02873)`; the first burst `ln(1/ε_S)/ℓ₁` (printed `9.9`) in
`[9.8215, 9.8225)`; at seven seats of Section 12's pool, with honest seats refusing `1/100`, the union bound
`7·((32/95)·ℓ₀/ℓ₁ + (1 − 32/95)/100)` (printed `0.115`) in `[0.1141, 0.1142)`; and at `ψ = 1/10` the one-time burst
`((1 − ψ)/ψ)(1 + ln(1/ε_S)/ℓ₁)` (printed `98`) in `[97.39, 97.41)`. The paper prints each as a bound, rounded up. -/
theorem worked_seat_rate :
    (0.02872 : ℝ) ≤ seatL0 1 (2 / 100) / seatL1 1 (2 / 100) ∧ seatL0 1 (2 / 100) / seatL1 1 (2 / 100) < 0.02873 ∧
    (9.8215 : ℝ) ≤ Real.log (1 / (1 / 1000)) / seatL1 1 (2 / 100) ∧
    Real.log (1 / (1 / 1000)) / seatL1 1 (2 / 100) < 9.8225 ∧
    (0.1141 : ℝ) ≤ 7 * (32 / 95 * (seatL0 1 (2 / 100) / seatL1 1 (2 / 100)) + (1 - 32 / 95) * (1 / 100)) ∧
    7 * (32 / 95 * (seatL0 1 (2 / 100) / seatL1 1 (2 / 100)) + (1 - 32 / 95) * (1 / 100)) < 0.1142 ∧
    (97.39 : ℝ) ≤ (1 - 1 / 10) / (1 / 10) * (1 + Real.log (1 / (1 / 1000)) / seatL1 1 (2 / 100)) ∧
    (1 - 1 / 10) / (1 / 10) * (1 + Real.log (1 / (1 / 1000)) / seatL1 1 (2 / 100)) < 97.41 := by
  sorry

end Veil.Panels3

/-! ## Part P717 -/

namespace Veil.Panels3
open Filter Topology

/-! ## Proposition 7.13 (authorizers who know the panel) -/

/-- (definition) `P_k = (1 − r·k^(−η))^k`: the chance that all `k` authorizers pass a deliberate attempt outside blind
rounds when an honest authorizer that knows `k` sit catches it with chance `d·k^(−η)` and `r = (1 − q)·d`. -/
noncomputable def knowPass (r η : ℝ) (k : ℕ) : ℝ := (1 - r * (k : ℝ) ^ (-η)) ^ k

/-- (definition) The escape chance `s + (1 − s)·P_k`, a blind round of chance `s` passing every authorizer. -/
noncomputable def knowEscape (s r η : ℝ) (k : ℕ) : ℝ := s + (1 - s) * knowPass r η k

/-- **Proposition 7.13, one authorizer.** An authorizer that is the adversary's with chance `q` and otherwise catches
with chance `d·k^(−η)` passes with chance `q + (1 − q)(1 − d·k^(−η)) = 1 − r·k^(−η)`, `r = (1 − q)d`; with independence
outside blind rounds, `k` of them all pass with chance `∏ (1 − r·k^(−η)) = P_k`. -/
theorem know_one_pass (q d η : ℝ) (k : ℕ) :
    q + (1 - q) * (1 - d * (k : ℝ) ^ (-η)) = 1 - (1 - q) * d * (k : ℝ) ^ (-η) ∧
      ∏ _i : Fin k, (1 - (1 - q) * d * (k : ℝ) ^ (-η)) = knowPass ((1 - q) * d) η k := by
  sorry

/-- **Proposition 7.13(a).** If `η < 1` (with `0 < r < 1`, `η ≥ 0`), `P_k → 0` as `k` grows. -/
theorem know_tendsto_zero (r η : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    Tendsto (knowPass r η) atTop (𝓝 0) := by
  sorry

/-- **Proposition 7.13(c).** If `η > 1` (with `0 ≤ r < 1`), `P_k → 1` as `k` grows. -/
theorem know_tendsto_one (r η : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hη1 : 1 < η) :
    Tendsto (knowPass r η) atTop (𝓝 1) := by
  sorry

/-- **Proposition 7.13(b).** If `η = 1` (with `0 < r < 1`), `P_k` rises strictly with `k`: `P_k < P_(k+1)` for
every `k ≥ 1`. -/
theorem know_strict_mono (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) (hk : 1 ≤ k) :
    knowPass r 1 k < knowPass r 1 (k + 1) := by
  sorry

/-- **Proposition 7.13(b), the limit.** If `η = 1`, `P_k → e^(−r)`. -/
theorem know_tendsto_exp (r : ℝ) : Tendsto (knowPass r 1) atTop (𝓝 (Real.exp (-r))) := by
  sorry

/-- **Proposition 7.13(b), the escape chance.** If `η = 1`, `0 < r < 1` and `s < 1`, every added authorizer raises the
escape chance `s + (1 − s)·P_k`, which tends to `s + (1 − s)·e^(−r)`. -/
theorem know_escape_rises (s r : ℝ) (hs : s < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ k : ℕ, 1 ≤ k → knowEscape s r 1 k < knowEscape s r 1 (k + 1)) ∧
      Tendsto (knowEscape s r 1) atTop (𝓝 (s + (1 - s) * Real.exp (-r))) := by
  sorry

/-- **Proposition 7.13, `η ≥ 1`: one authorizer is best.** For `η ≥ 1`, `0 < r < 1` and `s ≤ 1`, no panel of
`k ≥ 1` authorizers has a smaller escape chance than one authorizer, `s + (1 − s)(1 − r)`. -/
theorem know_one_best (s r η : ℝ) (hs : s ≤ 1) (hr0 : 0 < r) (hr1 : r < 1) (hη : 1 ≤ η) (k : ℕ) (hk : 1 ≤ k) :
    knowEscape s r η 1 ≤ knowEscape s r η k := by
  sorry

/-! ### The worked numbers (`examples/panel_size.py`): `s = 1/100`, `q = 6/100`, `d = 9/10`, so `r = 423/500` -/

/-- **Worked numbers, `η = 0` (Proposition 7.1).** Three authorizers give the escape chance
`1/100 + (99/100)(77/500)³ = 0.013616`, within the target `0.015`; two give `0.0335`, above it. -/
theorem know_worked_eta0 :
    knowEscape (1 / 100) (423 / 500) 0 3 = 1 / 100 + 99 / 100 * (77 / 500) ^ 3 ∧
      (0.0136155 : ℝ) ≤ knowEscape (1 / 100) (423 / 500) 0 3 ∧ knowEscape (1 / 100) (423 / 500) 0 3 < 0.0136165 ∧
      (15 / 1000 : ℝ) < knowEscape (1 / 100) (423 / 500) 0 2 ∧ (15 / 1000 : ℝ) < knowEscape (1 / 100) (423 / 500) 0 1 := by
  sorry

/-- **Worked numbers, `η = 1/4`: the target `0.015` takes eight authorizers.** Every panel of one to seven has escape
chance above `0.015`, and eight meet it. -/
theorem know_worked_quarter :
    (∀ k : ℕ, 1 ≤ k → k ≤ 7 → (15 / 1000 : ℝ) < knowEscape (1 / 100) (423 / 500) (1 / 4) k) ∧
      knowEscape (1 / 100) (423 / 500) (1 / 4) 8 ≤ 15 / 1000 := by
  sorry

/-- **Worked numbers, `η = 1/2`: the target takes `34` authorizers**, and a second authorizer raises the escape chance
from `0.162` to `0.170` before a third lowers it to `0.143`. -/
theorem know_worked_half :
    (∀ k : ℕ, 1 ≤ k → k ≤ 33 → (15 / 1000 : ℝ) < knowEscape (1 / 100) (423 / 500) (1 / 2) k) ∧
      knowEscape (1 / 100) (423 / 500) (1 / 2) 34 ≤ 15 / 1000 ∧
      knowEscape (1 / 100) (423 / 500) (1 / 2) 1 = 16246 / 100000 ∧
      ((0.1695 : ℝ) < knowEscape (1 / 100) (423 / 500) (1 / 2) 2 ∧
        knowEscape (1 / 100) (423 / 500) (1 / 2) 2 ≤ 0.1705) ∧
      ((0.1425 : ℝ) < knowEscape (1 / 100) (423 / 500) (1 / 2) 3 ∧
        knowEscape (1 / 100) (423 / 500) (1 / 2) 3 ≤ 0.1435) := by
  sorry

/-- **Worked numbers, `η = 1`.** Two authorizers give `0.340`; no number of authorizers meets the target `0.015`, one is
best; and the escape chance tends to `s + (1 − s)·e^(−r) = 0.435`. -/
theorem know_worked_one :
    ((0.3395 : ℝ) ≤ knowEscape (1 / 100) (423 / 500) 1 2 ∧ knowEscape (1 / 100) (423 / 500) 1 2 < 0.3405) ∧
      (∀ η : ℝ, 1 ≤ η → ∀ k : ℕ, 1 ≤ k → (15 / 1000 : ℝ) < knowEscape (1 / 100) (423 / 500) η k) ∧
      Tendsto (knowEscape (1 / 100) (423 / 500) 1) atTop
        (𝓝 (1 / 100 + (1 - 1 / 100) * Real.exp (-(423 / 500)))) ∧
      ((0.4345 : ℝ) ≤ 1 / 100 + (1 - 1 / 100) * Real.exp (-(423 / 500)) ∧
        1 / 100 + (1 - 1 / 100) * Real.exp (-(423 / 500)) < 0.4355) := by
  sorry

/-! ## Proposition 7.11 (a seat that fears loss) -/

/-- (definition) `T(W) = (U(W + 1) − U(W − y)) / (U(W + 1) − U(W − x))`: the seat gains `1` when a request it passed
proves sound, loses `x` when it proves harmful, and `y` by refusing; `U` is its utility of wealth `W`. -/
noncomputable def fearT (U : ℝ → ℝ) (W x y : ℝ) : ℝ := (U (W + 1) - U (W - y)) / (U (W + 1) - U (W - x))

/-- **Proposition 7.11(a).** For a utility strictly increasing on a set `S` holding `W − x`, `W − y` and `W + 1`, with
`x > −1`, passing a request found harmful, if passed, with chance `P` is preferred to refusing exactly when
`P < T(W)`. -/
theorem fear_pass_iff (U : ℝ → ℝ) (S : Set ℝ) (hU : StrictMonoOn U S) (W x y P : ℝ) (hx : -1 < x)
    (hxS : W - x ∈ S) (h1S : W + 1 ∈ S) :
    U (W - y) < (1 - P) * U (W + 1) + P * U (W - x) ↔ P < fearT U W x y := by
  sorry

/-- **Proposition 7.11(a), the freeze.** With `P = p₀ + ξ(p₁ − p₀)`, `p₀ ≤ p₁`, the seat passes the request of some
doubt `ξ ∈ [0, 1]` exactly when `p₀ < T(W)`; it freezes (passes none) exactly when `p₀ ≥ T(W)`. -/
theorem fear_freeze_iff (U : ℝ → ℝ) (S : Set ℝ) (hU : StrictMonoOn U S) (W x y p0 p1 : ℝ) (hx : -1 < x)
    (hxS : W - x ∈ S) (h1S : W + 1 ∈ S) (h01 : p0 ≤ p1) :
    ((∃ ξ ∈ Set.Icc (0 : ℝ) 1,
        U (W - y) < (1 - (p0 + ξ * (p1 - p0))) * U (W + 1) + (p0 + ξ * (p1 - p0)) * U (W - x)) ↔
      p0 < fearT U W x y) ∧
    ((¬ ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
        U (W - y) < (1 - (p0 + ξ * (p1 - p0))) * U (W + 1) + (p0 + ξ * (p1 - p0)) * U (W - x)) ↔
      fearT U W x y ≤ p0) := by
  sorry

/-- **Proposition 7.11(b).** For a utility strictly increasing and concave on a set `S` holding `W − x`, `W − y` and
`W + 1`, and `0 ≤ y < x`, `T(W) ≤ (1 + y)/(1 + x)`. -/
theorem fear_T_le (U : ℝ → ℝ) (S : Set ℝ) (hU : StrictMonoOn U S) (hc : ConcaveOn ℝ S U) (W x y : ℝ)
    (hy : 0 ≤ y) (hyx : y < x) (hxS : W - x ∈ S) (hyS : W - y ∈ S) (h1S : W + 1 ∈ S) :
    fearT U W x y ≤ (1 + y) / (1 + x) := by
  sorry

/-- **Proposition 7.11(b), the comparison.** Under the premises of (b), the seat freezes at every `p₀` at which the
seat of Proposition 7.10 does (`p₀ ≥ (1 + y)/(1 + x)`, `Veil.Levers.freeze_iff`); and the risk-neutral seat has
`T = (1 + y)/(1 + x)` exactly. -/
theorem fear_freezes_sooner (U : ℝ → ℝ) (S : Set ℝ) (hU : StrictMonoOn U S) (hc : ConcaveOn ℝ S U)
    (W x y p0 : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hxS : W - x ∈ S) (hyS : W - y ∈ S) (h1S : W + 1 ∈ S)
    (hp : (1 + y) / (1 + x) ≤ p0) :
    fearT U W x y ≤ p0 ∧ fearT id W x y = (1 + y) / (1 + x) := by
  sorry

/-- **Proposition 7.11(b) for logarithmic utility.** `log` is strictly increasing and concave on `(0, ∞)`, so a seat
with wealth `W > x` and `0 ≤ y < x` has `T(W) ≤ (1 + y)/(1 + x)`. -/
theorem fear_log_T_le (W x y : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hW : x < W) :
    fearT Real.log W x y ≤ (1 + y) / (1 + x) := by
  sorry

/-- **Proposition 7.11(c).** Under constant absolute risk aversion, `U(w) = −e^(−aw)` with `a > 0` and `x > −1`,
`T(W) = (e^(ay) − e^(−a)) / (e^(ax) − e^(−a))`, which does not depend on `W`. -/
theorem fear_cara_T (a W x y : ℝ) (ha : 0 < a) (hx : -1 < x) :
    fearT (fun w => -Real.exp (-(a * w))) W x y =
      (Real.exp (a * y) - Real.exp (-a)) / (Real.exp (a * x) - Real.exp (-a)) := by
  sorry

/-- **Proposition 7.11(c), payments.** Under constant absolute risk aversion a payment `v` made on every decision
(`W ↦ W + v`) changes neither the condition nor the doubt that passes: `T(W + v) = T(W)`. -/
theorem fear_cara_payment (a W v x y : ℝ) (ha : 0 < a) (hx : -1 < x) :
    fearT (fun w => -Real.exp (-(a * w))) (W + v) x y = fearT (fun w => -Real.exp (-(a * w))) W x y := by
  sorry

/-! ### The worked numbers (`examples/freeze_risk.py`): `x = 52`, `y = 0` -/

/-- **Worked numbers, constant absolute risk aversion.** With `a = 0.02` for each unit of gain the seat freezes once
`p₀ ≥ T = 0.0107`; with `a = 0.05`, once `p₀ ≥ 0.0039`, so at `p₀ = 1/100` it is frozen. Whatever the wealth. -/
theorem fear_worked_cara (W : ℝ) :
    ((0.01065 : ℝ) ≤ fearT (fun w => -Real.exp (-(1 / 50 * w))) W 52 0 ∧
        fearT (fun w => -Real.exp (-(1 / 50 * w))) W 52 0 < 0.01075) ∧
      ((0.00385 : ℝ) ≤ fearT (fun w => -Real.exp (-(1 / 20 * w))) W 52 0 ∧
        fearT (fun w => -Real.exp (-(1 / 20 * w))) W 52 0 < 0.00395) := by
  sorry

/-- **Worked numbers, the loss at which a seat freezes at `p₀ = 1/100`.** With `a = 0.02` the seat is not frozen at
`x = 54.25` and frozen at `x = 54.35`, so (`T` falling in `x`) the loss at which it freezes is `54.3` to the printed
digit; with `a = 0.05`, not frozen at `35.25` and frozen at `35.35`: `35.3`. -/
theorem fear_worked_loss (W : ℝ) :
    ((1 / 100 : ℝ) < fearT (fun w => -Real.exp (-(1 / 50 * w))) W (217 / 4) 0 ∧
        fearT (fun w => -Real.exp (-(1 / 50 * w))) W (1087 / 20) 0 ≤ 1 / 100) ∧
      ((1 / 100 : ℝ) < fearT (fun w => -Real.exp (-(1 / 20 * w))) W (141 / 4) 0 ∧
        fearT (fun w => -Real.exp (-(1 / 20 * w))) W (707 / 20) 0 ≤ 1 / 100) := by
  sorry

/-- **Worked numbers, logarithmic utility.** A seat with wealth `60` freezes once `p₀ ≥ 0.0081`; a payment of `10` on
every decision raises that to `0.0103`, one of `100` to `0.0156`. -/
theorem fear_worked_log :
    ((0.00805 : ℝ) ≤ fearT Real.log 60 52 0 ∧ fearT Real.log 60 52 0 < 0.00815) ∧
      ((0.01025 : ℝ) ≤ fearT Real.log 70 52 0 ∧ fearT Real.log 70 52 0 < 0.01035) ∧
      ((0.01555 : ℝ) ≤ fearT Real.log 160 52 0 ∧ fearT Real.log 160 52 0 < 0.01565) := by
  sorry

end Veil.Panels3

/-! ## Part P13 -/

namespace Veil.Panels3

open Finset

/-! ## Proposition 12.12 (a hold that lapses) -/

/-- **Proposition 12.12(1)(a), a hold that stands.** A release is an entry with `Q` approvals. If the honest seats
approve no release, every approval is the coalition's, so a coalition `C` whose members approve releases a held party
only if `Q ≤ |C|`. -/
theorem stands_release_le (Q : ℕ) (C approvers : Finset ℕ) (hhon : approvers ⊆ C) (hpass : Q ≤ approvers.card) :
    Q ≤ C.card := by
  sorry

/-- **Proposition 12.12(1)(b), seats lost before the hold was made.** The hold is an entry that `Q` seats approved, and
the release is another; no honest seat approves both. If the `x` lost seats approved neither, at most `N − x − C`
honest seats approve, each one of the two (`a` the release, `b` the hold). Then `2Q − N + x ≤ C`. Where the seats were
lost after the hold was made, `x` is `0` here, and the count is `2Q − N` (`Veil.StandingHold.release_needs`, on sets of
seats). This is `Veil.Levers.silent_conflict_le` with `h = x`. -/
theorem stands_split_le (N Q x C a b : ℤ) (hab : a + b ≤ N - x - C) (ha : Q ≤ C + a) (hb : Q ≤ C + b) :
    2 * Q - N + x ≤ C := by
  sorry

/-- **Proposition 12.12(2), a hold that lapses.** Under lapse a party is released exactly when the upholding fails,
that is when the `N − x − C` seats neither lost nor in the coalition are fewer than `Q`; this holds exactly when
`C ≥ N − Q + 1 − x`. -/
theorem lapse_release_iff (N Q x C : ℤ) : N - x - C < Q ↔ N - Q + 1 - x ≤ C := by
  sorry

/-- **Proposition 12.12(2), on sets of seats.** Seats `range N`; `X` lost, `C` the coalition, disjoint. The
upholding, which needs `Q` approvals from seats neither lost nor in the coalition, fails (and the party is released)
exactly when `|C| ≥ N − Q + 1 − |X|`. -/
theorem lapse_release_iff_sets (N Q : ℕ) (X C : Finset ℕ) (hX : X ⊆ Finset.range N) (hC : C ⊆ Finset.range N)
    (hXC : Disjoint X C) :
    (Finset.range N \ (X ∪ C)).card < Q ↔ (N : ℤ) - Q + 1 - X.card ≤ C.card := by
  sorry

/-- **Proposition 12.12(3), seats lost before the hold was made.** With `Q + x ≤ N`: the count of part 1(b) is the
smaller of part 1's counts (`2Q − N + x ≤ Q`); the lapse count is below it exactly when `2N + 1 < 3Q + 2x`; and each
seat lost before the hold lowers the lapse count by one and raises the count of part 1(b) by one. For seats lost after
the hold that count stays `2Q − N`: `Veil.StandingHold.lapse_below_standing`. -/
theorem lapse_vs_stands (N Q x : ℤ) (hQx : Q + x ≤ N) :
    min Q (2 * Q - N + x) = 2 * Q - N + x ∧
    (N - Q + 1 - x < 2 * Q - N + x ↔ 2 * N + 1 < 3 * Q + 2 * x) ∧
    (N - Q + 1 - (x + 1) = (N - Q + 1 - x) - 1) ∧ (2 * Q - N + (x + 1) = (2 * Q - N + x) + 1) := by
  sorry

/-- **Proposition 12.12(3), the harmful level.** Where `3Q ≥ 2N + 1` (and `Q ≤ N`) the lapse count is `z − x`, with
`z = Veil.harmfulLevel N Q` the harmful level of Proposition 12.6. -/
theorem lapse_harmful_sub (N Q x : ℕ) (hQ : Q ≤ N) (h3 : 2 * N + 1 ≤ 3 * Q) :
    N - Q + 1 - x = Veil.harmfulLevel N Q - x := by
  sorry

/-- **Proposition 12.12(3), the quorum of Proposition 12.11.** With `Q = N − f − x` and `x` seats lost, `f + 1` seats
release every held party under lapse. -/
theorem lapse_design (N f x : ℕ) (h : f + x ≤ N) : N - (N - f - x) + 1 - x = f + 1 := by
  sorry

/-- **Proposition 12.12, the worked numbers** (`examples/relief_deadline.py`). `N = 100`, `Q = 67`: the harmful level
is `34`; with two seats lost, lapse releases from `32` seats (the coalition of `32` releases). A hold that stands needs
`67`, or, where no honest seat that approved it approves the release, `34`, and `36` only if the two seats were lost
before the hold was made; without that rule no count of captured seats bounds a release (Proposition 12.12(1)). With
`31` seats lost, `3` captured seats release under lapse. -/
theorem worked_lapse :
    Veil.harmfulLevel 100 67 = 34 ∧ (100 : ℤ) - 67 + 1 - 2 = 32 ∧ (2 : ℤ) * 67 - 100 + 2 = 36 ∧
    (100 : ℤ) - 67 + 1 - 31 = 3 ∧ (100 - 2 - 32 < (67 : ℤ)) ∧ ¬ (100 - 1 - 32 < (67 : ℤ)) := by
  sorry

/-! ## Proposition 12.13 (inert relief) -/

/-- **Proposition 12.13(1), inert entries.** A state is a pair `(core, rest)`: `core` holds what the certified hazard
`μ` and the eligible actions `elig` are read from (decisions issued, holds, seats, deposits, fallback reserved), and an
inert entry changes only `rest`. After any list of inert entries, conflicting or repeated, taken at any quorum or at
none, the certified hazard of every action and the set of eligible actions are as they were. -/
theorem inert_entries_keep {C I Act : Type*} (μ : C → Act → ℝ) (elig : C → Set Act)
    (entries : List (I → I)) (s : C × I) :
    let s' := entries.foldl (fun t e => (t.1, e t.2)) s
    (∀ a, μ s'.1 a = μ s.1 a) ∧ elig s'.1 = elig s.1 := by
  sorry

/-- **Proposition 12.13(2), the fund.** If identifier `i` is paid at most `r_i ≥ 0` for each round of delay, for
`t_i ≤ d_i` rounds, the fund pays at most `Σ_i r_i d_i` in all, whatever entries are made. -/
theorem fund_le {ι : Type*} (s : Finset ι) (r d t paid : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hpaid : ∀ i ∈ s, paid i ≤ r i * t i) (ht : ∀ i ∈ s, t i ≤ d i) :
    ∑ i ∈ s, paid i ≤ ∑ i ∈ s, r i * d i := by
  sorry

/-- **Proposition 12.13(3), liveness.** Relief beyond the schedule granted by `Q'` of the `N` seats stays live after
any `x` losses, whatever a coalition of `f` withholds, when `Q' + x + f ≤ N` (`Veil.Viability.live_after_loss` with
`Q'` in place of `Q`); and if `x + f ≤ N < Q' + x + f`, some losses and coalition leave fewer than `Q'`
(`Veil.Viability.dead_after_loss`). -/
theorem relief_live_iff (N Q' x f : ℕ) (hxf : x + f ≤ N) :
    (∀ X C : Finset ℕ, X ⊆ Finset.range N → C ⊆ Finset.range N → X.card ≤ x → C.card ≤ f →
      Q' ≤ (Finset.range N \ (X ∪ C)).card) ↔ Q' + x + f ≤ N := by
  sorry

/-- **Proposition 12.13(3), the coalition alone.** A coalition of `f` seats, alone, has `f` approvals, so it grants
relief at quorum `Q'` exactly when `Q' ≤ f`: it grants none alone exactly when `f < Q'`. -/
theorem relief_alone_iff (f Q' : ℕ) (C : Finset ℕ) (hC : C.card = f) :
    (∀ S ⊆ C, ¬ Q' ≤ S.card) ↔ f < Q' := by
  sorry

/-- **Proposition 12.13(3).** Some `Q'` is both out of the coalition's reach alone (`f < Q'`) and live after `x`
losses with the coalition withholding (`Q' + x + f ≤ N`) exactly when `N ≥ 2f + x + 1`; `Q' = N − f − x` attains
it. -/
theorem inert_quorum_exists_iff (N f x : ℕ) :
    ((∃ Q', f < Q' ∧ Q' + x + f ≤ N) ↔ 2 * f + x + 1 ≤ N) ∧
    (2 * f + x + 1 ≤ N → f < N - f - x ∧ (N - f - x) + x + f ≤ N) := by
  sorry

/-- **Proposition 12.13, the worked numbers** (`examples/relief_deadline.py`). Among `100` seats with a coalition of
`32` withholding: `Q' = 51` keeps relief live after `17` losses and not `18`; `Q' = 33` after `35` and not `36`;
`Q = 67` after `1` and not `2`; and each of these quorums is out of the coalition's reach alone. -/
theorem worked_inert :
    (51 + 17 + 32 ≤ 100 ∧ ¬ 51 + 18 + 32 ≤ 100 ∧ 32 < 51) ∧ (33 + 35 + 32 ≤ 100 ∧ ¬ 33 + 36 + 32 ≤ 100 ∧ 32 < 33) ∧
    (67 + 1 + 32 ≤ 100 ∧ ¬ 67 + 2 + 32 ≤ 100 ∧ 32 < 67) := by
  sorry

/-! ## Proposition 12.14 (a step-down) -/

/-- **Proposition 12.14(1)–(2).** With the step-down's reach `y` admitted beside what is outstanding, `O + y ≤ L`, any
use `r ≤ y` of it, none included, leaves the ledger within `L`; a decision that later grants more, of reach `w ≥ 0`,
passes only if it fits beside `y`, which is never handed back. Admission itself is
`Veil.Viability.admit_viable_iff`. -/
theorem stepdown_within (O y r w L : ℝ) (hadm : O + y ≤ L) (hr : r ≤ y) :
    O + r ≤ L ∧ (O + y + w ≤ L → 0 ≤ w → O + y ≤ L) := by
  sorry

/-- **Proposition 12.14, the cost.** `n` holds, each reserving the reach `y` and using `used i ≤ y`, charge at most
`n·y`, used or not. -/
theorem stepdown_cost (n : ℕ) (y : ℝ) (used : Fin n → ℝ) (hu : ∀ i, used i ≤ y) :
    ∑ i, used i ≤ n * y := by
  sorry

/-- **Proposition 12.14, the worked numbers** (`examples/relief_deadline.py`). With `γ = 1/1000`, `s = 1/100`,
`ρ_A = 77/500`: `ῑ` is `0.0335` at two authorizers and `0.0106` at four; at an exposure of `1/10` a round and the
record `u = 10⁻⁵`, four authorizers cost `γῑ_4/10 + u/10` a round and the reach over `5` rounds is `1.03 × 10⁻⁵`; it
fits in `1.5 × 10⁻⁵` once and not twice; twenty holds spend `2.06 × 10⁻⁴`, `2.3%` of `9 × 10⁻³`. -/
theorem worked_stepdown :
    let ι2 : ℚ := 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2
    let ι4 : ℚ := 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 4
    let y : ℚ := 5 * ((1 / 1000) * ι4 * (1 / 10) + (1 / 10 ^ 5) * (1 / 10))
    (0.03345 ≤ ι2 ∧ ι2 < 0.03355) ∧ (0.01055 ≤ ι4 ∧ ι4 < 0.01065) ∧
    (1.025e-5 ≤ y ∧ y < 1.035e-5) ∧ y ≤ 1.5e-5 ∧ ¬ 2 * y ≤ 1.5e-5 ∧
    (2.055e-4 ≤ 20 * y ∧ 20 * y < 2.065e-4) ∧ (0.0225 ≤ 20 * y / 9e-3 ∧ 20 * y / 9e-3 < 0.0235) := by
  sorry

/-! ## Proposition 12.15 (standby seats) -/

/-- **Proposition 12.15(1).** With `a` of the `x` silent seats replaced by standbys outside the coalition of `f`
that withholds, the seats that approve are `N − f − x + a`, so an entry passes exactly when `Q + x + f ≤ N + a`; with
every lost seat replaced (`a = x`) the coalition blocks exactly when `f ≥ N − Q + 1`, whatever `x`. -/
theorem standby_live_iff (N Q f x a : ℕ) (hfx : f + x ≤ N) (hQ : Q ≤ N) :
    (Q ≤ N - f - x + a ↔ Q + x + f ≤ N + a) ∧ (N - f - x + x < Q ↔ N - Q + 1 ≤ f) := by
  sorry

/-- **Proposition 12.15(1), on sets of seats.** Seats `range N`; the coalition `C` withholds, the lost seats `X` are
disjoint from it, and the standbys `S` (outside the coalition) take the places of some lost seats (`S ⊆ X`): the
seats approving are those outside `C`, less the lost ones not replaced, `N − |C| − |X| + |S|` of them. -/
theorem standby_approvers_card (N : ℕ) (C X S : Finset ℕ) (hC : C ⊆ Finset.range N) (hX : X ⊆ Finset.range N)
    (hXC : Disjoint X C) (hSX : S ⊆ X) :
    ((Finset.range N \ C) \ (X \ S)).card + X.card + C.card = N + S.card := by
  sorry

/-- **Proposition 12.15(2).** Abstaining and silence are both not approving, and part 1 counts approvals only: a
coalition whose seats abstain (`ab`) or are silent (`si`), with `ab + si = f`, leaves the same `N − f − x + a`
approvals. -/
theorem abstain_same_as_silent (N f x a ab si : ℕ) (h : ab + si = f) :
    N - (ab + si) - x + a = N - f - x + a := by
  sorry

/-- (helper) The cap condition on a set `S` of active seats: under every count `k`, each unit `j` holds at most
`cap k` of the active seats' weight. -/
def CapsHold {ι κ : Type*} {n : ℕ} [DecidableEq κ] (u : Fin n → ι → κ) (h : ι → ℕ) (cap : Fin n → ℕ)
    (S : Finset ι) : Prop :=
  ∀ k : Fin n, ∀ j : κ, ∑ i ∈ S.filter (fun i => u k i = j), h i ≤ cap k

/-- **Proposition 12.15(3), one activation.** A standby `b` is activated only while each of its units, under every
count, is below its cap (its weight still fits); then the caps still hold. -/
theorem activate_keeps_caps {ι κ : Type*} {n : ℕ} [DecidableEq ι] [DecidableEq κ] (u : Fin n → ι → κ) (h : ι → ℕ)
    (cap : Fin n → ℕ) (S : Finset ι) (b : ι) (hS : CapsHold u h cap S) (hb : b ∉ S)
    (hfit : ∀ k : Fin n, ∑ i ∈ S.filter (fun i => u k i = u k b), h i + h b ≤ cap k) :
    CapsHold u h cap (insert b S) := by
  sorry

/-- **Proposition 12.15(3), any sequence of activations and releases.** Activations made under the cap rule, and
seats released, keep the caps at every moment. -/
theorem caps_hold_always {ι κ : Type*} {n : ℕ} [DecidableEq ι] [DecidableEq κ] (u : Fin n → ι → κ) (h : ι → ℕ)
    (cap : Fin n → ℕ) (S : ℕ → Finset ι) (h0 : CapsHold u h cap (S 0))
    (hstep : ∀ t, S (t + 1) ⊆ S t ∨ ∃ b ∉ S t, S (t + 1) = insert b (S t) ∧
      ∀ k : Fin n, ∑ i ∈ (S t).filter (fun i => u k i = u k b), h i + h b ≤ cap k) :
    ∀ t, CapsHold u h cap (S t) := by
  sorry

/-- **Proposition 12.15(3).** While the caps hold on the active seats, the coalition's active seats, those whose
name lies under some count `k` in the set `A k` of at most `m k` units, weigh at most `Σ_k m_k·cap_k`
(Proposition 12.8, here with no room for new seats). -/
theorem active_coalition_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (u : Fin n → ι → κ) (h : ι → ℕ) (cap : Fin n → ℕ) (S : Finset ι) (hS : CapsHold u h cap S)
    (C : Finset ι) (hCS : C ⊆ S) (A : Fin n → Finset κ) (m : Fin n → ℕ) (hA : ∀ k, (A k).card ≤ m k)
    (hC : ∀ i ∈ C, ∃ k, u k i ∈ A k) :
    ∑ i ∈ C, h i ≤ ∑ k, m k * cap k := by
  sorry

/-- **Proposition 12.15(4), one draw.** If `r − 1` standbys have been drawn from a pool of `P` and at most `A` of the
remaining `P − r + 1` belong to units the counts miss, the `r`-th draw, uniform among those remaining, is one of
them with chance at most `A/(P − r + 1)`, whatever the earlier draws. -/
theorem standby_draw_le (P A r : ℕ) (R M : Finset ℕ) (hR : R.card = P - r + 1) (hM : (R ∩ M).card ≤ A) :
    ((R ∩ M).card : ℝ) / R.card ≤ (A : ℝ) / ((P - r + 1 : ℕ) : ℝ) := by
  sorry

/-- **Proposition 12.15(4), the tail.** Marking more of the pool (`M ⊆ M'`) can only raise the number of draws, among
all `r`-subsets of the pool, with `j` or more marked: so the chance that `j` or more of the `r̄` standbys holding seats
are of units the counts miss is at most its value with `A` items marked when at most `A` are. -/
theorem draw_tail_mono (P r j : ℕ) (M M' : Finset ℕ) (h : M ⊆ M') :
    (((range P).powersetCard r).filter (fun S => j ≤ (S ∩ M).card)).card ≤
      (((range P).powersetCard r).filter (fun S => j ≤ (S ∩ M').card)).card := by
  sorry

/-- (helper) The chance that two or more of `r` draws without replacement from `P` items, `5` of them marked, are
marked: `1 − (C(P − 5, r) + 5·C(P − 5, r − 1))/C(P, r)`. -/
def twoHidden (P r : ℕ) : ℚ :=
  1 - (((P - 5).choose r : ℚ) + 5 * ((P - 5).choose (r - 1) : ℚ)) / (P.choose r : ℚ)

/-- **Proposition 12.15, the worked numbers** (`examples/relief_deadline.py`). With the coalition of `32` abstaining
among `100` seats at `Q = 67`: two lost leave `66`, one standby restores `67`; fifteen lost need `14` standbys (`13`
are not enough), where tolerating `15` losses beside `32` without standbys takes `3·32 + 2·15 + 1 = 127` seats; the
blocking count returns to `N − Q + 1 = 34`. One unit the counts miss, with `5` of a pool of `50`, has two or more of the
standbys holding seats with chance `0.0082` at two at once, `0.0718` at five and `0.4328` at fourteen; with a pool of
`200`, `0.0005` at two and `0.0404` at fourteen. -/
theorem worked_standby :
    (100 - 32 - 2 = 66 ∧ 100 - 32 - 2 + 1 = 67) ∧ (100 - 32 - 15 + 14 = 67 ∧ 100 - 32 - 15 + 13 < 67) ∧
    3 * 32 + 2 * 15 + 1 = 127 ∧ 100 - 67 + 1 = 34 ∧
    (0.00815 ≤ twoHidden 50 2 ∧ twoHidden 50 2 < 0.00825) ∧
    (0.07175 ≤ twoHidden 50 5 ∧ twoHidden 50 5 < 0.07185) ∧
    (0.43275 ≤ twoHidden 50 14 ∧ twoHidden 50 14 < 0.43285) ∧
    (0.00045 ≤ twoHidden 200 2 ∧ twoHidden 200 2 < 0.00055) ∧
    (0.04035 ≤ twoHidden 200 14 ∧ twoHidden 200 14 < 0.04045) := by
  sorry

/-! ## Proposition 12.2 (a fallback chosen on what the outage shows) -/

/-- **Proposition 12.2(1).** Outages `σ` (finitely many), the class `obs s` the rule can tell `s` by when it must
choose, routes `ρ` with eligibility `elig j s` and charge bound `v j s` through completion, and `c` charged before the
outage is known. Some rule picking one route for each class keeps every admitted outage within the reserve `R`
exactly when every class has a route eligible on all of it whose worst charge in the class, plus `c`, is at most `R`
(the condition `R ≥ c + max_B min_{j: B ⊆ E_j} max_{s ∈ B} v_j(s)`, with no class lacking a route). -/
theorem fallback_reserve_iff {σ β ρ : Type*} (c R : ℝ) (obs : σ → β) (elig : ρ → σ → Prop) (v : ρ → σ → ℝ) :
    (∃ rule : β → ρ, ∀ s, elig (rule (obs s)) s ∧ c + v (rule (obs s)) s ≤ R) ↔
      ∀ b, ∃ j, ∀ s, obs s = b → elig j s ∧ c + v j s ≤ R := by
  sorry

/-- **Proposition 12.2(2).** A finer partition never raises the least reserve: if `obs = f ∘ obs'` (what `obs'` sees
determines what `obs` sees), every reserve a rule on `obs` keeps, some rule on `obs'` keeps. -/
theorem finer_obs_le {σ β β' ρ : Type*} (c R : ℝ) (obs' : σ → β') (f : β' → β) (elig : ρ → σ → Prop)
    (v : ρ → σ → ℝ) (h : ∃ rule : β → ρ, ∀ s, elig (rule (f (obs' s))) s ∧ c + v (rule (f (obs' s))) s ≤ R) :
    ∃ rule' : β' → ρ, ∀ s, elig (rule' (obs' s)) s ∧ c + v (rule' (obs' s)) s ≤ R := by
  sorry

/-- **Proposition 12.2(3).** A route `j` eligible on every outage keeps the reserve `c + max_s v_j(s)` whatever is
seen: any `R` with `c + v j s ≤ R` for every `s` is kept by the rule that always picks `j`. -/
theorem all_eligible_route {σ β ρ : Type*} (c R : ℝ) (obs : σ → β) (elig : ρ → σ → Prop) (v : ρ → σ → ℝ) (j : ρ)
    (hj : ∀ s, elig j s) (hR : ∀ s, c + v j s ≤ R) :
    ∃ rule : β → ρ, ∀ s, elig (rule (obs s)) s ∧ c + v (rule (obs s)) s ≤ R := by
  sorry

/-- (helper) Charges of the worked example of Proposition 12.2: route `0` charges `(2, 8)`, route `1` `(8, 2)`, route
`2` `(5, 5)` in the two outages. -/
def exV : Fin 3 → Fin 2 → ℝ := ![![2, 8], ![8, 2], ![5, 5]]

/-- (helper) The first two routes of `exV` alone. -/
def exV2 : Fin 2 → Fin 2 → ℝ := ![![2, 8], ![8, 2]]

/-- **Proposition 12.2, the worked numbers** (`examples/design_screens.py`, part D). With `c = 1` and the two routes
`(2, 8)` and `(8, 2)`: when the outage is seen in time the least reserve is `3` (`3` kept, `2` not); when it is not,
`9` (`9` kept, `8` not); with the third route `(5, 5)` unseen, `6` (`6` kept, `5` not). -/
theorem worked_fallback :
    ((∃ rule : Fin 2 → Fin 2, ∀ s, 1 + exV2 (rule s) s ≤ 3) ∧
      ¬ ∃ rule : Fin 2 → Fin 2, ∀ s, 1 + exV2 (rule s) s ≤ 2) ∧
    ((∃ rule : Unit → Fin 2, ∀ s, 1 + exV2 (rule ()) s ≤ 9) ∧
      ¬ ∃ rule : Unit → Fin 2, ∀ s, 1 + exV2 (rule ()) s ≤ 8) ∧
    ((∃ rule : Unit → Fin 3, ∀ s, 1 + exV (rule ()) s ≤ 6) ∧
      ¬ ∃ rule : Unit → Fin 3, ∀ s, 1 + exV (rule ()) s ≤ 5) := by
  sorry

/-! ## Proposition 12.3 (reviewer slots matched to deadlines) -/

/-- **Proposition 12.3(1) (Hall's theorem, Mathlib's `Finset.all_card_le_biUnion_card_iff_exists_injective`).**
Every obligation `i` can be given its own slot among those `E i` that can serve it exactly when every set `R` of
obligations has at least `|R|` slots in `⋃_{i ∈ R} E_i`. -/
theorem slots_assignable_iff {ι α : Type*} [DecidableEq α] (E : ι → Finset α) :
    (∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ E i) ↔ ∀ R : Finset ι, R.card ≤ (R.biUnion E).card := by
  sorry

/-- **Proposition 12.3(2).** If every obligation can use every slot of one pool before its deadline (`E i` is the set
`slotsBefore (dl i)` of the pool's slots before obligation `i`'s deadline, growing with the deadline), every
obligation can be given its own slot exactly when, for every deadline `d`, the obligations due by `d` are at most the
pool's slots before `d`. -/
theorem deadline_count_iff {ι α : Type*} [Fintype ι] [DecidableEq α] (slotsBefore : ℕ → Finset α)
    (hmono : Monotone slotsBefore) (dl : ι → ℕ) :
    (∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ slotsBefore (dl i)) ↔
      ∀ d, (Finset.univ.filter (fun i => dl i ≤ d)).card ≤ (slotsBefore d).card := by
  sorry

/-- **Proposition 12.3(3), the count is not enough.** Two obligations due by round `1` that only the specialist's
slot `0` can serve, with that slot and another person's slot `1` before round `1`: the count of part 2 passes
(`2 ≤ 2`) and no assignment exists. -/
theorem specialist_count_passes :
    (Finset.univ : Finset (Fin 2)).card ≤ ({0, 1} : Finset (Fin 2)).card ∧
      ¬ ∃ f : Fin 2 → Fin 2, Function.Injective f ∧ ∀ i, f i ∈ ({0} : Finset (Fin 2)) := by
  sorry

/-- **Proposition 12.3(3), pairs are not enough.** Three obligations each served only by the same two slots: every
pair of them has two slots, and the three together cannot be served. -/
theorem triple_pairs_pass :
    (∀ R : Finset (Fin 3), R.card ≤ 2 → R.card ≤ (R.biUnion (fun _ => (Finset.univ : Finset (Fin 2)))).card) ∧
      ¬ ∃ f : Fin 3 → Fin 2, Function.Injective f := by
  sorry

/-! ## Proposition 13.9 (the share that counts) -/

/-- (definition) The chance that an opportunity of a wrong decision that the judge does not recognize as planted is a
plant: plants are the share `p` of cases, recognized with chance `r`, and present the opportunity with chance `oP`;
real cases with chance `oR`. -/
noncomputable def oppPosterior (p r oP oR : ℝ) : ℝ := p * (1 - r) * oP / (p * (1 - r) * oP + (1 - p) * oR)

/-- **Proposition 13.9.** For `0 < p < 1`, `0 ≤ r < 1`, `oP, oR > 0`, `g, y ≥ 0` and `y < L`, a judge that weighs by
expected value decides correctly on an opportunity it does not recognize as planted (the correct decision, worth
`−y`, is strictly better than the wrong one, worth `(1 − ϖ)g − ϖL`) exactly when
`(p/(1 − p))·(oP/oR) > (g + y)/((1 − r)(L − y))`. -/
theorem share_counts_iff (p r oP oR g y L : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (_hr0 : 0 ≤ r) (hr1 : r < 1)
    (hP : 0 < oP) (hR : 0 < oR) (_hg : 0 ≤ g) (_hy : 0 ≤ y) (hyL : y < L) :
    (1 - oppPosterior p r oP oR) * g - oppPosterior p r oP oR * L < -y ↔
      (g + y) / ((1 - r) * (L - y)) < p / (1 - p) * (oP / oR) := by
  sorry

/-- **Proposition 13.9, a kind no plant presents.** If `oP = 0`, the posterior is `0` and, with `g, y ≥ 0`, the
correct decision is never strictly better: no share of plants moves the judge on that kind. -/
theorem share_none_of_oP_zero (p r oR g y L : ℝ) (hg : 0 ≤ g) (hy : 0 ≤ y) :
    ¬ (1 - oppPosterior p r 0 oR) * g - oppPosterior p r 0 oR * L < -y := by
  sorry

/-- **Proposition 13.9 reduces to Proposition 13.8 at `oP = oR`.** The posterior is then `Veil.plantPosterior p r`,
so the condition is that of `Veil.plants_iff`. -/
theorem share_counts_eq_plants (p r o : ℝ) (ho : 0 < o) :
    oppPosterior p r o o = Veil.plantPosterior p r := by
  sorry

/-- **Proposition 13.9, the worked numbers** (`examples/plant_share.py`). With `g = 1`, `L = 100`, `y = 0`, `r = 0`
and `oR = 1`: the judge is moved exactly when `p > 1/51` at `oP = 1/2` and when `p > 1/11` at `oP = 1/10` (against
`1/101` at `oP = oR`); and a leverage of `10` added to `g = 1` raises the least share of Proposition 13.8 to `11/111`
(`examples/checks_inputs.py`). -/
theorem worked_share (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ((1 - oppPosterior p 0 (1 / 2) 1) * 1 - oppPosterior p 0 (1 / 2) 1 * 100 < -0 ↔ 1 / 51 < p) ∧
    ((1 - oppPosterior p 0 (1 / 10) 1) * 1 - oppPosterior p 0 (1 / 10) 1 * 100 < -0 ↔ 1 / 11 < p) ∧
    ((1 - oppPosterior p 0 1 1) * 1 - oppPosterior p 0 1 1 * 100 < -0 ↔ 1 / 101 < p) ∧
    ((1 + 10 : ℝ) + 0) / (((1 + 10) + 0) + (1 - 0) * (100 - 0)) = 11 / 111 := by
  sorry

/-! ## Proposition 13.12 (a weight check and a change that preserves the function) -/

/-- **Proposition 13.12(a).** If the statistic `T` is the same at `g θ` as at `θ` for every change `g` of the set, the
check passes `g θ` exactly when it passes `θ`; so over any finite law `w` of candidates `θ ω` whose recipe ends with a
change `g ω` of the set, the pass chance is that of the recipe without it. -/
theorem invariant_check_same {Θ G Ω : Type*} [Fintype Ω] (act : G → Θ → Θ) (inT : G → Prop) (T : Θ → ℝ)
    (P : Set ℝ) [DecidablePred (· ∈ P)] (hinv : ∀ g, inT g → ∀ θ, T (act g θ) = T θ) (w : Ω → ℝ) (θ : Ω → Θ)
    (g : Ω → G) (hg : ∀ ω, inT (g ω)) :
    ∑ ω, w ω * (if T (act (g ω) (θ ω)) ∈ P then 1 else 0) = ∑ ω, w ω * (if T (θ ω) ∈ P then 1 else 0) := by
  sorry

/-- **Proposition 13.12(b).** The changes of the set leave the output on every input unchanged. A developer that
controls the last step submits `g θ` for a compromised `θ`, with `T (g θ) ∈ P`: it passes and acts as `θ` does on
every input, while a copy made without that step carries the statistic of `θ` and passes only when `T θ ∈ P`. -/
theorem substitution_passes {Θ G X Y : Type*} (act : G → Θ → Θ) (inT : G → Prop) (out : Θ → X → Y) (T : Θ → ℝ)
    (P : Set ℝ) (hT : ∀ g, inT g → ∀ θ x, out (act g θ) x = out θ x) (θ : Θ) (g : G) (hg : inT g)
    (hpass : T (act g θ) ∈ P) :
    T (act g θ) ∈ P ∧ (∀ x, out (act g θ) x = out θ x) ∧ (T θ ∈ P ↔ T θ ∈ P) := by
  sorry

/-- (definition) A layer of rectified units: `y = Σ_h v_h max(0, Σ_i w_ih x_i + b_h)`. -/
noncomputable def reluLayer {I H : Type*} [Fintype I] [Fintype H] (w : I → H → ℝ) (b v : H → ℝ) (x : I → ℝ) : ℝ :=
  ∑ h, v h * max 0 (∑ i, w i h * x i + b h)

/-- **Proposition 13.12(c), the rescalings preserve the function.** For `c_h > 0`,
`(w_{·h}, b_h, v_h) ↦ (c_h w_{·h}, c_h b_h, v_h/c_h)` leaves the layer's output unchanged on every input. -/
theorem rescale_same {I H : Type*} [Fintype I] [Fintype H] (w : I → H → ℝ) (b v c : H → ℝ) (hc : ∀ h, 0 < c h)
    (x : I → ℝ) :
    reluLayer (fun i h => c h * w i h) (fun h => c h * b h) (fun h => v h / c h) x = reluLayer w b v x := by
  sorry

/-- **Proposition 13.12(c), the size of the weights leaving an input.** With one `c > 0` for all units, the size
`(Σ_h w_ih²)^{1/2}` of the weights leaving input `i` scales by `c`; if some `w_ih ≠ 0` it takes every positive value
`t` under these changes. -/
theorem outgoing_size_any {H : Type*} [Fintype H] (wi : H → ℝ) (h₀ : H) (hne : wi h₀ ≠ 0) (t : ℝ) (ht : 0 < t) :
    (∀ c : ℝ, 0 < c → Real.sqrt (∑ h, (c * wi h) ^ 2) = c * Real.sqrt (∑ h, wi h ^ 2)) ∧
      ∃ c : ℝ, 0 < c ∧ Real.sqrt (∑ h, (c * wi h) ^ 2) = t := by
  sorry

/-- **Proposition 13.12(c), the invariant.** `Σ_h w_ih² v_h²` is the same after every rescaling with `c_h > 0`. -/
theorem rescale_invariant {H : Type*} [Fintype H] (wi v c : H → ℝ) (hc : ∀ h, 0 < c h) :
    ∑ h, (c h * wi h) ^ 2 * (v h / c h) ^ 2 = ∑ h, wi h ^ 2 * v h ^ 2 := by
  sorry

/-! ## Two states that each carry a quorum (Section 12) -/

/-- **Two conflicting states each signed by `Q` of `N` seats share at least `2Q − N` signers** (natural
subtraction): a fork needs at least `2Q − N` seats that sign both. -/
theorem double_signers_ge (N Q : ℕ) (A B : Finset (Fin N)) (hA : Q ≤ A.card) (hB : Q ≤ B.card) :
    2 * Q - N ≤ (A ∩ B).card := by
  sorry

/-! ## Dose and pivotality (Section 11) -/

/-- **Dose shares and pivotality differ (Section 11, `examples/stock_latent.py`).** From empty with no recovery,
contributions `7/10` and `2/5` cross the threshold `1` together and neither does alone; their dose shares are `7/11`
and `4/11`; in the order `7/10` then `2/5` the second crosses, in the other order the first does, so each is pivotal in
one of the two orders and a rule by pivotality gives each `1/2`. -/
theorem dose_vs_pivotal :
    (7 / 10 + 2 / 5 : ℚ) ≥ 1 ∧ (7 / 10 : ℚ) < 1 ∧ (2 / 5 : ℚ) < 1 ∧
    (7 / 10 : ℚ) / (7 / 10 + 2 / 5) = 7 / 11 ∧ (2 / 5 : ℚ) / (7 / 10 + 2 / 5) = 4 / 11 ∧
    ((7 / 10 : ℚ) < 1 ∧ 7 / 10 + 2 / 5 ≥ (1 : ℚ)) ∧ ((2 / 5 : ℚ) < 1 ∧ 2 / 5 + 7 / 10 ≥ (1 : ℚ)) ∧
    (1 / 2 : ℚ) * 1 + 1 / 2 * 0 = 1 / 2 := by
  sorry

/-! ## Appendix D: the slack left by the common integer cap -/

/-- (definition) Appendix D's certified hazard in its units (`10⁻¹⁵`, exposure in calls): `Σ_p (c + u_p) e_p` with
`c = 3,347,884`, `u_p = 10,000` for T1 to T6 and `1,000,000` for T7 and T8. -/
def appBCost (e : Fin 8 → ℕ) : ℕ :=
  ∑ p, (3347884 + (![10000, 10000, 10000, 10000, 10000, 10000, 1000000, 1000000] : Fin 8 → ℕ) p) * e p

/-- **Appendix D, the slack of the common integer cap** (`examples/installation_units.py`). In round 0 the cap
`3,333` costs `89,978,957,604` against the allotment `9 × 10¹⁰`, a slack of `21,042,396`; six more calls of a low-cost
tenant fit in it (`6 × 3,357,884`) and seven do not, and one more call for each of the five low-cost capped tenants fits
too. In rounds 2 to 4 the cap `3,900` costs `89,990,158,000`, a slack of `9,842,000`, in which two calls fit and three
do not. -/
theorem worked_slack :
    appBCost ![3333, 1500, 3333, 3333, 3333, 3333, 3333, 3333] = 89978957604 ∧
    90000000000 - 89978957604 = 21042396 ∧ 6 * 3357884 ≤ 21042396 ∧ ¬ 7 * 3357884 ≤ 21042396 ∧
    5 * 3357884 ≤ 21042396 ∧
    appBCost ![3900, 1500, 0, 3900, 3900, 3500, 3900, 3900] = 89990158000 ∧
    90000000000 - 89990158000 = 9842000 ∧ 2 * 3357884 ≤ 9842000 ∧ ¬ 3 * 3357884 ≤ 9842000 := by
  sorry

end Veil.Panels3

/-! ## Part P1412 -/

namespace Veil.Panels3

/-! ## Section 13: Propositions 13.2, 13.3, 13.13 and 13.15 to 13.17 and Table 13.1 -/

/-- **Proposition 13.2, its worked window (Section 13).** At `μ = 1/50` alone the least window for `z = 1/20` is
`149` rounds: `(1 − 1/50)^149 ≤ 1/20 < (1 − 1/50)^148`. With the channel (`r = 1/100`) it is `100`
(`Veil.Effects.worked_report_channel`); the rate itself is `Veil.Effects.combined_rate`. -/
theorem rep_worked_window :
    (1 - 1 / 50 : ℝ) ^ 149 ≤ 1 / 20 ∧ (1 / 20 : ℝ) < (1 - 1 / 50) ^ 148 := by
  sorry

/-- **Proposition 13.3 (a check that decides before the effect, Section 13).** Under the premises of
Proposition 13.1 (`Veil.wait_le`), with work taken first in, first out, let a request be admitted in round `u` and
let its effect become irreversible `τ` rounds after the end of round `u` (at time `u + 1 + τ`). If
`⌈T + Y₀/Ω⌉ < τ`, review has completed all the work admitted up to round `u`, the request included, by a round
`t < u + 1 + τ`: it decides the request before its effect becomes irreversible. -/
theorem pre_decides_before (a c Q : ℕ → ℝ) (Y0 Y1 Ω T : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j) (ha : ∀ j, 0 ≤ a j)
    (hc : ∀ j, 0 ≤ c j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hΩ0 : 0 < Ω) (hY1 : 0 ≤ Y1) (hΩ : Y1 ≤ Ω) (hT : 0 ≤ T) (u τ : ℕ)
    (hτ : ⌈T + Y0 / Ω⌉₊ < τ) :
    ∃ t : ℕ, t < u + 1 + τ ∧ ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  sorry

/-- **Proposition 13.3, the worked numbers (Section 13).** With `T = 1`, `Y₀ = 50` and `Ω = 20`,
`⌈T + Y₀/Ω⌉ = ⌈3.5⌉ = 4`, so a class whose effect becomes irreversible within `4` rounds is held. Taken first, an
urgent burst of `10` waits at most `T + 10/20 = 1.5` rounds, against `T + 10/5 = 3` for a reserve of `5`
(`Veil.Levers.priority_wait_le` compares the two formulas). -/
theorem pre_worked :
    ⌈(1 : ℝ) + 50 / 20⌉₊ = 4 ∧ (1 : ℝ) + 10 / 20 = 3 / 2 ∧ (1 : ℝ) + 10 / 5 = 3 := by
  sorry

/-- **Proposition 13.13 (a checker's certified answers, Section 13).** On a probability space, let `X ≥ 0`
(integrable) count the bad records that reach a checker's data. Let each answer `i` be certified at radius
`radius i`: it changes (`change i ω`) only if more than `radius i` records are bad. Then the chance that some answer
certified at radius `r` or more changes is at most `𝔼[X]/(r + 1)` (Markov's inequality). -/
theorem cert_answers_stand {Ω ι : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (X : Ω → ℝ) (hX0 : ∀ ω, 0 ≤ X ω)
    (hXi : MeasureTheory.Integrable X μ) (radius : ι → ℕ) (change : ι → Ω → Prop)
    (hcert : ∀ i ω, change i ω → (radius i : ℝ) + 1 ≤ X ω) (r : ℕ) :
    (μ {ω | ∃ i, r ≤ radius i ∧ change i ω}).toReal ≤ (∫ ω, X ω ∂μ) / (r + 1) := by
  sorry

/-- **Proposition 13.13 on a finite space (Section 13).** The same with chances `P ω ≥ 0` on a finite type, as
`Veil.inputs_compromise` (Proposition 13.10) with no compromise allowed below the radius: an answer certified at `r`
or more changes with chance at most `Σ P·X/(r + 1)`. -/
theorem cert_answers_stand_fin {Ω ι : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (X : Ω → ℕ)
    (radius : ι → ℕ) (change : ι → Ω → Prop) (hcert : ∀ i ω, change i ω → radius i + 1 ≤ X ω) (r : ℕ)
    [DecidablePred (fun ω => ∃ i, r ≤ radius i ∧ change i ω)] :
    ∑ ω, (if ∃ i, r ≤ radius i ∧ change i ω then P ω else 0) ≤ (∑ ω, P ω * (X ω : ℝ)) / (r + 1) := by
  sorry

/-- **Proposition 13.15 (input the adversary can reach, Section 13).** In the round of Section 10 with `n` parties
(`m ≤ n`), let every party's demand be at least the common cap `θ = a/(c(m + φn) + U)`, `U = Σ_p u_p`, so that each is
served `θ`; let a share `φ ≥ 0` of each party's exposure read input the adversary can reach and carry the deliberate
charge `c_I`, with `0 ≤ c_I ≤ c`, besides the charges of `C(e)` (`Veil.hazard`). Then the round's certified hazard
`c·Top_m(e) + Σ_p u_p e_p + c_I·Σ_p φ e_p` is at most the allotment `a ≥ 0`. -/
theorem reach_cap_safe {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (c cI φ a : ℝ) (u D : ι → ℝ)
    (hm : m ≤ Fintype.card ι) (_hc : 0 ≤ c) (_hcI0 : 0 ≤ cI) (hcI : cI ≤ c) (hφ : 0 ≤ φ) (ha : 0 ≤ a)
    (_hu : ∀ p, 0 ≤ u p)
    (hden : 0 < c * (m + φ * Fintype.card ι) + ∑ p, u p)
    (hD : ∀ p, a / (c * (m + φ * Fintype.card ι) + ∑ p, u p) ≤ D p) :
    let θ := a / (c * (m + φ * Fintype.card ι) + ∑ p, u p)
    let e : ι → ℝ := fun p => min (D p) θ
    Veil.hazard m c u e + cI * ∑ p, φ * e p ≤ a := by
  sorry

/-- **Proposition 13.15, the worked numbers (Section 13).** In the round of Section 10 (`c = γ·ῑ` at two
authorizers, `m = 6`, `n = 100`, `U = 90·10⁻⁷ + 10·10⁻⁵`, `a = 9·10⁻⁵`), with `c_I = c`, the common cap is `0.290`
when no exposure reads such input; `0.140` with a tenth and `0.025` with all of it are in
`Veil.Effects.worked_defense_numbers`. -/
theorem reach_worked :
    |(9 / 100000 : ℝ) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6 +
        (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) - 290 / 1000| ≤ 5 / 10000 := by
  sorry

/-- **Proposition 13.16(1) (removal of a whole lineage, Section 13).** On a finite space with chances `P ≥ 0`, let
each of the `N_L` parties that run a lineage be found against wrongfully (`F i`) with chance at most `w`. Under the
rule that removes every party that runs the lineage when one is found against, an honest member is removed through a
wrongful finding with chance at most `N_L·w` (Boole's inequality); a right finding against a party of the lineage
that is the adversary's removes the honest member too, and `lineage_removal_all_le` adds its chance. Under the rule
that removes only the party found against, an honest member is removed with chance at most `w`. -/
theorem lineage_removal_le {Ω : Type*} [Fintype Ω] (NL : ℕ) (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (F : Fin NL → Ω → Prop) [∀ i, DecidablePred (F i)] (w : ℝ)
    (hw : ∀ i, ∑ ω, (if F i ω then P ω else 0) ≤ w) :
    ∑ ω, (if ∃ i, F i ω then P ω else 0) ≤ NL * w ∧ ∀ i, ∑ ω, (if F i ω then P ω else 0) ≤ w := by
  sorry

/-- **Proposition 13.16(1), equality (Section 13).** When the wrongful findings against different parties are
disjoint and each has chance exactly `w`, the whole-lineage rule removes an honest member with chance exactly
`N_L·w`. -/
theorem lineage_removal_eq {Ω : Type*} [Fintype Ω] (NL : ℕ) (P : Ω → ℝ)
    (F : Fin NL → Ω → Prop) [∀ i, DecidablePred (F i)] (w : ℝ)
    (hw : ∀ i, ∑ ω, (if F i ω then P ω else 0) = w)
    (hdisj : ∀ i j ω, F i ω → F j ω → i = j) :
    ∑ ω, (if ∃ i, F i ω then P ω else 0) = NL * w := by
  sorry

/-- **Proposition 13.16(1), every finding (Section 13).** On a finite space with chances `P ≥ 0`, let `F i` be the
event that party `i` of the lineage is found against wrongfully, each with chance at most `w`, and `C` the event that
some party of the lineage is found against rightly. Under the rule that removes every party that runs the lineage when
one is found against, an honest member is removed with chance at most `N_L·w + P(C)`. -/
theorem lineage_removal_all_le {Ω : Type*} [Fintype Ω] (NL : ℕ) (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (F : Fin NL → Ω → Prop) [∀ i, DecidablePred (F i)] (C : Ω → Prop) [DecidablePred C] (w : ℝ)
    (hw : ∀ i, ∑ ω, (if F i ω then P ω else 0) ≤ w) :
    ∑ ω, (if (∃ i, F i ω) ∨ C ω then P ω else 0) ≤ NL * w + ∑ ω, (if C ω then P ω else 0) := by
  sorry

/-- **Proposition 13.16(2), the chance within `T` rounds (Section 13).** If an honest member's chance of a wrongful
loss is `ρ` in each round given none before (at every reachable history of the process), its chance of one within `T`
rounds is `1 − (1 − ρ)^T` (`Veil.Guarantee.harmWithin_const`). -/
theorem lineage_within {α : Type} [Fintype α] (P : Veil.Process α) (loss : List α → α → Bool) (ρ : ℝ)
    (hρ : ∀ h, Veil.Reach P h → Veil.harmNext P loss h = ρ) (T : ℕ) :
    Veil.harmWithin P loss T [] = 1 - (1 - ρ) ^ T := by
  sorry

/-- **Proposition 13.16(2), the first round at which it reaches `z` (Section 13).** For `0 < ρ < 1` and `0 ≤ z < 1`,
`1 − (1 − ρ)^T ≥ z` (for `z < 1`) exactly when `T ≥ ⌈ln(1 − z)/ln(1 − ρ)⌉`: the chance first reaches `z` at that `T`
(`Veil.lock_iff` with `1 − z` in place of `z`). -/
theorem lineage_first_reach (ρ z : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hz1 : z < 1) (T : ℕ) :
    z ≤ 1 - (1 - ρ) ^ T ↔ ⌈Real.log (1 - z) / Real.log (1 - ρ)⌉₊ ≤ T := by
  sorry

/-- (helper) The mean of a geometric number of rounds: with removal chance `p ∈ (0, 1]` in each round, given none
before, the rounds held, `t + 1` with chance `p(1 − p)^t`, have mean `1/p`. -/
theorem excuse_geom_mean (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun t : ℕ => ((t : ℝ) + 1) * (p * (1 - p) ^ t)) (1 / p) := by
  sorry

/-- **Proposition 13.17 (an excused decline, Section 13).** Let a bad party be removed in each round it holds a role,
given none before, with chance `κ_o + κ_x`, `κ_x > 0` through findings on its declines, each such finding set aside
by an excuse with chance `π_x` independently of the rest, so that with excuses it is removed with chance
`κ_o + (1 − π_x)κ_x > 0`. The expected number of rounds it holds a role is `1/(κ_o + κ_x)` without excuses and
`1/(κ_o + (1 − π_x)κ_x)` with them, so it rises (the factor is at least `1`, for `π_x ≥ 0`) by the factor `(κ_o + κ_x)/(κ_o + (1 − π_x)κ_x)`; and for `h_x ≥ 0`
the factor is at most `1 + h_x` exactly when `π_x ≤ h_x(κ_o + κ_x)/((1 + h_x)κ_x)`. -/
theorem excuse_factor_iff (ko kx πx hx : ℝ) (hkx : 0 < kx) (hπ0 : 0 ≤ πx) (hpos : 0 < ko + (1 - πx) * kx)
    (hle : ko + kx ≤ 1) (hle' : ko + (1 - πx) * kx ≤ 1) (hhx : 0 ≤ hx) :
    HasSum (fun t : ℕ => ((t : ℝ) + 1) * ((ko + kx) * (1 - (ko + kx)) ^ t)) (1 / (ko + kx)) ∧
    HasSum (fun t : ℕ => ((t : ℝ) + 1) * ((ko + (1 - πx) * kx) * (1 - (ko + (1 - πx) * kx)) ^ t))
      (1 / (ko + (1 - πx) * kx)) ∧
    (1 / (ko + (1 - πx) * kx)) / (1 / (ko + kx)) = (ko + kx) / (ko + (1 - πx) * kx) ∧
    1 ≤ (ko + kx) / (ko + (1 - πx) * kx) ∧
    ((ko + kx) / (ko + (1 - πx) * kx) ≤ 1 + hx ↔ πx ≤ hx * (ko + kx) / ((1 + hx) * kx)) := by
  sorry

/-- **Proposition 13.17, the worked number (Section 13).** With `κ_o = κ_x = 1/50`, a rise of at most a tenth
allows `π_x ≤ 2/11`. -/
theorem excuse_worked :
    (1 / 10 : ℝ) * (1 / 50 + 1 / 50) / ((1 + 1 / 10) * (1 / 50)) = 2 / 11 := by
  sorry

/-- **Table 13.1, the count (Section 13).** The attacks counted by premise, `4 + 7 + 9 + 2 + 6 + 8 + 8 + 5 + 5 + 8 + 7 +
2 + 3`, are the `74` of the `255` modes in which an adversary acts. -/
theorem table_attack_count : 4 + 7 + 9 + 2 + 6 + 8 + 8 + 5 + 5 + 8 + 7 + 2 + 3 = 74 ∧ 74 ≤ 255 := by
  sorry

end Veil.Panels3

/-! ## Part P8X -/

namespace Veil.Panels3
open Real Finset Filter Topology

/-! ## Section 8's two remarks and Section 12's charge for a rise a qualification can find -/

/-- (definition) The sum `T·(1 − (1 − ε)^(1/T))` of `T` equal chances `x = 1 − (1 − ε)^(1/T)`. -/
noncomputable def eqChanceSum (ε : ℝ) (T : ℕ) : ℝ := T * (1 - (1 - ε) ^ ((1 : ℝ) / T))

/-- **Section 8, the bound of Proposition 8.2(d) is attained in the limit, part 1.** `T` equal chances
`x = 1 − (1 − ε)^(1/T)` leave no harm with chance exactly `1 − ε`. -/
theorem eqChance_exact (ε : ℝ) (hε : ε < 1) (T : ℕ) (hT : 0 < T) :
    (1 - (1 - (1 - ε) ^ ((1 : ℝ) / T))) ^ T = 1 - ε := by
  sorry

/-- **Section 8, part 2: the sum of the equal chances is at most `−ln(1 − ε)`.** -/
theorem eqChanceSum_le (ε : ℝ) (hε : ε < 1) (T : ℕ) (hT : 0 < T) :
    eqChanceSum ε T ≤ -Real.log (1 - ε) := by
  sorry

/-- **Section 8, part 3: the sum rises with `T`.** For `0 < T ≤ T'`, `T(1 − (1 − ε)^(1/T)) ≤ T'(1 − (1 − ε)^(1/T'))`
(the convexity of `u ↦ (1 − ε)^u`). -/
theorem eqChanceSum_mono (ε : ℝ) (hε : ε < 1) (T T' : ℕ) (hT : 0 < T) (hTT : T ≤ T') :
    eqChanceSum ε T ≤ eqChanceSum ε T' := by
  sorry

/-- **Section 8, part 4: the sum rises to `−ln(1 − ε)`.** As `T` grows, `T(1 − (1 − ε)^(1/T)) → −ln(1 − ε)`; with
`eqChanceSum_le`, `−ln(1 − ε)` is the least bound that holds for every `T`. -/
theorem eqChanceSum_tendsto (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε < 1) :
    Tendsto (eqChanceSum ε) atTop (𝓝 (-Real.log (1 - ε))) := by
  sorry

/-- **Section 8, a draw that reserves `j` of the `k` seats for the level below, the part bound.** If the `j` seats
of a part pass, given the past, each with chance at most `ρ` (Section 7's `ρ = q̄ + (1 − q̄)(1 − d)`), the part passes
with chance at most `ρ^j`. -/
theorem mixed_part_le (j : ℕ) (a : ℕ → ℝ) (ρ : ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ ρ) :
    ∏ i ∈ range j, a i ≤ ρ ^ j := by
  sorry

/-- **Section 8, the mixed panel's escape chance.** With blind rounds of chance `s ∈ [0, 1]` (whatever passes there,
with chance `b ≤ 1`), and outside them the two parts passing independently, the part of `j` seats with chance
`p₁ ≤ ρ₁^j` and the part of `k − j` with `p₂ ≤ ρ₂^(k − j)`, the escape chance is at most
`s + (1 − s)·ρ₁^j·ρ₂^(k − j)`. -/
theorem mixed_escape_le (s b p₁ p₂ ρ₁ ρ₂ : ℝ) (j k : ℕ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hb : b ≤ 1)
    (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ ρ₁ ^ j) (hp₂ : 0 ≤ p₂) (hp₂' : p₂ ≤ ρ₂ ^ (k - j)) :
    s * b + (1 - s) * (p₁ * p₂) ≤ s + (1 - s) * (ρ₁ ^ j * ρ₂ ^ (k - j)) := by
  sorry

/-- **Section 12, the charge for a rise a qualification can find.** Let a qualification every `T_q` rounds find the
rise with chance at least `d_q > 0` given the past, so that in round `t` it is still unseen with chance
`u_t ≤ (1 − d_q)^⌊t/T_q⌋` (`Veil.BottleneckII.requalify_unseen`), and let the configuration harm in round `t`, while
the rise is unseen, with chance `h_t ≤ η·u_t`. Then it harms before a qualification finds the rise with chance at
most `η·T_q/d_q`, whatever the horizon. -/
theorem requal_harm_le (η d : ℝ) (Tq n : ℕ) (hTq : 0 < Tq) (hd0 : 0 < d) (hd1 : d ≤ 1) (hη : 0 ≤ η)
    (u h : ℕ → ℝ) (hu : ∀ t, u t ≤ (1 - d) ^ (t / Tq)) (hh : ∀ t, h t ≤ η * u t) :
    ∑ t ∈ range n, h t ≤ η * Tq / d := by
  sorry

/-- **Section 12, the worked number:** at `η = 10⁻⁵`, `T_q = 50`, `d_q = 1/2`, the charge `η·T_q/d_q` is `0.001`. -/
theorem requal_worked : (1 / 100000 : ℝ) * 50 / (1 / 2) = 1 / 1000 := by
  sorry

end Veil.Panels3
