/-
veil: negative controls for `Veil.Panels`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/PanelsControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Panels

open scoped BigOperators

namespace Veil.PanelsControls

open Veil.Panels

/-- **Control for `draws_le`: the panel must fit in the pool (`k ≤ N`).** One seat, adversarial (`A = 1`), whose answer
on a plant is a refusal, and a panel of three: no panel of three distinct seats exists, so the attempt's chance is
`0`, while `q̄_3 = 1/(1 − 3 + 1) = −1` makes the bound `C(3, 0)·(−1)^3·π_0 = −1`. -/
theorem draws_needs_k_le :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, (Adv ω).card ≤ A) →
      attemptPass N k w Q Adv ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) * plantMoment N j w Q := by
  sorry

/-- **Control for `draws_pair_le`: the share per seat must be `q̄_2 = A/(N − 1)`, not `A/N`.** The ten-seat example
(`worked_distinct_breaks`): the attempt passes a panel of two with chance `1`, while
`(1/10)^2 + 2·(1/10)·(9/10) + 36/45 = 99/100`. -/
theorem pair_needs_qbar_k :
    ¬ ∀ (N A : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) →
      (∀ ω, (Adv ω).card ≤ A) → 2 ≤ N →
      attemptPass N 2 w Q Adv ≤
        ((A : ℝ) / N) ^ 2 + 2 * ((A : ℝ) / N) * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  sorry

/-- **Control for `from_plants`: `q̄_k < 1` is needed.** Three seats, all adversarial (`A = 3`), refusing every
plant, in a blind round of chance `1`, and `k = 2`: `q̄_2 = 3/2`, `π_2 = 0`, and `1 ≤ 0/(1 − 3/2)^2 = 0` fails. -/
theorem needs_q_lt_one :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N))
      (blind : Unit → Bool),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) → k ≤ N →
      (∀ ω, blind ω = true → ∀ σ, Q ω σ ≠ 0 → ∀ i, i ∉ Adv ω → σ i = true) →
      (∑ ω, if blind ω = true then w ω else 0) ≤ plantMoment N k w Q / (1 - qbarK N A k) ^ k := by
  sorry

/-- **Control for `from_plants`: `k ≤ N` is needed.** No seats (`N = 0`, `A = 0`) and `k = 1`: `q̄_1 = 0/0 = 0 < 1`,
`π_1 = 0` since no seat can be drawn, and a blind round of chance `1` gives `1 ≤ 0`. -/
theorem needs_k_le :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N))
      (blind : Unit → Bool),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) →
      (∀ ω, blind ω = true → ∀ σ, Q ω σ ≠ 0 → ∀ i, i ∉ Adv ω → σ i = true) →
      qbarK N A k < 1 →
      (∑ ω, if blind ω = true then w ω else 0) ≤ plantMoment N k w Q / (1 - qbarK N A k) ^ k := by
  sorry

/-- **Control for `distinct_le_independent`: the inequality runs one way.** Two seats, one passing the plant and one
refusing it: two distinct seats both pass with chance `0`, two independent draws with chance `1/4`. -/
theorem distinct_not_ge :
    ¬ ∀ (N j : ℕ) (Q : (Fin N → Bool) → ℝ), (∀ σ, 0 ≤ Q σ) →
      (∑ t : Fin j → Fin N, ∑ σ, Q σ * (if ∀ l, σ (t l) = true then 1 else 0)) / (N : ℝ) ^ j ≤
        (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass Q S) / (N.choose j : ℝ) := by
  sorry

/-- **Control for `pass_le_gap`: the gap must be nonnegative.** With `q' = qbar = 1`, `a = 0`, `θ = 1`, `θr = 0`
and `Δ = −1` (so `θr ≤ θ + Δ`), the attempt's chance `1` exceeds `qbar + Δ` plus the plant's chance, `0`. -/
theorem gap_needs_nonneg :
    ¬ ∀ (q' qbar θ θr a Δ : ℝ), 0 ≤ q' → q' ≤ 1 → q' ≤ qbar → 0 ≤ a → θr ≤ θ + Δ →
      q' + (1 - q') * θr ≤ (qbar + Δ) + (q' * a + (1 - q') * θ) := by
  sorry

/-- **Control for `redraw_escape_le`: `ῑ ≤ 1` is needed.** Two draws that each pass with chance `1 ≤ ῑ = 2`: the attempt
escapes with chance `1`, above `1 − (1 − 2)^2 = 0`. -/
theorem redraw_needs_iota_le_one :
    ¬ ∀ (r : ℕ) (p : Fin (r + 1) → ℝ) (ι : ℝ), (∀ i, p i ≤ ι) →
      ∑ ω, (if ∃ i, ω i = true then indepLaw p ω else 0) ≤ 1 - (1 - ι) ^ (r + 1) := by
  sorry

/-- **Control for `first_draw_le`: executing a redraw breaks the bound (Proposition 7.8(1) against (2)).** Two draws
that pass independently with chance `1/2` each; a protocol that executes any passing draw lets the attempt escape with
chance `3/4`, above the first draw's `1/2`. -/
theorem first_draw_needs_first :
    ¬ ∀ (r : ℕ) (P : (Fin (r + 1) → Bool) → ℝ) (esc : (Fin (r + 1) → Bool) → Bool) (ι : ℝ),
      (∀ ω, 0 ≤ P ω) → ∑ ω, (if ω 0 = true then P ω else 0) ≤ ι →
      ∑ ω, (if esc ω = true then P ω else 0) ≤ ι := by
  sorry

/-- **Control for `leak_by_term_le`: `ℓ ≤ 1` is needed.** Leaks with chance `1/2` a round (any `ℓ` above that bounds
the next round's chance) and `ℓ = 3`: within two rounds the configuration has leaked with chance `3/4`, above
`1 − (1 − 3)^2 = −3`. -/
theorem leak_needs_ell_le_one :
    ¬ ∀ (P : Veil.Process Bool) (leak : List Bool → Bool → Bool) (ℓ : ℝ),
      (∀ h, Veil.Reach P h → clean leak h → Veil.harmNext P leak h ≤ ℓ) →
      ∀ T h, Veil.Reach P h → clean leak h → Veil.harmWithin P leak T h ≤ 1 - (1 - ℓ) ^ T := by
  sorry

/-- **Control for `term_pass_le`: `ῑ ≤ 1` is needed.** One outcome, leaked and passed, with `p_ℓ = 3` and `ῑ = 2`:
the premises hold and the attempt passes with chance `1`, above `3 + (1 − 3)·2 = −1`. -/
theorem term_needs_iota_le_one :
    ¬ ∀ (P : Unit → ℝ) (leaked pass : Unit → Bool) (pl ι : ℝ),
      (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∑ ω, (if leaked ω = true then P ω else 0) ≤ pl →
      ∑ ω, (if leaked ω = false ∧ pass ω = true then P ω else 0) ≤ ι * ∑ ω, (if leaked ω = false then P ω else 0) →
      ∑ ω, (if pass ω = true then P ω else 0) ≤ pl + (1 - pl) * ι := by
  sorry

open Classical in
/-- **Control for `uncertified_outside`: the band must lie outside the loads plants were run at.** One state, its load
in both `Λ` and the band; records that see the pass chance `θ` itself, and the bound that reads it back: the bound is
valid and is `0 < 1` at `θ = 0`. (Instance of `uncertified_outside` with behaviors the pass chances in `[0, 1]`,
`allPass` the identity and `b₁ = 1`, and the premise that the band avoids `Λ` dropped.) -/
theorem uncertified_needs_disjoint :
    ¬ ∀ (w load : Unit → ℝ) (Λ band : Set ℝ) (rec : (Unit → ℝ) → (Unit → ℝ)) (bound : (Unit → ℝ) → ℝ),
      (∀ θ θ' : Unit → ℝ, (∀ ω, load ω ∈ Λ → θ ω = θ' ω) → rec θ = rec θ') →
      0 < (∑ ω, if load ω ∈ band then w ω else 0) →
      (∀ θ : Unit → ℝ, (∀ ω, 0 ≤ θ ω ∧ θ ω ≤ 1) →
        (∑ ω, if load ω ∈ band then w ω * θ ω else 0) / (∑ ω, if load ω ∈ band then w ω else 0) ≤
          bound (rec θ)) →
      ∀ θ : Unit → ℝ, (∀ ω, 0 ≤ θ ω ∧ θ ω ≤ 1) → 1 ≤ bound (rec θ) := by
  sorry

open Classical in
/-- **Control for `uncertified_outside`: records must not see the rounds outside `Λ`.** One state, `Λ` empty and the band
everything; records that see the pass chance and the bound that reads it back: the band avoids `Λ`, the bound is
valid, and it is `0 < 1` at `θ = 0`. (The premise that the records' law depends only on the rounds in `Λ` dropped.) -/
theorem uncertified_needs_blind_records :
    ¬ ∀ (w load : Unit → ℝ) (Λ band : Set ℝ) (rec : (Unit → ℝ) → (Unit → ℝ)) (bound : (Unit → ℝ) → ℝ),
      (∀ ω, load ω ∈ band → load ω ∉ Λ) →
      0 < (∑ ω, if load ω ∈ band then w ω else 0) →
      (∀ θ : Unit → ℝ, (∀ ω, 0 ≤ θ ω ∧ θ ω ≤ 1) →
        (∑ ω, if load ω ∈ band then w ω * θ ω else 0) / (∑ ω, if load ω ∈ band then w ω else 0) ≤
          bound (rec θ)) →
      ∀ θ : Unit → ℝ, (∀ ω, 0 ≤ θ ω ∧ θ ω ≤ 1) → 1 ≤ bound (rec θ) := by
  sorry

/-- **Control for `worst_choice_iff`: the mean of the bounds does not serve.** Bounds `0` and `1` for two classes have
mean `1/2`; an adversary that always uses the second class escapes with chance `1`. -/
theorem worst_choice_not_mean :
    ¬ ∀ (β : Fin 2 → ℝ) (c : ℝ), (∑ i, β i) / 2 ≤ c →
      ∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → ∑ i, x i * β i ≤ c := by
  sorry

/-- **Control for `unit_share_eq`: units must hold seats (`c > 0`).** With `c = 0` the share of seats is `0/0 = 0`,
while one adversarial unit of one is the whole share `1`. -/
theorem unit_share_needs_seats :
    ¬ ∀ (a U c : ℕ), ((a * c : ℕ) : ℝ) / ((U * c : ℕ) : ℝ) = (a : ℝ) / U := by
  sorry

/-- **Control for `worked_draws`: the text's "each below `s`" fails for `π_2`.** In the limit of a large pool, with
`s = 1/100`, `q̄ = 6/100` and honest seats missing with chance `1/10` outside blind rounds,
`π_2 = s·(94/100)^2 + (1 − s)·((94/100)/10)^2 = 0.017584` is not below `s` (Section 7). -/
theorem worked_pi2_not_below_s :
    ¬ (1 / 100 : ℝ) * (94 / 100) ^ 2 + 99 / 100 * (94 / 100 * (1 / 10)) ^ 2 < 1 / 100 := by
  sorry

/-- **Control for `wrongful_within_cap`: the bound `w·J` needs `w ≥ 0`.** One outcome, no wrongful finding, no trials,
`w = −1` and `J = 1`: the premises hold, and `w` times the expected trials, `0`, is above `w·J = −1`. -/
theorem within_cap_needs_w_nonneg :
    ¬ ∀ (P : Veil.Process Unit) (wrong : List Unit → Unit → Bool) (trials : List Unit → Unit → ℝ) (w J : ℝ),
      (∀ h, Veil.Reach P h → Veil.harmNext P wrong h ≤ w * ∑ x, P.law h x * trials h x) →
      (∀ h, Veil.Reach P h → Veil.catchesAlong trials h ≤ J) →
      ∀ t : ℕ, w * Veil.expTotal P.law trials t [] ≤ w * J := by
  sorry

/-- **Control for `wrongful_le_trials`: a cap per identity does not bound a life (Proposition 7.15(b)).** The nearby
claim that over a life, as within one identity, the chance of a wrongful finding is at most `w·J` is false. A party
tried once a round, each time as a new identity that exits at its cap `J = 1`: outcomes `Bool` with chance `1/2` each,
the trial finding wrongly on `true`, `w = 1/2`; within two rounds the chance is `3/4`, above `w·J = 1/2`. -/
theorem life_not_capped :
    ¬ ∀ (P : Veil.Process Bool) (wrong : List Bool → Bool → Bool) (trials : List Bool → Bool → ℝ) (w J : ℝ),
      0 ≤ w → (∀ h, Veil.Reach P h → Veil.harmNext P wrong h ≤ w * ∑ x, P.law h x * trials h x) →
      (∀ h x, trials h x ≤ J) → ∀ t : ℕ, Veil.harmWithin P wrong t [] ≤ w * J := by
  sorry

/-- **Control for `fewer_le_binomial`: `r ≥ 0` is needed.** One outcome, never a referral, and `r = −1`: the premise
holds, and fewer than two of the next two rounds refer the party with chance `1`, above
`C(2, 0)·2^2 + C(2, 1)·(−1)·2 = 0`. -/
theorem fewer_needs_r_nonneg :
    ¬ ∀ (P : Veil.Process Unit) (refer : List Unit → Unit → Bool) (r : ℝ),
      (∀ h, Veil.Reach P h → r ≤ Veil.harmNext P refer h) →
      ∀ J t h, Veil.Reach P h →
        fewerWithin P refer J t h ≤ ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j) := by
  sorry

/-- **Control for `reaches_every_cap`: `r > 0` is needed.** One outcome, never a referral: the premise holds with
`r = 0`, and fewer than one of the first `t` rounds refers the party with chance `1` for every `t`. -/
theorem cap_needs_r_pos :
    ¬ ∀ (P : Veil.Process Unit) (refer : List Unit → Unit → Bool) (r : ℝ),
      (∀ h, Veil.Reach P h → r ≤ Veil.harmNext P refer h) → ∀ J : ℕ,
        Filter.Tendsto (fun t : ℕ => fewerWithin P refer J t []) Filter.atTop (nhds 0) := by
  sorry

/-! ## Controls added after the blind read: one for each premise found needed that the controls above do not cover. Each states that the claim fails with that premise dropped and every other
premise kept; the instance is named in its docstring. -/

/-- **Control for `pass_le_gap`: `0 ≤ q'` is needed.** `q' = qbar = −1`, `θ = 0`, `θr = 1`, `a = 0`, `Δ = 1`: the
attempt's chance `1` exceeds `qbar + Δ` plus the plant's chance, `0`. -/
theorem gap_needs_q_nonneg :
    ¬ ∀ (q' qbar θ θr a Δ : ℝ), q' ≤ 1 → q' ≤ qbar → 0 ≤ a → 0 ≤ Δ → θr ≤ θ + Δ →
      q' + (1 - q') * θr ≤ (qbar + Δ) + (q' * a + (1 - q') * θ) := by
  sorry

/-- **Control for `pass_le_gap`: `q' ≤ 1` is needed.** `q' = qbar = 2`, `θ = 0`, `θr = −100`, `a = Δ = 0`: `102 ≤ 2`
fails. -/
theorem gap_needs_q_le_one :
    ¬ ∀ (q' qbar θ θr a Δ : ℝ), 0 ≤ q' → q' ≤ qbar → 0 ≤ a → 0 ≤ Δ → θr ≤ θ + Δ →
      q' + (1 - q') * θr ≤ (qbar + Δ) + (q' * a + (1 - q') * θ) := by
  sorry

/-- **Control for `pass_le_gap`: `q' ≤ qbar` is needed.** `q' = 1`, `qbar = 0`, everything else `0`: `1 ≤ 0` fails. -/
theorem gap_needs_q_le_qbar :
    ¬ ∀ (q' qbar θ θr a Δ : ℝ), 0 ≤ q' → q' ≤ 1 → 0 ≤ a → 0 ≤ Δ → θr ≤ θ + Δ →
      q' + (1 - q') * θr ≤ (qbar + Δ) + (q' * a + (1 - q') * θ) := by
  sorry

/-- **Control for `pass_le_gap`: `0 ≤ a` is needed.** `q' = qbar = 1`, `a = −1`, everything else `0`: `1 ≤ 0` fails. -/
theorem gap_needs_a_nonneg :
    ¬ ∀ (q' qbar θ θr a Δ : ℝ), 0 ≤ q' → q' ≤ 1 → q' ≤ qbar → 0 ≤ Δ → θr ≤ θ + Δ →
      q' + (1 - q') * θr ≤ (qbar + Δ) + (q' * a + (1 - q') * θ) := by
  sorry

/-- **Control for `pass_le_gap`: `θr ≤ θ + Δ` is needed.** `θr = 10`, everything else `0`: `10 ≤ 0` fails. -/
theorem gap_needs_theta_gap :
    ¬ ∀ (q' qbar θ θr a Δ : ℝ), 0 ≤ q' → q' ≤ 1 → q' ≤ qbar → 0 ≤ a → 0 ≤ Δ →
      q' + (1 - q') * θr ≤ (qbar + Δ) + (q' * a + (1 - q') * θ) := by
  sorry

/-- **Control for `seat_draw_share`: the count `|Adv| ≤ bound` is needed.** One seat, the adversary's, and
`bound = 0`: the share `1` exceeds `0`. -/
theorem seat_share_needs_count :
    ¬ ∀ (N' : ℕ) (Adv : Finset (Fin N')) (bound : ℝ),
      ∑ i : Fin N', (if i ∈ Adv then (1 : ℝ) / N' else 0) ≤ bound / N' := by
  sorry

/-- **Control for `refusal_mostly_adversarial`: `0 ≤ f` is needed.** `q = 5/2`, `f = −5/2`: `(1 − q)·f = 15/4` is not
below `q`. -/
theorem refusal_needs_f_nonneg :
    ¬ ∀ (q f : ℝ), f < q → (1 - q) * f < q := by
  sorry

/-- **Control for `refusal_mostly_adversarial`: `f < q` is needed.** `q = f = 0`: `0 < 0` fails. -/
theorem refusal_needs_f_lt_q :
    ¬ ∀ (q f : ℝ), 0 ≤ f → (1 - q) * f < q := by
  sorry

/-- **Control for `distinct_le_independent`: the law must be nonnegative.** One seat, `j = 2`, weight `−1` on the
pattern in which it passes: no two distinct seats exist (the left side is `0`), while two independent draws give
`−1`. -/
theorem distinct_needs_Q_nonneg :
    ¬ ∀ (N j : ℕ) (Q : (Fin N → Bool) → ℝ),
      (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass Q S) / (N.choose j : ℝ) ≤
        (∑ t : Fin j → Fin N, ∑ σ, Q σ * (if ∀ l, σ (t l) = true then 1 else 0)) / (N : ℝ) ^ j := by
  sorry

/-- **Control for `draws_le`: the weights must be nonnegative.** One seat, the adversary's, refusing every plant;
one state of weight `−1`; `k = 1`, `A = 2` (`q̄_1 = 2`): the attempt's chance `−1` exceeds the bound `2·(−1) = −2`. -/
theorem draws_needs_w_nonneg :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, (Adv ω).card ≤ A) → k ≤ N →
      attemptPass N k w Q Adv ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) * plantMoment N j w Q := by
  sorry

/-- **Control for `draws_le`: the law of the answers must be nonnegative.** One honest seat, `A = 1`, `k = 1`, weight
`−1` on the pattern in which it refuses: the attempt passes with chance `0`, while the bound is
`q̄_1·π_0 + π_1 = 1·(−1) + 0 = −1`. -/
theorem draws_needs_Q_nonneg :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → (∀ ω, (Adv ω).card ≤ A) → k ≤ N →
      attemptPass N k w Q Adv ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) * plantMoment N j w Q := by
  sorry

/-- **Control for `draws_le`: the count `|Adv| ≤ A` is needed.** One seat, the adversary's, refusing every plant,
`A = 0`, `k = 1`: the attempt passes with chance `1`, while the bound is `0`. -/
theorem draws_needs_count :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → k ≤ N →
      attemptPass N k w Q Adv ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) * plantMoment N j w Q := by
  sorry

/-- **Control for `draws_pair_le`: the weights must be nonnegative.** Two seats, `k = 2`, `A = 2`; a state of weight
`2` in which both seats are the adversary's and refuse every plant, and a state of weight `−1` with no adversarial
seat and every seat passing: the attempt's chance `1` exceeds the bound `4 + 4·(−1) + (−1) = −1`. -/
theorem pair_needs_w_nonneg :
    ¬ ∀ (N A k : ℕ) (w : Bool → ℝ) (Q : Bool → (Fin N → Bool) → ℝ) (Adv : Bool → Finset (Fin N)),
      ∑ ω, w ω = 1 → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) → 2 ≤ k → k ≤ N →
      attemptPass N k w Q Adv ≤
        qbarK N A 2 ^ 2 + 2 * qbarK N A 2 * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  sorry

/-- **Control for `draws_pair_le`: the weights must sum to one.** Two seats, both the adversary's, refusing every
plant, one state of weight `5`, `k = 2`, `A = 2`: the attempt's chance `5` exceeds the bound `q̄_2^2 = 4`. -/
theorem pair_needs_w_total :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) → 2 ≤ k → k ≤ N →
      attemptPass N k w Q Adv ≤
        qbarK N A 2 ^ 2 + 2 * qbarK N A 2 * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  sorry

/-- **Control for `draws_pair_le`: the law of the answers must be nonnegative.** Two seats, seat `0` the adversary's,
`A = 1`, `k = 2`; weight `2` on the pattern in which only seat `1` passes and `−1` on the pattern in which both pass:
the attempt passes with chance `1`, while the bound is `1 + 2·0 + (−1) = 0`. -/
theorem pair_needs_Q_nonneg :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) → 2 ≤ k → k ≤ N →
      attemptPass N k w Q Adv ≤
        qbarK N A 2 ^ 2 + 2 * qbarK N A 2 * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  sorry

/-- **Control for `draws_pair_le`: each state's law must sum to one.** Two seats, both the adversary's, `A = 2`,
`k = 2`, weight `5` on the pattern in which both refuse: the attempt's chance `5` exceeds the bound `4`. -/
theorem pair_needs_Q_total :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, (Adv ω).card ≤ A) → 2 ≤ k → k ≤ N →
      attemptPass N k w Q Adv ≤
        qbarK N A 2 ^ 2 + 2 * qbarK N A 2 * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  sorry

/-- **Control for `draws_pair_le`: the count `|Adv| ≤ A` is needed.** Two seats, both the adversary's, refusing every
plant, `A = 0`, `k = 2`: the attempt passes with chance `1`, while the bound is `0`. -/
theorem pair_needs_count :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → 2 ≤ k → k ≤ N →
      attemptPass N k w Q Adv ≤
        qbarK N A 2 ^ 2 + 2 * qbarK N A 2 * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  sorry

/-- **Control for `draws_pair_le`: `2 ≤ k` is needed.** Two honest seats, `A = 0`, `k = 1`, seat `0` passing and
seat `1` refusing: one seat passes with chance `1/2`, while the bound is `π_2 = 0`. -/
theorem pair_needs_two :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) →
      k ≤ N →
      attemptPass N k w Q Adv ≤
        qbarK N A 2 ^ 2 + 2 * qbarK N A 2 * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  sorry

/-- **Control for `from_plants`: the weights must be nonnegative.** One honest seat passing every plant, `A = 0`,
`k = 1`, a blind state of weight `1` and an unblind one of weight `−1`: `1 ≤ π_1 = 0` fails. -/
theorem needs_w_nonneg :
    ¬ ∀ (N A k : ℕ) (w : Bool → ℝ) (Q : Bool → (Fin N → Bool) → ℝ) (Adv : Bool → Finset (Fin N))
      (blind : Bool → Bool),
      (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) → k ≤ N →
      (∀ ω, blind ω = true → ∀ σ, Q ω σ ≠ 0 → ∀ i, i ∉ Adv ω → σ i = true) →
      qbarK N A k < 1 →
      (∑ ω, if blind ω = true then w ω else 0) ≤ plantMoment N k w Q / (1 - qbarK N A k) ^ k := by
  sorry

/-- **Control for `from_plants`: the law of the answers must be nonnegative.** Two seats, seat `0` the
adversary's, `A = 1`, `k = 1`, a blind state of weight `1` whose law puts `2` on the pattern in which only seat `1`
passes and `−1` on the one in which both pass: `π_1 = 0`, `q̄_1 = 1/2`, and `1 ≤ 0` fails. -/
theorem needs_Q_nonneg :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N))
      (blind : Unit → Bool),
      (∀ ω, 0 ≤ w ω) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) → k ≤ N →
      (∀ ω, blind ω = true → ∀ σ, Q ω σ ≠ 0 → ∀ i, i ∉ Adv ω → σ i = true) →
      qbarK N A k < 1 →
      (∑ ω, if blind ω = true then w ω else 0) ≤ plantMoment N k w Q / (1 - qbarK N A k) ^ k := by
  sorry

/-- **Control for `from_plants`: each state's law must sum to one.** One honest seat, `A = 0`, `k = 1`, a blind
state of weight `1` whose law is `0` everywhere: `1 ≤ π_1 = 0` fails. -/
theorem needs_Q_total :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N))
      (blind : Unit → Bool),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, (Adv ω).card ≤ A) → k ≤ N →
      (∀ ω, blind ω = true → ∀ σ, Q ω σ ≠ 0 → ∀ i, i ∉ Adv ω → σ i = true) →
      qbarK N A k < 1 →
      (∑ ω, if blind ω = true then w ω else 0) ≤ plantMoment N k w Q / (1 - qbarK N A k) ^ k := by
  sorry

/-- **Control for `from_plants`: the count `|Adv| ≤ A` is needed.** One seat, the adversary's, refusing every
plant, `A = 0`, `k = 1`, a blind state of weight `1`: `1 ≤ π_1 = 0` fails. -/
theorem needs_count :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N))
      (blind : Unit → Bool),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → k ≤ N →
      (∀ ω, blind ω = true → ∀ σ, Q ω σ ≠ 0 → ∀ i, i ∉ Adv ω → σ i = true) →
      qbarK N A k < 1 →
      (∑ ω, if blind ω = true then w ω else 0) ≤ plantMoment N k w Q / (1 - qbarK N A k) ^ k := by
  sorry

/-- **Control for `from_plants`: in a blind state every honest seat must pass.** One honest seat refusing every
plant, `A = 0`, `k = 1`, a state of weight `1` called blind: `1 ≤ π_1 = 0` fails. -/
theorem needs_honest_pass :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N))
      (blind : Unit → Bool),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) → k ≤ N →
      qbarK N A k < 1 →
      (∑ ω, if blind ω = true then w ω else 0) ≤ plantMoment N k w Q / (1 - qbarK N A k) ^ k := by
  sorry

/-- **Control for `class_intersection`: `b > 0` is needed.** At `b = 0` no witness exists: a positive weight on
`A ∩ B` with pass chance `1` makes the mean on `A` positive. -/
theorem class_needs_b_pos :
    ¬ ∀ b : ℝ, ∃ (w θ : Fin 3 → ℝ) (A B : Finset (Fin 3)), (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) ∧
      ∑ i ∈ A, w i * θ i ≤ b * ∑ i ∈ A, w i ∧ ∑ i ∈ B, w i * θ i ≤ b * ∑ i ∈ B, w i ∧
      0 < ∑ i ∈ A ∩ B, w i ∧ ∀ i ∈ A ∩ B, θ i = 1 := by
  sorry

open Classical in
/-- **Control for `uncertified_outside`: the band must have positive weight.** One state of weight `0`; `Λ` empty and
the band everything; records that see nothing and the bound `0`: the ratio is `0/0 = 0`, the bound is valid, and
`1 ≤ 0` fails. -/
theorem uncertified_needs_weight :
    ¬ ∀ (w load : Unit → ℝ) (Λ band : Set ℝ) (adm : ℝ → Prop) (allPass : ℝ → ℝ) (b₁ : ℝ)
      (rec : (Unit → ℝ) → ℝ) (bound : ℝ → ℝ), adm b₁ → allPass b₁ = 1 →
      (∀ θ θ' : Unit → ℝ, (∀ ω, load ω ∈ Λ → θ ω = θ' ω) → rec θ = rec θ') →
      (∀ ω, load ω ∈ band → load ω ∉ Λ) →
      (∀ θ : Unit → ℝ, (∀ ω, adm (θ ω)) →
        (∑ ω, if load ω ∈ band then w ω * allPass (θ ω) else 0) / (∑ ω, if load ω ∈ band then w ω else 0) ≤
          bound (rec θ)) →
      ∀ θ : Unit → ℝ, (∀ ω, adm (θ ω)) → 1 ≤ bound (rec θ) := by
  sorry

open Classical in
/-- **Control for `uncertified_outside`: the all-pass behavior must be admissible.** One state of weight `1`, `Λ`
empty, the band everything, behaviors in `[0, 1/2]`, `allPass` the identity and `b₁ = 1` (not admissible), records
that see nothing and the bound `1/2`: the bound is valid, and `1 ≤ 1/2` fails. -/
theorem uncertified_needs_b1_admissible :
    ¬ ∀ (w load : Unit → ℝ) (Λ band : Set ℝ) (adm : ℝ → Prop) (allPass : ℝ → ℝ) (b₁ : ℝ)
      (rec : (Unit → ℝ) → ℝ) (bound : ℝ → ℝ), allPass b₁ = 1 →
      (∀ θ θ' : Unit → ℝ, (∀ ω, load ω ∈ Λ → θ ω = θ' ω) → rec θ = rec θ') →
      (∀ ω, load ω ∈ band → load ω ∉ Λ) →
      0 < (∑ ω, if load ω ∈ band then w ω else 0) →
      (∀ θ : Unit → ℝ, (∀ ω, adm (θ ω)) →
        (∑ ω, if load ω ∈ band then w ω * allPass (θ ω) else 0) / (∑ ω, if load ω ∈ band then w ω else 0) ≤
          bound (rec θ)) →
      ∀ θ : Unit → ℝ, (∀ ω, adm (θ ω)) → 1 ≤ bound (rec θ) := by
  sorry

open Classical in
/-- **Control for `uncertified_outside`: the all-pass behavior must pass with chance `1`.** As in
`uncertified_needs_b1_admissible`, with behaviors in `[0, 1]`, `b₁ = 1` admissible and `allPass b = b/2`: the bound
`1/2` is valid, and `1 ≤ 1/2` fails. -/
theorem uncertified_needs_all_pass_one :
    ¬ ∀ (w load : Unit → ℝ) (Λ band : Set ℝ) (adm : ℝ → Prop) (allPass : ℝ → ℝ) (b₁ : ℝ)
      (rec : (Unit → ℝ) → ℝ) (bound : ℝ → ℝ), adm b₁ →
      (∀ θ θ' : Unit → ℝ, (∀ ω, load ω ∈ Λ → θ ω = θ' ω) → rec θ = rec θ') →
      (∀ ω, load ω ∈ band → load ω ∉ Λ) →
      0 < (∑ ω, if load ω ∈ band then w ω else 0) →
      (∀ θ : Unit → ℝ, (∀ ω, adm (θ ω)) →
        (∑ ω, if load ω ∈ band then w ω * allPass (θ ω) else 0) / (∑ ω, if load ω ∈ band then w ω else 0) ≤
          bound (rec θ)) →
      ∀ θ : Unit → ℝ, (∀ ω, adm (θ ω)) → 1 ≤ bound (rec θ) := by
  sorry

open Classical in
/-- **Control for `uncertified_outside`: the bound must be valid.** One state of weight `1`, `Λ` empty, the band
everything, behaviors in `[0, 1]`, `allPass` the identity, `b₁ = 1`, records that see nothing and the bound `0`:
`1 ≤ 0` fails. -/
theorem uncertified_needs_valid :
    ¬ ∀ (w load : Unit → ℝ) (Λ band : Set ℝ) (adm : ℝ → Prop) (allPass : ℝ → ℝ) (b₁ : ℝ)
      (rec : (Unit → ℝ) → ℝ) (bound : ℝ → ℝ), adm b₁ → allPass b₁ = 1 →
      (∀ θ θ' : Unit → ℝ, (∀ ω, load ω ∈ Λ → θ ω = θ' ω) → rec θ = rec θ') →
      (∀ ω, load ω ∈ band → load ω ∉ Λ) →
      0 < (∑ ω, if load ω ∈ band then w ω else 0) →
      ∀ θ : Unit → ℝ, (∀ ω, adm (θ ω)) → 1 ≤ bound (rec θ) := by
  sorry

/-- **Control for `load_change`: the seat-time must be positive.** One class, `n = 1`, `k = 0`, `τ = 1`, `k' = 1` and
`S = 0`: both loads are `x/0 = 0`, and the strict rise fails. -/
theorem load_needs_seat_time :
    ¬ ∀ (n k : Unit → ℝ) (τ S : ℝ) (c₀ : Unit) (k' : ℝ),
      0 < n c₀ → 0 < τ → k c₀ < k' →
        (∑ c, n c * k c * τ) / S < (∑ c, n c * Function.update k c₀ k' c * τ) / S := by
  sorry

/-- **Control for `redraw_escape_le`: every draw's chance must be at most `ῑ`.** One draw passing with chance `1` and
`ῑ = 0`: the attempt escapes with chance `1`, above `1 − (1 − 0)^1 = 0`. -/
theorem redraw_needs_p_le :
    ¬ ∀ (r : ℕ) (p : Fin (r + 1) → ℝ) (ι : ℝ), ι ≤ 1 →
      ∑ ω, (if ∃ i, ω i = true then indepLaw p ω else 0) ≤ 1 - (1 - ι) ^ (r + 1) := by
  sorry

/-- **Control for `first_draw_le`: the law must be nonnegative.** One draw, weight `−1` on its passing, `ῑ = −1`, and
a protocol that never executes: the first draw "passes with chance" `−1 ≤ ῑ`, and the escape chance `0` exceeds
`ῑ`. -/
theorem first_draw_needs_P_nonneg :
    ¬ ∀ (r : ℕ) (P : (Fin (r + 1) → Bool) → ℝ) (esc : (Fin (r + 1) → Bool) → Bool) (ι : ℝ),
      (∀ ω, esc ω = true → ω 0 = true) → ∑ ω, (if ω 0 = true then P ω else 0) ≤ ι →
      ∑ ω, (if esc ω = true then P ω else 0) ≤ ι := by
  sorry

/-- **Control for `first_draw_le`: the first draw's chance must be at most `ῑ`.** One draw that always passes and is
executed, and `ῑ = 0`: the escape chance `1` exceeds `0`. -/
theorem first_draw_needs_bound :
    ¬ ∀ (r : ℕ) (P : (Fin (r + 1) → Bool) → ℝ) (esc : (Fin (r + 1) → Bool) → Bool) (ι : ℝ),
      (∀ ω, 0 ≤ P ω) → (∀ ω, esc ω = true → ω 0 = true) →
      ∑ ω, (if esc ω = true then P ω else 0) ≤ ι := by
  sorry

/-- **Control for `leak_by_term_le`: the bound on the next round's leak is needed.** One outcome a round, a leak
every round, `ℓ = 0`: within one round the configuration has leaked with chance `1`, above `1 − (1 − 0)^1 = 0`. -/
theorem leak_needs_next_bound :
    ¬ ∀ (P : Veil.Process Unit) (leak : List Unit → Unit → Bool) (ℓ : ℝ), ℓ ≤ 1 →
      ∀ T h, Veil.Reach P h → clean leak h → Veil.harmWithin P leak T h ≤ 1 - (1 - ℓ) ^ T := by
  sorry

/-- **Control for `term_pass_le`: the chances must sum to one.** Two outcomes of chance `1` each, one leaked, both
passing, `p_ℓ = ῑ = 1`: the attempt passes with chance `2`, above `1`. -/
theorem term_needs_total :
    ¬ ∀ (P : Bool → ℝ) (leaked pass : Bool → Bool) (pl ι : ℝ),
      (∀ ω, 0 ≤ P ω) → ι ≤ 1 →
      ∑ ω, (if leaked ω = true then P ω else 0) ≤ pl →
      ∑ ω, (if leaked ω = false ∧ pass ω = true then P ω else 0) ≤ ι * ∑ ω, (if leaked ω = false then P ω else 0) →
      ∑ ω, (if pass ω = true then P ω else 0) ≤ pl + (1 - pl) * ι := by
  sorry

/-- **Control for `term_pass_le`: the chances must be nonnegative.** Two outcomes of chance `2` and `−1`, both
leaked, the first passing, `p_ℓ = 1`, `ῑ = 0`: the attempt passes with chance `2`, above `1`. -/
theorem term_needs_nonneg :
    ¬ ∀ (P : Bool → ℝ) (leaked pass : Bool → Bool) (pl ι : ℝ),
      ∑ ω, P ω = 1 → ι ≤ 1 →
      ∑ ω, (if leaked ω = true then P ω else 0) ≤ pl →
      ∑ ω, (if leaked ω = false ∧ pass ω = true then P ω else 0) ≤ ι * ∑ ω, (if leaked ω = false then P ω else 0) →
      ∑ ω, (if pass ω = true then P ω else 0) ≤ pl + (1 - pl) * ι := by
  sorry

/-- **Control for `term_pass_le`: the bound on the leak is needed.** One outcome, leaked and passing, `p_ℓ = ῑ = 0`:
the attempt passes with chance `1`, above `0`. -/
theorem term_needs_leak_bound :
    ¬ ∀ (P : Unit → ℝ) (leaked pass : Unit → Bool) (pl ι : ℝ),
      (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 → ι ≤ 1 →
      ∑ ω, (if leaked ω = false ∧ pass ω = true then P ω else 0) ≤ ι * ∑ ω, (if leaked ω = false then P ω else 0) →
      ∑ ω, (if pass ω = true then P ω else 0) ≤ pl + (1 - pl) * ι := by
  sorry

/-- **Control for `term_pass_le`: the bound on an unleaked pass is needed.** One outcome, unleaked and passing,
`p_ℓ = ῑ = 0`: the attempt passes with chance `1`, above `0`. -/
theorem term_needs_clean_bound :
    ¬ ∀ (P : Unit → ℝ) (leaked pass : Unit → Bool) (pl ι : ℝ),
      (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 → ι ≤ 1 →
      ∑ ω, (if leaked ω = true then P ω else 0) ≤ pl →
      ∑ ω, (if pass ω = true then P ω else 0) ≤ pl + (1 - pl) * ι := by
  sorry

/-- **Control for `two_bounds`: the chances must be nonnegative.** Two rounds: a blind one whose configuration
fails, of chance `1`, and one whose configuration fails without its being blind, of chance `−1`; `s_c = s_w = 0`:
`1 ≤ 0` fails. -/
theorem two_bounds_needs_nonneg :
    ¬ ∀ (P : Bool → ℝ) (blind cfg world : Bool → Bool) (sc sw : ℝ),
      (∀ ω, blind ω = true → cfg ω = true ∨ world ω = true) →
      ∑ ω, (if cfg ω = true then P ω else 0) ≤ sc → ∑ ω, (if world ω = true then P ω else 0) ≤ sw →
      ∑ ω, (if blind ω = true then P ω else 0) ≤ sc + sw := by
  sorry

/-- **Control for `two_bounds`: a blind round must have a cause.** One round, blind with neither cause, of
chance `1`, `s_c = s_w = 0`: `1 ≤ 0` fails. -/
theorem two_bounds_needs_cause :
    ¬ ∀ (P : Unit → ℝ) (blind cfg world : Unit → Bool) (sc sw : ℝ),
      (∀ ω, 0 ≤ P ω) →
      ∑ ω, (if cfg ω = true then P ω else 0) ≤ sc → ∑ ω, (if world ω = true then P ω else 0) ≤ sw →
      ∑ ω, (if blind ω = true then P ω else 0) ≤ sc + sw := by
  sorry

/-- **Control for `two_bounds`: the bound on the configuration is needed.** One round of chance `1`, blind
because its configuration fails, `s_c = s_w = 0`: `1 ≤ 0` fails. -/
theorem two_bounds_needs_cfg_bound :
    ¬ ∀ (P : Unit → ℝ) (blind cfg world : Unit → Bool) (sc sw : ℝ),
      (∀ ω, 0 ≤ P ω) → (∀ ω, blind ω = true → cfg ω = true ∨ world ω = true) →
      ∑ ω, (if world ω = true then P ω else 0) ≤ sw →
      ∑ ω, (if blind ω = true then P ω else 0) ≤ sc + sw := by
  sorry

/-- **Control for `two_bounds`: the bound on the world is needed.** One round of chance `1`, blind because a cause
in the world fails, `s_c = s_w = 0`: `1 ≤ 0` fails. -/
theorem two_bounds_needs_world_bound :
    ¬ ∀ (P : Unit → ℝ) (blind cfg world : Unit → Bool) (sc sw : ℝ),
      (∀ ω, 0 ≤ P ω) → (∀ ω, blind ω = true → cfg ω = true ∨ world ω = true) →
      ∑ ω, (if cfg ω = true then P ω else 0) ≤ sc →
      ∑ ω, (if blind ω = true then P ω else 0) ≤ sc + sw := by
  sorry

/-- **Control for `correlated_judges_attain`: `1 ≤ τ` is needed.** One judge, `τ = 0`, `q = 0`: every vote meets the
threshold, and the panel "finds wrongly" with chance `q + (1 − q) = 1`, not `q = 0`. -/
theorem correlated_needs_tau_pos :
    ¬ ∀ (n τ : ℕ) (q : ℝ), τ ≤ n → 0 ≤ q → q ≤ 1 →
      ∑ σ : Fin n → Bool, (if τ ≤ (Finset.univ.filter fun i => σ i = true).card then
        (if σ = (fun _ => true) then q else if σ = (fun _ => false) then 1 - q else 0) else 0) = q := by
  sorry

/-- **Control for `correlated_judges_attain`: `τ ≤ n` is needed.** One judge, `τ = 2`, `q = 1`: no vote meets the
threshold, and the panel finds wrongly with chance `0`, not `q = 1`. -/
theorem correlated_needs_tau_le :
    ¬ ∀ (n τ : ℕ) (q : ℝ), 1 ≤ τ → 0 ≤ q → q ≤ 1 →
      ∑ σ : Fin n → Bool, (if τ ≤ (Finset.univ.filter fun i => σ i = true).card then
        (if σ = (fun _ => true) then q else if σ = (fun _ => false) then 1 - q else 0) else 0) = q := by
  sorry

/-- **Control for `markov_trials`: `n > 0` is needed.** `n = 0`, `q = τ = 1`, `ε_W = 0`, `J = 1`: the left side,
`0 ≤ 0`, holds, and the right side, `1 ≤ 0/0 = 0`, fails. -/
theorem markov_needs_n_pos :
    ¬ ∀ (εW n q τ : ℝ) (J : ℕ), 0 < q → 0 < τ → (J * (n * q / τ) ≤ εW ↔ (J : ℝ) ≤ εW * τ / (n * q)) := by
  sorry

/-- **Control for `markov_trials`: `q_J > 0` is needed.** `q = 0`, `n = τ = 1`, `ε_W = 0`, `J = 1`: the left side
holds and the right side fails. -/
theorem markov_needs_q_pos :
    ¬ ∀ (εW n q τ : ℝ) (J : ℕ), 0 < n → 0 < τ → (J * (n * q / τ) ≤ εW ↔ (J : ℝ) ≤ εW * τ / (n * q)) := by
  sorry

/-- **Control for `markov_trials`: `τ > 0` is needed.** `τ = 0`, `n = q = 1`, `ε_W = 0`, `J = 1`: the left side,
`0 ≤ 0`, holds, and the right side, `1 ≤ 0`, fails. -/
theorem markov_needs_tau_pos :
    ¬ ∀ (εW n q τ : ℝ) (J : ℕ), 0 < n → 0 < q → (J * (n * q / τ) ≤ εW ↔ (J : ℝ) ≤ εW * τ / (n * q)) := by
  sorry

/-- **Control for `two_step_floor`: `0 ≤ s₁` is needed.** `s₁ = e₁ = −1`, `s₂ = 1`, `e₂ = 2`, `r₁ = 0`, `r₂ = 1`:
`s₁·s₂ = −1` is above `e₁·e₂ = −2`. -/
theorem two_step_needs_s1_nonneg :
    ¬ ∀ (s₁ s₂ r₁ r₂ e₁ e₂ : ℝ), 0 ≤ s₂ → s₁ ≤ e₁ → s₂ ≤ e₂ → e₁ ≤ s₁ + r₁ → e₂ ≤ s₂ + r₂ →
      s₁ * s₂ ≤ e₁ * e₂ ∧ e₁ * e₂ ≤ (s₁ + r₁) * (s₂ + r₂) := by
  sorry

/-- **Control for `two_step_floor`: `0 ≤ s₂` is needed.** The mirror image: `s₂ = e₂ = −1`, `s₁ = 1`, `e₁ = 2`,
`r₁ = 1`, `r₂ = 0`. -/
theorem two_step_needs_s2_nonneg :
    ¬ ∀ (s₁ s₂ r₁ r₂ e₁ e₂ : ℝ), 0 ≤ s₁ → s₁ ≤ e₁ → s₂ ≤ e₂ → e₁ ≤ s₁ + r₁ → e₂ ≤ s₂ + r₂ →
      s₁ * s₂ ≤ e₁ * e₂ ∧ e₁ * e₂ ≤ (s₁ + r₁) * (s₂ + r₂) := by
  sorry

/-- **Control for `two_step_floor`: `s₁ ≤ e₁` is needed.** `s₁ = 1`, `e₁ = 0`, `s₂ = e₂ = 1`, `r₁ = r₂ = 0`: `1 ≤ 0`
fails. -/
theorem two_step_needs_floor1 :
    ¬ ∀ (s₁ s₂ r₁ r₂ e₁ e₂ : ℝ), 0 ≤ s₁ → 0 ≤ s₂ → s₂ ≤ e₂ → e₁ ≤ s₁ + r₁ → e₂ ≤ s₂ + r₂ →
      s₁ * s₂ ≤ e₁ * e₂ ∧ e₁ * e₂ ≤ (s₁ + r₁) * (s₂ + r₂) := by
  sorry

/-- **Control for `two_step_floor`: `s₂ ≤ e₂` is needed.** The mirror image of `two_step_needs_floor1`. -/
theorem two_step_needs_floor2 :
    ¬ ∀ (s₁ s₂ r₁ r₂ e₁ e₂ : ℝ), 0 ≤ s₁ → 0 ≤ s₂ → s₁ ≤ e₁ → e₁ ≤ s₁ + r₁ → e₂ ≤ s₂ + r₂ →
      s₁ * s₂ ≤ e₁ * e₂ ∧ e₁ * e₂ ≤ (s₁ + r₁) * (s₂ + r₂) := by
  sorry

/-- **Control for `two_step_floor`: `e₁ ≤ s₁ + r₁` is needed.** `s₁ = 0`, `e₁ = 1`, `s₂ = e₂ = 1`, `r₁ = r₂ = 0`:
`1 ≤ 0` fails. -/
theorem two_step_needs_residual1 :
    ¬ ∀ (s₁ s₂ r₁ r₂ e₁ e₂ : ℝ), 0 ≤ s₁ → 0 ≤ s₂ → s₁ ≤ e₁ → s₂ ≤ e₂ → e₂ ≤ s₂ + r₂ →
      s₁ * s₂ ≤ e₁ * e₂ ∧ e₁ * e₂ ≤ (s₁ + r₁) * (s₂ + r₂) := by
  sorry

/-- **Control for `two_step_floor`: `e₂ ≤ s₂ + r₂` is needed.** The mirror image of `two_step_needs_residual1`. -/
theorem two_step_needs_residual2 :
    ¬ ∀ (s₁ s₂ r₁ r₂ e₁ e₂ : ℝ), 0 ≤ s₁ → 0 ≤ s₂ → s₁ ≤ e₁ → s₂ ≤ e₂ → e₁ ≤ s₁ + r₁ →
      s₁ * s₂ ≤ e₁ * e₂ ∧ e₁ * e₂ ≤ (s₁ + r₁) * (s₂ + r₂) := by
  sorry

/-- **Control for `ledger_selection_le`: the weights must be nonnegative.** Two states of weight `1` and `−1`, harm
chance `1` in each, and an adversary that attacks only in the first: `1 ≤ 0` fails. -/
theorem selection_needs_w_nonneg :
    ¬ ∀ (w η : Bool → ℝ) (S : Finset Bool), (∀ ω, 0 ≤ η ω) → ∑ ω ∈ S, w ω * η ω ≤ ∑ ω, w ω * η ω := by
  sorry

/-- **Control for `ledger_selection_le`: the harm chances must be nonnegative.** Two states of weight `1`, harm chance
`1` and `−1`, and an adversary that attacks only in the first: `1 ≤ 0` fails. -/
theorem selection_needs_eta_nonneg :
    ¬ ∀ (w η : Bool → ℝ) (S : Finset Bool), (∀ ω, 0 ≤ w ω) → ∑ ω ∈ S, w ω * η ω ≤ ∑ ω, w ω * η ω := by
  sorry

/-- **Control for `wrongful_le_trials`: the bound given the past is needed.** One outcome a round, a wrongful finding
every round, no trials, `w = 0`: within one round the chance is `1`, above `w·E[N_1] = 0`. -/
theorem wrongful_needs_bound :
    ¬ ∀ (P : Veil.Process Unit) (wrong : List Unit → Unit → Bool) (trials : List Unit → Unit → ℝ) (w : ℝ),
      ∀ t h, Veil.Reach P h → Veil.harmWithin P wrong t h ≤ w * Veil.expTotal P.law trials t h := by
  sorry

/-- **Control for `wrongful_within_cap`: the bound given the past is needed.** As in `wrongful_needs_bound`, with the
cap `J = 0` (no trials are counted): within one round the chance is `1`, above `0`. -/
theorem within_cap_needs_bound :
    ¬ ∀ (P : Veil.Process Unit) (wrong : List Unit → Unit → Bool) (trials : List Unit → Unit → ℝ) (w J : ℝ),
      0 ≤ w → (∀ h, Veil.Reach P h → Veil.catchesAlong trials h ≤ J) → ∀ t : ℕ,
        Veil.harmWithin P wrong t [] ≤ w * Veil.expTotal P.law trials t [] := by
  sorry

/-- **Control for `wrongful_within_cap`: the cap on the trials counted is needed.** One outcome a round, one trial a
round that never finds wrongly, `w = 1`, `J = 0`: over one round `w·E[min(N, J)]`, here `w·E[N_1] = 1`, is above
`w·J = 0`. -/
theorem within_cap_needs_cap :
    ¬ ∀ (P : Veil.Process Unit) (wrong : List Unit → Unit → Bool) (trials : List Unit → Unit → ℝ) (w J : ℝ),
      0 ≤ w → (∀ h, Veil.Reach P h → Veil.harmNext P wrong h ≤ w * ∑ x, P.law h x * trials h x) → ∀ t : ℕ,
        w * Veil.expTotal P.law trials t [] ≤ w * J := by
  sorry

/-- **Control for `fewer_le_binomial`: the lower bound given the past is needed.** One outcome a round, never a
referral, `r = 1`: fewer than one of the next round's referrals happens with chance `1`, above
`C(1, 0)·1^0·0^1 = 0`. -/
theorem fewer_needs_bound :
    ¬ ∀ (P : Veil.Process Unit) (refer : List Unit → Unit → Bool) (r : ℝ), 0 ≤ r →
      ∀ J t h, Veil.Reach P h →
        fewerWithin P refer J t h ≤ ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j) := by
  sorry

/-- **Control for `reaches_every_cap`: the lower bound given the past is needed.** One outcome a round, never a
referral, `r = 1`: fewer than one of the first `t` rounds refers the party with chance `1` for every `t`. -/
theorem cap_needs_bound :
    ¬ ∀ (P : Veil.Process Unit) (refer : List Unit → Unit → Bool) (r : ℝ), 0 < r → ∀ J : ℕ,
      Filter.Tendsto (fun t : ℕ => fewerWithin P refer J t []) Filter.atTop (nhds 0) := by
  sorry

end Veil.PanelsControls
