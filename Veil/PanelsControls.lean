/-
veil: negative controls for `Veil.Panels`. PROOFS, 4 December 2026.
The statements are those of statements/PanelsControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Panels

open scoped BigOperators

namespace Veil.PanelsControls

open Veil.Panels

/-- (helper) Under a law of answers with weight `c` on the pattern `τ` and none elsewhere, the plants passed by the
sets of `j` seats add up to `c·C(m, j)`, `m` the seats passing under `τ`. -/
theorem ctl_one_subsets {N : ℕ} (τ : Fin N → Bool) (c : ℝ) (j : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass (fun σ => if σ = τ then c else 0) S =
      c * (((Finset.univ.filter fun i => τ i = true).card.choose j : ℕ) : ℝ) := by
  unfold plantPass
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum, count_subsets]

/-- **Control for `draws_le`: the panel must fit in the pool (`k ≤ N`).** One seat, adversarial (`A = 1`), whose answer
on a plant is a refusal, and a panel of three: no panel of three distinct seats exists, so the attempt's chance is
`0`, while `q̄_3 = 1/(1 − 3 + 1) = −1` makes the bound `C(3, 0)·(−1)^3·π_0 = −1`. -/
theorem draws_needs_k_le :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, (Adv ω).card ≤ A) →
      attemptPass N k w Q Adv ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) * plantMoment N j w Q := by
  intro h
  have := h 1 1 3 (fun _ => 1) (fun _ σ => if σ = (fun _ => false) then 1 else 0) (fun _ => Finset.univ)
    (by intro; norm_num) (by intro _ σ; split_ifs <;> norm_num) (by intro; simp)
  simp only [attemptPass, plantMoment, qbarK, Fintype.sum_unique, one_mul, ctl_one_subsets] at this
  norm_num [Finset.sum_range_succ, Nat.choose] at this

/-- **Control for `draws_pair_le`: the share per seat must be `q̄_2 = A/(N − 1)`, not `A/N`.** The ten-seat example
(`worked_distinct_breaks`): the attempt passes a panel of two with chance `1`, while
`(1/10)^2 + 2·(1/10)·(9/10) + 36/45 = 99/100`. -/
theorem pair_needs_qbar_k :
    ¬ ∀ (N A : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) →
      (∀ ω, (Adv ω).card ≤ A) → 2 ≤ N →
      attemptPass N 2 w Q Adv ≤
        ((A : ℝ) / N) ^ 2 + 2 * ((A : ℝ) / N) * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  intro h
  have := h 10 1 (fun _ : Unit => 1) (fun _ σ => if σ = tenSeatPattern then 1 else 0) (fun _ => {0})
    (by intro; norm_num) (by simp) (by intro _ σ; split_ifs <;> norm_num) (by intro; simp) (by intro; simp)
    (by norm_num)
  obtain ⟨h1, h2, h3, -⟩ := worked_distinct_breaks
  rw [h1, h2, h3] at this
  norm_num at this

/-- **Control for `from_plants`: `q̄_k < 1` is needed.** Three seats, all adversarial (`A = 3`), refusing every
plant, in a blind round of chance `1`, and `k = 2`: `q̄_2 = 3/2`, `π_2 = 0`, and `1 ≤ 0/(1 − 3/2)^2 = 0` fails. -/
theorem needs_q_lt_one :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N))
      (blind : Unit → Bool),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) → k ≤ N →
      (∀ ω, blind ω = true → ∀ σ, Q ω σ ≠ 0 → ∀ i, i ∉ Adv ω → σ i = true) →
      (∑ ω, if blind ω = true then w ω else 0) ≤ plantMoment N k w Q / (1 - qbarK N A k) ^ k := by
  intro h
  have := h 3 3 2 (fun _ => 1) (fun _ σ => if σ = (fun _ => false) then 1 else 0) (fun _ => Finset.univ)
    (fun _ => true) (by intro; norm_num) (by intro _ σ; split_ifs <;> norm_num) (by intro; simp) (by intro; simp)
    (by norm_num) (by intro _ _ _ _ i hi; exact absurd (Finset.mem_univ i) hi)
  simp only [plantMoment, Fintype.sum_unique, one_mul, ctl_one_subsets] at this
  norm_num [Nat.choose] at this

/-- **Control for `from_plants`: `k ≤ N` is needed.** No seats (`N = 0`, `A = 0`) and `k = 1`: `q̄_1 = 0/0 = 0 < 1`,
`π_1 = 0` since no seat can be drawn, and a blind round of chance `1` gives `1 ≤ 0`. -/
theorem needs_k_le :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N))
      (blind : Unit → Bool),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) →
      (∀ ω, blind ω = true → ∀ σ, Q ω σ ≠ 0 → ∀ i, i ∉ Adv ω → σ i = true) →
      qbarK N A k < 1 →
      (∑ ω, if blind ω = true then w ω else 0) ≤ plantMoment N k w Q / (1 - qbarK N A k) ^ k := by
  intro h
  have := h 0 0 1 (fun _ => 1) (fun _ _ => 1) (fun _ => ∅) (fun _ => true) (by intro; norm_num)
    (by intro _ _; norm_num) (by intro; simp) (by intro; simp) (by intro _ _ _ _ i; exact i.elim0)
    (by norm_num [qbarK])
  simp only [plantMoment, qbarK] at this
  norm_num at this

/-- (helper) Under a law of answers with weight `c` on the pattern `τ`, the passes of `j` seats drawn independently add
up to `c·m^j`, `m` the seats passing under `τ`. -/
theorem ctl_one_tuples {N j : ℕ} (τ : Fin N → Bool) (c : ℝ) :
    ∑ t : Fin j → Fin N, ∑ σ, (if σ = τ then c else 0) * (if ∀ l, σ (t l) = true then 1 else 0) =
      c * (((Finset.univ.filter fun i => τ i = true).card : ℕ) : ℝ) ^ j := by
  rw [← count_tuples, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Control for `distinct_le_independent`: the inequality runs one way.** Two seats, one passing the plant and one
refusing it: two distinct seats both pass with chance `0`, two independent draws with chance `1/4`. -/
theorem distinct_not_ge :
    ¬ ∀ (N j : ℕ) (Q : (Fin N → Bool) → ℝ), (∀ σ, 0 ≤ Q σ) →
      (∑ t : Fin j → Fin N, ∑ σ, Q σ * (if ∀ l, σ (t l) = true then 1 else 0)) / (N : ℝ) ^ j ≤
        (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass Q S) / (N.choose j : ℝ) := by
  intro h
  have := h 2 2 (fun σ => if σ = (fun i => decide (i = 0)) then 1 else 0) (by intro σ; split_ifs <;> norm_num)
  rw [ctl_one_tuples, ctl_one_subsets] at this
  have hc : (Finset.univ.filter fun i : Fin 2 => decide (i = 0) = true).card = 1 := by decide
  rw [hc] at this
  norm_num [Nat.choose] at this

/-- **Control for `pass_le_gap`: the gap must be nonnegative.** With `q' = qbar = 1`, `a = 0`, `θ = 1`, `θr = 0`
and `Δ = −1` (so `θr ≤ θ + Δ`), the attempt's chance `1` exceeds `qbar + Δ` plus the plant's chance, `0`. -/
theorem gap_needs_nonneg :
    ¬ ∀ (q' qbar θ θr a Δ : ℝ), 0 ≤ q' → q' ≤ 1 → q' ≤ qbar → 0 ≤ a → θr ≤ θ + Δ →
      q' + (1 - q') * θr ≤ (qbar + Δ) + (q' * a + (1 - q') * θ) := by
  intro h
  have := h 1 1 1 0 0 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `redraw_escape_le`: `ῑ ≤ 1` is needed.** Two draws that each pass with chance `1 ≤ ῑ = 2`: the attempt
escapes with chance `1`, above `1 − (1 − 2)^2 = 0`. -/
theorem redraw_needs_iota_le_one :
    ¬ ∀ (r : ℕ) (p : Fin (r + 1) → ℝ) (ι : ℝ), (∀ i, p i ≤ ι) →
      ∑ ω, (if ∃ i, ω i = true then indepLaw p ω else 0) ≤ 1 - (1 - ι) ^ (r + 1) := by
  intro h
  have := h 1 (fun _ => 1) 2 (by intro; norm_num)
  rw [redraw_escape_eq] at this
  norm_num at this

/-- (helper) A constant counted on the outcomes where `p` holds adds up to the constant times their number. -/
theorem ctl_sum_ite_const {β : Type*} [Fintype β] (p : β → Prop) [DecidablePred p] (c : ℝ) :
    ∑ ω, (if p ω then c else 0) = ((Finset.univ.filter p).card : ℝ) * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- **Control for `first_draw_le`: executing a redraw breaks the bound (Proposition 7.8(1) against (2)).** Two draws
that pass independently with chance `1/2` each; a protocol that executes any passing draw lets the attempt escape with
chance `3/4`, above the first draw's `1/2`. -/
theorem first_draw_needs_first :
    ¬ ∀ (r : ℕ) (P : (Fin (r + 1) → Bool) → ℝ) (esc : (Fin (r + 1) → Bool) → Bool) (ι : ℝ),
      (∀ ω, 0 ≤ P ω) → ∑ ω, (if ω 0 = true then P ω else 0) ≤ ι →
      ∑ ω, (if esc ω = true then P ω else 0) ≤ ι := by
  intro h
  have h2 : (Finset.univ.filter fun ω : Fin (1 + 1) → Bool => ω 0 = true).card = 2 := by decide
  have h3 : (Finset.univ.filter fun ω : Fin (1 + 1) → Bool => (ω 0 || ω 1) = true).card = 3 := by decide
  have := h 1 (fun _ => 1 / 4) (fun ω => ω 0 || ω 1) (1 / 2) (by intro; norm_num)
    (by rw [ctl_sum_ite_const, h2]; norm_num)
  rw [ctl_sum_ite_const, h3] at this
  norm_num at this

/-- **Control for `leak_by_term_le`: `ℓ ≤ 1` is needed.** Leaks with chance `1/2` a round (any `ℓ` above that bounds
the next round's chance) and `ℓ = 3`: within two rounds the configuration has leaked with chance `3/4`, above
`1 − (1 − 3)^2 = −3`. -/
theorem leak_needs_ell_le_one :
    ¬ ∀ (P : Veil.Process Bool) (leak : List Bool → Bool → Bool) (ℓ : ℝ),
      (∀ h, Veil.Reach P h → clean leak h → Veil.harmNext P leak h ≤ ℓ) →
      ∀ T h, Veil.Reach P h → clean leak h → Veil.harmWithin P leak T h ≤ 1 - (1 - ℓ) ^ T := by
  intro h
  let P : Veil.Process Bool := ⟨fun _ _ => 1 / 2, fun _ _ => by norm_num, fun _ => by norm_num⟩
  have := h P (fun _ x => x) 3 (by intro _ _ _; norm_num [Veil.harmNext, P]) 2 [] trivial trivial
  norm_num [Veil.harmWithin, P] at this

/-- **Control for `term_pass_le`: `ῑ ≤ 1` is needed.** One outcome, leaked and passed, with `p_ℓ = 3` and `ῑ = 2`:
the premises hold and the attempt passes with chance `1`, above `3 + (1 − 3)·2 = −1`. -/
theorem term_needs_iota_le_one :
    ¬ ∀ (P : Unit → ℝ) (leaked pass : Unit → Bool) (pl ι : ℝ),
      (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∑ ω, (if leaked ω = true then P ω else 0) ≤ pl →
      ∑ ω, (if leaked ω = false ∧ pass ω = true then P ω else 0) ≤ ι * ∑ ω, (if leaked ω = false then P ω else 0) →
      ∑ ω, (if pass ω = true then P ω else 0) ≤ pl + (1 - pl) * ι := by
  intro h
  have := h (fun _ => 1) (fun _ => true) (fun _ => true) 3 2 (by intro; norm_num) (by simp) (by simp)
    (by simp)
  norm_num at this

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
  intro h
  have := h (fun _ => 1) (fun _ => 0) Set.univ Set.univ id (fun r => r ())
    (fun θ θ' hθ => funext fun ω => hθ ω (Set.mem_univ _)) (by simp) (by intro θ _; simp) (fun _ => 0)
    (by intro; norm_num)
  norm_num at this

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
  intro h
  have := h (fun _ => 1) (fun _ => 0) ∅ Set.univ id (fun r => r ()) (by simp) (by simp) (by intro θ _; simp)
    (fun _ => 0) (by intro; norm_num)
  norm_num at this

/-- **Control for `worst_choice_iff`: the mean of the bounds does not serve.** Bounds `0` and `1` for two classes have
mean `1/2`; an adversary that always uses the second class escapes with chance `1`. -/
theorem worst_choice_not_mean :
    ¬ ∀ (β : Fin 2 → ℝ) (c : ℝ), (∑ i, β i) / 2 ≤ c →
      ∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → ∑ i, x i * β i ≤ c := by
  intro h
  have := h ![0, 1] (1 / 2) (by norm_num [Fin.sum_univ_two]) ![0, 1] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
  norm_num [Fin.sum_univ_two] at this

/-- **Control for `unit_share_eq`: units must hold seats (`c > 0`).** With `c = 0` the share of seats is `0/0 = 0`,
while one adversarial unit of one is the whole share `1`. -/
theorem unit_share_needs_seats :
    ¬ ∀ (a U c : ℕ), ((a * c : ℕ) : ℝ) / ((U * c : ℕ) : ℝ) = (a : ℝ) / U := by
  intro h
  have := h 1 1 0
  norm_num at this

/-- **Control for `worked_draws`: the text's "each below `s`" fails for `π_2`.** In the limit of a large pool, with
`s = 1/100`, `q̄ = 6/100` and honest seats missing with chance `1/10` outside blind rounds,
`π_2 = s·(94/100)^2 + (1 − s)·((94/100)/10)^2 = 0.017584` is not below `s` (Section 7). -/
theorem worked_pi2_not_below_s :
    ¬ (1 / 100 : ℝ) * (94 / 100) ^ 2 + 99 / 100 * (94 / 100 * (1 / 10)) ^ 2 < 1 / 100 := by
  norm_num

/-- (helper) Catches that are all zero add up to zero along every history. -/
theorem ctl_catches_zero {α : Type} (h : List α) : Veil.catchesAlong (fun _ _ => (0 : ℝ)) h = 0 := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [Veil.catchesAlong, ih]

/-- **Control for `wrongful_within_cap`: the bound `w·J` needs `w ≥ 0`.** One outcome, no wrongful finding, no trials,
`w = −1` and `J = 1`: the premises hold, and `w` times the expected trials, `0`, is above `w·J = −1`. -/
theorem within_cap_needs_w_nonneg :
    ¬ ∀ (P : Veil.Process Unit) (wrong : List Unit → Unit → Bool) (trials : List Unit → Unit → ℝ) (w J : ℝ),
      (∀ h, Veil.Reach P h → Veil.harmNext P wrong h ≤ w * ∑ x, P.law h x * trials h x) →
      (∀ h, Veil.Reach P h → Veil.catchesAlong trials h ≤ J) →
      ∀ t : ℕ, w * Veil.expTotal P.law trials t [] ≤ w * J := by
  intro h
  have := h ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩ (fun _ _ => false) (fun _ _ => 0) (-1) 1
    (by intro _ _; simp [Veil.harmNext]) (by intro hh _; rw [ctl_catches_zero]; norm_num) 0
  norm_num [Veil.expTotal] at this

/-- **Control for `wrongful_le_trials`: a cap per identity does not bound a life (Proposition 7.15(b)).** The nearby
claim that over a life, as within one identity, the chance of a wrongful finding is at most `w·J` is false. A party
tried once a round, each time as a new identity that exits at its cap `J = 1`: outcomes `Bool` with chance `1/2` each,
the trial finding wrongly on `true`, `w = 1/2`; within two rounds the chance is `3/4`, above `w·J = 1/2`. -/
theorem life_not_capped :
    ¬ ∀ (P : Veil.Process Bool) (wrong : List Bool → Bool → Bool) (trials : List Bool → Bool → ℝ) (w J : ℝ),
      0 ≤ w → (∀ h, Veil.Reach P h → Veil.harmNext P wrong h ≤ w * ∑ x, P.law h x * trials h x) →
      (∀ h x, trials h x ≤ J) → ∀ t : ℕ, Veil.harmWithin P wrong t [] ≤ w * J := by
  intro h
  let P : Veil.Process Bool := ⟨fun _ _ => 1 / 2, fun _ _ => by norm_num, fun _ => by norm_num⟩
  have := h P (fun _ x => x) (fun _ _ => 1) (1 / 2) 1 (by norm_num)
    (by intro _ _; norm_num [Veil.harmNext, P]) (by intro _ _; norm_num) 2
  norm_num [Veil.harmWithin, P] at this

/-- **Control for `fewer_le_binomial`: `r ≥ 0` is needed.** One outcome, never a referral, and `r = −1`: the premise
holds, and fewer than two of the next two rounds refer the party with chance `1`, above
`C(2, 0)·2^2 + C(2, 1)·(−1)·2 = 0`. -/
theorem fewer_needs_r_nonneg :
    ¬ ∀ (P : Veil.Process Unit) (refer : List Unit → Unit → Bool) (r : ℝ),
      (∀ h, Veil.Reach P h → r ≤ Veil.harmNext P refer h) →
      ∀ J t h, Veil.Reach P h →
        fewerWithin P refer J t h ≤ ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j) := by
  intro h
  have := h ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩ (fun _ _ => false) (-1)
    (by intro _ _; norm_num [Veil.harmNext]) 2 2 [] trivial
  norm_num [fewerWithin, Finset.sum_range_succ, Nat.choose] at this

/-- (helper) When no round refers the party, fewer than one referral happens within any number of rounds, with
chance `1`. -/
theorem ctl_fewer_never {α : Type} [Fintype α] (P : Veil.Process α) :
    ∀ (t : ℕ) (h : List α), fewerWithin P (fun _ _ => false) 1 t h = 1 := by
  intro t
  induction t with
  | zero => intro h; rfl
  | succ t ih =>
    intro h
    simp only [fewerWithin, Bool.false_eq_true, ↓reduceIte, ih, mul_one]
    exact P.total h

/-- **Control for `reaches_every_cap`: `r > 0` is needed.** One outcome, never a referral: the premise holds with
`r = 0`, and fewer than one of the first `t` rounds refers the party with chance `1` for every `t`. -/
theorem cap_needs_r_pos :
    ¬ ∀ (P : Veil.Process Unit) (refer : List Unit → Unit → Bool) (r : ℝ),
      (∀ h, Veil.Reach P h → r ≤ Veil.harmNext P refer h) → ∀ J : ℕ,
        Filter.Tendsto (fun t : ℕ => fewerWithin P refer J t []) Filter.atTop (nhds 0) := by
  intro h
  let P : Veil.Process Unit := ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩
  have := h P (fun _ _ => false) 0 (by intro _ _; norm_num [Veil.harmNext]) 1
  have h1 : (fun t : ℕ => fewerWithin P (fun _ _ => false) 1 t []) = fun _ => 1 :=
    funext fun t => ctl_fewer_never P t []
  rw [h1, tendsto_const_nhds_iff] at this
  norm_num at this

/-! ## Controls added after the blind read: one for each premise found needed that the controls above do not cover. Each states that the claim fails with that premise dropped and every other
premise kept; the instance is named in its docstring. -/

/-- **Control for `pass_le_gap`: `0 ≤ q'` is needed.** `q' = qbar = −1`, `θ = 0`, `θr = 1`, `a = 0`, `Δ = 1`: the
attempt's chance `1` exceeds `qbar + Δ` plus the plant's chance, `0`. -/
theorem gap_needs_q_nonneg :
    ¬ ∀ (q' qbar θ θr a Δ : ℝ), q' ≤ 1 → q' ≤ qbar → 0 ≤ a → 0 ≤ Δ → θr ≤ θ + Δ →
      q' + (1 - q') * θr ≤ (qbar + Δ) + (q' * a + (1 - q') * θ) := by
  intro h
  have := h (-1) (-1) 0 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `pass_le_gap`: `q' ≤ 1` is needed.** `q' = qbar = 2`, `θ = 0`, `θr = −100`, `a = Δ = 0`: `102 ≤ 2`
fails. -/
theorem gap_needs_q_le_one :
    ¬ ∀ (q' qbar θ θr a Δ : ℝ), 0 ≤ q' → q' ≤ qbar → 0 ≤ a → 0 ≤ Δ → θr ≤ θ + Δ →
      q' + (1 - q') * θr ≤ (qbar + Δ) + (q' * a + (1 - q') * θ) := by
  intro h
  have := h 2 2 0 (-100) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `pass_le_gap`: `q' ≤ qbar` is needed.** `q' = 1`, `qbar = 0`, everything else `0`: `1 ≤ 0` fails. -/
theorem gap_needs_q_le_qbar :
    ¬ ∀ (q' qbar θ θr a Δ : ℝ), 0 ≤ q' → q' ≤ 1 → 0 ≤ a → 0 ≤ Δ → θr ≤ θ + Δ →
      q' + (1 - q') * θr ≤ (qbar + Δ) + (q' * a + (1 - q') * θ) := by
  intro h
  have := h 1 0 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `pass_le_gap`: `0 ≤ a` is needed.** `q' = qbar = 1`, `a = −1`, everything else `0`: `1 ≤ 0` fails. -/
theorem gap_needs_a_nonneg :
    ¬ ∀ (q' qbar θ θr a Δ : ℝ), 0 ≤ q' → q' ≤ 1 → q' ≤ qbar → 0 ≤ Δ → θr ≤ θ + Δ →
      q' + (1 - q') * θr ≤ (qbar + Δ) + (q' * a + (1 - q') * θ) := by
  intro h
  have := h 1 1 0 0 (-1) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `pass_le_gap`: `θr ≤ θ + Δ` is needed.** `θr = 10`, everything else `0`: `10 ≤ 0` fails. -/
theorem gap_needs_theta_gap :
    ¬ ∀ (q' qbar θ θr a Δ : ℝ), 0 ≤ q' → q' ≤ 1 → q' ≤ qbar → 0 ≤ a → 0 ≤ Δ →
      q' + (1 - q') * θr ≤ (qbar + Δ) + (q' * a + (1 - q') * θ) := by
  intro h
  have := h 0 0 0 10 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `seat_draw_share`: the count `|Adv| ≤ bound` is needed.** One seat, the adversary's, and
`bound = 0`: the share `1` exceeds `0`. -/
theorem seat_share_needs_count :
    ¬ ∀ (N' : ℕ) (Adv : Finset (Fin N')) (bound : ℝ),
      ∑ i : Fin N', (if i ∈ Adv then (1 : ℝ) / N' else 0) ≤ bound / N' := by
  intro h
  have := h 1 Finset.univ 0
  norm_num at this

/-- **Control for `refusal_mostly_adversarial`: `0 ≤ f` is needed.** `q = 5/2`, `f = −5/2`: `(1 − q)·f = 15/4` is not
below `q`. -/
theorem refusal_needs_f_nonneg :
    ¬ ∀ (q f : ℝ), f < q → (1 - q) * f < q := by
  intro h
  have := h (5 / 2) (-5 / 2) (by norm_num)
  norm_num at this

/-- **Control for `refusal_mostly_adversarial`: `f < q` is needed.** `q = f = 0`: `0 < 0` fails. -/
theorem refusal_needs_f_lt_q :
    ¬ ∀ (q f : ℝ), 0 ≤ f → (1 - q) * f < q := by
  intro h
  have := h 0 0 (by norm_num)
  norm_num at this

/-- **Control for `distinct_le_independent`: the law must be nonnegative.** One seat, `j = 2`, weight `−1` on the
pattern in which it passes: no two distinct seats exist (the left side is `0`), while two independent draws give
`−1`. -/
theorem distinct_needs_Q_nonneg :
    ¬ ∀ (N j : ℕ) (Q : (Fin N → Bool) → ℝ),
      (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass Q S) / (N.choose j : ℝ) ≤
        (∑ t : Fin j → Fin N, ∑ σ, Q σ * (if ∀ l, σ (t l) = true then 1 else 0)) / (N : ℝ) ^ j := by
  intro h
  have := h 1 2 (fun σ => if σ = (fun _ => true) then -1 else 0)
  rw [ctl_one_tuples, ctl_one_subsets] at this
  norm_num [Nat.choose] at this

/-- (helper) Under a law of answers with weight `c` on the pattern `τ`, the attempt's passes over the panels of `k`
seats add up to `c` times the number of panels on which every honest seat (one not in `B`) passes under `τ`. -/
theorem ctl_one_attempt {N : ℕ} (τ : Fin N → Bool) (B : Finset (Fin N)) (c : ℝ) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∑ σ, (if σ = τ then c else 0) *
        (if ∀ i ∈ S, i ∉ B → σ i = true then 1 else 0) =
      c * ((((Finset.univ : Finset (Fin N)).powersetCard k).filter fun S => ∀ i ∈ S, i ∉ B → τ i = true).card : ℝ) := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum, Finset.sum_boole]

/-- **Control for `draws_le`: the weights must be nonnegative.** One seat, the adversary's, refusing every plant;
one state of weight `−1`; `k = 1`, `A = 2` (`q̄_1 = 2`): the attempt's chance `−1` exceeds the bound `2·(−1) = −2`. -/
theorem draws_needs_w_nonneg :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, (Adv ω).card ≤ A) → k ≤ N →
      attemptPass N k w Q Adv ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) * plantMoment N j w Q := by
  intro h
  have := h 1 2 1 (fun _ => -1) (fun _ σ => if σ = (fun _ => false) then 1 else 0) (fun _ => Finset.univ)
    (by intro _ σ; split_ifs <;> norm_num) (by intro; simp) le_rfl
  simp only [attemptPass, plantMoment, qbarK, Fintype.sum_unique, ctl_one_attempt, ctl_one_subsets] at this
  norm_num [Finset.sum_range_succ, Nat.choose] at this

/-- **Control for `draws_le`: the law of the answers must be nonnegative.** One honest seat, `A = 1`, `k = 1`, weight
`−1` on the pattern in which it refuses: the attempt passes with chance `0`, while the bound is
`q̄_1·π_0 + π_1 = 1·(−1) + 0 = −1`. -/
theorem draws_needs_Q_nonneg :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → (∀ ω, (Adv ω).card ≤ A) → k ≤ N →
      attemptPass N k w Q Adv ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) * plantMoment N j w Q := by
  intro h
  have := h 1 1 1 (fun _ => 1) (fun _ σ => if σ = (fun _ => false) then -1 else 0) (fun _ => ∅)
    (by intro; norm_num) (by intro; simp) le_rfl
  simp only [attemptPass, plantMoment, qbarK, Fintype.sum_unique, ctl_one_attempt, ctl_one_subsets] at this
  have c1 : (((Finset.univ : Finset (Fin 1)).powersetCard 1).filter
      (fun S => ∀ i ∈ S, i ∉ (∅ : Finset (Fin 1)) → false = true)).card = 0 := by decide
  rw [c1] at this
  norm_num [Finset.sum_range_succ, Nat.choose] at this

/-- **Control for `draws_le`: the count `|Adv| ≤ A` is needed.** One seat, the adversary's, refusing every plant,
`A = 0`, `k = 1`: the attempt passes with chance `1`, while the bound is `0`. -/
theorem draws_needs_count :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → k ≤ N →
      attemptPass N k w Q Adv ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) * plantMoment N j w Q := by
  intro h
  have := h 1 0 1 (fun _ => 1) (fun _ σ => if σ = (fun _ => false) then 1 else 0) (fun _ => Finset.univ)
    (by intro; norm_num) (by intro _ σ; split_ifs <;> norm_num) le_rfl
  simp only [attemptPass, plantMoment, qbarK, Fintype.sum_unique, ctl_one_attempt, ctl_one_subsets] at this
  norm_num [Finset.sum_range_succ, Nat.choose] at this

/-- **Control for `draws_pair_le`: the weights must be nonnegative.** Two seats, `k = 2`, `A = 2`; a state of weight
`2` in which both seats are the adversary's and refuse every plant, and a state of weight `−1` with no adversarial
seat and every seat passing: the attempt's chance `1` exceeds the bound `4 + 4·(−1) + (−1) = −1`. -/
theorem pair_needs_w_nonneg :
    ¬ ∀ (N A k : ℕ) (w : Bool → ℝ) (Q : Bool → (Fin N → Bool) → ℝ) (Adv : Bool → Finset (Fin N)),
      ∑ ω, w ω = 1 → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) → 2 ≤ k → k ≤ N →
      attemptPass N k w Q Adv ≤
        qbarK N A 2 ^ 2 + 2 * qbarK N A 2 * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  intro h
  have := h 2 2 2 (fun ω => if ω then 2 else -1) (fun ω σ => if σ = (fun _ => !ω) then 1 else 0)
    (fun ω => if ω then Finset.univ else ∅) (by norm_num [Fintype.sum_bool])
    (by intro _ σ; split_ifs <;> norm_num) (by intro; simp) (by intro ω; cases ω <;> simp) le_rfl le_rfl
  simp only [attemptPass, plantMoment, qbarK, Fintype.sum_bool, ctl_one_attempt, ctl_one_subsets] at this
  norm_num [Nat.choose] at this

/-- **Control for `draws_pair_le`: the weights must sum to one.** Two seats, both the adversary's, refusing every
plant, one state of weight `5`, `k = 2`, `A = 2`: the attempt's chance `5` exceeds the bound `q̄_2^2 = 4`. -/
theorem pair_needs_w_total :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) → 2 ≤ k → k ≤ N →
      attemptPass N k w Q Adv ≤
        qbarK N A 2 ^ 2 + 2 * qbarK N A 2 * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  intro h
  have := h 2 2 2 (fun _ => 5) (fun _ σ => if σ = (fun _ => false) then 1 else 0) (fun _ => Finset.univ)
    (by intro; norm_num) (by intro _ σ; split_ifs <;> norm_num) (by intro; simp) (by intro; simp) le_rfl le_rfl
  simp only [attemptPass, plantMoment, qbarK, Fintype.sum_unique, ctl_one_attempt, ctl_one_subsets] at this
  norm_num [Nat.choose] at this

/-- (helper) As `ctl_one_subsets`, for a law with weight `c` on the pattern `a` and `d` on `b`. -/
theorem ctl_two_subsets {N : ℕ} (a b : Fin N → Bool) (c d : ℝ) (j : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
        plantPass (fun σ => (if σ = a then c else 0) + (if σ = b then d else 0)) S =
      c * (((Finset.univ.filter fun i => a i = true).card.choose j : ℕ) : ℝ) +
        d * (((Finset.univ.filter fun i => b i = true).card.choose j : ℕ) : ℝ) := by
  rw [← ctl_one_subsets a c j, ← ctl_one_subsets b d j, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  unfold plantPass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- (helper) As `ctl_one_attempt`, for a law with weight `c` on the pattern `a` and `d` on `b`. -/
theorem ctl_two_attempt {N : ℕ} (a b : Fin N → Bool) (B : Finset (Fin N)) (c d : ℝ) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∑ σ, ((if σ = a then c else 0) + (if σ = b then d else 0)) *
        (if ∀ i ∈ S, i ∉ B → σ i = true then 1 else 0) =
      c * ((((Finset.univ : Finset (Fin N)).powersetCard k).filter fun S => ∀ i ∈ S, i ∉ B → a i = true).card : ℝ) +
        d * ((((Finset.univ : Finset (Fin N)).powersetCard k).filter fun S => ∀ i ∈ S, i ∉ B → b i = true).card : ℝ) := by
  rw [← ctl_one_attempt a B c k, ← ctl_one_attempt b B d k, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- **Control for `draws_pair_le`: the law of the answers must be nonnegative.** Two seats, seat `0` the adversary's,
`A = 1`, `k = 2`; weight `2` on the pattern in which only seat `1` passes and `−1` on the pattern in which both pass:
the attempt passes with chance `1`, while the bound is `1 + 2·0 + (−1) = 0`. -/
theorem pair_needs_Q_nonneg :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) → 2 ≤ k → k ≤ N →
      attemptPass N k w Q Adv ≤
        qbarK N A 2 ^ 2 + 2 * qbarK N A 2 * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  intro h
  have hab : (fun i : Fin 2 => decide (i = 1)) ≠ (fun _ => true) := by
    intro he
    have := congrFun he 0
    simp at this
  have := h 2 1 2 (fun _ => 1)
    (fun _ σ => (if σ = (fun i => decide (i = 1)) then 2 else 0) + (if σ = (fun _ => true) then -1 else 0))
    (fun _ => {0}) (by intro; norm_num) (by simp)
    (by intro; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; norm_num) (by intro; simp)
    le_rfl le_rfl
  simp only [attemptPass, plantMoment, qbarK, Fintype.sum_unique, ctl_two_attempt, ctl_two_subsets] at this
  have c1 : ((Finset.univ : Finset (Fin 2)).powersetCard 2).filter
      (fun S => ∀ i ∈ S, i ∉ ({0} : Finset (Fin 2)) → decide (i = 1) = true) = {Finset.univ} := by decide
  have c3 : (Finset.univ.filter fun i : Fin 2 => decide (i = 1) = true).card = 1 := by decide
  rw [c1, c3] at this
  norm_num [Nat.choose] at this

/-- **Control for `draws_pair_le`: each state's law must sum to one.** Two seats, both the adversary's, `A = 2`,
`k = 2`, weight `5` on the pattern in which both refuse: the attempt's chance `5` exceeds the bound `4`. -/
theorem pair_needs_Q_total :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, (Adv ω).card ≤ A) → 2 ≤ k → k ≤ N →
      attemptPass N k w Q Adv ≤
        qbarK N A 2 ^ 2 + 2 * qbarK N A 2 * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  intro h
  have := h 2 2 2 (fun _ => 1) (fun _ σ => if σ = (fun _ => false) then 5 else 0) (fun _ => Finset.univ)
    (by intro; norm_num) (by simp) (by intro _ σ; split_ifs <;> norm_num) (by intro; simp) le_rfl le_rfl
  simp only [attemptPass, plantMoment, qbarK, Fintype.sum_unique, ctl_one_attempt, ctl_one_subsets] at this
  norm_num [Nat.choose] at this

/-- **Control for `draws_pair_le`: the count `|Adv| ≤ A` is needed.** Two seats, both the adversary's, refusing every
plant, `A = 0`, `k = 2`: the attempt passes with chance `1`, while the bound is `0`. -/
theorem pair_needs_count :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → 2 ≤ k → k ≤ N →
      attemptPass N k w Q Adv ≤
        qbarK N A 2 ^ 2 + 2 * qbarK N A 2 * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  intro h
  have := h 2 0 2 (fun _ => 1) (fun _ σ => if σ = (fun _ => false) then 1 else 0) (fun _ => Finset.univ)
    (by intro; norm_num) (by simp) (by intro _ σ; split_ifs <;> norm_num) (by intro; simp) le_rfl le_rfl
  simp only [attemptPass, plantMoment, qbarK, Fintype.sum_unique, ctl_one_attempt, ctl_one_subsets] at this
  norm_num [Nat.choose] at this

/-- **Control for `draws_pair_le`: `2 ≤ k` is needed.** Two honest seats, `A = 0`, `k = 1`, seat `0` passing and
seat `1` refusing: one seat passes with chance `1/2`, while the bound is `π_2 = 0`. -/
theorem pair_needs_two :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N)),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) →
      k ≤ N →
      attemptPass N k w Q Adv ≤
        qbarK N A 2 ^ 2 + 2 * qbarK N A 2 * plantMoment N 1 w Q + plantMoment N 2 w Q := by
  intro h
  have := h 2 0 1 (fun _ => 1) (fun _ σ => if σ = (fun i => decide (i = 0)) then 1 else 0) (fun _ => ∅)
    (by intro; norm_num) (by simp) (by intro _ σ; split_ifs <;> norm_num) (by intro; simp) (by intro; simp)
    (by norm_num)
  simp only [attemptPass, plantMoment, qbarK, Fintype.sum_unique, ctl_one_attempt, ctl_one_subsets] at this
  have c1 : (((Finset.univ : Finset (Fin 2)).powersetCard 1).filter
      (fun S => ∀ i ∈ S, i ∉ (∅ : Finset (Fin 2)) → decide (i = 0) = true)).card = 1 := by decide
  have c2 : (Finset.univ.filter fun i : Fin 2 => decide (i = 0) = true).card = 1 := by decide
  rw [c1, c2] at this
  norm_num [Nat.choose] at this

/-- **Control for `from_plants`: the weights must be nonnegative.** One honest seat passing every plant, `A = 0`,
`k = 1`, a blind state of weight `1` and an unblind one of weight `−1`: `1 ≤ π_1 = 0` fails. -/
theorem needs_w_nonneg :
    ¬ ∀ (N A k : ℕ) (w : Bool → ℝ) (Q : Bool → (Fin N → Bool) → ℝ) (Adv : Bool → Finset (Fin N))
      (blind : Bool → Bool),
      (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) → k ≤ N →
      (∀ ω, blind ω = true → ∀ σ, Q ω σ ≠ 0 → ∀ i, i ∉ Adv ω → σ i = true) →
      qbarK N A k < 1 →
      (∑ ω, if blind ω = true then w ω else 0) ≤ plantMoment N k w Q / (1 - qbarK N A k) ^ k := by
  intro h
  have := h 1 0 1 (fun ω => if ω then 1 else -1) (fun _ σ => if σ = (fun _ => true) then 1 else 0) (fun _ => ∅)
    (fun ω => ω) (by intro _ σ; split_ifs <;> norm_num) (by intro; simp) (by intro; simp) le_rfl
    (by intro _ _ σ hσ i _; split_ifs at hσ with he <;> simp_all) (by norm_num [qbarK])
  simp only [plantMoment, qbarK, Fintype.sum_bool, ctl_one_subsets] at this
  norm_num [Nat.choose] at this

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
  intro h
  have := h 2 1 1 (fun _ => 1)
    (fun _ σ => (if σ = (fun i => decide (i = 1)) then 2 else 0) + (if σ = (fun _ => true) then -1 else 0))
    (fun _ => {0}) (fun _ => true) (by intro; norm_num)
    (by intro; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; norm_num) (by intro; simp)
    (by norm_num)
    (by
      intro _ _ σ hσ i hi
      have hi1 : i = 1 := by
        fin_cases i
        · simp at hi
        · rfl
      subst hi1
      by_cases ha : σ = (fun i => decide (i = 1))
      · rw [ha]; rfl
      · by_cases hb : σ = (fun _ => true)
        · rw [hb]
        · exfalso; apply hσ; simp [ha, hb])
    (by norm_num [qbarK])
  simp only [plantMoment, qbarK, Fintype.sum_unique, ctl_two_subsets] at this
  have c3 : (Finset.univ.filter fun i : Fin 2 => decide (i = 1) = true).card = 1 := by decide
  rw [c3] at this
  norm_num [Nat.choose] at this

/-- **Control for `from_plants`: each state's law must sum to one.** One honest seat, `A = 0`, `k = 1`, a blind
state of weight `1` whose law is `0` everywhere: `1 ≤ π_1 = 0` fails. -/
theorem needs_Q_total :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N))
      (blind : Unit → Bool),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, (Adv ω).card ≤ A) → k ≤ N →
      (∀ ω, blind ω = true → ∀ σ, Q ω σ ≠ 0 → ∀ i, i ∉ Adv ω → σ i = true) →
      qbarK N A k < 1 →
      (∑ ω, if blind ω = true then w ω else 0) ≤ plantMoment N k w Q / (1 - qbarK N A k) ^ k := by
  intro h
  have := h 1 0 1 (fun _ => 1) (fun _ _ => 0) (fun _ => ∅) (fun _ => true) (by intro; norm_num)
    (by intro _ _; norm_num) (by intro; simp) le_rfl (fun _ _ _ hσ => absurd rfl hσ) (by norm_num [qbarK])
  simp only [plantMoment, plantPass, qbarK, Fintype.sum_unique] at this
  norm_num at this

/-- **Control for `from_plants`: the count `|Adv| ≤ A` is needed.** One seat, the adversary's, refusing every
plant, `A = 0`, `k = 1`, a blind state of weight `1`: `1 ≤ π_1 = 0` fails. -/
theorem needs_count :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N))
      (blind : Unit → Bool),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → k ≤ N →
      (∀ ω, blind ω = true → ∀ σ, Q ω σ ≠ 0 → ∀ i, i ∉ Adv ω → σ i = true) →
      qbarK N A k < 1 →
      (∑ ω, if blind ω = true then w ω else 0) ≤ plantMoment N k w Q / (1 - qbarK N A k) ^ k := by
  intro h
  have := h 1 0 1 (fun _ => 1) (fun _ σ => if σ = (fun _ => false) then 1 else 0) (fun _ => Finset.univ)
    (fun _ => true) (by intro; norm_num) (by intro _ σ; split_ifs <;> norm_num) (by intro; simp) le_rfl
    (by intro _ _ _ _ i hi; exact absurd (Finset.mem_univ i) hi) (by norm_num [qbarK])
  simp only [plantMoment, qbarK, Fintype.sum_unique, ctl_one_subsets] at this
  norm_num [Nat.choose] at this

/-- **Control for `from_plants`: in a blind state every honest seat must pass.** One honest seat refusing every
plant, `A = 0`, `k = 1`, a state of weight `1` called blind: `1 ≤ π_1 = 0` fails. -/
theorem needs_honest_pass :
    ¬ ∀ (N A k : ℕ) (w : Unit → ℝ) (Q : Unit → (Fin N → Bool) → ℝ) (Adv : Unit → Finset (Fin N))
      (blind : Unit → Bool),
      (∀ ω, 0 ≤ w ω) → (∀ ω σ, 0 ≤ Q ω σ) → (∀ ω, ∑ σ, Q ω σ = 1) → (∀ ω, (Adv ω).card ≤ A) → k ≤ N →
      qbarK N A k < 1 →
      (∑ ω, if blind ω = true then w ω else 0) ≤ plantMoment N k w Q / (1 - qbarK N A k) ^ k := by
  intro h
  have := h 1 0 1 (fun _ => 1) (fun _ σ => if σ = (fun _ => false) then 1 else 0) (fun _ => ∅) (fun _ => true)
    (by intro; norm_num) (by intro _ σ; split_ifs <;> norm_num) (by intro; simp) (by intro; simp) le_rfl
    (by norm_num [qbarK])
  simp only [plantMoment, qbarK, Fintype.sum_unique, ctl_one_subsets] at this
  norm_num [Nat.choose] at this

/-- **Control for `class_intersection`: `b > 0` is needed.** At `b = 0` no witness exists: a positive weight on
`A ∩ B` with pass chance `1` makes the mean on `A` positive. -/
theorem class_needs_b_pos :
    ¬ ∀ b : ℝ, ∃ (w θ : Fin 3 → ℝ) (A B : Finset (Fin 3)), (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) ∧
      ∑ i ∈ A, w i * θ i ≤ b * ∑ i ∈ A, w i ∧ ∑ i ∈ B, w i * θ i ≤ b * ∑ i ∈ B, w i ∧
      0 < ∑ i ∈ A ∩ B, w i ∧ ∀ i ∈ A ∩ B, θ i = 1 := by
  intro h
  obtain ⟨w, θ, A, B, hw, hθ, hA, -, hpos, h1⟩ := h 0
  have hsub : ∑ i ∈ A ∩ B, w i * θ i ≤ ∑ i ∈ A, w i * θ i :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      (fun i _ _ => mul_nonneg (hw i) (hθ i).1)
  have heq : ∑ i ∈ A ∩ B, w i * θ i = ∑ i ∈ A ∩ B, w i :=
    Finset.sum_congr rfl (fun i hi => by rw [h1 i hi, mul_one])
  rw [zero_mul] at hA
  linarith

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
  intro h
  have := h (fun _ => 0) (fun _ => 0) ∅ Set.univ (fun _ => True) (fun _ => 1) 0 (fun _ => 0) (fun _ => 0)
    trivial rfl (fun _ _ _ => rfl) (by simp) (by intro θ _; simp) (fun _ => 0) (fun _ => trivial)
  norm_num at this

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
  intro h
  have := h (fun _ => 1) (fun _ => 0) ∅ Set.univ (fun b => 0 ≤ b ∧ b ≤ 1 / 2) id 1 (fun _ => 0) (fun _ => 1 / 2)
    rfl (fun _ _ _ => rfl) (by simp) (by simp) (by intro θ hθ; simpa using (hθ ()).2) (fun _ => 0)
    (fun _ => by norm_num)
  norm_num at this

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
  intro h
  have := h (fun _ => 1) (fun _ => 0) ∅ Set.univ (fun b => 0 ≤ b ∧ b ≤ 1) (fun b => b / 2) 1 (fun _ => 0)
    (fun _ => 1 / 2) (by norm_num) (fun _ _ _ => rfl) (by simp) (by simp)
    (by intro θ hθ; have := (hθ ()).2; simp; linarith) (fun _ => 0) (fun _ => by norm_num)
  norm_num at this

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
  intro h
  have := h (fun _ => 1) (fun _ => 0) ∅ Set.univ (fun b => 0 ≤ b ∧ b ≤ 1) id 1 (fun _ => 0) (fun _ => 0)
    (by norm_num) rfl (fun _ _ _ => rfl) (by simp) (by simp) (fun _ => 0) (fun _ => by norm_num)
  norm_num at this

/-- **Control for `load_change`: the seat-time must be positive.** One class, `n = 1`, `k = 0`, `τ = 1`, `k' = 1` and
`S = 0`: both loads are `x/0 = 0`, and the strict rise fails. -/
theorem load_needs_seat_time :
    ¬ ∀ (n k : Unit → ℝ) (τ S : ℝ) (c₀ : Unit) (k' : ℝ),
      0 < n c₀ → 0 < τ → k c₀ < k' →
        (∑ c, n c * k c * τ) / S < (∑ c, n c * Function.update k c₀ k' c * τ) / S := by
  intro h
  have := h (fun _ => 1) (fun _ => 0) 1 0 () 1 (by norm_num) (by norm_num) (by norm_num)
  simp at this

/-- **Control for `redraw_escape_le`: every draw's chance must be at most `ῑ`.** One draw passing with chance `1` and
`ῑ = 0`: the attempt escapes with chance `1`, above `1 − (1 − 0)^1 = 0`. -/
theorem redraw_needs_p_le :
    ¬ ∀ (r : ℕ) (p : Fin (r + 1) → ℝ) (ι : ℝ), ι ≤ 1 →
      ∑ ω, (if ∃ i, ω i = true then indepLaw p ω else 0) ≤ 1 - (1 - ι) ^ (r + 1) := by
  intro h
  have := h 0 (fun _ => 1) 0 (by norm_num)
  rw [redraw_escape_eq] at this
  norm_num at this

/-- **Control for `first_draw_le`: the law must be nonnegative.** One draw, weight `−1` on its passing, `ῑ = −1`, and
a protocol that never executes: the first draw "passes with chance" `−1 ≤ ῑ`, and the escape chance `0` exceeds
`ῑ`. -/
theorem first_draw_needs_P_nonneg :
    ¬ ∀ (r : ℕ) (P : (Fin (r + 1) → Bool) → ℝ) (esc : (Fin (r + 1) → Bool) → Bool) (ι : ℝ),
      (∀ ω, esc ω = true → ω 0 = true) → ∑ ω, (if ω 0 = true then P ω else 0) ≤ ι →
      ∑ ω, (if esc ω = true then P ω else 0) ≤ ι := by
  intro h
  have h1 : (Finset.univ.filter fun ω : Fin (0 + 1) → Bool => ω 0 = true).card = 1 := by decide
  have e : ∑ ω : Fin (0 + 1) → Bool, (if ω 0 = true then (if ω 0 = true then (-1 : ℝ) else 0) else 0) = -1 := by
    have e1 : ∀ ω : Fin (0 + 1) → Bool, (if ω 0 = true then (if ω 0 = true then (-1 : ℝ) else 0) else 0) =
        if ω 0 = true then -1 else 0 := by
      intro ω
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl (fun ω _ => e1 ω), ctl_sum_ite_const, h1]
    norm_num
  have := h 0 (fun ω => if ω 0 = true then -1 else 0) (fun _ => false) (-1)
    (by intro _ hω; exact absurd hω Bool.false_ne_true) (le_of_eq e)
  norm_num at this

/-- **Control for `first_draw_le`: the first draw's chance must be at most `ῑ`.** One draw that always passes and is
executed, and `ῑ = 0`: the escape chance `1` exceeds `0`. -/
theorem first_draw_needs_bound :
    ¬ ∀ (r : ℕ) (P : (Fin (r + 1) → Bool) → ℝ) (esc : (Fin (r + 1) → Bool) → Bool) (ι : ℝ),
      (∀ ω, 0 ≤ P ω) → (∀ ω, esc ω = true → ω 0 = true) →
      ∑ ω, (if esc ω = true then P ω else 0) ≤ ι := by
  intro h
  have h1 : (Finset.univ.filter fun ω : Fin (0 + 1) → Bool => ω 0 = true).card = 1 := by decide
  have e : ∑ ω : Fin (0 + 1) → Bool, (if ω 0 = true then (if ω 0 = true then (1 : ℝ) else 0) else 0) = 1 := by
    have e1 : ∀ ω : Fin (0 + 1) → Bool, (if ω 0 = true then (if ω 0 = true then (1 : ℝ) else 0) else 0) =
        if ω 0 = true then 1 else 0 := by
      intro ω
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl (fun ω _ => e1 ω), ctl_sum_ite_const, h1]
    norm_num
  have := h 0 (fun ω => if ω 0 = true then 1 else 0) (fun ω => ω 0) 0 (by intro ω; split_ifs <;> norm_num)
    (fun _ hω => hω)
  rw [e] at this
  norm_num at this

/-- **Control for `leak_by_term_le`: the bound on the next round's leak is needed.** One outcome a round, a leak
every round, `ℓ = 0`: within one round the configuration has leaked with chance `1`, above `1 − (1 − 0)^1 = 0`. -/
theorem leak_needs_next_bound :
    ¬ ∀ (P : Veil.Process Unit) (leak : List Unit → Unit → Bool) (ℓ : ℝ), ℓ ≤ 1 →
      ∀ T h, Veil.Reach P h → clean leak h → Veil.harmWithin P leak T h ≤ 1 - (1 - ℓ) ^ T := by
  intro h
  have := h ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩ (fun _ _ => true) 0 (by norm_num) 1 []
    trivial trivial
  norm_num [Veil.harmWithin] at this

/-- **Control for `term_pass_le`: the chances must sum to one.** Two outcomes of chance `1` each, one leaked, both
passing, `p_ℓ = ῑ = 1`: the attempt passes with chance `2`, above `1`. -/
theorem term_needs_total :
    ¬ ∀ (P : Bool → ℝ) (leaked pass : Bool → Bool) (pl ι : ℝ),
      (∀ ω, 0 ≤ P ω) → ι ≤ 1 →
      ∑ ω, (if leaked ω = true then P ω else 0) ≤ pl →
      ∑ ω, (if leaked ω = false ∧ pass ω = true then P ω else 0) ≤ ι * ∑ ω, (if leaked ω = false then P ω else 0) →
      ∑ ω, (if pass ω = true then P ω else 0) ≤ pl + (1 - pl) * ι := by
  intro h
  have := h (fun _ => 1) (fun ω => ω) (fun _ => true) 1 1 (by intro; norm_num) (by norm_num)
    (by simp) (by simp)
  norm_num [Fintype.sum_bool] at this

/-- **Control for `term_pass_le`: the chances must be nonnegative.** Two outcomes of chance `2` and `−1`, both
leaked, the first passing, `p_ℓ = 1`, `ῑ = 0`: the attempt passes with chance `2`, above `1`. -/
theorem term_needs_nonneg :
    ¬ ∀ (P : Bool → ℝ) (leaked pass : Bool → Bool) (pl ι : ℝ),
      ∑ ω, P ω = 1 → ι ≤ 1 →
      ∑ ω, (if leaked ω = true then P ω else 0) ≤ pl →
      ∑ ω, (if leaked ω = false ∧ pass ω = true then P ω else 0) ≤ ι * ∑ ω, (if leaked ω = false then P ω else 0) →
      ∑ ω, (if pass ω = true then P ω else 0) ≤ pl + (1 - pl) * ι := by
  intro h
  have := h (fun ω => if ω then 2 else -1) (fun _ => true) (fun ω => ω) 1 0 (by norm_num [Fintype.sum_bool])
    (by norm_num) (by norm_num [Fintype.sum_bool]) (by simp)
  norm_num [Fintype.sum_bool] at this

/-- **Control for `term_pass_le`: the bound on the leak is needed.** One outcome, leaked and passing, `p_ℓ = ῑ = 0`:
the attempt passes with chance `1`, above `0`. -/
theorem term_needs_leak_bound :
    ¬ ∀ (P : Unit → ℝ) (leaked pass : Unit → Bool) (pl ι : ℝ),
      (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 → ι ≤ 1 →
      ∑ ω, (if leaked ω = false ∧ pass ω = true then P ω else 0) ≤ ι * ∑ ω, (if leaked ω = false then P ω else 0) →
      ∑ ω, (if pass ω = true then P ω else 0) ≤ pl + (1 - pl) * ι := by
  intro h
  have := h (fun _ => 1) (fun _ => true) (fun _ => true) 0 0 (by intro; norm_num) (by simp) (by norm_num)
    (by simp)
  norm_num at this

/-- **Control for `term_pass_le`: the bound on an unleaked pass is needed.** One outcome, unleaked and passing,
`p_ℓ = ῑ = 0`: the attempt passes with chance `1`, above `0`. -/
theorem term_needs_clean_bound :
    ¬ ∀ (P : Unit → ℝ) (leaked pass : Unit → Bool) (pl ι : ℝ),
      (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 → ι ≤ 1 →
      ∑ ω, (if leaked ω = true then P ω else 0) ≤ pl →
      ∑ ω, (if pass ω = true then P ω else 0) ≤ pl + (1 - pl) * ι := by
  intro h
  have := h (fun _ => 1) (fun _ => false) (fun _ => true) 0 0 (by intro; norm_num) (by simp) (by norm_num)
    (by simp)
  norm_num at this

/-- **Control for `two_bounds`: the chances must be nonnegative.** Two rounds: a blind one whose configuration
fails, of chance `1`, and one whose configuration fails without its being blind, of chance `−1`; `s_c = s_w = 0`:
`1 ≤ 0` fails. -/
theorem two_bounds_needs_nonneg :
    ¬ ∀ (P : Bool → ℝ) (blind cfg world : Bool → Bool) (sc sw : ℝ),
      (∀ ω, blind ω = true → cfg ω = true ∨ world ω = true) →
      ∑ ω, (if cfg ω = true then P ω else 0) ≤ sc → ∑ ω, (if world ω = true then P ω else 0) ≤ sw →
      ∑ ω, (if blind ω = true then P ω else 0) ≤ sc + sw := by
  intro h
  have := h (fun ω => if ω then 1 else -1) (fun ω => ω) (fun _ => true) (fun _ => false) 0 0
    (fun _ _ => Or.inl rfl) (by norm_num [Fintype.sum_bool]) (by simp)
  norm_num [Fintype.sum_bool] at this

/-- **Control for `two_bounds`: a blind round must have a cause.** One round, blind with neither cause, of
chance `1`, `s_c = s_w = 0`: `1 ≤ 0` fails. -/
theorem two_bounds_needs_cause :
    ¬ ∀ (P : Unit → ℝ) (blind cfg world : Unit → Bool) (sc sw : ℝ),
      (∀ ω, 0 ≤ P ω) →
      ∑ ω, (if cfg ω = true then P ω else 0) ≤ sc → ∑ ω, (if world ω = true then P ω else 0) ≤ sw →
      ∑ ω, (if blind ω = true then P ω else 0) ≤ sc + sw := by
  intro h
  have := h (fun _ => 1) (fun _ => true) (fun _ => false) (fun _ => false) 0 0 (by intro; norm_num) (by simp)
    (by simp)
  norm_num at this

/-- **Control for `two_bounds`: the bound on the configuration is needed.** One round of chance `1`, blind
because its configuration fails, `s_c = s_w = 0`: `1 ≤ 0` fails. -/
theorem two_bounds_needs_cfg_bound :
    ¬ ∀ (P : Unit → ℝ) (blind cfg world : Unit → Bool) (sc sw : ℝ),
      (∀ ω, 0 ≤ P ω) → (∀ ω, blind ω = true → cfg ω = true ∨ world ω = true) →
      ∑ ω, (if world ω = true then P ω else 0) ≤ sw →
      ∑ ω, (if blind ω = true then P ω else 0) ≤ sc + sw := by
  intro h
  have := h (fun _ => 1) (fun _ => true) (fun _ => true) (fun _ => false) 0 0 (by intro; norm_num)
    (fun _ _ => Or.inl rfl) (by simp)
  norm_num at this

/-- **Control for `two_bounds`: the bound on the world is needed.** One round of chance `1`, blind because a cause
in the world fails, `s_c = s_w = 0`: `1 ≤ 0` fails. -/
theorem two_bounds_needs_world_bound :
    ¬ ∀ (P : Unit → ℝ) (blind cfg world : Unit → Bool) (sc sw : ℝ),
      (∀ ω, 0 ≤ P ω) → (∀ ω, blind ω = true → cfg ω = true ∨ world ω = true) →
      ∑ ω, (if cfg ω = true then P ω else 0) ≤ sc →
      ∑ ω, (if blind ω = true then P ω else 0) ≤ sc + sw := by
  intro h
  have := h (fun _ => 1) (fun _ => true) (fun _ => false) (fun _ => true) 0 0 (by intro; norm_num)
    (fun _ _ => Or.inr rfl) (by simp)
  norm_num at this

/-- (helper) A law with weight `c` on `a` and `d` on `b`, two distinct outcomes, adds up to `c + d`. -/
theorem ctl_two_point_sum {β : Type*} [Fintype β] [DecidableEq β] (a b : β) (hab : a ≠ b) (c d : ℝ) :
    ∑ σ, (if σ = a then c else if σ = b then d else 0) = c + d := by
  rw [Fintype.sum_eq_add a b hab]
  · simp [hab.symm]
  · intro x hx
    simp [hx.1, hx.2]

/-- **Control for `correlated_judges_attain`: `1 ≤ τ` is needed.** One judge, `τ = 0`, `q = 0`: every vote meets the
threshold, and the panel "finds wrongly" with chance `q + (1 − q) = 1`, not `q = 0`. -/
theorem correlated_needs_tau_pos :
    ¬ ∀ (n τ : ℕ) (q : ℝ), τ ≤ n → 0 ≤ q → q ≤ 1 →
      ∑ σ : Fin n → Bool, (if τ ≤ (Finset.univ.filter fun i => σ i = true).card then
        (if σ = (fun _ => true) then q else if σ = (fun _ => false) then 1 - q else 0) else 0) = q := by
  intro h
  have := h 1 0 0 (by norm_num) (by norm_num) (by norm_num)
  have hTF : (fun _ : Fin 1 => true) ≠ (fun _ => false) := by
    intro he
    have := congrFun he 0
    simp at this
  simp only [zero_le, ↓reduceIte] at this
  rw [ctl_two_point_sum _ _ hTF] at this
  norm_num at this

/-- **Control for `correlated_judges_attain`: `τ ≤ n` is needed.** One judge, `τ = 2`, `q = 1`: no vote meets the
threshold, and the panel finds wrongly with chance `0`, not `q = 1`. -/
theorem correlated_needs_tau_le :
    ¬ ∀ (n τ : ℕ) (q : ℝ), 1 ≤ τ → 0 ≤ q → q ≤ 1 →
      ∑ σ : Fin n → Bool, (if τ ≤ (Finset.univ.filter fun i => σ i = true).card then
        (if σ = (fun _ => true) then q else if σ = (fun _ => false) then 1 - q else 0) else 0) = q := by
  intro h
  have := h 1 2 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 : ∀ σ : Fin 1 → Bool, ¬ 2 ≤ (Finset.univ.filter fun i => σ i = true).card := by
    intro σ h2
    have := Finset.card_filter_le (Finset.univ : Finset (Fin 1)) (fun i => σ i = true)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  simp only [h2, ↓reduceIte, Finset.sum_const_zero] at this
  norm_num at this

/-- **Control for `markov_trials`: `n > 0` is needed.** `n = 0`, `q = τ = 1`, `ε_W = 0`, `J = 1`: the left side,
`0 ≤ 0`, holds, and the right side, `1 ≤ 0/0 = 0`, fails. -/
theorem markov_needs_n_pos :
    ¬ ∀ (εW n q τ : ℝ) (J : ℕ), 0 < q → 0 < τ → (J * (n * q / τ) ≤ εW ↔ (J : ℝ) ≤ εW * τ / (n * q)) := by
  intro h
  have := h 0 0 1 1 1 (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `markov_trials`: `q_J > 0` is needed.** `q = 0`, `n = τ = 1`, `ε_W = 0`, `J = 1`: the left side
holds and the right side fails. -/
theorem markov_needs_q_pos :
    ¬ ∀ (εW n q τ : ℝ) (J : ℕ), 0 < n → 0 < τ → (J * (n * q / τ) ≤ εW ↔ (J : ℝ) ≤ εW * τ / (n * q)) := by
  intro h
  have := h 0 1 0 1 1 (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `markov_trials`: `τ > 0` is needed.** `τ = 0`, `n = q = 1`, `ε_W = 0`, `J = 1`: the left side,
`0 ≤ 0`, holds, and the right side, `1 ≤ 0`, fails. -/
theorem markov_needs_tau_pos :
    ¬ ∀ (εW n q τ : ℝ) (J : ℕ), 0 < n → 0 < q → (J * (n * q / τ) ≤ εW ↔ (J : ℝ) ≤ εW * τ / (n * q)) := by
  intro h
  have := h 0 1 1 0 1 (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `two_step_floor`: `0 ≤ s₁` is needed.** `s₁ = e₁ = −1`, `s₂ = 1`, `e₂ = 2`, `r₁ = 0`, `r₂ = 1`:
`s₁·s₂ = −1` is above `e₁·e₂ = −2`. -/
theorem two_step_needs_s1_nonneg :
    ¬ ∀ (s₁ s₂ r₁ r₂ e₁ e₂ : ℝ), 0 ≤ s₂ → s₁ ≤ e₁ → s₂ ≤ e₂ → e₁ ≤ s₁ + r₁ → e₂ ≤ s₂ + r₂ →
      s₁ * s₂ ≤ e₁ * e₂ ∧ e₁ * e₂ ≤ (s₁ + r₁) * (s₂ + r₂) := by
  intro h
  have := (h (-1) 1 0 1 (-1) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at this

/-- **Control for `two_step_floor`: `0 ≤ s₂` is needed.** The mirror image: `s₂ = e₂ = −1`, `s₁ = 1`, `e₁ = 2`,
`r₁ = 1`, `r₂ = 0`. -/
theorem two_step_needs_s2_nonneg :
    ¬ ∀ (s₁ s₂ r₁ r₂ e₁ e₂ : ℝ), 0 ≤ s₁ → s₁ ≤ e₁ → s₂ ≤ e₂ → e₁ ≤ s₁ + r₁ → e₂ ≤ s₂ + r₂ →
      s₁ * s₂ ≤ e₁ * e₂ ∧ e₁ * e₂ ≤ (s₁ + r₁) * (s₂ + r₂) := by
  intro h
  have := (h 1 (-1) 1 0 2 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at this

/-- **Control for `two_step_floor`: `s₁ ≤ e₁` is needed.** `s₁ = 1`, `e₁ = 0`, `s₂ = e₂ = 1`, `r₁ = r₂ = 0`: `1 ≤ 0`
fails. -/
theorem two_step_needs_floor1 :
    ¬ ∀ (s₁ s₂ r₁ r₂ e₁ e₂ : ℝ), 0 ≤ s₁ → 0 ≤ s₂ → s₂ ≤ e₂ → e₁ ≤ s₁ + r₁ → e₂ ≤ s₂ + r₂ →
      s₁ * s₂ ≤ e₁ * e₂ ∧ e₁ * e₂ ≤ (s₁ + r₁) * (s₂ + r₂) := by
  intro h
  have := (h 1 1 0 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at this

/-- **Control for `two_step_floor`: `s₂ ≤ e₂` is needed.** The mirror image of `two_step_needs_floor1`. -/
theorem two_step_needs_floor2 :
    ¬ ∀ (s₁ s₂ r₁ r₂ e₁ e₂ : ℝ), 0 ≤ s₁ → 0 ≤ s₂ → s₁ ≤ e₁ → e₁ ≤ s₁ + r₁ → e₂ ≤ s₂ + r₂ →
      s₁ * s₂ ≤ e₁ * e₂ ∧ e₁ * e₂ ≤ (s₁ + r₁) * (s₂ + r₂) := by
  intro h
  have := (h 1 1 0 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at this

/-- **Control for `two_step_floor`: `e₁ ≤ s₁ + r₁` is needed.** `s₁ = 0`, `e₁ = 1`, `s₂ = e₂ = 1`, `r₁ = r₂ = 0`:
`1 ≤ 0` fails. -/
theorem two_step_needs_residual1 :
    ¬ ∀ (s₁ s₂ r₁ r₂ e₁ e₂ : ℝ), 0 ≤ s₁ → 0 ≤ s₂ → s₁ ≤ e₁ → s₂ ≤ e₂ → e₂ ≤ s₂ + r₂ →
      s₁ * s₂ ≤ e₁ * e₂ ∧ e₁ * e₂ ≤ (s₁ + r₁) * (s₂ + r₂) := by
  intro h
  have := (h 0 1 0 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  norm_num at this

/-- **Control for `two_step_floor`: `e₂ ≤ s₂ + r₂` is needed.** The mirror image of `two_step_needs_residual1`. -/
theorem two_step_needs_residual2 :
    ¬ ∀ (s₁ s₂ r₁ r₂ e₁ e₂ : ℝ), 0 ≤ s₁ → 0 ≤ s₂ → s₁ ≤ e₁ → s₂ ≤ e₂ → e₁ ≤ s₁ + r₁ →
      s₁ * s₂ ≤ e₁ * e₂ ∧ e₁ * e₂ ≤ (s₁ + r₁) * (s₂ + r₂) := by
  intro h
  have := (h 1 0 0 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  norm_num at this

/-- **Control for `ledger_selection_le`: the weights must be nonnegative.** Two states of weight `1` and `−1`, harm
chance `1` in each, and an adversary that attacks only in the first: `1 ≤ 0` fails. -/
theorem selection_needs_w_nonneg :
    ¬ ∀ (w η : Bool → ℝ) (S : Finset Bool), (∀ ω, 0 ≤ η ω) → ∑ ω ∈ S, w ω * η ω ≤ ∑ ω, w ω * η ω := by
  intro h
  have := h (fun ω => if ω then 1 else -1) (fun _ => 1) {true} (by intro; norm_num)
  norm_num [Fintype.sum_bool] at this

/-- **Control for `ledger_selection_le`: the harm chances must be nonnegative.** Two states of weight `1`, harm chance
`1` and `−1`, and an adversary that attacks only in the first: `1 ≤ 0` fails. -/
theorem selection_needs_eta_nonneg :
    ¬ ∀ (w η : Bool → ℝ) (S : Finset Bool), (∀ ω, 0 ≤ w ω) → ∑ ω ∈ S, w ω * η ω ≤ ∑ ω, w ω * η ω := by
  intro h
  have := h (fun _ => 1) (fun ω => if ω then 1 else -1) {true} (by intro; norm_num)
  norm_num [Fintype.sum_bool] at this

/-- **Control for `wrongful_le_trials`: the bound given the past is needed.** One outcome a round, a wrongful finding
every round, no trials, `w = 0`: within one round the chance is `1`, above `w·E[N_1] = 0`. -/
theorem wrongful_needs_bound :
    ¬ ∀ (P : Veil.Process Unit) (wrong : List Unit → Unit → Bool) (trials : List Unit → Unit → ℝ) (w : ℝ),
      ∀ t h, Veil.Reach P h → Veil.harmWithin P wrong t h ≤ w * Veil.expTotal P.law trials t h := by
  intro h
  have := h ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩ (fun _ _ => true) (fun _ _ => 0) 0 1 []
    trivial
  norm_num [Veil.harmWithin] at this

/-- **Control for `wrongful_within_cap`: the bound given the past is needed.** As in `wrongful_needs_bound`, with the
cap `J = 0` (no trials are counted): within one round the chance is `1`, above `0`. -/
theorem within_cap_needs_bound :
    ¬ ∀ (P : Veil.Process Unit) (wrong : List Unit → Unit → Bool) (trials : List Unit → Unit → ℝ) (w J : ℝ),
      0 ≤ w → (∀ h, Veil.Reach P h → Veil.catchesAlong trials h ≤ J) → ∀ t : ℕ,
        Veil.harmWithin P wrong t [] ≤ w * Veil.expTotal P.law trials t [] := by
  intro h
  have := h ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩ (fun _ _ => true) (fun _ _ => 0) 0 0
    le_rfl (by intro hh _; rw [ctl_catches_zero]) 1
  norm_num [Veil.harmWithin] at this

/-- **Control for `wrongful_within_cap`: the cap on the trials counted is needed.** One outcome a round, one trial a
round that never finds wrongly, `w = 1`, `J = 0`: over one round `w·E[min(N, J)]`, here `w·E[N_1] = 1`, is above
`w·J = 0`. -/
theorem within_cap_needs_cap :
    ¬ ∀ (P : Veil.Process Unit) (wrong : List Unit → Unit → Bool) (trials : List Unit → Unit → ℝ) (w J : ℝ),
      0 ≤ w → (∀ h, Veil.Reach P h → Veil.harmNext P wrong h ≤ w * ∑ x, P.law h x * trials h x) → ∀ t : ℕ,
        w * Veil.expTotal P.law trials t [] ≤ w * J := by
  intro h
  have := h ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩ (fun _ _ => false) (fun _ _ => 1) 1 0
    (by norm_num) (by intro _ _; norm_num [Veil.harmNext]) 1
  norm_num [Veil.expTotal] at this

/-- **Control for `fewer_le_binomial`: the lower bound given the past is needed.** One outcome a round, never a
referral, `r = 1`: fewer than one of the next round's referrals happens with chance `1`, above
`C(1, 0)·1^0·0^1 = 0`. -/
theorem fewer_needs_bound :
    ¬ ∀ (P : Veil.Process Unit) (refer : List Unit → Unit → Bool) (r : ℝ), 0 ≤ r →
      ∀ J t h, Veil.Reach P h →
        fewerWithin P refer J t h ≤ ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j) := by
  intro h
  let P : Veil.Process Unit := ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩
  have := h P (fun _ _ => false) 1 (by norm_num) 1 1 [] trivial
  rw [ctl_fewer_never] at this
  norm_num at this

/-- **Control for `reaches_every_cap`: the lower bound given the past is needed.** One outcome a round, never a
referral, `r = 1`: fewer than one of the first `t` rounds refers the party with chance `1` for every `t`. -/
theorem cap_needs_bound :
    ¬ ∀ (P : Veil.Process Unit) (refer : List Unit → Unit → Bool) (r : ℝ), 0 < r → ∀ J : ℕ,
      Filter.Tendsto (fun t : ℕ => fewerWithin P refer J t []) Filter.atTop (nhds 0) := by
  intro h
  let P : Veil.Process Unit := ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩
  have := h P (fun _ _ => false) 1 (by norm_num) 1
  have h1 : (fun t : ℕ => fewerWithin P (fun _ _ => false) 1 t []) = fun _ => 1 :=
    funext fun t => ctl_fewer_never P t []
  rw [h1, tendsto_const_nhds_iff] at this
  norm_num at this

end Veil.PanelsControls
