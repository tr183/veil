/-
veil: release 47, Section 1.1 of the paper (In brief) and Sections 2, 3, 5 and 6, in Lean. PROOFS, 9 December 2026.
The statements are those of statements/InBriefII_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Five claims of Section 1.1 that no earlier release states in the form Section 1.1 gives them. Part A (item 7): the
blind-round floor holds of the law, whatever the number and design of the checks (`blind_floor_any_checks`), so no
certificate valid for the world's laws goes below it (`no_certificate_below_floor`), and only a check that does not
miss in a blind round lowers it (`only_diverse_lower`). Part B (item 2, third bullet): with potency, share and exposure
that change with time, the harm floors have a finite sum exactly when the true floor's product with them and their
ratio to the draws do (`floors_summable_iff`), so one allowance lasts for good only if the draws outgrow the product
(`lasts_needs_faster`). Part C (Proposition 7.20(2)): with the adversary's capital over all time as the premise, its
lives are at most `j·⌊β/b⌋` (`removals_le_capital`, `harm_le_capital`). Part D (item 7, Proposition 7.3): a draw whose
law given the committed record is uniform is the draw `Veil.Panels.draws_le` assumes (`commit_then_draw`). Part E
(item 3, Propositions 10.6 and 10.7): a least plan of the hazard over every route lies in an explicit finite set of at
most `(2n + 1)·3^n` candidate plans, so the least of them is a least plan (`least_in_candidates`,
`least_by_enumeration`, `candidates_card_le`).
-/
import Veil.Rest
import Veil.PanelsII

open scoped BigOperators

namespace Veil.InBriefII

open Veil

/-! ## A. The blind-round floor (item 7; Section 2, "Blind rounds") -/

/-- **No number of checks lowers the blind-round floor, whatever the checks (item 7; Section 2, "Blind rounds").** Let
`w ≥ 0` be a finite law of the round's states, under which the round is blind (`blind ω`) with chance at least `s`.
Take any number `k` of checks, of any design, check `i` missing the attempt on the states where `miss i ω`, and
suppose only that in a blind round every check misses. Then all `k` miss together with chance at least `s`: the floor
is a property of the law, not only of the formula `s + (1 − s)·ρ^k`, and it holds for every `k` and every design. -/
theorem blind_floor_any_checks {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (blind : Ω → Bool) (s : ℝ)
    (hs : s ≤ Rest.massOf w (fun ω => blind ω = true)) (k : ℕ) (miss : Fin k → Ω → Bool)
    (hmiss : ∀ ω, blind ω = true → ∀ i, miss i ω = true) :
    s ≤ Rest.massOf w (fun ω => ∀ i, miss i ω = true) := by
  refine le_trans hs ?_
  unfold Rest.massOf
  apply Finset.sum_le_sum
  intro ω _
  by_cases hb : blind ω = true
  · rw [ite_eq_left hb, ite_eq_left (hmiss ω hb)]
  · rw [ite_eq_right hb]
    split_ifs
    · exact hw ω
    · exact le_rfl

/-- **No regime of checks certifies an escape chance below the floor (item 7; Section 2, "Blind rounds").** Let a
certificate `ib` be valid for a set `W` of laws the world may choose: under each, all `k` checks miss together with
chance at most `ib`. If one law of `W` makes the round blind with chance at least `s`, and every check misses in a
blind round, then `s ≤ ib`, whatever the number `k` and the design of the checks. -/
theorem no_certificate_below_floor {Ω : Type} [Fintype Ω] (W : Set (Ω → ℝ)) (w₀ : Ω → ℝ) (hw₀ : w₀ ∈ W)
    (hw₀0 : ∀ ω, 0 ≤ w₀ ω) (blind : Ω → Bool) (s : ℝ) (hs : s ≤ Rest.massOf w₀ (fun ω => blind ω = true)) (k : ℕ)
    (miss : Fin k → Ω → Bool) (hmiss : ∀ ω, blind ω = true → ∀ i, miss i ω = true) (ib : ℝ)
    (hvalid : ∀ w ∈ W, Rest.massOf w (fun ω => ∀ i, miss i ω = true) ≤ ib) :
    s ≤ ib := by
  exact le_trans (blind_floor_any_checks w₀ hw₀0 blind s hs k miss hmiss) (hvalid w₀ hw₀)

/-- **Only checks that fail for different reasons lower the floor (item 7; Section 7, after Proposition 7.1).** Under
a law `w ≥ 0`, if `k` checks all miss together with chance below the chance of a blind round, then on some blind state
of positive weight some check does not miss: a check that does not fail for the common cause. -/
theorem only_diverse_lower {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (blind : Ω → Bool) (k : ℕ)
    (miss : Fin k → Ω → Bool)
    (hlow : Rest.massOf w (fun ω => ∀ i, miss i ω = true) < Rest.massOf w (fun ω => blind ω = true)) :
    ∃ ω, blind ω = true ∧ 0 < w ω ∧ ∃ i, miss i ω = false := by
  by_contra hno
  push Not at hno
  have hle : Rest.massOf w (fun ω => blind ω = true) ≤ Rest.massOf w (fun ω => ∀ i, miss i ω = true) := by
    unfold Rest.massOf
    apply Finset.sum_le_sum
    intro ω _
    by_cases hb : blind ω = true
    · rcases (hw ω).lt_or_eq with hpos | hzero
      · have hall : ∀ i, miss i ω = true := fun i => by
          have := hno ω hb hpos i
          simpa using this
        rw [ite_eq_left hb, ite_eq_left hall]
      · rw [ite_eq_left hb, ← hzero]
        split_ifs <;> exact le_rfl
    · rw [ite_eq_right hb]
      split_ifs
      · exact hw ω
      · exact le_rfl
  linarith

/-! ## B. Evidence that outgrows use (item 2, third bullet; Proposition 8.3(c)) -/

/-- (helper) For `N ≥ 1` and `a > 0`, `1/N ≤ ((1 + a)/a)·(a/(N + a))`. -/
theorem inv_le_zero_record (N a : ℝ) (hN : 1 ≤ N) (ha : 0 < a) : 1 / N ≤ (1 + a) / a * (a / (N + a)) := by
  have hNpos : 0 < N := by linarith
  have hden : 0 < N + a := by linarith
  rw [show (1 + a) / a * (a / (N + a)) = (1 + a) / (N + a) by field_simp]
  rw [div_le_div_iff₀ hNpos hden]
  nlinarith

/-- **The harm floors of the third type have a finite sum exactly when safeguards and evidence outgrow use (item 2,
third bullet; Proposition 8.3(c), with factors that change with time).** Let round `t` carry the potency `γ t`, the
adversary's share `σ t`, and the exposure `W t`, all `≥ 0`; let `s t ≥ 0` be the true blind-round floor, which added
and improved safeguards lower, and let the certified bound rest on `N t ≥ 1` draws, so that it is at least the
clean-record bound `a/(N t + a)`, `a = ln(1/δ_s) > 0` (Proposition 8.3(a)). The harm floors
`γ t·σ t·W t·max(s t, a/(N t + a))` have a finite sum exactly when `γ t·σ t·W t·s t` and `γ t·σ t·W t/N t` both do. -/
theorem floors_summable_iff (γ σ W s N : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (hγ : ∀ t, 0 ≤ γ t) (hσ : ∀ t, 0 ≤ σ t)
    (hW : ∀ t, 0 ≤ W t) (hs : ∀ t, 0 ≤ s t) (hN : ∀ t, 1 ≤ N t) :
    Summable (fun t => γ t * σ t * W t * max (s t) (a / (N t + a))) ↔
      Summable (fun t => γ t * σ t * W t * s t) ∧ Summable (fun t => γ t * σ t * W t / N t) := by
  have hg : ∀ t, 0 ≤ γ t * σ t * W t := fun t => mul_nonneg (mul_nonneg (hγ t) (hσ t)) (hW t)
  have hNp : ∀ t, 0 < N t := fun t => by linarith [hN t]
  constructor
  · intro h
    refine ⟨Summable.of_nonneg_of_le (fun t => mul_nonneg (hg t) (hs t))
      (fun t => mul_le_mul_of_nonneg_left (le_max_left _ _) (hg t)) h, ?_⟩
    refine Summable.of_nonneg_of_le (fun t => div_nonneg (hg t) (hNp t).le) (fun t => ?_)
      (h.mul_left ((1 + a) / a))
    have h1 := inv_le_zero_record (N t) a (hN t) ha
    have hc : 0 ≤ (1 + a) / a := by positivity
    calc γ t * σ t * W t / N t = γ t * σ t * W t * (1 / N t) := by ring
      _ ≤ γ t * σ t * W t * ((1 + a) / a * (a / (N t + a))) := mul_le_mul_of_nonneg_left h1 (hg t)
      _ ≤ γ t * σ t * W t * ((1 + a) / a * max (s t) (a / (N t + a))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right _ _) hc) (hg t)
      _ = (1 + a) / a * (γ t * σ t * W t * max (s t) (a / (N t + a))) := by ring
  · rintro ⟨h1, h2⟩
    refine Summable.of_nonneg_of_le (fun t => mul_nonneg (hg t) (le_trans (hs t) (le_max_left _ _)))
      (fun t => ?_) (h1.add (h2.mul_left a))
    have hm : max (s t) (a / (N t + a)) ≤ s t + a / N t := by
      apply max_le
      · have : 0 ≤ a / N t := div_nonneg ha.le (hNp t).le
        linarith
      · have : a / (N t + a) ≤ a / N t := div_le_div_of_nonneg_left ha.le (hNp t) (by linarith)
        linarith [hs t]
    calc γ t * σ t * W t * max (s t) (a / (N t + a)) ≤ γ t * σ t * W t * (s t + a / N t) :=
          mul_le_mul_of_nonneg_left hm (hg t)
      _ = γ t * σ t * W t * s t + a * (γ t * σ t * W t / N t) := by ring

/-- **The Risk Budget lasts for good only if safeguards and evidence outgrow use (item 2, third bullet; Proposition
8.3(c), with factors that change with time).** Let round `t`'s charge `c t` be at least its harm floor
`γ t·σ t·W t·sbar t` (potency, the adversary's share, and exposure, all `≥ 0`), where the certified blind-round bound
`sbar t` is at least the true floor `s t ≥ 0` and at least the clean-record bound `a/(N t + a)` after `N t ≥ 1` draws.
If the charges of every horizon stay within one allowance `L`, then `γ t·σ t·W t·s t` and `γ t·σ t·W t/N t` have
finite sums; and where `γ t·σ t·W t > 0` in every round, the draws outgrow the product of exposure, potency, and share:
`N t/(γ t·σ t·W t)` tends to infinity. -/
theorem lasts_needs_faster (γ σ W s sbar N c : ℕ → ℝ) (a L : ℝ) (ha : 0 < a) (hγ : ∀ t, 0 ≤ γ t)
    (hσ : ∀ t, 0 ≤ σ t) (hW : ∀ t, 0 ≤ W t) (hs : ∀ t, 0 ≤ s t) (hN : ∀ t, 1 ≤ N t) (hsb : ∀ t, s t ≤ sbar t)
    (hsz : ∀ t, a / (N t + a) ≤ sbar t) (hc : ∀ t, γ t * σ t * W t * sbar t ≤ c t)
    (hL : ∀ T : ℕ, ∑ t ∈ Finset.range T, c t ≤ L) :
    Summable (fun t => γ t * σ t * W t * s t) ∧ Summable (fun t => γ t * σ t * W t / N t) ∧
      ((∀ t, 0 < γ t * σ t * W t) →
        Filter.Tendsto (fun t => N t / (γ t * σ t * W t)) Filter.atTop Filter.atTop) := by
  have hg : ∀ t, 0 ≤ γ t * σ t * W t := fun t => mul_nonneg (mul_nonneg (hγ t) (hσ t)) (hW t)
  have hNp : ∀ t, 0 < N t := fun t => by linarith [hN t]
  have hz : ∀ t, 0 ≤ a / (N t + a) := fun t => div_nonneg ha.le (by linarith [hN t])
  have hfl : ∀ t, 0 ≤ γ t * σ t * W t * max (s t) (a / (N t + a)) := fun t =>
    mul_nonneg (hg t) (le_trans (hz t) (le_max_right _ _))
  have hle : ∀ t, γ t * σ t * W t * max (s t) (a / (N t + a)) ≤ c t := fun t =>
    le_trans (mul_le_mul_of_nonneg_left (max_le (hsb t) (hsz t)) (hg t)) (hc t)
  have hsum : Summable (fun t => γ t * σ t * W t * max (s t) (a / (N t + a))) :=
    summable_of_sum_range_le hfl (fun T => le_trans (Finset.sum_le_sum fun t _ => hle t) (hL T))
  obtain ⟨h1, h2⟩ := (floors_summable_iff γ σ W s N a ha hγ hσ hW hs hN).1 hsum
  refine ⟨h1, h2, fun hpos => ?_⟩
  apply Summable.tendsto_atTop_of_pos
  · have e : (fun t => N t / (γ t * σ t * W t))⁻¹ = fun t => γ t * σ t * W t / N t := by
      funext t
      simp [inv_div]
    rw [e]
    exact h2
  · intro t
    exact div_pos (hNp t) (hpos t)

/-! ## C. Lives and the adversary's capital over all time (Proposition 7.20(2); Section 2, "Findings and removal") -/

/-- (helper) A whole number `k` of deposits at the price `b > 0`, paid from capital `β`, is at most `⌊β/b⌋`. -/
theorem count_le_floor_div (b β : ℝ) (hb : 0 < b) (k : ℕ) (h : b * k ≤ β) : k ≤ ⌊β / b⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ hb]
  linarith

/-- **The removals are at most `j` times the adversary's lifetime capital at the deposit's price (Proposition
7.20(2); Section 2, "Findings and removal").** In every accepted trace of identities and deposits from the start
(`Veil.PanelsII.depRun`), where a deposit backs at most `j` live identities at once, if each forfeited deposit cost the
adversary `b > 0`, never returned, and the forfeited deposits cost at most its capital over all time `β`, then the
removals are at most `j·⌊β/b⌋`. The premise is capital over all time, income and recruits included, not capital at
one time. -/
theorem removals_le_capital {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] (j : ℕ)
    (es : List (PanelsII.DepEvent I D)) (s : PanelsII.DepState I D) (h : PanelsII.depRun j PanelsII.depInit es = some s)
    (b β : ℝ) (hb : 0 < b) (hcap : b * ((Finset.univ.filter (fun d => s.forfeited d = true)).card : ℝ) ≤ β) :
    PanelsII.removals es ≤ j * ⌊β / b⌋₊ := by
  exact le_trans (PanelsII.removals_le_deposits j es s h) (Nat.mul_le_mul_left j (count_le_floor_div b β hb _ hcap))

/-- **Lives bounded by the adversary's capital over all time at the deposit's price (Proposition 7.20(2); Section 2,
"Findings and removal").** The premises of `Veil.PanelsII.harm_le_deposits`, and one more, stated plainly: the
adversary's capital over all time is `β`, and each deposit it forfeits costs it `b > 0`, never returned, so along every
reachable history the deposits forfeited in the accepted trace cost at most `β`. Then the chance of a harm within any
`n` rounds is at most `(η/κ)·j·⌊β/b⌋`. Capital at one time does not bound the lives: a deposit forfeited and replaced
from new income is a new life (`Veil.InBriefIIControls.one_time_capital_not_lives`). -/
theorem harm_le_capital {α I D : Type} [Fintype α] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    (law : List α → α → ℝ) (harm : List α → α → Bool) (nh nc : List α → α → ℝ) (η κ : ℝ) (j : ℕ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm h x = true → 1 ≤ nh h x)
    (hratio : ∀ h, Veil.raceReach law h → κ * ∑ x, law h x * nh h x ≤ η * ∑ x, law h x * nc h x)
    (tr : List α → List (PanelsII.DepEvent I D))
    (hrun : ∀ h, Veil.raceReach law h → ∃ s, PanelsII.depRun j PanelsII.depInit (tr h) = some s)
    (hcount : ∀ h, Veil.raceReach law h → Veil.catchesAlong nc h ≤ PanelsII.removals (tr h))
    (b β : ℝ) (hb : 0 < b)
    (hcap : ∀ h, Veil.raceReach law h → ∀ s, PanelsII.depRun j PanelsII.depInit (tr h) = some s →
      b * ((Finset.univ.filter (fun d => s.forfeited d = true)).card : ℝ) ≤ β) (n : ℕ) :
    Veil.firstHarm law harm n [] ≤ η / κ * ((j : ℝ) * ⌊β / b⌋₊) := by
  apply Veil.harm_le_lives law harm nh nc η κ _ hlaw0 hlaw1 hη hκ hnh0 hnh1 hratio _ n
  intro h hh
  obtain ⟨s, hs⟩ := hrun h hh
  have h3 := removals_le_capital j (tr h) s hs b β hb (hcap h hh s hs)
  calc Veil.catchesAlong nc h ≤ PanelsII.removals (tr h) := hcount h hh
    _ ≤ ((j * ⌊β / b⌋₊ : ℕ) : ℝ) := by exact_mod_cast h3
    _ = (j : ℝ) * ⌊β / b⌋₊ := by push_cast; ring

/-! ## D. Commit, then draw (item 7; Proposition 7.3) -/

/-- (helper) Averaging a function of the panel over randomness whose law makes every set of `k` seats equally likely
gives the uniform average over the sets of `k` seats. -/
theorem uniform_draw_avg {U : Type} [Fintype U] (N k : ℕ) (K : U → ℝ) (draw : U → Finset (Fin N))
    (hdraw : ∀ u, draw u ∈ (Finset.univ : Finset (Fin N)).powersetCard k)
    (hunif : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      ∑ u, (if draw u = S then K u else 0) = 1 / (N.choose k : ℝ))
    (F : Finset (Fin N) → ℝ) :
    ∑ u, K u * F (draw u) = (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, F S) / (N.choose k : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin N)).powersetCard k) (fun u _ => hdraw u), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S hS
  have hc : ∀ u ∈ Finset.univ.filter (fun u => draw u = S), K u * F (draw u) = K u * F S := fun u hu => by
    rw [(Finset.mem_filter.1 hu).2]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, Finset.sum_filter, hunif S hS]
  ring

/-- **Drawing after the request commits makes the draw independent of it (item 7; Proposition 7.3, and Section 7,
"Commit, then draw").** Let the committed record `h` (the request, the adversary's seats `Adv h`, and the law `Q h` of
the seats' verdicts) have law `P ≥ 0`, and let the panel be `draw u`, a set of `k ≤ N` seats computed from randomness
`u` produced after the commitment, whose law `K h` given the record makes every set of `k` seats equally likely,
`1/C(N, k)`, whatever the record. Then the chance that every seat on the panel passes the attempt (an honest seat by
its verdict, the adversary's always) is exactly `Veil.Panels.attemptPass`, the uniform draw independent of the attempt
that `Veil.Panels.draws_le` assumes, and so at most its bound `Σ_{j ≤ k} C(k, j)·q̄_k^(k − j)·π_j`. -/
theorem commit_then_draw {H U : Type} [Fintype H] [Fintype U] (N A k : ℕ) (P : H → ℝ) (K : H → U → ℝ)
    (draw : U → Finset (Fin N)) (Q : H → (Fin N → Bool) → ℝ) (Adv : H → Finset (Fin N))
    (hP : ∀ h, 0 ≤ P h) (hQ : ∀ h σ, 0 ≤ Q h σ) (hA : ∀ h, (Adv h).card ≤ A) (hk : k ≤ N)
    (hdraw : ∀ u, draw u ∈ (Finset.univ : Finset (Fin N)).powersetCard k)
    (hunif : ∀ h, ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      ∑ u, (if draw u = S then K h u else 0) = 1 / (N.choose k : ℝ)) :
    ∑ h, P h * ∑ u, K h u * ∑ σ, Q h σ * (if ∀ i ∈ draw u, i ∉ Adv h → σ i = true then (1 : ℝ) else 0) =
        Panels.attemptPass N k P Q Adv ∧
      ∑ h, P h * ∑ u, K h u * ∑ σ, Q h σ * (if ∀ i ∈ draw u, i ∉ Adv h → σ i = true then (1 : ℝ) else 0) ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Panels.qbarK N A k ^ (k - j) * Panels.plantMoment N j P Q := by
  have heq : ∑ h, P h * ∑ u, K h u * ∑ σ, Q h σ *
      (if ∀ i ∈ draw u, i ∉ Adv h → σ i = true then (1 : ℝ) else 0) = Panels.attemptPass N k P Q Adv := by
    unfold Panels.attemptPass
    apply Finset.sum_congr rfl
    intro h _
    exact congrArg (fun x => P h * x) (uniform_draw_avg N k (K h) draw hdraw (hunif h)
      (fun S => ∑ σ, Q h σ * (if ∀ i ∈ S, i ∉ Adv h → σ i = true then (1 : ℝ) else 0)))
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Panels.draws_le N A k P Q Adv hP hQ hA hk

/-! ## E. The least plan, computed by enumeration (item 3; Propositions 10.6 and 10.7) -/

section Enumeration

/-- The adversarial entry of party `p` at service `x`: `g·(ib·x + λ_p·(D_p − x))`. -/
def advEntry {ι : Type} (g ib : ℝ) (lam D : ι → ℝ) (p : ι) (x : ℝ) : ℝ := g * (ib * x + lam p * (D p - x))

/-- The own term of party `p` at service `x`: `u_p·x + λ_p·u°_p·(D_p − x)`. -/
def ownTerm {ι : Type} (lam u uo D : ι → ℝ) (p : ι) (x : ℝ) : ℝ := u p * x + lam p * uo p * (D p - x)

/-- Party `p`'s term in the separable form at the level `θ` and service `x`: `(a_p(x) − θ)⁺ + b_p(x)`. -/
noncomputable def partyTerm {ι : Type} (g ib : ℝ) (lam u uo D : ι → ℝ) (p : ι) (θ x : ℝ) : ℝ :=
  max (advEntry g ib lam D p x - θ) 0 + ownTerm lam u uo D p x

/-- The separable form of the hazard at the level `θ`: `m·θ + Σ_p ((a_p(e_p) − θ)⁺ + b_p(e_p))`. -/
noncomputable def sepForm {ι : Type} [Fintype ι] (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (θ : ℝ) (e : ι → ℝ) : ℝ :=
  m * θ + ∑ p, partyTerm g ib lam u uo D p θ (e p)

/-- The candidate levels: `0`, and every party's adversarial entry at no service and at its full demand. -/
noncomputable def levels {ι : Type} [Fintype ι] (g ib : ℝ) (lam D : ι → ℝ) : Finset ℝ :=
  insert 0 (Finset.univ.image (fun p => advEntry g ib lam D p 0) ∪
    Finset.univ.image (fun p => advEntry g ib lam D p (D p)))

/-- The service at which party `p`'s adversarial entry equals `θ`: `(θ − g·λ_p·D_p)/(g·(ib − λ_p))`. -/
noncomputable def crossAt {ι : Type} (g ib : ℝ) (lam D : ι → ℝ) (p : ι) (θ : ℝ) : ℝ :=
  (θ - g * lam p * D p) / (g * (ib - lam p))

/-- Party `p`'s service under the choice `k`: none (`0`), its full demand (`1`), or the service at which its entry
equals `θ` (`2`). -/
noncomputable def pick {ι : Type} (g ib : ℝ) (lam D : ι → ℝ) (p : ι) (k : Fin 3) (θ : ℝ) : ℝ :=
  if k = 0 then 0 else if k = 1 then D p else crossAt g ib lam D p θ

/-- The candidate plans: for each candidate level `θ`, every plan that gives each party no service, its full demand,
or the service at which its entry equals `θ`, kept when it lies within `0 ≤ e ≤ D`. -/
noncomputable def candidates {ι : Type} [Fintype ι] [DecidableEq ι] (g ib : ℝ) (lam D : ι → ℝ) : Finset (ι → ℝ) :=
  ((levels g ib lam D).biUnion (fun θ =>
    Fintype.piFinset (fun p => ({0, D p, crossAt g ib lam D p θ} : Finset ℝ)))).filter
    (fun e => ∀ p, 0 ≤ e p ∧ e p ≤ D p)

/-- (helper) A function that interpolates linearly between `y` and `z` at `x` is at least the smaller end value. -/
theorem interp_ge_min (f : ℝ → ℝ) (y x z : ℝ) (hyx : y ≤ x) (hxz : x ≤ z)
    (h : (z - y) * f x = (z - x) * f y + (x - y) * f z) : min (f y) (f z) ≤ f x := by
  rcases eq_or_lt_of_le (le_trans hyx hxz) with hyz | hyz
  · have hx : x = y := by linarith
    rw [hx]
    exact min_le_left _ _
  · rcases le_total (f y) (f z) with hle | hle
    · rw [min_eq_left hle]
      have : (z - y) * f y ≤ (z - y) * f x := by
        nlinarith [mul_nonneg (sub_nonneg.2 hyx) (sub_nonneg.2 hle)]
      exact le_of_mul_le_mul_left this (by linarith)
    · rw [min_eq_right hle]
      have : (z - y) * f z ≤ (z - y) * f x := by
        nlinarith [mul_nonneg (sub_nonneg.2 hxz) (sub_nonneg.2 hle)]
      exact le_of_mul_le_mul_left this (by linarith)

/-- (helper) `max(α + β·t, 0)` interpolates linearly on `[y, z]` when `α + β·t` has one sign at both ends. -/
theorem interp_pos_part (α β y x z : ℝ) (hyx : y ≤ x) (hxz : x ≤ z)
    (hs : (0 ≤ α + β * y ∧ 0 ≤ α + β * z) ∨ (α + β * y ≤ 0 ∧ α + β * z ≤ 0)) :
    (z - y) * max (α + β * x) 0 = (z - x) * max (α + β * y) 0 + (x - y) * max (α + β * z) 0 := by
  have key : (z - y) * (α + β * x) = (z - x) * (α + β * y) + (x - y) * (α + β * z) := by ring
  rcases eq_or_lt_of_le (le_trans hyx hxz) with hyz | hyz
  · have hx : x = y := by linarith
    subst hx
    subst hyz
    ring
  · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hx : 0 ≤ α + β * x := by
        nlinarith [mul_nonneg (sub_nonneg.2 hxz) h1, mul_nonneg (sub_nonneg.2 hyx) h2]
      rw [max_eq_left hx, max_eq_left h1, max_eq_left h2, key]
    · have hx : α + β * x ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hxz) (neg_nonneg.2 h1), mul_nonneg (sub_nonneg.2 hyx) (neg_nonneg.2 h2)]
      rw [max_eq_right hx, max_eq_right h1, max_eq_right h2]
      ring

/-- (helper) The adversarial entry less `θ` is affine in the service: `(g·λ_p·D_p − θ) + g·(ib − λ_p)·x`. -/
theorem advEntry_sub {ι : Type} (g ib : ℝ) (lam D : ι → ℝ) (p : ι) (θ x : ℝ) :
    advEntry g ib lam D p x - θ = (g * lam p * D p - θ) + g * (ib - lam p) * x := by
  unfold advEntry
  ring

/-- (helper) At a fixed level, a party's term interpolates linearly in its service on `[y, z]` when its adversarial
entry less the level has one sign at both ends. -/
theorem partyTerm_interp {ι : Type} (g ib : ℝ) (lam u uo D : ι → ℝ) (p : ι) (θ y x z : ℝ) (hyx : y ≤ x) (hxz : x ≤ z)
    (hs : (0 ≤ advEntry g ib lam D p y - θ ∧ 0 ≤ advEntry g ib lam D p z - θ) ∨
      (advEntry g ib lam D p y - θ ≤ 0 ∧ advEntry g ib lam D p z - θ ≤ 0)) :
    (z - y) * partyTerm g ib lam u uo D p θ x =
      (z - x) * partyTerm g ib lam u uo D p θ y + (x - y) * partyTerm g ib lam u uo D p θ z := by
  simp only [advEntry_sub] at hs
  have hm := interp_pos_part (g * lam p * D p - θ) (g * (ib - lam p)) y x z hyx hxz hs
  unfold partyTerm ownTerm
  simp only [advEntry_sub]
  linear_combination hm

/-- (helper) Where `g·(ib − λ_p) ≠ 0`, the adversarial entry at `crossAt θ` is `θ`. -/
theorem advEntry_crossAt {ι : Type} (g ib : ℝ) (lam D : ι → ℝ) (p : ι) (θ : ℝ) (hs : g * (ib - lam p) ≠ 0) :
    advEntry g ib lam D p (crossAt g ib lam D p θ) = θ := by
  have h := advEntry_sub g ib lam D p θ (crossAt g ib lam D p θ)
  unfold crossAt at h ⊢
  rw [mul_div_cancel₀ _ hs] at h
  linarith


/-- (helper) **One party, one level.** For a level `θ` and a service `x ∈ [0, D_p]`, one of no service, full service,
and (where `g·(ib − λ_p) ≠ 0` and it lies in `[0, D_p]`) the service at which the entry equals `θ` has a term at
most that of `x`. -/
theorem party_vertex {ι : Type} (g ib : ℝ) (lam u uo D : ι → ℝ) (p : ι) (θ x : ℝ) (hx0 : 0 ≤ x) (hxD : x ≤ D p) :
    ∃ k : Fin 3, (k = 2 → g * (ib - lam p) ≠ 0 ∧ 0 ≤ crossAt g ib lam D p θ ∧ crossAt g ib lam D p θ ≤ D p) ∧
      partyTerm g ib lam u uo D p θ (pick g ib lam D p k θ) ≤ partyTerm g ib lam u uo D p θ x := by
  have hp0 : pick g ib lam D p 0 θ = 0 := by simp [pick]
  have hp1 : pick g ib lam D p 1 θ = D p := by simp [pick]
  have hp2 : pick g ib lam D p 2 θ = crossAt g ib lam D p θ := by simp [pick]
  have hn0 : ¬ ((0 : Fin 3) = 2) := by decide
  have hn1 : ¬ ((1 : Fin 3) = 2) := by decide
  have e0 := advEntry_sub g ib lam D p θ 0
  have eD := advEntry_sub g ib lam D p θ (D p)
  set T := partyTerm g ib lam u uo D p θ with hT
  by_cases hsame : (0 ≤ advEntry g ib lam D p 0 - θ ∧ 0 ≤ advEntry g ib lam D p (D p) - θ) ∨
      (advEntry g ib lam D p 0 - θ ≤ 0 ∧ advEntry g ib lam D p (D p) - θ ≤ 0)
  · have hi := partyTerm_interp g ib lam u uo D p θ 0 x (D p) hx0 hxD hsame
    have hm : min (T 0) (T (D p)) ≤ T x := interp_ge_min T 0 x (D p) hx0 hxD hi
    rcases le_total (T 0) (T (D p)) with h | h
    · rw [min_eq_left h] at hm
      exact ⟨0, fun h' => absurd h' hn0, by rw [hp0]; exact hm⟩
    · rw [min_eq_right h] at hm
      exact ⟨1, fun h' => absurd h' hn1, by rw [hp1]; exact hm⟩
  · have hD0 : 0 ≤ D p := le_trans hx0 hxD
    rw [e0, eD] at hsame
    simp only [mul_zero, add_zero] at hsame
    push Not at hsame
    have hα : (g * lam p * D p - θ < 0 ∧ 0 < g * lam p * D p - θ + g * (ib - lam p) * D p) ∨
        (0 < g * lam p * D p - θ ∧ g * lam p * D p - θ + g * (ib - lam p) * D p < 0) := by
      rcases lt_or_ge (g * lam p * D p - θ) 0 with h | h
      · exact Or.inl ⟨h, hsame.2 h.le⟩
      · rcases eq_or_lt_of_le h with h' | h'
        · exact absurd (hsame.2 h'.symm.le) (not_lt.2 (hsame.1 h).le)
        · exact Or.inr ⟨h', hsame.1 h⟩
    have hne : g * (ib - lam p) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, add_zero] at hα
      rcases hα with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hcA : g * (ib - lam p) * crossAt g ib lam D p θ = -(g * lam p * D p - θ) := by
      unfold crossAt
      rw [mul_div_cancel₀ _ hne]
      ring
    have hc0 : 0 ≤ crossAt g ib lam D p θ ∧ crossAt g ib lam D p θ ≤ D p := by
      rcases hα with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hS : 0 < g * (ib - lam p) := by nlinarith
        exact ⟨by nlinarith, by nlinarith⟩
      · have hS : g * (ib - lam p) < 0 := by nlinarith
        exact ⟨by nlinarith, by nlinarith⟩
    have hcross : advEntry g ib lam D p (crossAt g ib lam D p θ) - θ = 0 := by
      rw [advEntry_crossAt g ib lam D p θ hne]
      ring
    rcases le_total x (crossAt g ib lam D p θ) with hxc | hxc
    · have hs' : (0 ≤ advEntry g ib lam D p 0 - θ ∧ 0 ≤ advEntry g ib lam D p (crossAt g ib lam D p θ) - θ) ∨
          (advEntry g ib lam D p 0 - θ ≤ 0 ∧ advEntry g ib lam D p (crossAt g ib lam D p θ) - θ ≤ 0) := by
        rw [hcross]
        rcases le_total 0 (advEntry g ib lam D p 0 - θ) with h | h
        · exact Or.inl ⟨h, le_rfl⟩
        · exact Or.inr ⟨h, le_rfl⟩
      have hi := partyTerm_interp g ib lam u uo D p θ 0 x (crossAt g ib lam D p θ) hx0 hxc hs'
      have hm : min (T 0) (T (crossAt g ib lam D p θ)) ≤ T x := interp_ge_min T 0 x _ hx0 hxc hi
      rcases le_total (T 0) (T (crossAt g ib lam D p θ)) with h | h
      · rw [min_eq_left h] at hm
        exact ⟨0, fun h' => absurd h' hn0, by rw [hp0]; exact hm⟩
      · rw [min_eq_right h] at hm
        exact ⟨2, fun _ => ⟨hne, hc0⟩, by rw [hp2]; exact hm⟩
    · have hs' : (0 ≤ advEntry g ib lam D p (crossAt g ib lam D p θ) - θ ∧ 0 ≤ advEntry g ib lam D p (D p) - θ) ∨
          (advEntry g ib lam D p (crossAt g ib lam D p θ) - θ ≤ 0 ∧ advEntry g ib lam D p (D p) - θ ≤ 0) := by
        rw [hcross]
        rcases le_total 0 (advEntry g ib lam D p (D p) - θ) with h | h
        · exact Or.inl ⟨le_rfl, h⟩
        · exact Or.inr ⟨le_rfl, h⟩
      have hi := partyTerm_interp g ib lam u uo D p θ (crossAt g ib lam D p θ) x (D p) hxc hxD hs'
      have hm : min (T (crossAt g ib lam D p θ)) (T (D p)) ≤ T x := interp_ge_min T _ x (D p) hxc hxD hi
      rcases le_total (T (crossAt g ib lam D p θ)) (T (D p)) with h | h
      · rw [min_eq_left h] at hm
        exact ⟨2, fun _ => ⟨hne, hc0⟩, by rw [hp2]; exact hm⟩
      · rw [min_eq_right h] at hm
        exact ⟨1, fun h' => absurd h' hn1, by rw [hp1]; exact hm⟩

/-- (helper) Under the choice `k`, party `p`'s term at its chosen service interpolates linearly in the level on
`[y, z]` when each of its two levels lies at or below `y` or at or above `z`, and, for the crossing (`k = 2`),
`g·(ib − λ_p) ≠ 0`. -/
theorem pickTerm_interp {ι : Type} (g ib : ℝ) (lam u uo D : ι → ℝ) (p : ι) (k : Fin 3) (y x z : ℝ) (hyx : y ≤ x)
    (hxz : x ≤ z) (h0 : advEntry g ib lam D p 0 ≤ y ∨ z ≤ advEntry g ib lam D p 0)
    (hD : advEntry g ib lam D p (D p) ≤ y ∨ z ≤ advEntry g ib lam D p (D p))
    (h2 : k = 2 → g * (ib - lam p) ≠ 0) :
    (z - y) * partyTerm g ib lam u uo D p x (pick g ib lam D p k x) =
      (z - x) * partyTerm g ib lam u uo D p y (pick g ib lam D p k y) +
        (x - y) * partyTerm g ib lam u uo D p z (pick g ib lam D p k z) := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · have hp : ∀ t, pick g ib lam D p 0 t = 0 := fun t => by simp [pick]
    simp only [hp]
    unfold partyTerm
    have hm := interp_pos_part (advEntry g ib lam D p 0) (-1) y x z hyx hxz (by
      rcases h0 with h | h
      · right; constructor <;> linarith
      · left; constructor <;> linarith)
    simp only [neg_one_mul, ← sub_eq_add_neg] at hm
    linear_combination hm
  · have hp : ∀ t, pick g ib lam D p 1 t = D p := fun t => by simp [pick]
    simp only [hp]
    unfold partyTerm
    have hm := interp_pos_part (advEntry g ib lam D p (D p)) (-1) y x z hyx hxz (by
      rcases hD with h | h
      · right; constructor <;> linarith
      · left; constructor <;> linarith)
    simp only [neg_one_mul, ← sub_eq_add_neg] at hm
    linear_combination hm
  · have hs := h2 rfl
    have hp : ∀ t, pick g ib lam D p 2 t = crossAt g ib lam D p t := fun t => by simp [pick]
    simp only [hp]
    unfold partyTerm
    rw [advEntry_crossAt g ib lam D p x hs, advEntry_crossAt g ib lam D p y hs, advEntry_crossAt g ib lam D p z hs]
    simp only [sub_self, max_self, zero_add]
    unfold ownTerm crossAt
    ring

/-- (helper) Under a choice for every party, the separable form at the chosen plan interpolates linearly in the level
on `[y, z]` when every party's two levels lie at or below `y` or at or above `z`. -/
theorem sepForm_pick_interp {ι : Type} [Fintype ι] (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (k : ι → Fin 3) (y x z : ℝ) (hyx : y ≤ x)
    (hxz : x ≤ z) (h0 : ∀ p, advEntry g ib lam D p 0 ≤ y ∨ z ≤ advEntry g ib lam D p 0)
    (hD : ∀ p, advEntry g ib lam D p (D p) ≤ y ∨ z ≤ advEntry g ib lam D p (D p))
    (h2 : ∀ p, k p = 2 → g * (ib - lam p) ≠ 0) :
    (z - y) * sepForm m g ib lam u uo D x (fun p => pick g ib lam D p (k p) x) =
      (z - x) * sepForm m g ib lam u uo D y (fun p => pick g ib lam D p (k p) y) +
        (x - y) * sepForm m g ib lam u uo D z (fun p => pick g ib lam D p (k p) z) := by
  unfold sepForm
  have hsum : (z - y) * ∑ p, partyTerm g ib lam u uo D p x (pick g ib lam D p (k p) x) =
      (z - x) * ∑ p, partyTerm g ib lam u uo D p y (pick g ib lam D p (k p) y) +
        (x - y) * ∑ p, partyTerm g ib lam u uo D p z (pick g ib lam D p (k p) z) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ =>
      pickTerm_interp g ib lam u uo D p (k p) y x z hyx hxz (h0 p) (hD p) (h2 p))
  linear_combination hsum

/-- (helper) If the crossing at `θ₀` lies in `[0, D_p]`, so does the crossing at every level `t ∈ [y, z]`, when each of
the party's two levels that is at most `θ₀` is at most `y`, and each that is at least `θ₀` is at least `z`. -/
theorem cross_valid {ι : Type} (g ib : ℝ) (lam D : ι → ℝ) (p : ι) (θ0 y z t : ℝ) (hty : y ≤ t) (htz : t ≤ z)
    (hs : g * (ib - lam p) ≠ 0) (hc0 : 0 ≤ crossAt g ib lam D p θ0) (hcD : crossAt g ib lam D p θ0 ≤ D p)
    (h0 : (advEntry g ib lam D p 0 ≤ θ0 → advEntry g ib lam D p 0 ≤ y) ∧
      (θ0 ≤ advEntry g ib lam D p 0 → z ≤ advEntry g ib lam D p 0))
    (hD : (advEntry g ib lam D p (D p) ≤ θ0 → advEntry g ib lam D p (D p) ≤ y) ∧
      (θ0 ≤ advEntry g ib lam D p (D p) → z ≤ advEntry g ib lam D p (D p))) :
    0 ≤ crossAt g ib lam D p t ∧ crossAt g ib lam D p t ≤ D p := by
  have e0 : advEntry g ib lam D p 0 = g * lam p * D p := by unfold advEntry; ring
  have eD : advEntry g ib lam D p (D p) = g * lam p * D p + g * (ib - lam p) * D p := by unfold advEntry; ring
  have hmul : ∀ θ, g * (ib - lam p) * crossAt g ib lam D p θ = θ - g * lam p * D p := fun θ => by
    unfold crossAt
    rw [mul_div_cancel₀ _ hs]
  rw [e0] at h0
  rw [eD] at hD
  have m0 := hmul θ0
  have mt := hmul t
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have hθr : θ0 ≤ g * lam p * D p := by nlinarith
    have hz := h0.2 hθr
    have hθr' : g * lam p * D p + g * (ib - lam p) * D p ≤ θ0 := by nlinarith
    have hy := hD.1 hθr'
    exact ⟨by nlinarith, by nlinarith⟩
  · have hθr : g * lam p * D p ≤ θ0 := by nlinarith
    have hy := h0.1 hθr
    have hθr' : θ0 ≤ g * lam p * D p + g * (ib - lam p) * D p := by nlinarith
    have hz := hD.2 hθr'
    exact ⟨by nlinarith, by nlinarith⟩

/-- (helper) The hazard over every route is at most the separable form at every level (`Veil.topSum_le_lp`). -/
theorem riskHazard_le_sepForm {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (hm : m ≤ Fintype.card ι) (θ : ℝ)
    (e : ι → ℝ) : Veil.riskHazard m g ib lam u uo D e ≤ sepForm m g ib lam u uo D θ e := by
  have h := Veil.topSum_le_lp m (fun p => advEntry g ib lam D p (e p)) θ hm
  unfold advEntry at h
  unfold Veil.riskHazard sepForm partyTerm advEntry ownTerm
  simp only [Finset.sum_add_distrib]
  linarith

/-- (helper) Every party's adversarial entry at a service in `[0, D_p]` lies between its entries at `0` and at
`D_p`. -/
theorem advEntry_between {ι : Type} (g ib : ℝ) (lam D : ι → ℝ) (p : ι) (x : ℝ) (hx0 : 0 ≤ x) (hxD : x ≤ D p) :
    min (advEntry g ib lam D p 0) (advEntry g ib lam D p (D p)) ≤ advEntry g ib lam D p x ∧
      advEntry g ib lam D p x ≤ max (advEntry g ib lam D p 0) (advEntry g ib lam D p (D p)) := by
  have e : ∀ t, advEntry g ib lam D p t = g * lam p * D p + g * (ib - lam p) * t := fun t => by
    unfold advEntry; ring
  rw [e x, e 0, e (D p)]
  rcases le_total 0 (g * (ib - lam p)) with h | h
  · exact ⟨le_trans (min_le_left _ _) (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩

/-- (helper) The candidate levels contain `0` and every party's entries at no service and at full service. -/
theorem mem_levels {ι : Type} [Fintype ι] (g ib : ℝ) (lam D : ι → ℝ) (p : ι) :
    advEntry g ib lam D p 0 ∈ levels g ib lam D ∧ advEntry g ib lam D p (D p) ∈ levels g ib lam D := by
  unfold levels
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩)),
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩))⟩

/-- (helper) The candidate levels are not empty. -/
theorem levels_nonempty {ι : Type} [Fintype ι] (g ib : ℝ) (lam D : ι → ℝ) : (levels g ib lam D).Nonempty := by
  exact ⟨0, Finset.mem_insert_self _ _⟩

/-- (helper) For a plan in `[0, D]`, the hazard over every route equals the separable form at some level between the
least and the largest candidate levels. -/
theorem exists_level {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (hm : m ≤ Fintype.card ι) (e : ι → ℝ)
    (he : ∀ p, 0 ≤ e p ∧ e p ≤ D p) :
    ∃ θ, (levels g ib lam D).min' (levels_nonempty g ib lam D) ≤ θ ∧
      θ ≤ (levels g ib lam D).max' (levels_nonempty g ib lam D) ∧
      Veil.riskHazard m g ib lam u uo D e = sepForm m g ib lam u uo D θ e := by
  set lo := (levels g ib lam D).min' (levels_nonempty g ib lam D) with hlo
  set hi := (levels g ib lam D).max' (levels_nonempty g ib lam D) with hhi
  have hb : ∀ p, lo ≤ advEntry g ib lam D p (e p) ∧ advEntry g ib lam D p (e p) ≤ hi := by
    intro p
    have hbt := advEntry_between g ib lam D p (e p) (he p).1 (he p).2
    have hm0 := mem_levels g ib lam D p
    constructor
    · refine le_trans ?_ hbt.1
      exact le_min (Finset.min'_le _ _ hm0.1) (Finset.min'_le _ _ hm0.2)
    · refine le_trans hbt.2 ?_
      exact max_le (Finset.le_max' _ _ hm0.1) (Finset.le_max' _ _ hm0.2)
  have hlohi : lo ≤ hi := Finset.min'_le_max' _ (levels_nonempty g ib lam D)
  obtain ⟨θ, hθ⟩ := Veil.topSum_eq_lp m (fun p => advEntry g ib lam D p (e p)) hm
  have heq : Veil.riskHazard m g ib lam u uo D e = sepForm m g ib lam u uo D θ e := by
    unfold advEntry at hθ
    unfold Veil.riskHazard sepForm partyTerm advEntry ownTerm
    rw [hθ]
    simp only [Finset.sum_add_distrib]
    ring
  have hcard : (m : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
  rcases le_total θ lo with h1 | h1
  · -- below every entry: the form falls as the level rises to `lo`
    refine ⟨lo, le_rfl, hlohi, le_antisymm (riskHazard_le_sepForm m g ib lam u uo D hm lo e) ?_⟩
    rw [heq]
    have hp : ∀ p, partyTerm g ib lam u uo D p θ (e p) = partyTerm g ib lam u uo D p lo (e p) + (lo - θ) := by
      intro p
      unfold partyTerm
      rw [max_eq_left (by linarith [(hb p).1]), max_eq_left (by linarith [(hb p).1])]
      ring
    unfold sepForm
    rw [Finset.sum_congr rfl (fun p _ => hp p), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    nlinarith
  · rcases le_total hi θ with h2 | h2
    · refine ⟨hi, hlohi, le_rfl, le_antisymm (riskHazard_le_sepForm m g ib lam u uo D hm hi e) ?_⟩
      rw [heq]
      have hp : ∀ p, partyTerm g ib lam u uo D p θ (e p) = partyTerm g ib lam u uo D p hi (e p) := by
        intro p
        unfold partyTerm
        rw [max_eq_right (by linarith [(hb p).2]), max_eq_right (by linarith [(hb p).2])]
      unfold sepForm
      rw [Finset.sum_congr rfl (fun p _ => hp p)]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    · exact ⟨θ, h1, h2, heq⟩

/-- **A least plan of the hazard over every route lies among finitely many candidates (item 3; Propositions 10.6 and
10.7).** Let `m ≤ n` and every demand `D_p ≥ 0`. Some least plan of Proposition 10.7's worst-case total hazard
`H_λ(e) = Top_m(γ·(ῑ·e_p + λ_p·(D_p − e_p))) + Σ_p (u_p·e_p + λ_p·u°_p·(D_p − e_p))` over `0 ≤ e ≤ D` lies in the
explicit finite set `candidates`: at some level `θ` among `0` and the parties' entries at no and at full service,
each party gets no service, its full demand, or the service at which its entry equals `θ`. -/
theorem least_in_candidates {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (hm : m ≤ Fintype.card ι)
    (hD : ∀ p, 0 ≤ D p) : ∃ c ∈ candidates g ib lam D, Rule.LeastPlan m g ib lam u uo D c := by
  obtain ⟨e0, he0, hmin⟩ := Rule.least_exists m g ib lam u uo D hD
  obtain ⟨θ0, hlo, hhi, hθ0⟩ := exists_level m g ib lam u uo D hm e0 he0
  choose k hk using fun p => party_vertex g ib lam u uo D p θ0 (e0 p) (he0 p).1 (he0 p).2
  set G := fun t => sepForm m g ib lam u uo D t (fun p => pick g ib lam D p (k p) t) with hG
  have hstep1 : G θ0 ≤ sepForm m g ib lam u uo D θ0 e0 := by
    simp only [hG]
    unfold sepForm
    have := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => (hk p).2)
    linarith
  set L := levels g ib lam D with hL
  have hne := levels_nonempty g ib lam D
  have hyne : (L.filter (· ≤ θ0)).Nonempty := ⟨L.min' hne, Finset.mem_filter.2 ⟨L.min'_mem hne, hlo⟩⟩
  have hzne : (L.filter (θ0 ≤ ·)).Nonempty := ⟨L.max' hne, Finset.mem_filter.2 ⟨L.max'_mem hne, hhi⟩⟩
  set y := (L.filter (· ≤ θ0)).max' hyne with hy
  set z := (L.filter (θ0 ≤ ·)).min' hzne with hz
  have hyL : y ∈ L ∧ y ≤ θ0 := Finset.mem_filter.1 (Finset.max'_mem _ hyne)
  have hzL : z ∈ L ∧ θ0 ≤ z := Finset.mem_filter.1 (Finset.min'_mem _ hzne)
  have hbelow : ∀ ℓ ∈ L, ℓ ≤ θ0 → ℓ ≤ y := fun ℓ hℓ h => Finset.le_max' _ ℓ (Finset.mem_filter.2 ⟨hℓ, h⟩)
  have habove : ∀ ℓ ∈ L, θ0 ≤ ℓ → z ≤ ℓ := fun ℓ hℓ h => Finset.min'_le _ ℓ (Finset.mem_filter.2 ⟨hℓ, h⟩)
  have hsplit : ∀ ℓ ∈ L, ℓ ≤ y ∨ z ≤ ℓ := by
    intro ℓ hℓ
    rcases le_total ℓ θ0 with h | h
    · exact Or.inl (hbelow ℓ hℓ h)
    · exact Or.inr (habove ℓ hℓ h)
  have hi := sepForm_pick_interp m g ib lam u uo D k y θ0 z hyL.2 hzL.2
    (fun p => hsplit _ (mem_levels g ib lam D p).1) (fun p => hsplit _ (mem_levels g ib lam D p).2)
    (fun p hp => ((hk p).1 hp).1)
  have hmn : min (G y) (G z) ≤ G θ0 := interp_ge_min G y θ0 z hyL.2 hzL.2 hi
  obtain ⟨θs, hθsL, hθs_le, hθy, hθz⟩ : ∃ θs ∈ L, G θs ≤ G θ0 ∧ y ≤ θs ∧ θs ≤ z := by
    rcases le_total (G y) (G z) with h | h
    · rw [min_eq_left h] at hmn
      exact ⟨y, hyL.1, hmn, le_rfl, le_trans hyL.2 hzL.2⟩
    · rw [min_eq_right h] at hmn
      exact ⟨z, hzL.1, hmn, le_trans hyL.2 hzL.2, le_rfl⟩
  have hbox : ∀ p, 0 ≤ pick g ib lam D p (k p) θs ∧ pick g ib lam D p (k p) θs ≤ D p := by
    intro p
    have hkp : k p = 0 ∨ k p = 1 ∨ k p = 2 := by
      generalize k p = kk
      fin_cases kk <;> simp
    rcases hkp with h | h | h
    · rw [h, show pick g ib lam D p 0 θs = 0 by simp [pick]]
      exact ⟨le_rfl, hD p⟩
    · rw [h, show pick g ib lam D p 1 θs = D p by simp [pick]]
      exact ⟨hD p, le_rfl⟩
    · rw [h, show pick g ib lam D p 2 θs = crossAt g ib lam D p θs by simp [pick]]
      obtain ⟨hs, hc0, hcD⟩ := (hk p).1 h
      have hm0 := mem_levels g ib lam D p
      exact cross_valid g ib lam D p θ0 y z θs hθy hθz hs hc0 hcD
        ⟨hbelow _ hm0.1, habove _ hm0.1⟩ ⟨hbelow _ hm0.2, habove _ hm0.2⟩
  refine ⟨fun p => pick g ib lam D p (k p) θs, ?_, hbox, fun e' he' => ?_⟩
  · unfold candidates
    refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨θs, hθsL, Fintype.mem_piFinset.2 (fun p => ?_)⟩, hbox⟩
    unfold pick
    split_ifs <;> simp
  · calc Veil.riskHazard m g ib lam u uo D (fun p => pick g ib lam D p (k p) θs)
        ≤ G θs := riskHazard_le_sepForm m g ib lam u uo D hm θs _
      _ ≤ G θ0 := hθs_le
      _ ≤ sepForm m g ib lam u uo D θ0 e0 := hstep1
      _ = Veil.riskHazard m g ib lam u uo D e0 := hθ0.symm
      _ ≤ Veil.riskHazard m g ib lam u uo D e' := hmin e' he'

/-- **The plan with the least total risk is computed each round, by enumeration (item 3; Propositions 10.6 and
10.7).** Let `m ≤ n` and every demand `D_p ≥ 0`. Every candidate whose hazard over every route is least among the
finitely many `candidates` is a least plan of `H_λ` over all of `0 ≤ e ≤ D`: evaluating `H_λ` at each candidate and
taking the least computes the plan the round serves, up to the order among least plans. -/
theorem least_by_enumeration {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (hm : m ≤ Fintype.card ι)
    (hD : ∀ p, 0 ≤ D p) (e : ι → ℝ) (he : e ∈ candidates g ib lam D)
    (hmin : ∀ e' ∈ candidates g ib lam D,
      Veil.riskHazard m g ib lam u uo D e ≤ Veil.riskHazard m g ib lam u uo D e') :
    Rule.LeastPlan m g ib lam u uo D e := by
  obtain ⟨c, hc, hcl⟩ := least_in_candidates m g ib lam u uo D hm hD
  exact ⟨(Finset.mem_filter.1 he).2, fun e' he' => le_trans (hmin c hc) (hcl.2 e' he')⟩

/-- **The enumeration is finite: at most `(2n + 1)·3^n` candidates (item 3; Propositions 10.6 and 10.7).** With `n`
parties there are at most `2n + 1` candidate levels and, at each, at most three services for each party. -/
theorem candidates_card_le {ι : Type} [Fintype ι] [DecidableEq ι] (g ib : ℝ) (lam D : ι → ℝ) :
    (candidates g ib lam D).card ≤ (2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι := by
  unfold candidates
  refine le_trans (Finset.card_filter_le _ _) (le_trans Finset.card_biUnion_le ?_)
  have hpi : ∀ θ ∈ levels g ib lam D,
      (Fintype.piFinset (fun p => ({0, D p, crossAt g ib lam D p θ} : Finset ℝ))).card ≤ 3 ^ Fintype.card ι := by
    intro θ _
    rw [Fintype.card_piFinset]
    have := Finset.prod_le_pow_card (Finset.univ : Finset ι)
      (fun p => ({0, D p, crossAt g ib lam D p θ} : Finset ℝ).card) 3 (fun p _ => Finset.card_le_three)
    simpa using this
  refine le_trans (Finset.sum_le_card_nsmul _ _ _ hpi) ?_
  rw [smul_eq_mul]
  apply Nat.mul_le_mul_right
  unfold levels
  refine le_trans (Finset.card_insert_le _ _) ?_
  have h1 := Finset.card_union_le (Finset.univ.image (fun p => advEntry g ib lam D p 0))
    (Finset.univ.image (fun p => advEntry g ib lam D p (D p)))
  have h2 : (Finset.univ.image (fun p => advEntry g ib lam D p 0)).card ≤ Fintype.card ι :=
    le_trans Finset.card_image_le (by rw [Finset.card_univ])
  have h3 : (Finset.univ.image (fun p => advEntry g ib lam D p (D p))).card ≤ Fintype.card ι :=
    le_trans Finset.card_image_le (by rw [Finset.card_univ])
  omega

end Enumeration

end Veil.InBriefII
