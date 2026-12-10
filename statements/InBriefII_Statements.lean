/-
veil: release 47, Section 1.1 of the paper (In brief) and Sections 2, 3, 5 and 6, in Lean. STATEMENTS, 9 December 2026.
Every proof here is `sorry`. The proof file `Veil/InBriefII.lean` repeats every statement word for word. Helper lemmas carry docstrings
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
  sorry

/-- **No regime of checks certifies an escape chance below the floor (item 7; Section 2, "Blind rounds").** Let a
certificate `ib` be valid for a set `W` of laws the world may choose: under each, all `k` checks miss together with
chance at most `ib`. If one law of `W` makes the round blind with chance at least `s`, and every check misses in a
blind round, then `s ≤ ib`, whatever the number `k` and the design of the checks. -/
theorem no_certificate_below_floor {Ω : Type} [Fintype Ω] (W : Set (Ω → ℝ)) (w₀ : Ω → ℝ) (hw₀ : w₀ ∈ W)
    (hw₀0 : ∀ ω, 0 ≤ w₀ ω) (blind : Ω → Bool) (s : ℝ) (hs : s ≤ Rest.massOf w₀ (fun ω => blind ω = true)) (k : ℕ)
    (miss : Fin k → Ω → Bool) (hmiss : ∀ ω, blind ω = true → ∀ i, miss i ω = true) (ib : ℝ)
    (hvalid : ∀ w ∈ W, Rest.massOf w (fun ω => ∀ i, miss i ω = true) ≤ ib) :
    s ≤ ib := by
  sorry

/-- **Only checks that fail for different reasons lower the floor (item 7; Section 7, after Proposition 7.1).** Under
a law `w ≥ 0`, if `k` checks all miss together with chance below the chance of a blind round, then on some blind state
of positive weight some check does not miss: a check that does not fail for the common cause. -/
theorem only_diverse_lower {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (blind : Ω → Bool) (k : ℕ)
    (miss : Fin k → Ω → Bool)
    (hlow : Rest.massOf w (fun ω => ∀ i, miss i ω = true) < Rest.massOf w (fun ω => blind ω = true)) :
    ∃ ω, blind ω = true ∧ 0 < w ω ∧ ∃ i, miss i ω = false := by
  sorry

/-! ## B. Evidence that outgrows use (item 2, third bullet; Proposition 8.3(c)) -/

/-- (helper) For `N ≥ 1` and `a > 0`, `1/N ≤ ((1 + a)/a)·(a/(N + a))`. -/
theorem inv_le_zero_record (N a : ℝ) (hN : 1 ≤ N) (ha : 0 < a) : 1 / N ≤ (1 + a) / a * (a / (N + a)) := by
  sorry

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
  sorry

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
  sorry

/-! ## C. Lives and the adversary's capital over all time (Proposition 7.20(2); Section 2, "Findings and removal") -/

/-- (helper) A whole number `k` of deposits at the price `b > 0`, paid from capital `β`, is at most `⌊β/b⌋`. -/
theorem count_le_floor_div (b β : ℝ) (hb : 0 < b) (k : ℕ) (h : b * k ≤ β) : k ≤ ⌊β / b⌋₊ := by
  sorry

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
  sorry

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
  sorry

/-! ## D. Commit, then draw (item 7; Proposition 7.3) -/

/-- (helper) Averaging a function of the panel over randomness whose law makes every set of `k` seats equally likely
gives the uniform average over the sets of `k` seats. -/
theorem uniform_draw_avg {U : Type} [Fintype U] (N k : ℕ) (K : U → ℝ) (draw : U → Finset (Fin N))
    (hdraw : ∀ u, draw u ∈ (Finset.univ : Finset (Fin N)).powersetCard k)
    (hunif : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      ∑ u, (if draw u = S then K u else 0) = 1 / (N.choose k : ℝ))
    (F : Finset (Fin N) → ℝ) :
    ∑ u, K u * F (draw u) = (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, F S) / (N.choose k : ℝ) := by
  sorry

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
  sorry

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
  sorry

/-- (helper) `max(α + β·t, 0)` interpolates linearly on `[y, z]` when `α + β·t` has one sign at both ends. -/
theorem interp_pos_part (α β y x z : ℝ) (hyx : y ≤ x) (hxz : x ≤ z)
    (hs : (0 ≤ α + β * y ∧ 0 ≤ α + β * z) ∨ (α + β * y ≤ 0 ∧ α + β * z ≤ 0)) :
    (z - y) * max (α + β * x) 0 = (z - x) * max (α + β * y) 0 + (x - y) * max (α + β * z) 0 := by
  sorry

/-- (helper) The adversarial entry less `θ` is affine in the service: `(g·λ_p·D_p − θ) + g·(ib − λ_p)·x`. -/
theorem advEntry_sub {ι : Type} (g ib : ℝ) (lam D : ι → ℝ) (p : ι) (θ x : ℝ) :
    advEntry g ib lam D p x - θ = (g * lam p * D p - θ) + g * (ib - lam p) * x := by
  sorry

/-- (helper) At a fixed level, a party's term interpolates linearly in its service on `[y, z]` when its adversarial
entry less the level has one sign at both ends. -/
theorem partyTerm_interp {ι : Type} (g ib : ℝ) (lam u uo D : ι → ℝ) (p : ι) (θ y x z : ℝ) (hyx : y ≤ x) (hxz : x ≤ z)
    (hs : (0 ≤ advEntry g ib lam D p y - θ ∧ 0 ≤ advEntry g ib lam D p z - θ) ∨
      (advEntry g ib lam D p y - θ ≤ 0 ∧ advEntry g ib lam D p z - θ ≤ 0)) :
    (z - y) * partyTerm g ib lam u uo D p θ x =
      (z - x) * partyTerm g ib lam u uo D p θ y + (x - y) * partyTerm g ib lam u uo D p θ z := by
  sorry

/-- (helper) Where `g·(ib − λ_p) ≠ 0`, the adversarial entry at `crossAt θ` is `θ`. -/
theorem advEntry_crossAt {ι : Type} (g ib : ℝ) (lam D : ι → ℝ) (p : ι) (θ : ℝ) (hs : g * (ib - lam p) ≠ 0) :
    advEntry g ib lam D p (crossAt g ib lam D p θ) = θ := by
  sorry


/-- (helper) **One party, one level.** For a level `θ` and a service `x ∈ [0, D_p]`, one of no service, full service,
and (where `g·(ib − λ_p) ≠ 0` and it lies in `[0, D_p]`) the service at which the entry equals `θ` has a term at
most that of `x`. -/
theorem party_vertex {ι : Type} (g ib : ℝ) (lam u uo D : ι → ℝ) (p : ι) (θ x : ℝ) (hx0 : 0 ≤ x) (hxD : x ≤ D p) :
    ∃ k : Fin 3, (k = 2 → g * (ib - lam p) ≠ 0 ∧ 0 ≤ crossAt g ib lam D p θ ∧ crossAt g ib lam D p θ ≤ D p) ∧
      partyTerm g ib lam u uo D p θ (pick g ib lam D p k θ) ≤ partyTerm g ib lam u uo D p θ x := by
  sorry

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
  sorry

/-- (helper) Under a choice for every party, the separable form at the chosen plan interpolates linearly in the level
on `[y, z]` when every party's two levels lie at or below `y` or at or above `z`. -/
theorem sepForm_pick_interp {ι : Type} [Fintype ι] (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (k : ι → Fin 3) (y x z : ℝ) (hyx : y ≤ x)
    (hxz : x ≤ z) (h0 : ∀ p, advEntry g ib lam D p 0 ≤ y ∨ z ≤ advEntry g ib lam D p 0)
    (hD : ∀ p, advEntry g ib lam D p (D p) ≤ y ∨ z ≤ advEntry g ib lam D p (D p))
    (h2 : ∀ p, k p = 2 → g * (ib - lam p) ≠ 0) :
    (z - y) * sepForm m g ib lam u uo D x (fun p => pick g ib lam D p (k p) x) =
      (z - x) * sepForm m g ib lam u uo D y (fun p => pick g ib lam D p (k p) y) +
        (x - y) * sepForm m g ib lam u uo D z (fun p => pick g ib lam D p (k p) z) := by
  sorry

/-- (helper) If the crossing at `θ₀` lies in `[0, D_p]`, so does the crossing at every level `t ∈ [y, z]`, when each of
the party's two levels that is at most `θ₀` is at most `y`, and each that is at least `θ₀` is at least `z`. -/
theorem cross_valid {ι : Type} (g ib : ℝ) (lam D : ι → ℝ) (p : ι) (θ0 y z t : ℝ) (hty : y ≤ t) (htz : t ≤ z)
    (hs : g * (ib - lam p) ≠ 0) (hc0 : 0 ≤ crossAt g ib lam D p θ0) (hcD : crossAt g ib lam D p θ0 ≤ D p)
    (h0 : (advEntry g ib lam D p 0 ≤ θ0 → advEntry g ib lam D p 0 ≤ y) ∧
      (θ0 ≤ advEntry g ib lam D p 0 → z ≤ advEntry g ib lam D p 0))
    (hD : (advEntry g ib lam D p (D p) ≤ θ0 → advEntry g ib lam D p (D p) ≤ y) ∧
      (θ0 ≤ advEntry g ib lam D p (D p) → z ≤ advEntry g ib lam D p (D p))) :
    0 ≤ crossAt g ib lam D p t ∧ crossAt g ib lam D p t ≤ D p := by
  sorry

/-- (helper) The hazard over every route is at most the separable form at every level (`Veil.topSum_le_lp`). -/
theorem riskHazard_le_sepForm {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (hm : m ≤ Fintype.card ι) (θ : ℝ)
    (e : ι → ℝ) : Veil.riskHazard m g ib lam u uo D e ≤ sepForm m g ib lam u uo D θ e := by
  sorry

/-- (helper) Every party's adversarial entry at a service in `[0, D_p]` lies between its entries at `0` and at
`D_p`. -/
theorem advEntry_between {ι : Type} (g ib : ℝ) (lam D : ι → ℝ) (p : ι) (x : ℝ) (hx0 : 0 ≤ x) (hxD : x ≤ D p) :
    min (advEntry g ib lam D p 0) (advEntry g ib lam D p (D p)) ≤ advEntry g ib lam D p x ∧
      advEntry g ib lam D p x ≤ max (advEntry g ib lam D p 0) (advEntry g ib lam D p (D p)) := by
  sorry

/-- (helper) The candidate levels contain `0` and every party's entries at no service and at full service. -/
theorem mem_levels {ι : Type} [Fintype ι] (g ib : ℝ) (lam D : ι → ℝ) (p : ι) :
    advEntry g ib lam D p 0 ∈ levels g ib lam D ∧ advEntry g ib lam D p (D p) ∈ levels g ib lam D := by
  sorry

/-- (helper) The candidate levels are not empty. -/
theorem levels_nonempty {ι : Type} [Fintype ι] (g ib : ℝ) (lam D : ι → ℝ) : (levels g ib lam D).Nonempty := by
  sorry

/-- (helper) For a plan in `[0, D]`, the hazard over every route equals the separable form at some level between the
least and the largest candidate levels. -/
theorem exists_level {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (hm : m ≤ Fintype.card ι) (e : ι → ℝ)
    (he : ∀ p, 0 ≤ e p ∧ e p ≤ D p) :
    ∃ θ, (levels g ib lam D).min' (levels_nonempty g ib lam D) ≤ θ ∧
      θ ≤ (levels g ib lam D).max' (levels_nonempty g ib lam D) ∧
      Veil.riskHazard m g ib lam u uo D e = sepForm m g ib lam u uo D θ e := by
  sorry

/-- **A least plan of the hazard over every route lies among finitely many candidates (item 3; Propositions 10.6 and
10.7).** Let `m ≤ n` and every demand `D_p ≥ 0`. Some least plan of Proposition 10.7's worst-case total hazard
`H_λ(e) = Top_m(γ·(ῑ·e_p + λ_p·(D_p − e_p))) + Σ_p (u_p·e_p + λ_p·u°_p·(D_p − e_p))` over `0 ≤ e ≤ D` lies in the
explicit finite set `candidates`: at some level `θ` among `0` and the parties' entries at no and at full service,
each party gets no service, its full demand, or the service at which its entry equals `θ`. -/
theorem least_in_candidates {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (hm : m ≤ Fintype.card ι)
    (hD : ∀ p, 0 ≤ D p) : ∃ c ∈ candidates g ib lam D, Rule.LeastPlan m g ib lam u uo D c := by
  sorry

/-- **The plan with the least total risk is computed each round, by enumeration (item 3; Propositions 10.6 and
10.7).** Let `m ≤ n` and every demand `D_p ≥ 0`. Every candidate whose hazard over every route is least among the
finitely many `candidates` is a least plan of `H_λ` over all of `0 ≤ e ≤ D`: evaluating `H_λ` at each candidate and
taking the least computes the plan the round serves, up to the order among least plans. -/
theorem least_by_enumeration {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (hm : m ≤ Fintype.card ι)
    (hD : ∀ p, 0 ≤ D p) (e : ι → ℝ) (he : e ∈ candidates g ib lam D)
    (hmin : ∀ e' ∈ candidates g ib lam D,
      Veil.riskHazard m g ib lam u uo D e ≤ Veil.riskHazard m g ib lam u uo D e') :
    Rule.LeastPlan m g ib lam u uo D e := by
  sorry

/-- **The enumeration is finite: at most `(2n + 1)·3^n` candidates (item 3; Propositions 10.6 and 10.7).** With `n`
parties there are at most `2n + 1` candidate levels and, at each, at most three services for each party. -/
theorem candidates_card_le {ι : Type} [Fintype ι] [DecidableEq ι] (g ib : ℝ) (lam D : ι → ℝ) :
    (candidates g ib lam D).card ≤ (2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι := by
  sorry

end Enumeration

end Veil.InBriefII
