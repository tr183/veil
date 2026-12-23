/-
veil: release 55, removal against the ledger alone, the debit it needs, and charges by the life or by the round
(Proposition 10.5(3)). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/RemovalDebit.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.GuaranteeStopped

/-!
# Veil.RemovalDebit: removal against the ledger alone

Proposition 10.5(3) of version 5.

1. `level_ge_iff`: after a debit `x` of the allowance `L`, removal's level is at least `1 − x/L` times the ledger-only
   level exactly when the level the debit buys is.
2. `debit_ge_iff`: that holds exactly from the least debit `leastDebit` on (a closed form), up to the whole allowance;
   `debit_ge_iff_removals` for the count of removals; `best_debit` for the debit with the highest level.
3. `worked_small_debit`: with Section 10's inputs it fails at a debit of one millionth.
4. `mixed_charge`: a class, or a party, may be charged once for its lives in some rounds and by the round in others, if
   the choice is fixed before the round (`switch_sound`, `larger_level_sound`); where the premise of the race holds in every
   round, also above the level that the debit buys, it is enough to charge by the round only the part of the exposure
   above that level (`excess_sound`). `larger_level` and `excess_level`
   give the levels: with either rule the claim of part 3 holds for every debit. `uncharged_excess_unsound`: the excess
   must be charged.
-/

open scoped BigOperators

namespace Veil.RemovalDebit

/-! ### Removal against the ledger alone -/

/-- The level that a debit `x` buys for a class whose identities are backed by `M` deposits over all time:
`θ_R = xκ/(c(M − x))` (Proposition 10.5; `debit_identity` gives the charge back). -/
noncomputable def levelBought (c κ M x : ℝ) : ℝ := x * κ / (c * (M - x))

/-- **The debit is the lives' charge.** At `θ = xκ/(c(M − x))`, `M` lives cost `M·cθ/(cθ + κ) = x`. -/
theorem debit_identity (c κ M x : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hx : 0 ≤ x) (hxM : x < M) :
    M * (c * levelBought c κ M x / (c * levelBought c κ M x + κ)) = x := by
  sorry

/-- (helper) The level bought is nonnegative. -/
theorem levelBought_nonneg (c κ M x : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hx : 0 ≤ x) (hxM : x < M) :
    0 ≤ levelBought c κ M x := by
  sorry

/-- (helper) A larger debit buys a higher level. -/
theorem levelBought_mono (c κ M x y : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hx : 0 ≤ x) (hxy : x ≤ y) (hyM : y < M) :
    levelBought c κ M x ≤ levelBought c κ M y := by
  sorry

/-- **Proposition 10.5(3), corrected: the exact condition.** In a round whose allotment without removal is `a ≥ 0`, let
the per-round hazard per unit of the common level be `D0` without removal and `DR` with it, `0 < DR ≤ D0`, and let a
debit `x` of the allowance `L` lower the allotment in proportion, to `(1 − x/L)a`. The ledger-only level is `a/D0`, and
removal's level is `min(θ, (1 − x/L)a/DR)`, with `θ` the level that the debit buys. Removal's level is at least
`1 − x/L` times the ledger-only level exactly when `θ` is. (Version 4 states the conclusion with no condition, and its
cited theorem `Veil.removal_never_worse` bounds the second term of the minimum only.) -/
theorem level_ge_iff (L x a DR D0 θ : ℝ) (hL : 0 < L) (hxL : x ≤ L) (ha : 0 ≤ a) (hDR : 0 < DR) (hD : DR ≤ D0) :
    (1 - x / L) * (a / D0) ≤ min θ ((1 - x / L) * a / DR) ↔ (1 - x / L) * (a / D0) ≤ θ := by
  sorry

/-- **The least debit** at which the level bought is at least `1 − x/L` times a level `ℓ`: the smaller root of
`cℓ(M − x)(L − x) = κLx`. -/
noncomputable def leastDebit (c κ M L ℓ : ℝ) : ℝ :=
  2 * (c * ℓ * M * L) /
    (c * ℓ * (M + L) + κ * L + √((c * ℓ * (M - L) + κ * L) ^ 2 + 4 * (c * ℓ) * κ * L ^ 2))

/-- (helper) The condition on the debit as a quadratic. -/
theorem condition_iff_quadratic (c κ M L ℓ x : ℝ) (hc : 0 < c) (hL : 0 < L) (hxM : x < M) :
    (1 - x / L) * ℓ ≤ levelBought c κ M x ↔ c * ℓ * (M - x) * (L - x) ≤ κ * L * x := by
  sorry

/-- (helper) The quadratic is at most zero, below the midpoint of its roots, exactly from its smaller root on. -/
theorem quadratic_le_iff (A B C s x : ℝ) (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) (hs : 0 ≤ s)
    (hs2 : s ^ 2 = B ^ 2 - 4 * A * C) (hx : 2 * A * x < B) :
    A * x ^ 2 - B * x + C ≤ 0 ↔ 2 * C / (B + s) ≤ x := by
  sorry

/-- **The least debit, and every larger one.** For `c`, `κ`, `ℓ > 0`, `0 < L < M`, and a debit `x ≤ L`, the level that
the debit buys is at least `(1 − x/L)ℓ` exactly when `x` is at least `leastDebit`. So with `ℓ` the ledger-only level
the condition of `level_ge_iff` holds for every debit from the least one up to the whole allowance, and for no smaller
one. -/
theorem debit_ge_iff (c κ M L ℓ x : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hℓ : 0 < ℓ) (hL : 0 < L) (hLM : L < M)
    (hxL : x ≤ L) : (1 - x / L) * ℓ ≤ levelBought c κ M x ↔ leastDebit c κ M L ℓ ≤ x := by
  sorry

/-- **The least debit lies strictly between `0` and the allowance**, and at it the level bought is exactly
`(1 − x/L)ℓ`. -/
theorem leastDebit_spec (c κ M L ℓ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hℓ : 0 < ℓ) (hL : 0 < L) (hLM : L < M) :
    0 < leastDebit c κ M L ℓ ∧ leastDebit c κ M L ℓ < L ∧
      levelBought c κ M (leastDebit c κ M L ℓ) = (1 - leastDebit c κ M L ℓ / L) * ℓ := by
  sorry

/-- **The least debit when only the removals are counted.** Where `M` bounds the removals (Proposition 7.20, part 2), a
debit `x` buys the level `xκ/(cM)`, and it is at least `(1 − x/L)ℓ` exactly when `x ≥ cMLℓ/(κL + cMℓ)`. -/
theorem debit_ge_iff_removals (c κ M L ℓ x : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hℓ : 0 < ℓ) (hL : 0 < L) (hM : 0 < M) :
    (1 - x / L) * ℓ ≤ x * κ / (c * M) ↔ c * M * L * ℓ / (κ * L + c * M * ℓ) ≤ x := by
  sorry

/-- **The debit with the highest level.** Let `ℓR ≥ ℓ0 > 0` be the levels that the undiminished allotment supports with
removal and without it. The level `min(θ(x), (1 − x/L)ℓR)` is highest, among debits `0 ≤ x ≤ L`, at the debit
`leastDebit` for `ℓR`, where its two terms are equal. That debit is at least the least one for `ℓ0`, so the condition of
`level_ge_iff` holds at it: a regime that sets the debit for the highest level never meets the failure of
`worked_small_debit`. -/
theorem best_debit (c κ M L ℓ0 ℓR : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hℓ0 : 0 < ℓ0) (hℓ : ℓ0 ≤ ℓR) (hL : 0 < L)
    (hLM : L < M) :
    (∀ x, 0 ≤ x → x ≤ L → min (levelBought c κ M x) ((1 - x / L) * ℓR) ≤
        min (levelBought c κ M (leastDebit c κ M L ℓR)) ((1 - leastDebit c κ M L ℓR / L) * ℓR)) ∧
      leastDebit c κ M L ℓ0 ≤ leastDebit c κ M L ℓR := by
  sorry

/-- **Version 4's part 3 fails at a small debit, with Section 10's inputs** (`examples/removal.py`, two authorizers, no
room, the unit of unlinked names open): `γ = 1/1000`, `ῑ = 1/100 + (99/100)(77/500)²`, `c = γῑ`, the records' sum `U`,
the trial's power `g` (the best panel, twelve judges, ten to find against), `κ = (1 − ῑ)g`, `M = m_P = 5`, `L =
9/1000`, `T = 100`. The ledger-only level is `L/(100(6c + U))`. At the debit `10⁻⁶` the class is served at most
`0.0042`, though the second term of the minimum is above `0.63`, and part 3 claims at least `0.2904`. At `5 × 10⁻⁵` it
is served `0.2085` at most, and the claim is `0.2888`. The least debit that meets the condition lies between `6.914 ×
10⁻⁵` and `6.915 × 10⁻⁵`, less than `0.8%` of the allowance. -/
theorem worked_small_debit (i c U g κ : ℝ) (hi : i = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hc : c = 1 / 1000 * i) (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))
    (hg : g = (1 - 1 / 10 ^ 4) * (66 * (423 / 500) ^ 10 * (77 / 500) ^ 2 + 12 * (423 / 500) ^ 11 * (77 / 500) +
      (423 / 500) ^ 12)) (hκ : κ = (1 - i) * g) :
    levelBought c κ 5 (1 / 10 ^ 6) < 42 / 10 ^ 4 ∧
      63 / 100 < (9 / 1000 - 1 / 10 ^ 6) / (100 * (c + U)) ∧
      2904 / 10 ^ 4 < (1 - 1 / 10 ^ 6 / (9 / 1000)) * (9 / 1000 / (100 * (6 * c + U))) ∧
      levelBought c κ 5 (5 / 10 ^ 5) < 2085 / 10 ^ 4 ∧
      2888 / 10 ^ 4 < (1 - 5 / 10 ^ 5 / (9 / 1000)) * (9 / 1000 / (100 * (6 * c + U))) ∧
      6914 / 10 ^ 8 < leastDebit c κ 5 (9 / 1000) (9 / 1000 / (100 * (6 * c + U))) ∧
      leastDebit c κ 5 (9 / 1000) (9 / 1000 / (100 * (6 * c + U))) ≤ 6915 / 10 ^ 8 ∧
      (6915 / 10 ^ 8 : ℝ) / (9 / 1000) < 8 / 1000 := by
  sorry

/-- **The best debit with Section 10's inputs** (those of `worked_small_debit`). With removal the undiminished
allotment supports the level `L/(100(c + U))`. The debit with the highest level (`best_debit`) lies between `1.4902 ×
10⁻⁴` and `1.4903 × 10⁻⁴`, above the least debit of `worked_small_debit`, and the level there is the `0.621` of the
worked example of Section 10. -/
theorem worked_best_debit (i c U g κ : ℝ) (hi : i = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hc : c = 1 / 1000 * i) (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))
    (hg : g = (1 - 1 / 10 ^ 4) * (66 * (423 / 500) ^ 10 * (77 / 500) ^ 2 + 12 * (423 / 500) ^ 11 * (77 / 500) +
      (423 / 500) ^ 12)) (hκ : κ = (1 - i) * g) :
    let x := leastDebit c κ 5 (9 / 1000) (9 / 1000 / (100 * (c + U)))
    14902 / 10 ^ 8 < x ∧ x ≤ 14903 / 10 ^ 8 ∧ 6211 / 10 ^ 4 < levelBought c κ 5 x ∧
      levelBought c κ 5 x < 6213 / 10 ^ 4 := by
  sorry

/-! #### Charging some rounds to the lives and others to the round -/

section Mixed

variable {α : Type} [Fintype α] {ι : Type} [Fintype ι]

open GuaranteeStopped (forfeited certHeld)

/-- A harm in the round that extends `h` by `x`: by an identity whose deposit is not yet forfeited, or of the other
kind. -/
def anyHarm (harm caught : ι → List α → α → Bool) (harm₂ : List α → α → Bool) (h : List α) (x : α) : Bool :=
  decide (∃ i, forfeited (caught i) h = false ∧ harm i h x = true) || harm₂ h x

/-- (helper) What a deposit is still charged for: `p` until it is forfeited. -/
noncomputable def lifeLeft (caught : List α → α → Bool) (p : ℝ) (h : List α) : ℝ :=
  if forfeited caught h then 0 else p

/-- (helper) One round of one deposit: the part of its harm that the released charge does not cover. -/
theorem life_step (P : Process α) (harm caught : List α → α → Bool) (p : ℝ) (h : List α) :
    ∑ x, P.law h x * (if forfeited caught h then 0 else if harm h x then 1 else if caught h x then 0 else p) =
      lifeLeft caught p h + (if forfeited caught h then 0 else
        raceHarmNext P.law harm h - p * (raceHarmNext P.law harm h + raceCatchNext P.law harm caught h)) := by
  sorry

/-- **Lives and the round's allotment, mixed.** Index by `ι` the deposits that back the class's identities, each backing
one identity at a time. `harm i h x` and `caught i h x` say that in the round that extends `h` by `x` the identity on
deposit `i` harms, and that it is found against, which forfeits the deposit. Charge each deposit once with `p ≥ 0`,
and let each round's allotment `a h ≥ 0`, fixed by the history, cover the other harms and, for each deposit not yet
forfeited, `H − p(H + C)`: what the chance `H` of its harm exceeds the share `p` of the chance that its race ends, with
`C` the chance of a finding without a harm. Suppose this and the spending rule hold while the certificate has held.
Then the chance of a harm within `n` rounds is at most the chance that the certificate fails, plus the charges of the
deposits not yet forfeited, plus what remains of the allowance. No premise ties the rounds together: which part a
round is charged to may change from round to round and from deposit to deposit, as the history decides. -/
theorem mixed_charge_from (P : Process α) (harm caught : ι → List α → α → Bool) (harm₂ : List α → α → Bool)
    (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (p : ℝ) (hp : 0 ≤ p) (ha : ∀ h, 0 ≤ a h)
    (hcover : ∀ h, Reach P h → certHeld G h →
      ∑ i, (if forfeited (caught i) h then 0 else raceHarmNext P.law (harm i) h -
        p * (raceHarmNext P.law (harm i) h + raceCatchNext P.law (harm i) (caught i) h)) + harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) :
    ∀ n h, Reach P h → certHeld G h → harmWithin P (anyHarm harm caught harm₂) n h ≤
      failWithin P G n h + ∑ i, lifeLeft (caught i) p h + remaining L₀ a h := by
  sorry

/-- **The mixed charge, from the start.** With the certificate holding at the start, the chance of a harm within `T`
rounds is at most the chance that it fails, plus `p` for each deposit, plus the allowance. -/
theorem mixed_charge (P : Process α) (harm caught : ι → List α → α → Bool) (harm₂ : List α → α → Bool)
    (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (p : ℝ) (hp : 0 ≤ p) (ha : ∀ h, 0 ≤ a h)
    (hcover : ∀ h, Reach P h → certHeld G h →
      ∑ i, (if forfeited (caught i) h then 0 else raceHarmNext P.law (harm i) h -
        p * (raceHarmNext P.law (harm i) h + raceCatchNext P.law (harm i) (caught i) h)) + harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (T : ℕ) :
    harmWithin P (anyHarm harm caught harm₂) T [] ≤
      failWithin P G T [] + (Fintype.card ι : ℝ) * p + L₀ := by
  sorry

/-- (helper) A chance is nonnegative. -/
theorem raceHarmNext_nonneg (P : Process α) (harm : List α → α → Bool) (h : List α) :
    0 ≤ raceHarmNext P.law harm h := by
  sorry

/-- (helper) A chance is nonnegative. -/
theorem raceCatchNext_nonneg (P : Process α) (harm caught : List α → α → Bool) (h : List α) :
    0 ≤ raceCatchNext P.law harm caught h := by
  sorry

/-- **Switching between the two charges is sound.** In the round after `h`, `lives i h` says whether the identity on
deposit `i` is charged to its life. If so, the premise of the race holds for it, `κH ≤ ηC`. If not, the round's
allotment covers its whole chance of a harm, together with every other such identity's and the harms of the other kind,
and no premise on findings is asked. The switch is a function of the history, so it is fixed before the round. Then
the chance of a harm within `T` rounds is at most the chance that the certificate fails, plus `η/(η + κ)` for each
deposit, plus the allowance. The case of a class that switches as a whole is `lives i h = s h`. -/
theorem switch_sound (P : Process α) (harm caught : ι → List α → α → Bool) (harm₂ : List α → α → Bool)
    (lives : ι → List α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (η κ : ℝ) (hη : 0 ≤ η) (hκ : 0 < κ)
    (ha : ∀ h, 0 ≤ a h)
    (hrace : ∀ i h, Reach P h → certHeld G h → forfeited (caught i) h = false → lives i h = true →
      κ * raceHarmNext P.law (harm i) h ≤ η * raceCatchNext P.law (harm i) (caught i) h)
    (hround : ∀ h, Reach P h → certHeld G h →
      ∑ i, (if forfeited (caught i) h = false ∧ lives i h = false then raceHarmNext P.law (harm i) h else 0) +
        harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (T : ℕ) :
    harmWithin P (anyHarm harm caught harm₂) T [] ≤
      failWithin P G T [] + (Fintype.card ι : ℝ) * (η / (η + κ)) + L₀ := by
  sorry

/-- **Charging only the excess is sound.** In the round after `h` the identity on deposit `i` is served the exposure `e
i h`. It attempts with chance `q i h ≤ 1`, whatever it knows, harms with chance at most `q·c·e`, and is found against
without a harm with chance at least `q·κ`. The deposits are charged once at the level `θ`, and each round's allotment
covers `c·(e − θ)⁺` for each identity not yet removed, and the other harms. Then the chance of a harm within `T` rounds
is at most the chance that the certificate fails, plus `cθ/(cθ + κ)` for each deposit, plus the allowance. -/
theorem excess_sound (P : Process α) (harm caught : ι → List α → α → Bool) (harm₂ : List α → α → Bool)
    (e q : ι → List α → ℝ) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (c κ θ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hθ : 0 ≤ θ) (ha : ∀ h, 0 ≤ a h) (hq0 : ∀ i h, 0 ≤ q i h) (hq1 : ∀ i h, q i h ≤ 1)
    (hH : ∀ i h, Reach P h → certHeld G h → forfeited (caught i) h = false →
      raceHarmNext P.law (harm i) h ≤ q i h * (c * e i h))
    (hC : ∀ i h, Reach P h → certHeld G h → forfeited (caught i) h = false →
      q i h * κ ≤ raceCatchNext P.law (harm i) (caught i) h)
    (hround : ∀ h, Reach P h → certHeld G h →
      ∑ i, (if forfeited (caught i) h then 0 else c * max (e i h - θ) 0) + harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (T : ℕ) :
    harmWithin P (anyHarm harm caught harm₂) T [] ≤
      failWithin P G T [] + (Fintype.card ι : ℝ) * (c * θ / (c * θ + κ)) + L₀ := by
  sorry

/-- **The rule for a debit that is too small.** Debit `x < M` of the allowance `L` once, for the `M` deposits that back
the class (`M = card ι`), which buys the level `θ = xκ/(c(M − x))`. In each round the identity on deposit `i` is served
`e i h`. If `e i h ≤ θ`, it may be charged to its life; if `e i h > θ`, the round's allotment, out of `L − x`, covers
its whole chance of a harm. An identity attempts with chance `q i h`, and an attempt at an exposure `e` harms with
chance at most `c·e` and is found against without a harm with chance at least `κ`. Then the chance of a harm within `T`
rounds is at most the chance that the certificate fails plus `L`: serving a class at the larger of the two levels keeps
the guarantee, whatever the debit. -/
theorem larger_level_sound (P : Process α) (harm caught : ι → List α → α → Bool) (harm₂ : List α → α → Bool)
    (e q : ι → List α → ℝ) (G : List α → Bool) (L x : ℝ) (a : List α → ℝ) (c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hx : 0 ≤ x) (hxM : x < Fintype.card ι) (ha : ∀ h, 0 ≤ a h) (hq0 : ∀ i h, 0 ≤ q i h)
    (hH : ∀ i h, Reach P h → certHeld G h → forfeited (caught i) h = false →
      raceHarmNext P.law (harm i) h ≤ q i h * (c * e i h))
    (hC : ∀ i h, Reach P h → certHeld G h → forfeited (caught i) h = false →
      q i h * κ ≤ raceCatchNext P.law (harm i) (caught i) h)
    (hround : ∀ h, Reach P h → certHeld G h →
      ∑ i, (if forfeited (caught i) h = false ∧ levelBought c κ (Fintype.card ι) x < e i h
        then raceHarmNext P.law (harm i) h else 0) + harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining (L - x) a h) (hG : G [] = true) (T : ℕ) :
    harmWithin P (anyHarm harm caught harm₂) T [] ≤ failWithin P G T [] + L := by
  sorry

end Mixed

/-- **The level under the rule.** Let the round's allotment after the debit be `a`, and serve every position at `ℓ =
max(min(θ, a/DR), a/D0)`, the larger of removal's level and the ledger-only level at the same allotment. Then either
`ℓ` is within `θ` and the round pays for it with the class charged to its lives, `DR·ℓ ≤ a`, or the round pays for it
with the class charged by the round, `D0·ℓ ≤ a`. And with `a = (1 − x/L)a₀` the level is at least `1 − x/L` times the
ledger-only level `a₀/D0`, for every debit: part 3 without its condition. -/
theorem larger_level (L x a₀ DR D0 θ : ℝ) (hDR : 0 < DR) (hD : DR ≤ D0) :
    let a := (1 - x / L) * a₀
    let ℓ := max (min θ (a / DR)) (a / D0)
    ((ℓ ≤ θ ∧ DR * ℓ ≤ a) ∨ D0 * ℓ ≤ a) ∧ (1 - x / L) * (a₀ / D0) ≤ ℓ := by
  sorry

/-- **The level when only the excess is charged.** Let the class's `mP` priced adversarial units cost `c·mP = K ≥ 0` a
round per unit of level, `D0 = DR + K`, and charge a common level `ℓ` with `DR·ℓ + K·(ℓ − θ)⁺`. The highest level that
the allotment `a ≥ 0` pays for is `min(a/DR, (a + Kθ)/D0)`. It is at least the level of `larger_level`. -/
theorem excess_level (a DR K θ : ℝ) (ha : 0 ≤ a) (hDR : 0 < DR) (hK : 0 ≤ K) (hθ : 0 ≤ θ) :
    (∀ ℓ, DR * ℓ + K * max (ℓ - θ) 0 ≤ a ↔ ℓ ≤ min (a / DR) ((a + K * θ) / (DR + K))) ∧
      max (min θ (a / DR)) (a / (DR + K)) ≤ min (a / DR) ((a + K * θ) / (DR + K)) := by
  sorry

/-- **The two rules with Section 10's inputs, at the debit `10⁻⁶`** (the inputs of `worked_small_debit`; the round's
allotment is `(L − x)/100`). Version 4's level is below `0.0042`. Serving at the larger of the two levels gives more
than `0.2904`, and charging only the excess more than `0.2926`. -/
theorem worked_rules (i c U g κ a : ℝ) (hi : i = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hc : c = 1 / 1000 * i) (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))
    (hg : g = (1 - 1 / 10 ^ 4) * (66 * (423 / 500) ^ 10 * (77 / 500) ^ 2 + 12 * (423 / 500) ^ 11 * (77 / 500) +
      (423 / 500) ^ 12)) (hκ : κ = (1 - i) * g) (ha : a = (9 / 1000 - 1 / 10 ^ 6) / 100) :
    min (levelBought c κ 5 (1 / 10 ^ 6)) (a / (c + U)) < 42 / 10 ^ 4 ∧
      2904 / 10 ^ 4 < max (min (levelBought c κ 5 (1 / 10 ^ 6)) (a / (c + U))) (a / (c + U + 5 * c)) ∧
      2926 / 10 ^ 4 < min (a / (c + U))
        ((a + 5 * c * levelBought c κ 5 (1 / 10 ^ 6)) / (c + U + 5 * c)) := by
  sorry

/-- **A level above the one the debit buys must be charged.** One deposit, `c = 1/2`, `κ = 1/4`, and a debit for the
level `θ = 1/10`, so the charge is `cθ/(cθ + κ) = 1/6`. If the class is served at `e = 1` and the round charges
nothing, one attempt harms with chance `c·e = 1/2` and is found against with chance `κ = 1/4`, and the chance of a harm
in one round is three times the charge. -/
theorem uncharged_excess_unsound :
    ∃ P : Process (Fin 3), raceCatchNext P.law (fun _ x => decide (x = 0)) (fun _ x => decide (x = 1)) [] = 1 / 4 ∧
      harmWithin P (fun _ x => decide (x = 0)) 1 [] = 1 / 2 ∧
      (1 / 2 : ℝ) * (1 / 10) / (1 / 2 * (1 / 10) + 1 / 4) = 1 / 6 ∧ (1 / 6 : ℝ) < 1 / 2 := by
  sorry

end Veil.RemovalDebit
