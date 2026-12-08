/-
veil: the guarantee with removal, stopped at the certificate's failure, and the form η/(η + κ) (Section 10; Proposition 7.20). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/GuaranteeStopped.lean` repeats every definition and statement word for
word.
The process, histories (newest first), `Reach`, `harmWithin`, `failWithin`, `harmNext` and `remaining` are those of
`Veil.Ledger`; `raceHarmNext`, `raceCatchNext` and `catchesAlong` are those of `Veil.Removal`.
`Veil.Guarantee.guarantee_with_removal` asks its ratio `κ t · E[harms] ≤ η t · E[catches]` and its bound on lives at
EVERY reachable history, and it is the form `η/κ` (Proposition 7.20, part 2). The paper's rates are certified bounds,
which hold only on the certificate event, and the paper also quotes the form `η/(η + κ)` (Proposition 7.20, part 3).
This module states: A. the guarantee with every premise asked only while the certificate has held (the process stopped
at the certificate's first failure, which is charged once), the lives bound holding through the round in which it fails;
and that the lives bound is needed there; B. the form `η/(η + κ)`: one race for each deposit, a union over the deposits,
the ledger for the other harms, the certificate's failure charged once; C. that both forms count a life as a deposit
that backs one identity at a time: two identities on one deposit, each meeting the premise of the race, harm with chance
above `η/κ`.
-/
import Veil.Ledger
import Veil.Removal

open scoped BigOperators

namespace Veil.GuaranteeStopped

open Classical

variable {α : Type} [Fintype α]

/-- The certificate has held so far: `G` holds at the history `h` and at every earlier history (the start
included). -/
def certHeld (G : List α → Bool) : List α → Prop
  | [] => G [] = true
  | x :: h => certHeld G h ∧ G (x :: h) = true

/-- Whether a catch has been recorded along the history `h`: `caught h x` says that the round which extends `h` by the
outcome `x` ends in a finding that forfeits the deposit. -/
def forfeited (caught : List α → α → Bool) : List α → Bool
  | [] => false
  | x :: h => forfeited caught h || caught h x

/-! ## A. Premises only while the certificate holds -/

/-- **The guarantee with removal, on the certificate event (Section 10, the guarantee with removal; Proposition 7.20,
part 2).** As `Veil.Guarantee.guarantee_with_removal`, with every premise asked only at reachable histories at which
the certificate has held throughout (`certHeld`): the cover and the spend of the ledger for the harms `harm₂`; the
ratio `κ t · E[harms] ≤ η t · E[catches]` for the removal-backed class `harm₁`. The bound on lives is asked through the
round that follows such a history, whether or not the certificate holds after it: along `x :: h`, with `certHeld G h`
and `h` of fewer than `T` rounds, the catches are at most `M₀ + λ 0 + … + λ |h|`. Then, with the certificate holding
at the start, the chance of a harm within `T` rounds is at most the chance that the certificate fails within `T`
rounds, plus `(M₀ + Σ_{t<T} λ t) · ρ`, plus `L₀`. The certificate's failure is charged once. -/
theorem guarantee_with_removal_stopped (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool)
    (L₀ : ℝ) (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
    (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h)
    (hG : G [] = true)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x)
    (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ) (hρ : ∀ t, η t / κ t ≤ ρ)
    (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
    (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀)
    (hlives : ∀ h x, Reach P (x :: h) → certHeld G h → h.length < T →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range (h.length + 1), lam t) :
    harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
      failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  sorry

/-- **The lives bound is needed through the round in which the certificate fails (control).** There is a process of
one round in which the ratio holds with `η/κ = 1/2` at every history where the certificate has held, no catch is
counted along any such history (so the lives bound holds there with `M₀ = 0`), and the chance of a harm within one
round, `1/2`, exceeds the chance `1/1000` that the certificate fails: the catches that pay for the ratio are counted
in the round in which the certificate fails. -/
theorem stopped_needs_lives_through_failure :
    ∃ (P : Process (Fin 3)) (harm₁ : List (Fin 3) → Fin 3 → Bool) (G : List (Fin 3) → Bool)
      (nh nc : List (Fin 3) → Fin 3 → ℝ),
      G [] = true ∧ (∀ h x, 0 ≤ nh h x) ∧ (∀ h x, harm₁ h x = true → 1 ≤ nh h x) ∧ (∀ h x, 0 ≤ nc h x) ∧
      (∀ h, Reach P h → certHeld G h → 2 * ∑ x, P.law h x * nh h x ≤ 1 * ∑ x, P.law h x * nc h x) ∧
      (∀ h, Reach P h → certHeld G h → catchesAlong nc h ≤ 0) ∧
      failWithin P G 1 [] + (0 : ℝ) * (1 / 2) + 0 < harmWithin P (fun h x => harm₁ h x || false) 1 [] := by
  sorry

/-! ## B. The form `η/(η + κ)` -/

/-- **The guarantee with removal when each deposit backs one identity at a time (Section 10, the guarantee with
removal; Proposition 7.20, part 3).** Index the deposits the adversary can lose within the horizon by a finite type
`ι` (`M₀` at the start and those added later; a deposit not yet added, or between two identities, waits). For the
deposit `c`, `harm c h x` says that the identity it backs causes a harm in the round that extends `h` by `x`, and
`caught c h x` that the round ends in a finding against that identity, which forfeits the deposit and ends its chain.
Suppose that at every reachable history at which the certificate has held and the deposit `c` is not yet forfeited,
the next round's chances `H` of a harm by its identity and `C` of a finding without a harm satisfy
`κ t · H ≤ η t · C`, with `η t ≥ 0`, `κ t > 0` and `η t / (η t + κ t) ≤ ρ` (the premise of Proposition 7.19, given
the whole past, the other deposits' outcomes included; any number of identities may act in one round). Let the other
harms `harm₂` meet the ledger's cover and spend while the certificate has held. Then, with the certificate holding at
the start, the chance within `T` rounds of a harm by an identity whose deposit is not yet forfeited, or of a harm of
the other kind, is at most the chance that the certificate fails within `T` rounds, plus `ρ` for each deposit, plus
`L₀`. -/
theorem guarantee_one_identity_per_deposit {ι : Type} [Fintype ι] (P : Process α)
    (harm caught : ι → List α → α → Bool) (harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
    (a : List α → ℝ) (η κ : ℕ → ℝ) (ρ : ℝ) (T : ℕ)
    (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h)
    (hG : G [] = true)
    (hη : ∀ t, 0 ≤ η t) (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ)
    (hratio : ∀ c h, Reach P h → certHeld G h → forfeited (caught c) h = false →
      κ h.length * raceHarmNext P.law (harm c) h ≤ η h.length * raceCatchNext P.law (harm c) (caught c) h) :
    harmWithin P
        (fun h x => decide (∃ c, forfeited (caught c) h = false ∧ harm c h x = true) || harm₂ h x) T [] ≤
      failWithin P G T [] + (Fintype.card ι : ℝ) * ρ + L₀ := by
  sorry

/-! ## C. A life is a deposit that backs one identity at a time -/

/-- **One deposit that backs two identities at once (control).** There is a process of one round with two identities
whose attempts each meet the premise of Proposition 7.19 with `η = 3/10` and `κ = 7/10` at every history, and in which
the chance of a harm within one round exceeds `η/κ = 3/7` (it is `51/100`). So if one deposit backed both, an
adversary able to forfeit one deposit would exceed both `M η/κ` and `M η/(η + κ)` with `M = 1`: the lives of
Proposition 7.20 count removals, and a removal costs a deposit only when each deposit backs one identity at a time. -/
theorem shared_deposit_exceeds :
    ∃ (P : Process (Bool × Bool)) (harm caught : Bool → List (Bool × Bool) → Bool × Bool → Bool),
      (∀ c h, (7 / 10 : ℝ) * raceHarmNext P.law (harm c) h ≤
        3 / 10 * raceCatchNext P.law (harm c) (caught c) h) ∧
      harmWithin P (fun h x => harm true h x || harm false h x) 1 [] = 51 / 100 ∧
      (1 : ℝ) * ((3 / 10) / (7 / 10)) < harmWithin P (fun h x => harm true h x || harm false h x) 1 [] := by
  sorry

end Veil.GuaranteeStopped
