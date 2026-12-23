/-
veil: release 55, what runs beyond what was admitted, and in place of it (Proposition 12.21). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/Substitution.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.Substitution: what runs beyond what was admitted, and in place of it

Proposition 12.21 of version 5, parts 1 to 3. Version 4 counts the unadmitted work of a round as `X - E`, executed less
admitted. That is right only when all that was admitted ran. Here a round is a finite set of units, each with an
amount, so that the statements say which units ran and not only how much. `A` is the set the kernel admitted, of amount
`E`; `R` is the set that ran, of amount `X`; `S` is the amount of `A` that did not run.

1. `unadmitted_eq`: what ran unadmitted is `X - (E - S)`. `harm_le`: the chance of a harm is at most `γ ι E + γ (X - E)
   + γ S`, also when what runs is chosen after the checks have answered; `harm_le_share`: at most `γ E (ι + μ + σ)`.
   `Round.harm_le_fixed`, `bound_attained`: for a run fixed beforehand it is at most `γ ι (E - S) + γ (X - E) + γ S`,
   and this is attained. `fixed_form_fails_after_checks`: that smaller form is false when the run is chosen after the
   checks.
2. `version4_form_fails`, `meters_blind`, `no_meter_reads_unrun`, `quantity_charge_full`: version 4's form fails; two
   meters of quantities read the same in a round with no substitution and in one where all was substituted; a charge
   computed from quantities alone must be `γ E`, as if there were no checks.
3. `quantity_audit_blind`: an audit that reads quantities and the gateway's own log, and does not accuse the honest
   gateway, finds no substitution of the same size by a gateway that logs the admitted calls. `life_exposure_le`,
   `life_harm_le`: if each executed call is checked against its own votes with chance at least `r` given every past,
   and a finding ends the gateway, the expected unvoted exposure over its life is at most `c / r`, with `c` the largest
   call; `life_exposure_lag` adds what runs between a finding and the end. `life_attained`: attained.
   `Veil.Advise.audit_excess_le` sums a bound on each excess round that the paper derives by hand; here the bound comes
   from the premise on the checks itself, since the findings exclude each other.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Veil.Substitution

/-! ### 1. A round as a finite set of units -/

section Amounts

variable {U : Type*} [DecidableEq U]

/-- (definition) The amount of exposure in a set of units, `w u` the amount of unit `u`. A unit is one execution, so a
second execution of a call that was admitted once is another unit. -/
def amount (w : U → ℝ) (T : Finset U) : ℝ := ∑ u ∈ T, w u

omit [DecidableEq U] in
/-- (helper) An amount is not negative. -/
theorem amount_nonneg {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (T : Finset U) : 0 ≤ amount w T := by
  sorry

/-- **What ran unadmitted.** With `E` admitted, `X` run, and `S` of the admitted not run, the amount that ran without
being admitted is `X - (E - S)`, and not `X - E`. -/
theorem unadmitted_eq (w : U → ℝ) (A R : Finset U) :
    amount w (R \ A) = amount w R - (amount w A - amount w (A \ R)) := by
  sorry

/-- **An excess and a substitution.** What ran unadmitted is the excess of the run over the admitted, if any, and the
part put in the place of admitted work that did not run: the smaller of what did not run and what ran unadmitted.
Admitted work that did not run and that nothing replaced adds nothing. -/
theorem unadmitted_split (w : U → ℝ) (A R : Finset U) :
    amount w (R \ A) = max (amount w R - amount w A) 0 + min (amount w (A \ R)) (amount w (R \ A)) := by
  sorry

end Amounts

section Round

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- (helper) The amount of a random set of units is integrable, and its mean is the sum of the units' amounts times
their chances of being in the set. -/
theorem integral_amount (w : U → ℝ) (Q : Ω → Finset U) (hQ : ∀ u, MeasurableSet {ω | u ∈ Q ω}) :
    Integrable (fun ω => amount w (Q ω)) μ ∧
      ∫ ω, amount w (Q ω) ∂μ = ∑ u, w u * μ.real {ω | u ∈ Q ω} := by
  sorry

omit [Fintype U] in
/-- (helper) The part of the admitted set that does not run is a random set of units. -/
theorem measurable_unrun (A : Finset U) (R : Ω → Finset U) (hR : ∀ u, MeasurableSet {ω | u ∈ R ω}) (u : U) :
    MeasurableSet {ω | u ∈ A \ R ω} := by
  sorry

/-- **The round's charge, in the mean.** The kernel admits the units of `A`. The set `R ω` that runs is random and may
be chosen after the checks have answered. Each admitted unit escapes every check with chance at most `ι`; an unadmitted
unit passes no check, so nothing is asked of its escape; and a unit that ran and escaped harms with chance at most `γ`
times its amount. Then the chance that some unit that ran escaped and harmed is at most `γ ι E + γ (𝔼X - E) + γ 𝔼S`.
The proof is a union bound over the units, so the units may depend on each other in any way. -/
theorem harm_le_mean (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (A : Finset U) (R : Ω → Finset U)
    (hR : ∀ u, MeasurableSet {ω | u ∈ R ω}) (esc harm : U → Set Ω) {γ ι : ℝ} (hγ : 0 ≤ γ)
    (hesc : ∀ u ∈ A, μ.real (esc u) ≤ ι)
    (hharm : ∀ u, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * w u * μ.real ({ω | u ∈ R ω} ∩ esc u)) :
    μ.real (⋃ u, {ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤
      γ * ι * amount w A + γ * (∫ ω, amount w (R ω) ∂μ - amount w A) + γ * ∫ ω, amount w (A \ R ω) ∂μ := by
  sorry

/-- **Corrected Proposition 12.21(1).** If in every case at most `x` runs in all, and at most `s` of what was admitted
does not run, the chance of a harm in the round is at most `γ ι E + γ (x - E) + γ s`. What runs may be chosen after the
checks have answered. -/
theorem harm_le (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (A : Finset U) (R : Ω → Finset U)
    (hR : ∀ u, MeasurableSet {ω | u ∈ R ω}) (esc harm : U → Set Ω) {γ ι x s : ℝ} (hγ : 0 ≤ γ)
    (hesc : ∀ u ∈ A, μ.real (esc u) ≤ ι)
    (hharm : ∀ u, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * w u * μ.real ({ω | u ∈ R ω} ∩ esc u))
    (hX : ∀ᵐ ω ∂μ, amount w (R ω) ≤ x) (hS : ∀ᵐ ω ∂μ, amount w (A \ R ω) ≤ s) :
    μ.real (⋃ u, {ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * ι * amount w A + γ * (x - amount w A) + γ * s := by
  sorry

/-- **The charge as shares.** If the run is at most `E (1 + m)` and at most `σ E` of the admitted does not run, the
chance of a harm is at most `γ E (ι + m + σ)`: the substituted share `σ` (the catalog's `mu_sub`) is added to the
escape chance, as the excess share is. -/
theorem harm_le_share (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (A : Finset U) (R : Ω → Finset U)
    (hR : ∀ u, MeasurableSet {ω | u ∈ R ω}) (esc harm : U → Set Ω) {γ ι m σ : ℝ} (hγ : 0 ≤ γ)
    (hesc : ∀ u ∈ A, μ.real (esc u) ≤ ι)
    (hharm : ∀ u, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * w u * μ.real ({ω | u ∈ R ω} ∩ esc u))
    (hX : ∀ᵐ ω ∂μ, amount w (R ω) ≤ amount w A * (1 + m))
    (hS : ∀ᵐ ω ∂μ, amount w (A \ R ω) ≤ σ * amount w A) :
    μ.real (⋃ u, {ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * amount w A * (ι + m + σ) := by
  sorry

/-- **Only what replaced admitted work is charged.** The same bound when `σ E` bounds the substituted amount alone, the
smaller of what did not run and what ran unadmitted, and `m E` the excess: a lease left unused, with nothing run in its
place, costs nothing. -/
theorem harm_le_substituted (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (A : Finset U) (R : Ω → Finset U)
    (hR : ∀ u, MeasurableSet {ω | u ∈ R ω}) (esc harm : U → Set Ω) {γ ι m σ : ℝ} (hγ : 0 ≤ γ)
    (hesc : ∀ u ∈ A, μ.real (esc u) ≤ ι)
    (hharm : ∀ u, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * w u * μ.real ({ω | u ∈ R ω} ∩ esc u))
    (hX : ∀ᵐ ω ∂μ, max (amount w (R ω) - amount w A) 0 ≤ m * amount w A)
    (hS : ∀ᵐ ω ∂μ, min (amount w (A \ R ω)) (amount w (R ω \ A)) ≤ σ * amount w A) :
    μ.real (⋃ u, {ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * amount w A * (ι + m + σ) := by
  sorry

/-- **Every executed call checked before it runs.** If only admitted units run, the charge is `γ ι E` whatever was left
unused: a check of each call against its own votes, before it runs (the catalog's O97), leaves no substitution and no
excess. -/
theorem harm_le_all_checked (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (A : Finset U) (R : Ω → Finset U)
    (hR : ∀ u, MeasurableSet {ω | u ∈ R ω}) (esc harm : U → Set Ω) {γ ι : ℝ} (hγ : 0 ≤ γ)
    (hesc : ∀ u ∈ A, μ.real (esc u) ≤ ι)
    (hharm : ∀ u, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * w u * μ.real ({ω | u ∈ R ω} ∩ esc u))
    (hRA : ∀ ω, R ω ⊆ A) :
    μ.real (⋃ u, {ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * ι * amount w A := by
  sorry

end Round

/-! ### 2. Which units ran, and what quantities show -/

/-- (definition) A round whose run is fixed beforehand, with every premise of Proposition 12.21(1): units with amounts,
the set admitted, the set run, and for each unit the event that it escapes every check and the event that it harms. An
admitted unit escapes with chance at most `ι`; an unadmitted one may escape for certain; an escaped unit harms with
chance at most `γ` times its amount. -/
structure Round (γ ι : ℝ) where
  /-- the world's outcomes -/
  Ω : Type
  /-- their events -/
  mΩ : MeasurableSpace Ω
  /-- their law -/
  μ : Measure Ω
  /-- it is a probability -/
  prob : IsProbabilityMeasure μ
  /-- the units, admitted or run -/
  U : Type
  /-- finitely many -/
  fin : Fintype U
  /-- told apart -/
  dec : DecidableEq U
  /-- the amount of each -/
  w : U → ℝ
  /-- never negative -/
  w_nonneg : ∀ u, 0 ≤ w u
  /-- the units the kernel admitted -/
  A : Finset U
  /-- the units that ran -/
  R : Finset U
  /-- the event that a unit escapes every check -/
  esc : U → Set Ω
  /-- the event that a unit harms -/
  harm : U → Set Ω
  /-- an admitted unit escapes with chance at most `ι` -/
  esc_le : ∀ u ∈ A, μ.real (esc u) ≤ ι
  /-- an escaped unit harms with chance at most `γ` times its amount -/
  harm_le : ∀ u, μ.real (esc u ∩ harm u) ≤ γ * w u * μ.real (esc u)

namespace Round

variable {γ ι : ℝ} (r : Round γ ι)

/-- (definition) The exposure admitted. -/
def E : ℝ := amount r.w r.A

/-- (definition) The exposure run, which a complete meter of quantities reads. -/
def X : ℝ := amount r.w r.R

/-- (definition) The admitted exposure that did not run. -/
def S : ℝ := letI := r.dec; amount r.w (r.A \ r.R)

/-- (definition) The chance that some unit that ran escaped every check and harmed. -/
def chance : ℝ := letI := r.mΩ; r.μ.real (⋃ u ∈ r.R, r.esc u ∩ r.harm u)

end Round

/-- **The bound for a run fixed beforehand**: `γ ι (E - S) + γ (X - E) + γ S`, a little less than Proposition
12.21(1)'s, since only the `E - S` of admitted work that ran can escape. -/
theorem Round.harm_le_fixed {γ ι : ℝ} (r : Round γ ι) (hγ : 0 ≤ γ) :
    r.chance ≤ γ * ι * (r.E - r.S) + γ * (r.X - r.E) + γ * r.S := by
  sorry

/-- **Corrected Proposition 12.21(1), for a run fixed beforehand.** -/
theorem Round.chance_le {γ ι : ℝ} (r : Round γ ι) (hγ : 0 ≤ γ) (hι : 0 ≤ ι) :
    r.chance ≤ γ * ι * r.E + γ * (r.X - r.E) + γ * r.S := by
  sorry

/-- **The bound is attained.** For every admitted `E`, run `X`, and unrun `S ≤ E` that some round can have, and a bound
that is a chance, some round meets every premise and harms with exactly the chance
`γ ι (E - S) + γ (X - E) + γ S`. -/
theorem bound_attained {γ ι E X S : ℝ} (hγ : 0 ≤ γ) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) (hS0 : 0 ≤ S) (hSE : S ≤ E)
    (hXE : E - S ≤ X) (h1 : γ * (E - S) ≤ 1) (h2 : γ * ι * (E - S) + γ * (X - E) + γ * S ≤ 1) :
    ∃ r : Round γ ι, r.E = E ∧ r.X = X ∧ r.S = S ∧
      r.chance = γ * ι * (E - S) + γ * (X - E) + γ * S := by
  sorry

/-- **Version 4's form of Proposition 12.21(1) is false.** One unit is admitted and does not run; one unit without votes
runs in its place: `E = X = S = 1`, `γ = 1/100`, `ι = 1/30`. Every premise printed in version 4 holds, `X ≥ E` among
them, and the chance of a harm is `1/100`, against the printed `γ ι E + γ (X - E) = 1/3000`. -/
theorem version4_form_fails :
    ∃ r : Round (1 / 100) (1 / 30), r.E = 1 ∧ r.X = 1 ∧ r.S = 1 ∧ r.chance = 1 / 100 ∧
      (1 / 100 : ℝ) * (1 / 30) * r.E + 1 / 100 * (r.X - r.E) = 1 / 3000 ∧ (1 / 3000 : ℝ) < 1 / 100 := by
  sorry

/-- **Quantities do not show a substitution.** For every `E > 0` with `γ E ≤ 1` there are two rounds with the same
admitted exposure and the same executed exposure, so that two complete meters read the same in both. In one all that was
admitted ran, and the chance of a harm is `γ ι E`; in the other none of it did, and the chance is `γ E`. -/
theorem meters_blind {γ ι E : ℝ} (hγ : 0 ≤ γ) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) (hE : 0 < E) (h1 : γ * E ≤ 1) :
    ∃ r r' : Round γ ι, r.E = E ∧ r'.E = E ∧ r.X = E ∧ r'.X = E ∧ r.S = 0 ∧ r'.S = E ∧
      r.chance = γ * ι * E ∧ r'.chance = γ * E := by
  sorry

/-- **No function of the admitted exposure and two complete counts gives what did not run.** -/
theorem no_meter_reads_unrun {γ ι : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) :
    ¬ ∃ f : ℝ → ℝ → ℝ → ℝ, ∀ r : Round γ ι, ∀ G B : ℝ, G = r.X → B = r.X → r.S = f r.E G B := by
  sorry

/-- **A charge computed from quantities alone gives the checks no credit.** If `f E G B` is at least the chance of a
harm in every round with admitted exposure `E` and complete counts `G` and `B`, then `f E E E ≥ γ E`, the charge at an
escape chance of `1`. So `γ ι E + γ (max G B - E)` is not such a charge, and the substituted share needs a term of its
own. -/
theorem quantity_charge_full {γ ι E : ℝ} (hγ : 0 ≤ γ) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) (hE : 0 < E) (h1 : γ * E ≤ 1)
    (f : ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ r : Round γ ι, ∀ G B : ℝ, G = r.X → B = r.X → r.chance ≤ f r.E G B) : γ * E ≤ f E E E := by
  sorry

/-- **An audit of quantities finds no substitution of the same size by a gateway that logs the admitted calls.** Let an
audit accuse by any rule `φ` on the admitted exposure, two complete counts, and a log that the gateway writes, and let
it not accuse a gateway that ran exactly what was admitted and wrote the log `l`. Then there is a round in which none
of the admitted work ran and all of the executed work was unvoted, and the gateway that writes the same `l` is not
accused; repeated, the unvoted exposure passes every bound. So the audits of Proposition 12.21(3), read as audits for
an excess, do not reach a substitution, and an audit that does must read what ran from a record the gateway does not
write. -/
theorem quantity_audit_blind {γ ι E : ℝ} (hγ : 0 ≤ γ) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) (hE : 0 < E) (h1 : γ * E ≤ 1)
    {Log : Type*} (φ : ℝ → ℝ → ℝ → Log → Prop) (l : Log) (hφ : ¬ φ E E E l) :
    ∃ r : Round γ ι, r.E = E ∧ r.X = E ∧ r.S = E ∧ r.chance = γ * E ∧ ¬ φ r.E r.X r.X l ∧
      ∀ b : ℝ, ∃ n : ℕ, b < ∑ _t ∈ range n, r.S := by
  sorry

/-- **The smaller form is false when the run is chosen after the checks.** Two units are admitted, each escaping with
chance `1/2`, independently; the gateway sees the answers, runs the one that escaped if there is one, and drops the
other. Always `E = 2`, `X = 1`, `S = 1`, nothing unadmitted runs, and with `γ = 1` the chance of a harm is `3/4`. The
form `γ ι (E - S) + γ (X - E) + γ S` would give `1/2`; `harm_le` gives `γ ι E = 1`. So Proposition 12.21(1) keeps `E`.
-/
theorem fixed_form_fails_after_checks :
    ∃ (ν : Measure (Bool × Bool)) (_ : IsProbabilityMeasure ν) (R : Bool × Bool → Finset Bool)
      (esc : Bool → Set (Bool × Bool)),
      (∀ u, ν.real (esc u) = 1 / 2) ∧ (∀ ω, amount (fun _ => 1) (R ω) = 1) ∧
      (∀ ω, amount (fun _ => 1) (univ \ R ω) = 1) ∧ amount (fun _ : Bool => 1) univ = 2 ∧
      ν.real (⋃ u, {ω | u ∈ R ω} ∩ esc u ∩ Set.univ) = 3 / 4 ∧
      (1 : ℝ) * (1 / 2) * (2 - 1) + 1 * (1 - 2) + 1 * 1 < 3 / 4 := by
  sorry

/-! ### 3. Checking executed calls against their own votes, over the gateway's life -/

section Life

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- (helper) **Chances of findings add to at most one.** If each of the events `B n` is followed by a finding with
chance at least `r`, and the findings exclude each other, the chances of the events `B n` add to at most `1 / r`. -/
theorem sum_chance_le (B F : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n)) (hF : ∀ n, MeasurableSet (F n))
    (hd : Pairwise (Function.onFun Disjoint fun n => B n ∩ F n)) {r : ℝ} (hr : 0 < r)
    (hrate : ∀ n, ENNReal.ofReal r * μ (B n) ≤ μ (B n ∩ F n)) :
    ∑' n, μ (B n) ≤ 1 / ENNReal.ofReal r := by
  sorry

/-- (helper) A chance given the past, bounded below on an event of the past, bounds the joint chance. -/
theorem rate_of_condExp (𝒢 : MeasurableSpace Ω) (h𝒢 : 𝒢 ≤ m) (B F : Set Ω) (hB : MeasurableSet[𝒢] B)
    (hF : MeasurableSet[m] F) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ᵐ ω ∂μ, ω ∈ B → r ≤ (μ[F.indicator (fun _ => (1 : ℝ)) | 𝒢]) ω) :
    ENNReal.ofReal r * μ B ≤ μ (B ∩ F) := by
  sorry

/-- (definition) No unvoted call has been found before call `n`. -/
def clear (up unvoted found : ℕ → Set Ω) (n : ℕ) : Set Ω := ⋂ k < n, (up k ∩ unvoted k ∩ found k)ᶜ

/-- **Calls checked against their own votes, over the gateway's life.** Number the calls the gateway executes. Before
call `n` its operator knows the past `ℱ n`, chooses whether the call carries valid votes of its own (`unvoted n` if
not), and knows whether the gateway still runs (`up n`). Given every past in which an unvoted call runs and nothing was
found before, the call is checked against its own votes, and found, with chance at least `r`. No call is larger than
`c`, and at most `ℓ` of unvoted exposure runs between the first finding and the end of the gateway. Then the expected
unvoted exposure over the gateway's life, however long, is at most `c / r + ℓ`. -/
theorem life_exposure_lag (ℱ : Filtration ℕ m) (up unvoted found : ℕ → Set Ω) (size : ℕ → Ω → ℝ≥0∞)
    (hup : ∀ n, MeasurableSet[ℱ n] (up n)) (hun : ∀ n, MeasurableSet[ℱ n] (unvoted n))
    (hfo : ∀ n, MeasurableSet[ℱ (n + 1)] (found n)) {r : ℝ} (hr : 0 < r) {c ℓ : ℝ≥0∞} (hsize : ∀ n ω, size n ω ≤ c)
    (hcheck : ∀ n, ∀ᵐ ω ∂μ, ω ∈ up n ∩ unvoted n ∩ clear up unvoted found n →
      r ≤ (μ[(found n).indicator (fun _ => (1 : ℝ)) | ℱ n]) ω)
    (hlag : ∀ ω, ∑' n, (up n ∩ unvoted n ∩ (clear up unvoted found n)ᶜ).indicator (size n) ω ≤ ℓ) :
    ∫⁻ ω, ∑' n, (up n ∩ unvoted n).indicator (size n) ω ∂μ ≤ c / ENNReal.ofReal r + ℓ := by
  sorry

/-- (helper) If a finding ends the gateway at once, no unvoted call runs after one. -/
theorem lag_zero (up unvoted found : ℕ → Set Ω) (size : ℕ → Ω → ℝ≥0∞)
    (hend : ∀ n k, n < k → ∀ ω, ω ∈ up n → ω ∈ unvoted n → ω ∈ found n → ω ∉ up k) (ω : Ω) :
    ∑' n, (up n ∩ unvoted n ∩ (clear up unvoted found n)ᶜ).indicator (size n) ω ≤ 0 := by
  sorry

/-- **Corrected Proposition 12.21(3), call by call.** If each executed call is checked against its own votes, and an
unvoted one found, with chance at least `r` given every past, and a finding ends the gateway, then the expected unvoted
exposure over the gateway's life is at most `c / r`, with `c` the largest call. Read with rounds for calls and `c` the
most a round can run unvoted, it is the bound for audits of whole rounds. -/
theorem life_exposure_le (ℱ : Filtration ℕ m) (up unvoted found : ℕ → Set Ω) (size : ℕ → Ω → ℝ≥0∞)
    (hup : ∀ n, MeasurableSet[ℱ n] (up n)) (hun : ∀ n, MeasurableSet[ℱ n] (unvoted n))
    (hfo : ∀ n, MeasurableSet[ℱ (n + 1)] (found n)) {r : ℝ} (hr : 0 < r) {c : ℝ≥0∞} (hsize : ∀ n ω, size n ω ≤ c)
    (hcheck : ∀ n, ∀ᵐ ω ∂μ, ω ∈ up n ∩ unvoted n → r ≤ (μ[(found n).indicator (fun _ => (1 : ℝ)) | ℱ n]) ω)
    (hend : ∀ n k, n < k → ∀ ω, ω ∈ up n → ω ∈ unvoted n → ω ∈ found n → ω ∉ up k) :
    ∫⁻ ω, ∑' n, (up n ∩ unvoted n).indicator (size n) ω ∂μ ≤ c / ENNReal.ofReal r := by
  sorry

/-- **The harm through it, ever.** Under the premises of `life_exposure_le`, if each unvoted call that runs harms with
chance at most `γ` times the largest call, the chance of a severe harm through one of them, ever, is at most
`γ c / r`. -/
theorem life_harm_le (ℱ : Filtration ℕ m) (up unvoted found harm : ℕ → Set Ω)
    (hup : ∀ n, MeasurableSet[ℱ n] (up n)) (hun : ∀ n, MeasurableSet[ℱ n] (unvoted n))
    (hfo : ∀ n, MeasurableSet[ℱ (n + 1)] (found n)) {r : ℝ} (hr : 0 < r) {c γ : ℝ≥0∞}
    (hcheck : ∀ n, ∀ᵐ ω ∂μ, ω ∈ up n ∩ unvoted n → r ≤ (μ[(found n).indicator (fun _ => (1 : ℝ)) | ℱ n]) ω)
    (hend : ∀ n k, n < k → ∀ ω, ω ∈ up n → ω ∈ unvoted n → ω ∈ found n → ω ∉ up k)
    (hharm : ∀ n, μ (up n ∩ unvoted n ∩ harm n) ≤ γ * c * μ (up n ∩ unvoted n)) :
    μ (⋃ n, up n ∩ unvoted n ∩ harm n) ≤ γ * (c / ENNReal.ofReal r) := by
  sorry

end Life

/-- **Attained.** For every rate `0 < r ≤ 1` and size `c`, a gateway whose every call is an unvoted call of size `c`,
each found with chance exactly `r` given that it runs, runs an expected unvoted exposure of exactly `c / r`. The
outcomes are the number of calls before the one that is found. -/
theorem life_attained {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (c : ℝ≥0∞) :
    ∃ (ν : Measure ℕ) (_ : IsProbabilityMeasure ν) (up found : ℕ → Set ℕ),
      (∀ n, ν (up n ∩ found n) = ENNReal.ofReal r * ν (up n)) ∧
      (∀ n k, n < k → ∀ ω, ω ∈ up n → ω ∈ found n → ω ∉ up k) ∧
      ∫⁻ ω, ∑' n, (up n).indicator (fun _ => c) ω ∂ν = c / ENNReal.ofReal r := by
  sorry

end Veil.Substitution
