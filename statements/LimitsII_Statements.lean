/-
veil: release 47, Section 11 ("Limits") in Lean. STATEMENTS, 9 December 2026.
Helper lemmas carry docstrings beginning `(helper)`.
Claims of Section 11 that no earlier release states. The blind-round floor: plants that can be told apart from use,
or chosen to spare a class, turn a valid plant-based bound into a confident error (`recognized_plants_confident_error`),
and the realized floor under a hold is `s(1 − ψ)` (`realized_floor`). What the bounds estimate: mimicry in time
(`mimicry_in_time`, `mimicry_clean_then_change`) and hazard beyond the exposures granted (`hazard_beyond_granted`).
The size of the adversary: a forfeit that returns a share `s` multiplies the fronts by `1/(1 − s)`
(`forfeit_share_fronts`). Channels: noninterference is not a property of single runs
(`noninterference_not_single_run`). Harm that builds slowly: the upper stock unrolled, a kernel of mass `1/ρ`
(`upper_unrolled`), the gate as a discrete-time barrier with `γ = 1` (`barrier_discrete`), the detector's guarantee
with a certified rise bound (`alarm_chance_certified_rise`), dose shares (`dose_split`, `worked_dose_start`).
Proposition 11.8's and 11.9's worked numbers (`worked_hoarding`, `worked_pooled_share`), the expected number of
failed share bounds (`expected_failures_le`, `expected_failures_step1`), the one-slot example
(`worked_one_slot`), participation with a cost (`participation_cost`), repeat burden (`worked_repeat_burden_more`),
running totals (`running_totals`), the years a cut buys (`worked_years`), capability shares (`homogeneous_share`,
`worked_capability_shares`), the chance of no harm (`no_harm_numbers`), and the worked stock with an inflow
(`worked_inflow_rooms`, `worked_inflow_crossings`, `worked_inflow_paths`). The leaky bucket passes exactly the
flows below its arrival curve (`bucket_passes_iff`), and the weighted stock of Proposition 11.5 is shared by its room
(`weighted_room_keeps_below`). Harm that happens once: a procedure that sees only whether the harm has
come certifies at a time whose law does not depend on what it sees (`once_from_procedure`).
-/
import Veil.Final
import Veil.Rest
import Veil.Limits
import Veil.EntryII

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

namespace Veil.LimitsII

open Veil.Final (plantLaw)
open Veil.Rest (massOf)

noncomputable section

/-! ## The blind-round floor (Section 11, "The blind-round floor" and "What the certificates rest on") -/

/-- The clean-record certificate from `n` graded plants at level `δ` (`h i = true`: plant `i` escaped): the bound
`1 − δ^(1/n)` on the chance that an attempt escapes when no plant escaped, and the trivial bound `1` otherwise. -/
def cleanCert (n : ℕ) (δ : ℝ) (h : Fin n → Bool) : ℝ :=
  if ∀ i, h i = false then 1 - δ ^ ((1 : ℝ) / n) else 1

/-- (helper) Only the clean record has a certificate below `1`. -/
theorem cleanCert_of_ne {n : ℕ} (δ : ℝ) (h : Fin n → Bool) (hh : h ≠ fun _ => false) : cleanCert n δ h = 1 := by
  sorry

/-- (helper) The certificate on the clean record. -/
theorem cleanCert_clean (n : ℕ) (δ : ℝ) : cleanCert n δ (fun _ : Fin n => false) = 1 - δ ^ ((1 : ℝ) / n) := by
  sorry

/-- (helper) The chance of the clean record. -/
theorem plantLaw_clean (n : ℕ) (v : ℝ) : plantLaw n v (fun _ => false) = (1 - v) ^ n := by
  sorry

/-- (helper) The plant law is nonnegative for `0 ≤ v ≤ 1`. -/
theorem plantLaw_nonneg (n : ℕ) (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) (h : Fin n → Bool) : 0 ≤ plantLaw n v h := by
  sorry

/-- (helper) The clean-record certificate is valid at level `δ`: whatever the chance `v` that a plant escapes, the
certified bound is below `v` with chance at most `δ`. -/
theorem cleanCert_valid (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 ≤ δ) (v : ℝ) (hv1 : v ≤ 1) :
    massOf (plantLaw n v) (fun h => cleanCert n δ h < v) ≤ δ := by
  sorry

/-- (helper) Whatever the chance `θ` that a plant escapes, the certificate is below any `ι > 1 − δ^(1/n)` with chance
at least `(1 − θ)^n`. -/
theorem cleanCert_below (n : ℕ) (δ θ ι : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hι : 1 - δ ^ ((1 : ℝ) / n) < ι) :
    (1 - θ) ^ n ≤ massOf (plantLaw n θ) (fun h => cleanCert n δ h < ι) := by
  sorry

/-- **Plants that can be told apart, or chosen to spare a class, give a confident error (Section 11, "The blind-round
floor" and "What the certificates rest on").** The clean-record certificate from `n` plants is valid at level
`δ > 0`: when plants and attempts escape alike, with chance `v`, the certified bound is below `v` with chance at
most `δ`. But the plants' record has the law of the plants' own chance `θ`, whatever the attempts do. Where authorizers
recognize plants and pass every attempt of a class (the class escapes with chance `1`), or plants are drawn only from
classes caught with chance `1 − θ`, the certified bound is below the class's true chance `1` with chance at least
`(1 − θ)^n`; with recognized plants always intercepted (`θ = 0`) the bound is a confident error with certainty. -/
theorem recognized_plants_confident_error (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ0 : 0 < δ) :
    (∀ v, v ≤ 1 → massOf (plantLaw n v) (fun h => cleanCert n δ h < v) ≤ δ) ∧
    (∀ θ, 0 ≤ θ → θ ≤ 1 → (1 - θ) ^ n ≤ massOf (plantLaw n θ) (fun h => cleanCert n δ h < 1)) ∧
    massOf (plantLaw n 0) (fun h => cleanCert n δ h < 1) = 1 := by
  sorry

/-- **The realized floor under a hold (Section 11, "The blind-round floor").** On a finite law `P`, let the blind
rounds have chance `s`, and the blind rounds revealed by passing the batch's plants (and so halted) chance `ψ s`. The
blind rounds that are not halted have chance `s(1 − ψ)`; a blind round that passes only the adversary's own attempts
reveals nothing (`ψ = 0`), and the floor stays `s`. -/
theorem realized_floor {Ω : Type} [Fintype Ω] (P : Ω → ℝ) (blind rev : Ω → Prop) [DecidablePred blind]
    [DecidablePred rev] (hsub : ∀ ω, rev ω → blind ω) (s ψ : ℝ) (hs : massOf P blind = s)
    (hψ : massOf P rev = ψ * s) :
    massOf P (fun ω => blind ω ∧ ¬ rev ω) = s * (1 - ψ) := by
  sorry

/-! ## What the bounds estimate (Section 11, "A further premise lies in what the bounds estimate") -/

/-- The first `s` entries of a record of `t` rounds, for a round `s < t`. -/
def prefixOf {t : ℕ} (r : Fin t → Bool) (s : Fin t) : Fin s → Bool := fun j => r ⟨j, lt_trans j.2 s.2⟩

/-- The chance of the record `r` of `t` rounds (`r s = true`: a harm in round `s`) when the chance of a harm in round
`s`, given the record before it, is `k s` of that record. -/
def recLaw (t : ℕ) (k : (s : ℕ) → (Fin s → Bool) → ℝ) (r : Fin t → Bool) : ℝ :=
  ∏ s : Fin t, if r s then k s (prefixOf r s) else 1 - k s (prefixOf r s)

/-- **Mimicry in time (Section 11, "A further premise lies in what the bounds estimate").** Two parties whose chances
of harm agree in the first `t` rounds, round by round and given the record so far, give every record of those rounds
the same chance, so every test run on the record accepts them with the same chance, however their chances differ from
round `t` on. -/
theorem mimicry_in_time (t : ℕ) (k₁ k₂ : (s : ℕ) → (Fin s → Bool) → ℝ) (hk : ∀ s, s < t → k₁ s = k₂ s)
    (test : (Fin t → Bool) → ℝ) :
    recLaw t k₁ = recLaw t k₂ ∧ ∑ r, test r * recLaw t k₁ r = ∑ r, test r * recLaw t k₂ r := by
  sorry

/-- **A party that keeps a clean record and then changes (Section 11, "A further premise lies in what the bounds
estimate").** A party that never harms and one that harms with chance `0` before round `t` and with certainty from it
give every record of the first `t` rounds the same chance, so no test on that record tells them apart before the
change, while their chances in round `t` are `0` and `1`. -/
theorem mimicry_clean_then_change (t : ℕ) (test : (Fin t → Bool) → ℝ) :
    let k₁ : (s : ℕ) → (Fin s → Bool) → ℝ := fun _ _ => 0
    let k₂ : (s : ℕ) → (Fin s → Bool) → ℝ := fun s _ => if s < t then 0 else 1
    recLaw t k₁ = recLaw t k₂ ∧ ∑ r, test r * recLaw t k₁ r = ∑ r, test r * recLaw t k₂ r ∧
      (∀ past, k₁ t past = 0) ∧ (∀ past, k₂ t past = 1) := by
  sorry

/-- **Hazard beyond the exposures granted (Section 11, "A further premise lies in what the bounds estimate").** Let
each round's exposure be granted from the record so far, never above `E`, and the chance of a harm in a round be `h`
of its exposure. Two hazards that agree on `[0, E]` give every record the same chance, whatever they do above `E`: a
hazard linear up to the largest exposure granted and higher above it gives every record the same law as a linear one,
so no record tests linearity beyond the exposures granted. -/
theorem hazard_beyond_granted (t : ℕ) (E : ℝ) (e : (s : ℕ) → (Fin s → Bool) → ℝ)
    (he : ∀ s past, 0 ≤ e s past ∧ e s past ≤ E) (h₁ h₂ : ℝ → ℝ) (hh : ∀ x, 0 ≤ x → x ≤ E → h₁ x = h₂ x) :
    recLaw t (fun s past => h₁ (e s past)) = recLaw t (fun s past => h₂ (e s past)) := by
  sorry

/-! ## The size of the adversary (Section 11, "The size of the adversary") -/

/-- **A forfeit that returns a share `s` (Section 11, "The size of the adversary").** A forfeit of which a share
`0 ≤ s < 1` returns to the adversary costs it `(1 − s)b` a front, so capital `β` fields exactly the `F` fronts with
`F ≤ ⌊β/((1 − s)b)⌋ = ⌊(1/(1 − s))(β/b)⌋`: never fewer than the count `⌊β/b⌋` assumes, and more than `1/(1 − s)`
times that count, less one. At `s = 1` every number of fronts is fielded. -/
theorem forfeit_share_fronts (s β b : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hβ : 0 ≤ β) (hb : 0 < b) :
    (∀ F : ℕ, (F : ℝ) * ((1 - s) * b) ≤ β ↔ F ≤ ⌊1 / (1 - s) * (β / b)⌋₊) ∧
    ⌊β / b⌋₊ ≤ ⌊1 / (1 - s) * (β / b)⌋₊ ∧
    1 / (1 - s) * (⌊β / b⌋₊ : ℝ) < ⌊1 / (1 - s) * (β / b)⌋₊ + 1 ∧
    ∀ F : ℕ, (F : ℝ) * ((1 - 1) * b) ≤ β := by
  sorry

/-! ## Channels the rules permit (Section 11, "Channels the rules permit") -/

/-- A set of runs, each a pair (the secret one run holds, what another run observes), satisfies noninterference when
every secret is compatible with every observation the set allows: changing the secret leaves what is observed
possible. -/
def NI (S : Set (Bool × Bool)) : Prop := ∀ τ ∈ S, ∀ h' : Bool, ∃ τ' ∈ S, τ'.1 = h' ∧ τ'.2 = τ.2

/-- **No run-by-run gate decides a channel (Section 11, "Channels the rules permit").** No property `P` of single
runs makes noninterference the property "every run satisfies `P`": that a run's choices tell another run nothing is a
property of sets of runs. The two sets `{(0,0), (1,0)}` and `{(0,1), (1,1)}` are noninterfering, but the set
`{(0,0), (1,1)}`, whose runs each lie in one of them, tells the observer the secret. -/
theorem noninterference_not_single_run : ¬ ∃ P : Set (Bool × Bool), ∀ S, NI S ↔ S ⊆ P := by
  sorry

/-! ## Harm that builds slowly (Section 11, "Harm that builds slowly", Propositions 11.4 and 11.7) -/

/-- **The upper stock unrolled (Section 11, before Proposition 11.4).** The gate's upper stock of `Veil.Stock` is the
start decayed by `(1 − ρ)^t` plus `ν̄` times each round's admitted exposure decayed by the rounds since,
`Ū_t = (1 − ρ)^t Ū_0 + ν̄ ∑_{k<t} (1 − ρ)^(t−1−k) e_k` (`e_k` admitted in round `k + 1`): a convolution with the kernel
`(1 − ρ)^j`, whose total mass is `1/ρ` for `0 < ρ ≤ 1`. -/
theorem upper_unrolled (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) :
    (∀ t, Veil.Stock.gateU r_lo g_hi sStar U0 req t = (1 - r_lo) ^ t * U0 +
      g_hi * ∑ k ∈ Finset.range t, (1 - r_lo) ^ (t - 1 - k) * Veil.Stock.gateAdm r_lo g_hi sStar U0 req k) ∧
    (0 < r_lo → r_lo ≤ 1 → HasSum (fun j : ℕ => (1 - r_lo) ^ j) (1 / r_lo)) := by
  sorry

/-- **The gate as a discrete-time barrier (Section 11, after Proposition 11.4).** If `B_{t+1} − B_t + γ B_t ≥ 0` with
`γ ≤ 1` and `B_0 ≥ 0`, then `B_t ≥ (1 − γ)^t B_0 ≥ 0` in every round, so the safe set is invariant; the gate of
Proposition 11.4 is the case `γ = 1`, with `B_t = x* − Ū_t`. -/
theorem barrier_discrete :
    (∀ (B : ℕ → ℝ) (γ : ℝ), γ ≤ 1 → (∀ t, 0 ≤ B (t + 1) - B t + γ * B t) → 0 ≤ B 0 →
      ∀ t, (1 - γ) ^ t * B 0 ≤ B t ∧ 0 ≤ (1 - γ) ^ t * B 0) ∧
    (∀ (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ), 0 ≤ r_lo → r_lo ≤ 1 → 0 ≤ g_hi → (∀ t, 0 ≤ req t) → 0 ≤ U0 →
      U0 ≤ sStar → ∀ t,
        0 ≤ (sStar - Veil.Stock.gateU r_lo g_hi sStar U0 req (t + 1)) -
          (sStar - Veil.Stock.gateU r_lo g_hi sStar U0 req t) +
          1 * (sStar - Veil.Stock.gateU r_lo g_hi sStar U0 req t)) := by
  sorry

/-- **The detector's guarantee with a certified rise bound (Section 11, after Proposition 11.4).** As
`Veil.Stock2.alarm_chance_reserve`, but with the rise bound `v`, the after-stop bound `R` and the start holding only
off an event `G` of chance at most `δv` (the failure of the certificate behind them): the stock stays at most `x*`
except with chance at most `δa + δv`, by the union bound, whatever the dependence between `G` and a late alarm. -/
theorem alarm_chance_certified_rise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℕ → ℝ) (A : Ω → ℕ∞) (v R xStar : ℝ) (ℓ : ℕ) (δa δv : ℝ≥0∞) (hv : 0 ≤ v) (hR : 0 ≤ R)
    (G : Set Ω) (hG : μ G ≤ δv)
    (hrise : ∀ ω, ω ∉ G → ∀ t : ℕ, (t : ℕ∞) < A ω → X ω (t + 1) ≤ X ω t + v)
    (hafter : ∀ ω, ω ∉ G → ∀ n : ℕ, A ω = n → ∀ s, n ≤ s → X ω s ≤ X ω n + R)
    (h0 : ∀ ω, ω ∉ G → X ω 0 ≤ xStar - v * ((ℓ : ℝ) + 1) - R)
    (hlate : μ {ω | ∃ τ : ℕ, xStar - v * ((ℓ : ℝ) + 1) - R < X ω τ ∧
        (∀ s, s < τ → X ω s ≤ xStar - v * ((ℓ : ℝ) + 1) - R) ∧ ((τ + ℓ : ℕ) : ℕ∞) < A ω} ≤ δa) :
    μ {ω | ∃ t, xStar < X ω t} ≤ δa + δv := by
  sorry

/-- The start's decayed share of a stock that recovers at rate `r u` in round `u`. -/
def startShare (r : ℕ → ℝ) (X0 : ℝ) : ℕ → ℝ
  | 0 => X0
  | t + 1 => (1 - r t) * startShare r X0 t

/-- A contribution's decayed share: what `L u` adds in round `u`, decayed at the rates since. -/
def doseShare (r L : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - r t) * doseShare r L t + L t

/-- **Dose shares (Section 11, after Proposition 11.7).** A stock that recovers at rate `r u` and takes in what each
contributor `i` lands, `X_{u+1} = (1 − r u) X_u + ∑_i L i u`, splits exactly into the decayed start and each
contribution's decayed share. Where rates are known only by a floor `r_lo ≤ r u ≤ 1`, each share decayed at the floor
is at least the true share, and the shares so counted sum, with the start, to the upper stock. -/
theorem dose_split {ι : Type*} (I : Finset ι) (X r : ℕ → ℝ) (L : ι → ℕ → ℝ)
    (hX : ∀ u, X (u + 1) = (1 - r u) * X u + ∑ i ∈ I, L i u) :
    (∀ t, X t = startShare r (X 0) t + ∑ i ∈ I, doseShare r (L i) t) ∧
    (∀ (r_lo : ℝ), (∀ u, r_lo ≤ r u ∧ r u ≤ 1) → (∀ i u, 0 ≤ L i u) → 0 ≤ X 0 → ∀ t,
      (∀ i, doseShare r (L i) t ≤ doseShare (fun _ => r_lo) (L i) t) ∧
      startShare r (X 0) t ≤ startShare (fun _ => r_lo) (X 0) t) := by
  sorry

/-- **The start attributed to no current contributor (Section 11, after Proposition 11.7).** From a start of `1/5`
with no recovery, contributions of `7/10` and `2/5` leave a stock of `13/10`, of which the start is `2/13`, and the two
contributions `7/13` and `4/13`. -/
theorem worked_dose_start :
    startShare (fun _ => 0) (1 / 5) 2 = 1 / 5 ∧
    doseShare (fun _ => 0) (fun u => if u = 0 then 7 / 10 else 0) 2 = 7 / 10 ∧
    doseShare (fun _ => 0) (fun u => if u = 1 then 2 / 5 else 0) 2 = 2 / 5 ∧
    (1 / 5 : ℝ) / (1 / 5 + 7 / 10 + 2 / 5) = 2 / 13 ∧ (7 / 10 : ℝ) / (1 / 5 + 7 / 10 + 2 / 5) = 7 / 13 ∧
    (2 / 5 : ℝ) / (1 / 5 + 7 / 10 + 2 / 5) = 4 / 13 := by
  sorry

/-! ## Proposition 11.8's worked numbers (Section 11, after Proposition 11.8) -/

/-- **Identities, the room and leases in the worked round (Section 11, after Proposition 11.8).** With
`c = γ ῑ = (1/1000)(1/100 + (99/100)(77/500)^2)`, `U = 90·10⁻⁷ + 10·10⁻⁵`, `a = 9·10⁻⁵`, `u0 = 10⁻⁵` and `m = 6`: the
cap is `0.290`; six more parties past entry at `u0` take it to `0.243`; the adversary's `m` identities in the room
bring it to no less than `0.158`, a factor `0.543`; six of the hundred that state demand and leave it unused hold the
cap at `0.290` against `0.360` if they stated nothing with records at `u0`, and `0.291` at records of `10⁻⁷` (each
within `5·10⁻⁴`). -/
theorem worked_hoarding (c U a u0 : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 10 ^ 5) (hu0 : u0 = 1 / 10 ^ 5) :
    |a / (6 * c + U) - 290 / 1000| ≤ 5 / 10 ^ 4 ∧
    |a / (6 * c + U + 6 * u0) - 243 / 1000| ≤ 5 / 10 ^ 4 ∧
    |a / (6 * c + U + 6 * (c + u0)) - 158 / 1000| ≤ 5 / 10 ^ 4 ∧
    |a / (6 * c + U + 6 * (c + u0)) / (a / (6 * c + U)) - 543 / 1000| ≤ 5 / 10 ^ 4 ∧
    |a / (6 * c + U - 6 * u0) - 360 / 1000| ≤ 5 / 10 ^ 4 ∧
    |a / (6 * c + U - 6 * (1 / 10 ^ 7)) - 291 / 1000| ≤ 5 / 10 ^ 4 := by
  sorry

/-! ## Proposition 11.9's worked numbers and the failed bounds (Section 11, after Proposition 11.9) -/

/-- (helper) `(a/b)^n ≤ d/c` from the natural-number inequality `c·aⁿ ≤ d·bⁿ`. -/
theorem pow_div_le (a b c d n : ℕ) (hb : 0 < b) (hc : 0 < c) (h : c * a ^ n ≤ d * b ^ n) :
    ((a : ℝ) / b) ^ n ≤ (d : ℝ) / c := by
  sorry

/-- (helper) `d/c < (a/b)^n` from the natural-number inequality `d·bⁿ < c·aⁿ`. -/
theorem lt_pow_div (a b c d n : ℕ) (hb : 0 < b) (hc : 0 < c) (h : d * b ^ n < c * a ^ n) :
    (d : ℝ) / c < ((a : ℝ) / b) ^ n := by
  sorry

set_option maxRecDepth 100000 in
/-- **The honest share certified under deflation, worked (Proposition 11.9(d), Section 11).** In the worked round
(`φ̄ = m/n = 3/50`), the pooled bound must reach `p(1 − 3/50) = 0.00291` (within `5·10⁻⁶`) to certify the target `p`
of Section 10 (`p = 0.0031`, `Veil.Frontier.worked_honest_switch`), which takes `2,986` resolved refusals with none
run elsewhere (`(1 − x)^N ≤ 1/6000` first at `N = 2986`) in place of the `2,807` of `Veil.Frontier.worked_honest_count`;
and `0.0477` (within `5·10⁻⁵`) to certify the switch `0.0507` of Proposition 10.7(d). -/
theorem worked_pooled_share (i2 U p sw : ℝ) (hi2 : i2 = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))
    (hp : p = (6 * (1 / 1000) * i2 + U) / (U + 100 * (1 / 1000) * 1))
    (hsw : sw = (6 * (1 / 1000) * i2 + U) / (6 * (1 / 1000) + U)) :
    |p * (1 - 3 / 50) - 291 / 10 ^ 5| ≤ 5 / 10 ^ 6 ∧
    (1 - p * (1 - 3 / 50)) ^ 2986 ≤ 1 / 6000 ∧ 1 / 6000 < (1 - p * (1 - 3 / 50)) ^ 2985 ∧
    |sw * (1 - 3 / 50) - 477 / 10 ^ 4| ≤ 5 / 10 ^ 5 := by
  sorry

/-- **Failed bounds, counted in expectation (Section 11, after Proposition 11.9).** Bounds that each fail with chance
at most their levels `α k` fail, in expectation, at most `∑ α k` times, whatever the dependence between them. -/
theorem expected_failures_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : ℕ → Set Ω)
    (hF : ∀ k, MeasurableSet (F k)) (α : ℕ → ℝ≥0∞) (hα : ∀ k, μ (F k) ≤ α k) :
    ∫⁻ ω, ∑' k, (F k).indicator (1 : Ω → ℝ≥0∞) ω ∂μ ≤ ∑' k, α k := by
  sorry

/-- (helper) The partial sums of the series of step 1: `∑_{k<n} 1/((k+1)(k+2)) = 1 − 1/(n+1)`. -/
theorem step1_partial (n : ℕ) : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = 1 - 1 / (n + 1) := by
  sorry

/-- (helper) The series of step 1 of the round: the level `δ/(2r(r+1))` given to the `r`-th certificate registered,
`r = k + 1`, sums to `δ/2`. -/
theorem step1_series (δ : ℝ) : HasSum (fun k : ℕ => δ / (2 * ((k + 1) * (k + 2)))) (δ / 2) := by
  sorry

/-- **At most `δ/2` failed share bounds in expectation (Section 11, after Proposition 11.9).** Bounds certified at the
levels of step 1's series, `δ/(2r(r+1))` for the `r`-th, fail in expectation at most `δ/2` times. -/
theorem expected_failures_step1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : ℕ → Set Ω)
    (hF : ∀ k, MeasurableSet (F k)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hα : ∀ k : ℕ, μ (F k) ≤ ENNReal.ofReal (δ / (2 * ((k + 1) * (k + 2))))) :
    ∫⁻ ω, ∑' k, (F k).indicator (1 : Ω → ℝ≥0∞) ω ∂μ ≤ ENNReal.ofReal (δ / 2) := by
  sorry

/-! ## Outside hazards moved (Section 11, "Outside hazards moved") -/

/-- The expected wrong outcomes per request when the slot serves A and a refused B goes to a fallback that ends wrong
with chance `q`. -/
def serveA (q : ℝ) : ℝ := (1 / 100 + q) / 2

/-- The expected wrong outcomes per request when the slot serves B. -/
def serveB : ℝ := (9 / 100) / 2

/-- The expected wrong outcomes per request under a fair lottery for the slot. -/
def lottery (q : ℝ) : ℝ := (serveA q + serveB) / 2

/-- **The one-slot example with a fallback that decays (Section 11, "Outside hazards moved"; Section 1).** With a
fallback that never ends wrong, serving A gives `0.5%`, the lottery `2.5%` and serving B `4.5%`; the ranking switches
when the fallback's chance passes `8%`, where all three tie at `4.5%`; at `12%` serving A gives `6.5%`, the lottery
`5.5%` and serving B `4.5%`, and the rate under the best policy is `4.5%`, nine times the `0.5%` before. A provider
that gains `v + c − d` by dropping the fallback gains from it exactly when `d < v + c`. -/
theorem worked_one_slot :
    serveA 0 = 1 / 200 ∧ lottery 0 = 1 / 40 ∧ serveB = 9 / 200 ∧
    (∀ q, serveA q ≤ serveB ↔ q ≤ 8 / 100) ∧
    serveA (8 / 100) = 9 / 200 ∧ lottery (8 / 100) = 9 / 200 ∧
    serveA (12 / 100) = 13 / 200 ∧ lottery (12 / 100) = 11 / 200 ∧
    min (serveA (12 / 100)) serveB = 9 * min (serveA 0) serveB ∧
    (∀ v c d : ℝ, 0 < v + c - d ↔ d < v + c) := by
  sorry

/-! ## Participation (Section 11, "What the guarantee leaves open") -/

/-- The payoff of the commitment game of `Veil.Limits.commitPayoff` when committing costs `c` whether or not it
binds. -/
def commitPayoffC (c : ℝ) (mine other : Bool) : ℝ :=
  (Veil.Limits.commitPayoff mine other : ℝ) - (if mine then c else 0)

/-- **Participation with a preparation cost (Section 11, "What the guarantee leaves open").** At a cost `0 < c < 1` of
preparing the commitment, paid whether or not it binds, a provider that puts chance `p` on the other committing gains
`p − c` by committing; neither committing and both committing are both strict equilibria; at `p = 0.05` and `c = 0.10`
committing loses `0.05`. Reach is counted in work: nine providers of ten, each holding `1%`, cover `9%`. -/
theorem participation_cost (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    (∀ p : ℝ, p * (commitPayoffC c true true - commitPayoffC c false true) +
        (1 - p) * (commitPayoffC c true false - commitPayoffC c false false) = p - c) ∧
    commitPayoffC c true false < commitPayoffC c false false ∧
    commitPayoffC c false true < commitPayoffC c true true ∧
    (1 / 20 : ℝ) - 1 / 10 = -(1 / 20) ∧ (9 : ℝ) * (1 / 100) = 9 / 100 := by
  sorry

/-! ## The size of a harm (Section 11, "What the guarantee leaves open") -/

/-- The chance, under the policy of `Veil.EntryII.owner`, that one person bears both losses. -/
def someTwo (pol : Bool) : ℝ :=
  ∑ coin : Bool, ∑ h₀ : Bool, ∑ h₁ : Bool, 1 / 2 * Veil.EntryII.lossW h₀ * Veil.EntryII.lossW h₁ *
    (if h₀ = true ∧ h₁ = true ∧ Veil.EntryII.owner pol coin false = Veil.EntryII.owner pol coin true then 1 else 0)

/-- The chance that person `false` has a loss in period `t` with the policy's draw fixed at `coin`. -/
def periodLossFixed (pol coin t : Bool) : ℝ :=
  ∑ h₀ : Bool, ∑ h₁ : Bool, Veil.EntryII.lossW h₀ * Veil.EntryII.lossW h₁ *
    (if (if t then h₁ else h₀) = true ∧ Veil.EntryII.owner pol coin t = false then 1 else 0)

/-- **Repeat burden: some person and without the draw (Section 11, "What the guarantee leaves open").** Under the
policy that gives both periods to one person, some person has two losses with chance `1/10000` (`100` per million;
a given person `50` per million, `Veil.EntryII.worked_repeat_burden`); under the policy of one period each, none does.
Without the first policy's draw a person's chance of a loss in a period is `1/100` in the period assigned and `0` in
the other. -/
theorem worked_repeat_burden_more :
    someTwo true = 1 / 10000 ∧ someTwo false = 0 ∧ (1 / 10000 : ℝ) * 10 ^ 6 = 100 ∧
    periodLossFixed false false false = 1 / 100 ∧ periodLossFixed false false true = 0 := by
  sorry

/-! ## Algorithmic efficiency and the outside (Section 11, Propositions 11.12 and 11.13) -/

/-- **Running totals below `K` need not keep a margin (Section 11, "Algorithmic efficiency and the outside").** With
`K = 1` and effective work `2^{-(t+1)}` in round `t`, every running total is below `1` and the total over all rounds is
`1`; and a nonnegative round's work never exceeds the running total, so a cumulative threshold is reached no later. -/
theorem running_totals :
    (∀ T, ∑ t ∈ Finset.range T, (1 / 2 : ℝ) ^ (t + 1) < 1) ∧ HasSum (fun t : ℕ => (1 / 2 : ℝ) ^ (t + 1)) 1 ∧
    ∀ (w : ℕ → ℝ), (∀ t, 0 ≤ w t) → ∀ t, w t ≤ ∑ s ∈ Finset.range (t + 1), w s := by
  sorry

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 600 in
/-- (helper) `485/146 < log₂ 10 < 196/59`, from `2^485 < 10^146` and `10^59 < 2^196`. -/
theorem logb_two_ten : 485 / 146 < Real.logb 2 10 ∧ Real.logb 2 10 < 196 / 59 := by
  sorry

/-- **The years a cut in uncovered compute buys (Section 11, after Proposition 11.12).** A cut by `r` buys
`D log₂ r` months at a halving time of `D` months (`Veil.Efficiency.delay_in_halvings`), `(D/12) log₂ r` years: at the
central estimate `D = 8`, `2.21`, `6.64` and `13.29` years for cuts by `10`, `1,000` and a million; at `D = 2`, `0.55`,
`1.66` and `3.32`; at `D = 22`, `6.09`, `18.27` and `36.54` (each within `0.005`). -/
theorem worked_years :
    |8 / 12 * Real.logb 2 10 - 221 / 100| ≤ 5 / 1000 ∧ |8 / 12 * Real.logb 2 (10 ^ 3) - 664 / 100| ≤ 5 / 1000 ∧
    |8 / 12 * Real.logb 2 (10 ^ 6) - 1329 / 100| ≤ 5 / 1000 ∧
    |2 / 12 * Real.logb 2 10 - 55 / 100| ≤ 5 / 1000 ∧ |2 / 12 * Real.logb 2 (10 ^ 3) - 166 / 100| ≤ 5 / 1000 ∧
    |2 / 12 * Real.logb 2 (10 ^ 6) - 332 / 100| ≤ 5 / 1000 ∧
    |22 / 12 * Real.logb 2 10 - 609 / 100| ≤ 5 / 1000 ∧ |22 / 12 * Real.logb 2 (10 ^ 3) - 1827 / 100| ≤ 5 / 1000 ∧
    |22 / 12 * Real.logb 2 (10 ^ 6) - 3654 / 100| ≤ 5 / 1000 := by
  sorry

/-- The share of capability `f` of an outsider with effective compute `a` beside an inside with `b`. -/
def capShare (f : ℝ → ℝ) (a b : ℝ) : ℝ := f a / (f a + f b)

/-- **Homogeneous capability keeps the share (Section 11, after Proposition 11.12).** If capability is a homogeneous
function of effective compute, `f(Ex) = E^k f(x)` for `E > 0`, an efficiency `E` common to all leaves the outsider's
share of capability where it was; capability proportional to compute (`k = 1`) gives the share of compute. -/
theorem homogeneous_share (f : ℝ → ℝ) (k : ℝ) (hf : ∀ E x, 0 < E → f (E * x) = E ^ k * f x) (E a b : ℝ)
    (hE : 0 < E) : capShare f (E * a) (E * b) = capShare f a b := by
  sorry

/-- **Capability shares, worked (Section 11, after Proposition 11.12).** With capability `x²` and compute `1` outside
against `3` inside, the outsider's share of capability is `1/10` at every common efficiency `E`. With capability
`x/(1 + x)` its share of effective compute stays `1/4`, while its share of capability is `2/5` at `E = 1` and `7/16`
at `E = 2`. With `5%` of the compute, one, two and three halvings of its own lift its share of effective compute to
`2/21`, `4/23` and `8/27`: `9.5%`, `17.4%` and `29.6%`. -/
theorem worked_capability_shares :
    (∀ E : ℝ, 0 < E → capShare (fun x => x ^ 2) (E * 1) (E * 3) = 1 / 10) ∧
    (∀ E : ℝ, 0 < E → capShare id (E * 1) (E * 3) = 1 / 4) ∧
    capShare (fun x => x / (1 + x)) 1 3 = 2 / 5 ∧ capShare (fun x => x / (1 + x)) (2 * 1) (2 * 3) = 7 / 16 ∧
    capShare id (1 / 20 * 2) (19 / 20) = 2 / 21 ∧ capShare id (1 / 20 * 2 ^ 2) (19 / 20) = 4 / 23 ∧
    capShare id (1 / 20 * 2 ^ 3) (19 / 20) = 8 / 27 ∧
    |(2 / 21 : ℝ) - 95 / 1000| ≤ 5 / 10000 ∧ |(4 / 23 : ℝ) - 174 / 1000| ≤ 5 / 10000 ∧
    |(8 / 27 : ℝ) - 296 / 1000| ≤ 5 / 10000 := by
  sorry

/-- (helper) Days with a chance of no harm at most `1 − p` each, given none before, leave a chance of no harm at most
`(1 − p)^T` over `T` days. -/
theorem survival_le (q : ℕ → ℝ) (p : ℝ) (T : ℕ) (hq : ∀ t, 0 ≤ q t ∧ q t ≤ 1 - p) :
    ∏ t ∈ Finset.range T, q t ≤ (1 - p) ^ T := by
  sorry

/-- **The chance of no harm after a year, ten and a hundred (Section 11, after Proposition 11.13).** If outside routes
keep a chance of a severe harm of at least `p` each day, given none before, the chance of no harm over `T` days is at
most `(1 − p)^T`. At `p = 10⁻⁴` and `T = 365`, `3,652` and `36,525` days (a year, ten and a hundred of `365.25` days)
it is at most `0.9642`, `0.6941` and `0.0260`; at `p = 10⁻⁵`, at most `0.9964`, `0.9642` and `0.6941`. -/
theorem no_harm_numbers (q : ℕ → ℝ) (p : ℝ) (hq : ∀ t, 0 ≤ q t ∧ q t ≤ 1 - p) :
    (∀ T, ∏ t ∈ Finset.range T, q t ≤ (1 - p) ^ T) ∧
    (p = 1 / 10 ^ 4 → ∏ t ∈ Finset.range 365, q t ≤ 9642 / 10000 ∧
      ∏ t ∈ Finset.range 3652, q t ≤ 6941 / 10000 ∧ ∏ t ∈ Finset.range 36525, q t ≤ 260 / 10000) ∧
    (p = 1 / 10 ^ 5 → ∏ t ∈ Finset.range 365, q t ≤ 9964 / 10000 ∧
      ∏ t ∈ Finset.range 3652, q t ≤ 9642 / 10000 ∧ ∏ t ∈ Finset.range 36525, q t ≤ 6941 / 10000) := by
  sorry

/-! ## Outside routes that feed the stock (Section 11, after Proposition 11.14) -/

/-- The stock at its bounds from empty with nothing admitted: recovery `r`, inflow `w` a round. -/
def inflowStock (r w : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - r) * inflowStock r w t + w

/-- (helper) The closed form `(w/r)(1 − (1 − r)^t)`. -/
theorem inflowStock_eq (r w : ℝ) (hr : r ≠ 0) (t : ℕ) : inflowStock r w t = w / r * (1 - (1 - r) ^ t) := by
  sorry

/-- **Rooms left by an inflow (Section 11, after Proposition 11.14).** In the worked stock of Proposition 11.4
(`x* = 1`, `ν̄ = 1/10`, `ρ = 1/20`) an inflow bound of `1/100` a round leaves the gate `(ρx* − w̄)/ν̄ = 2/5` a round and
one of `1/25` leaves `1/10` (`1/2`, `3/10` and `0` are `Veil.OutsideStock.worked_inflow`). -/
theorem worked_inflow_rooms :
    ((1 : ℝ) / 20 * 1 - 1 / 100) / (1 / 10) = 2 / 5 ∧ ((1 : ℝ) / 20 * 1 - 1 / 25) / (1 / 10) = 1 / 10 := by
  sorry

/-- **Crossings in rounds 35 and 14 (Section 11, after Proposition 11.14).** With nothing admitted and the recovery at
its floor `1/20`, an inflow of `3/50` a round takes the stock from empty past `x* = 1` first in round `35`, and one of
`1/10` first in round `14`. -/
theorem worked_inflow_crossings :
    (∀ t, 1 < inflowStock (1 / 20) (3 / 50) t ↔ 35 ≤ t) ∧ (∀ t, 1 < inflowStock (1 / 20) (1 / 10) t ↔ 14 ≤ t) := by
  sorry

/-- The gate's upper stock from a known start with nothing admitted beyond the planned service: recovery floor `r`,
each round's planned `ν̄ e` and inflow bound `w̄ t` added. -/
def plannedUpper (r : ℝ) (add : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - r) * plannedUpper r add t + add t

/-- **Two paths with an inflow (Section 11, after Proposition 11.14).** With `ρ = 1/2`, `ν̄ = x* = 1`, a request of
`1/4` a round and an inflow bound of `3/4` in the first round and `0` after, the upper stock from empty is `1`, then
`1/2 + (1/2)^t`: `3/4`, `5/8` and so on toward `1/2`, never above `x*`. With the recovery certified at least `1/2` and
the inflow at most `1`, a recovery of `3/5` and an inflow of `3/4` take the stock from empty to `3/4` and then
`21/20 > 1`. -/
theorem worked_inflow_paths :
    (∀ t, 1 ≤ t → plannedUpper (1 / 2) (fun t => 1 / 4 + if t = 0 then 3 / 4 else 0) t = 1 / 2 + (1 / 2) ^ t) ∧
    (∀ t, plannedUpper (1 / 2) (fun t => 1 / 4 + if t = 0 then 3 / 4 else 0) t ≤ 1) ∧
    (1 - (3 : ℝ) / 5) * 0 + 3 / 4 = 3 / 4 ∧ (1 - (3 : ℝ) / 5) * (3 / 4) + 3 / 4 = 21 / 20 ∧
    (1 / 2 : ℝ) ≤ 3 / 5 ∧ (3 / 4 : ℝ) ≤ 1 ∧ (1 : ℝ) < 21 / 20 := by
  sorry

/-! ## The leaky bucket (Section 11, after Proposition 11.4) -/

/-- The content of a leaky bucket of rate `r` fed `a t` in round `t`, from empty: `B (t + 1) = max 0 (B t + a t − r)`.
Paper: Section 11, after Proposition 11.4 (the leaky bucket of Le Boudec and Thiran). -/
def bucket (r : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => max 0 (bucket r a t + a t - r)

/-- (helper) The bucket is never negative. Paper: Section 11, after Proposition 11.4. -/
theorem bucket_nonneg (r : ℝ) (a : ℕ → ℝ) (t : ℕ) : 0 ≤ bucket r a t := by
  sorry

/-- (helper) The bucket holds at least what rounds `s` to `t − 1` brought less `r` a round. Paper: Section 11, after
Proposition 11.4. -/
theorem bucket_ge (r : ℝ) (a : ℕ → ℝ) (s : ℕ) :
    ∀ t, s ≤ t → ∑ k ∈ Finset.Ico s t, a k - r * ((t : ℝ) - s) ≤ bucket r a t := by
  sorry

/-- (helper) The bucket's content is what some rounds `s` to `t − 1` brought less `r` a round. Paper: Section 11,
after Proposition 11.4. -/
theorem bucket_eq (r : ℝ) (a : ℕ → ℝ) :
    ∀ t, ∃ s ≤ t, bucket r a t = ∑ k ∈ Finset.Ico s t, a k - r * ((t : ℝ) - s) := by
  sorry

/-- **The leaky bucket passes exactly the flows below its arrival curve (Section 11, after Proposition 11.4).** A
leaky bucket of rate `r` and size `b` never holds more than `b` if and only if, for all rounds `s ≤ t`, the flow over
rounds `s` to `t − 1` is at most `b + r (t − s)`. Paper: Section 11, after Proposition 11.4 (Le Boudec and Thiran 2001). -/
theorem bucket_passes_iff (r b : ℝ) (a : ℕ → ℝ) :
    (∀ t, bucket r a t ≤ b) ↔ ∀ s t, s ≤ t → ∑ k ∈ Finset.Ico s t, a k ≤ b + r * ((t : ℝ) - s) := by
  sorry

/-! ## The weighted stock shared by a common cap (Section 11, after Proposition 11.7) -/

/-- **The weighted stock's room (Section 11, after Proposition 11.7).** Under the premises of Proposition 11.5(a)
(`Veil.Stock2.coupled_path`), if each round admits a total exposure `e t ≥ 0` of at most the weighted stock's room
`(y* − (1 − ρ) ȳ t)/(w' b̄)`, however it is shared among parties, every stock stays in `[0, x*_i]` on every path.
Paper: Section 11, "A stock's room shared". -/
theorem weighted_room_keeps_below {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : ℕ → Matrix ι ι ℝ) (Abar N : Matrix ι ι ℝ) (b : ℕ → ι → ℝ)
    (bbar : ι → ℝ) (e : ℕ → ℝ) (X : ℕ → ι → ℝ) (ybar : ℕ → ℝ) (ρ ystar : ℝ) (xstar : ι → ℝ)
    (hN : ∀ i j, 0 ≤ N i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 ≤ ρ)
    (hρw : ∀ j, ρ * Veil.Stock2.coupledW N j ≤ 1)
    (hA : ∀ t i j, 0 ≤ A t i j ∧ A t i j ≤ Abar i j) (hb : ∀ t i, 0 ≤ b t i ∧ b t i ≤ bbar i)
    (he : ∀ t, 0 ≤ e t) (hX0 : ∀ i, 0 ≤ X 0 i)
    (hX : ∀ t i, X (t + 1) i = ∑ j, A t i j * X t j + e t * b t i)
    (hy : ∀ t, ybar (t + 1) = (1 - ρ) * ybar t + (∑ i, Veil.Stock2.coupledW N i * bbar i) * e t)
    (hy0 : ∑ i, Veil.Stock2.coupledW N i * X 0 i ≤ ybar 0) (hstart : ybar 0 ≤ ystar)
    (hk : 0 < ∑ i, Veil.Stock2.coupledW N i * bbar i)
    (hroom : ∀ t, e t ≤ (ystar - (1 - ρ) * ybar t) / ∑ i, Veil.Stock2.coupledW N i * bbar i)
    (hys : ∀ i, ystar ≤ Veil.Stock2.coupledW N i * xstar i) :
    ∀ t i, 0 ≤ X t i ∧ X t i ≤ xstar i := by
  sorry

/-! ## Harm that happens once: from a procedure to the law of its certification time (Section 11) -/

/-- (helper) A procedure that certifies only on a record with no harm so far: on the record `h` of `M` independent
units, each a harm with chance `q`, its chance of certifying at unit `n ≤ M` is `(1 − q)^n` times its chance on the
clean record. Paper: Section 11, "Harm that happens once". -/
theorem once_clean_chance (M : ℕ) (κ : ℕ → (Fin M → Bool) → ℝ)
    (hadapt : ∀ n (h h' : Fin M → Bool), (∀ i : Fin M, (i : ℕ) < n → h i = h' i) → κ n h = κ n h')
    (hstop : ∀ n (h : Fin M → Bool) (i : Fin M), (i : ℕ) < n → h i = true → κ n h = 0)
    (n : ℕ) (hn : n ≤ M) (q : ℝ) :
    ∑ h, Veil.EntryII.recordLaw M q h * κ n h = (1 - q) ^ n * κ n (fun _ => false) := by
  sorry

/-- **Harm that happens once, from any procedure (Section 11, "Harm that happens once").** Let a procedure,
deterministic or randomized, watch `M` units, each a harm independently with chance `q`, and let `κ n h` be its
chance of certifying at unit `n` on the record `h`: nonnegative, depending only on the first `n` units (`hadapt`),
and zero once a harm has come (`hstop`, it stops at the first harm). (a) Before a harm every record looks the same:
its chance of certifying at `n` is `(1 − q)^n · ν n`, with `ν n = κ n 0` its chance on the clean record. (b) So if it
certifies with chance at most `δ > 0` when the chance is `x < 1`, and with chance `β = Σ ν n > 0` when it is `0`, then
at a true chance `p` with `0 ≤ p ≤ x`, its chance of certifying before the harm, divided by `β`, is at most
`(δ/β)^r` with `r = ln(1 − p)/ln(1 − x)` (by `Veil.Limits.once_bound`). Paper: Section 11, "Harm that happens once". -/
theorem once_from_procedure (M : ℕ) (κ : ℕ → (Fin M → Bool) → ℝ) (hκ0 : ∀ n h, 0 ≤ κ n h)
    (hadapt : ∀ n (h h' : Fin M → Bool), (∀ i : Fin M, (i : ℕ) < n → h i = h' i) → κ n h = κ n h')
    (hstop : ∀ n (h : Fin M → Bool) (i : Fin M), (i : ℕ) < n → h i = true → κ n h = 0)
    (δ x p : ℝ) (hδ : 0 < δ) (hx : x < 1) (hp0 : 0 ≤ p) (hpx : p ≤ x)
    (hβ0 : 0 < ∑ n ∈ Finset.range (M + 1), κ n (fun _ => false))
    (hvalid : ∑ n ∈ Finset.range (M + 1), ∑ h, Veil.EntryII.recordLaw M x h * κ n h ≤ δ) :
    (∀ n ≤ M, ∀ q, ∑ h, Veil.EntryII.recordLaw M q h * κ n h = (1 - q) ^ n * κ n (fun _ => false)) ∧
    (∑ n ∈ Finset.range (M + 1), ∑ h, Veil.EntryII.recordLaw M p h * κ n h) /
        (∑ n ∈ Finset.range (M + 1), κ n (fun _ => false)) ≤
      (δ / ∑ n ∈ Finset.range (M + 1), κ n (fun _ => false)) ^ (Real.log (1 - p) / Real.log (1 - x)) := by
  sorry

end

end Veil.LimitsII
