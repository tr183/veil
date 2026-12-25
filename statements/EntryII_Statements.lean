/-
veil: gates, entry, stakes and limits, the second pass (Sections 4, 9 and 11). STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/EntryII.lean` repeats every definition and statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each proof with `sorry`.
What the earlier modules (`Veil.Gate`, `Veil.History`, `Veil.Gates`, `Veil.Deposit`, `Veil.Boundary`, `Veil.Levers`,
`Veil.Bottleneck`, `Veil.Defenses`, `Veil.Reports`, `Veil.Limits`, `Veil.Channels`, `Veil.Incentives`) left as
arithmetic or did not state:
A. Section 4: finer observations never raise the least harm at a given service, and no signal lowers the bypass;
   the separation test of Theorem 4.1 is a finite check.
B. Section 9.1–9.2: the cap `θ(b)` derived from the per-round program; the best count without the demand bound and
   with an affordability floor; the worked instances of Proposition 9.2; the cap is flat beyond `β`; the entry example
   for every number of authorizers from four on; the bound `85.2` of Section 9.3.
C. Proposition 9.6 on a model of seats: the draw without replacement, the votes of silent seats, the recomputed
   quorum, and why framing feeds back when holds remove seats.
D. Proposition 9.7 on the law of the round in which evidence surfaces: the hidden chance and the catch chance are
   derived from a per-round surfacing chance, not assumed.
E. Section 9.4's gamble example, and the unseen route.
F. Section 11's numbers: records, insurance, capital multiples, potency, removal without the foresight premise,
   memory, cumulative exposure, evidence allocation, the repeated burden, and the coverage thresholds behind
   Appendix B; the least bound over registered rivals.
G. The items closed in the second commit: the pooled-reward optima for forty and eighty candidates, solved exactly and
   certified by a primal and a dual point (`examples/pooled_lp_exact.py`); the case of Kaufmann, Cappé and Garivier's
   lower bound that Section 11 uses, a clean record cannot certify early; and Section 4's complexity claims in a
   counting model: the reduction from 3-SAT is linear in size, a candidate gate is checked, and the polynomial case
   decided, in a number of steps bounded by a polynomial in the input's size. The model counts inspected visits and
   list lookups; the link to Turing machines and to the class NP is not formalized.
Chances in D are real numbers attached to rounds (a law on the round of surfacing); in F the probability claim on
completion is stated for any measure.
-/
import Mathlib
import Veil.Gate
import Veil.History
import Veil.Gates
import Veil.Boundary
import Veil.Levers
import Veil.Bottleneck
import Veil.Defenses
import Veil.Reports
import Veil.Limits
import Veil.Channels
import Veil.Incentives

open scoped BigOperators

namespace Veil.EntryII

noncomputable section

/-- **A finer observation does what a coarser one does (Section 4, after Proposition 4.2).** If the coarse
observation is a function `f` of the fine one, a randomized public gate on the coarse observations, run on the fine
ones through `f`, passes every route with the same chance as the coarse gate passes the route seen through `f`. So for
any useful and harmful masses, whatever a mixture of coarse gates serves and lets through, a mixture of fine gates
serves and lets through too: a better signal never raises the least harm at a given service. -/
theorem finer_passProb {O O' ι : Type} [Fintype ι] (f : O' → O) (μ : ι → ℝ) (gs : ι → O → Bool)
    (r : List (Visit O')) :
    passProb μ (fun i => gs i ∘ f) r = passProb μ gs (relabel f r) := by
  sorry

/-- **And the masses it lets through (Section 4, after Proposition 4.2).** For any masses `w` on fine routes, the
fine mixture `gs i ∘ f` lets through exactly the mass the coarse mixture lets through on the routes seen through
`f`. -/
theorem finer_massPassed {O O' ι : Type} [Fintype ι] (f : O' → O) (routes : Finset (List (Visit O')))
    (w : List (Visit O') → ℝ) (μ : ι → ℝ) (gs : ι → O → Bool) :
    massPassed routes w μ (fun i => gs i ∘ f) = ∑ r ∈ routes, w r * passProb μ gs (relabel f r) := by
  sorry

/-- **No signal lowers the bypass (Section 4, after Proposition 4.2).** For any kind of observation, every randomized
public gate lets through at least the harmful mass on the routes that meet no veto-capable visit. -/
theorem bypass_floor {O ι : Type} [Fintype ι] (routes : Finset (List (Visit O))) (wH : List (Visit O) → ℝ)
    (μ : ι → ℝ) (gs : ι → O → Bool) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (hw : ∀ r ∈ routes, 0 ≤ wH r) :
    ∑ r ∈ routes.filter (fun r => vetoable r = false), wH r ≤ massPassed routes wH μ gs := by
  sorry

/-- **The test of Theorem 4.1 is a finite check (Section 4, "the polynomial case").** With every required route
kept, whether some public gate passes every required route and stops every prohibited one is decided by evaluating
the finite condition of `Veil.gate_iff`: for each prohibited route, a veto-capable visit whose observation occurs at
no veto-capable visit of a required route. The check compares pairs of visits; the time bound itself is not stated. -/
theorem separable_decide {O : Type} [DecidableEq O] (good bad : Finset (List (Visit O))) :
    decide (∀ r ∈ bad, ∃ v ∈ r, v.veto = true ∧ ¬ ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs) = true ↔
      ∃ g : O → Bool, (∀ r ∈ good, passes g r = true) ∧ (∀ r ∈ bad, passes g r = false) := by
  sorry

/-- **The cap a deposit buys, from the per-round program (Section 9.1).** With every party at the common cap `θ`, the
adversary's `m(b) = ⌊β/b⌋₊ + ξ + 1` units and the parties' non-deliberate hazard `U ≥ 0` per unit of cap, the round's
hazard is `(γῑ·m(b) + U)·θ`. For `γῑ > 0` the largest `θ` within the allotment `a` is `a/(γῑ·m(b) + U)`, and it is
`A/(⌊β/b⌋₊ + c)` with `A = a/(γῑ)` and `c = ξ + 1 + U/(γῑ)`. -/
theorem cap_of_program (a γι U β b : ℝ) (ξ : ℕ) (hγ : 0 < γι) (hU : 0 ≤ U) :
    (γι * ((⌊β / b⌋₊ : ℝ) + ξ + 1) + U) * (a / (γι * ((⌊β / b⌋₊ : ℝ) + ξ + 1) + U)) = a ∧
      (∀ x : ℝ, (γι * ((⌊β / b⌋₊ : ℝ) + ξ + 1) + U) * x ≤ a → x ≤ a / (γι * ((⌊β / b⌋₊ : ℝ) + ξ + 1) + U)) ∧
      a / (γι * ((⌊β / b⌋₊ : ℝ) + ξ + 1) + U) = (a / γι) / ((⌊β / b⌋₊ : ℝ) + (ξ + 1 + U / γι)) := by
  sorry

/-- **The best count without the demand bound, with an affordability floor (Proposition 9.2).** Let `c ≥ 1` and
`0 ≤ ν β < A`. There is a first count `j*` at which one more front stops raising `netFree`: before it each front
raises it, from it on none does. Among the counts from any least affordable count `j₀` on, the best is `j*` if `j*`
is affordable and `j₀` otherwise, that is `max j₀ j*`. -/
theorem netFree_best_from (A c β ν : ℝ) (hc : 1 ≤ c) (hνβ : 0 ≤ ν * β) (hA : ν * β < A) :
    ∃ jstar : ℕ, (∀ j : ℕ, j < jstar → Veil.netFree A c β ν j < Veil.netFree A c β ν (j + 1)) ∧
      (∀ j : ℕ, jstar ≤ j → Veil.netFree A c β ν (j + 1) ≤ Veil.netFree A c β ν j) ∧
      ∀ j₀ j : ℕ, j₀ ≤ j → Veil.netFree A c β ν j ≤ Veil.netFree A c β ν (max j₀ jstar) := by
  sorry

/-- **Proposition 9.2, the instance with no best count.** With `A = β = ν = D = 1` and `c = 2`, the net service is
`−1/((j + 1)(j + 2))` at every count, with the demand bound and without it. -/
theorem worked_net_instance (j : ℕ) :
    Veil.netAt 1 1 2 1 1 j = -1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ∧
      Veil.netFree 1 2 1 1 j = -1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  sorry

/-- **Proposition 9.2, the tie with the demand bound.** With `c = 1` and `ν β = A`, a count gives net service zero
exactly when `D ≥ A/(j + 1)`, and less than zero otherwise. -/
theorem netAt_tie_iff (A dem β ν : ℝ) (hA : A = ν * β) (j : ℕ) :
    (Veil.netAt A dem 1 β ν j = 0 ↔ A / ((j : ℝ) + 1) ≤ dem) ∧ Veil.netAt A dem 1 β ν j ≤ 0 := by
  sorry

/-- **Proposition 9.2, the tie worked.** With `A = β = ν = w = 1` and `D = 1/4` the affordable counts are those from
`⌊β/w⌋₊ = 1` on, and `net(1) = −1/4`, `net(3) = 0`. -/
theorem worked_tie_instance :
    ⌊(1 : ℝ) / 1⌋₊ = 1 ∧ Veil.netAt 1 (1 / 4) 1 1 1 1 = -1 / 4 ∧ Veil.netAt 1 (1 / 4) 1 1 1 3 = 0 := by
  sorry

/-- **The cap stops growing once the fronts are gone (Section 9.1).** A deposit above the adversary's capital `β ≥ 0`
leaves it no front, `⌊β/b⌋₊ = 0`, and the cap `A/(⌊β/b⌋₊ + c)` is `A/c` whatever the deposit. -/
theorem cap_flat_beyond (A c β b : ℝ) (hβ : 0 ≤ β) (hb : β < b) :
    ⌊β / b⌋₊ = 0 ∧ A / ((⌊β / b⌋₊ : ℝ) + c) = A / c := by
  sorry

/-- **Above `β` a larger deposit buys nothing (Section 9.2, after Proposition 9.2).** For `ν > 0`, between two
deposits above the adversary's capital the larger has strictly smaller net service. -/
theorem net_falls_beyond (A dem c β ν b b' : ℝ) (hβ : 0 ≤ β) (hν : 0 < ν) (hb : β < b) (hbb : b < b') :
    min dem (A / ((⌊β / b'⌋₊ : ℝ) + c)) - ν * b' < min dem (A / ((⌊β / b⌋₊ : ℝ) + c)) - ν * b := by
  sorry

/-- **The relaxed optimum can sit above `β` (Section 9.2, after Proposition 9.2).** With `A = 4`, `c = 1`, `β = 1` and
`ν = 1/16`, the relaxed optimum `b* = (√(Aβ/ν) − β)/c` is `7`, above `β`. -/
theorem worked_relaxed_above :
    (Real.sqrt (4 * 1 / (1 / 16)) - 1) / 1 = (7 : ℝ) ∧ (1 : ℝ) < 7 := by
  sorry

/-- **The relaxation falls short, worked (Section 9.2, `examples/deposit_checks.py`).** With `β = 1`, `A_k` the `A` of
Section 7's inputs at `k` authorizers (`a = 9·10⁻⁵`, `γ = 1/1000`), and the five pairs `(A, c, νβ)` =
`(A_2, 1, 1/10)`, `(A_3, 1, 1/10)`, `(A_3, 5, 1/10)`, `(A_3, 5, 1)`, `(20, 3, 1/2)`: the exact best net service without
the demand bound is `netFree` at the count `0`, `0`, `0`, `2`, `0`, and the relaxed optimum `(√A − √(νβ))²/c` is
`0.677`, `0.781`, `0.832`, `0.808` and `0.766` of it (each within `5·10⁻⁴`), so it falls `17%` to `32%` short. -/
theorem worked_relaxation_short :
    (∀ j, Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))) 1 1 (1 / 10) j ≤
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))) 1 1 (1 / 10) 0) ∧
      |(Real.sqrt ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))) -
          Real.sqrt (1 / 10)) ^ 2 / 1 /
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))) 1 1 (1 / 10) 0 -
        677 / 1000| ≤ 5 / 10 ^ 4 ∧
    (∀ j, Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 1 1 (1 / 10) j ≤
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 1 1 (1 / 10) 0) ∧
      |(Real.sqrt ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) -
          Real.sqrt (1 / 10)) ^ 2 / 1 /
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 1 1 (1 / 10) 0 -
        781 / 1000| ≤ 5 / 10 ^ 4 ∧
    (∀ j, Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 5 1 (1 / 10) j ≤
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 5 1 (1 / 10) 0) ∧
      |(Real.sqrt ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) -
          Real.sqrt (1 / 10)) ^ 2 / 5 /
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 5 1 (1 / 10) 0 -
        832 / 1000| ≤ 5 / 10 ^ 4 ∧
    (∀ j, Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 5 1 1 j ≤
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 5 1 1 2) ∧
      |(Real.sqrt ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) -
          Real.sqrt 1) ^ 2 / 5 /
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 5 1 1 2 -
        808 / 1000| ≤ 5 / 10 ^ 4 ∧
    (∀ j, Veil.netFree 20 3 1 (1 / 2) j ≤ Veil.netFree 20 3 1 (1 / 2) 0) ∧
      |(Real.sqrt 20 - Real.sqrt (1 / 2)) ^ 2 / 3 / Veil.netFree 20 3 1 (1 / 2) 0 - 766 / 1000| ≤ 5 / 10 ^ 4 := by
  sorry

/-- **Beyond four authorizers more stop helping (Section 9.1, worked example).** With Section 7's inputs (allotment
`9·10⁻⁵`, `γ = 1/1000`, `s = 1/100`, `ρ_A = 77/500`, `D = 1`, `c = 1`), for every number `k ≥ 4` of authorizers
`J = ⌊A_k − 1⌋ = 7`, so the least deposit for full service is `β/8` whatever `k ≥ 4`: the escape chance is within
`ρ_A^4` of its floor `s`, and `A_k < a/(γ s) = 9`. -/
theorem worked_entry_from_four (k : ℕ) (hk : 4 ≤ k) :
    ⌊(9 / 100000 : ℝ) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ k)) - 1⌋ = 7 := by
  sorry

/-- **The bound on a stake's gain, worked (Section 9.3).** With three authorizers, `m = 6`,
`G = γ·m·ῑ(3)`, `a = 9·10⁻⁵`, `n = 100`, `U = n·5·10⁻⁶` and `U' = n·5·10⁻⁷`, the bound `(n/G)(a/(G + U))(U − U')` of
Proposition 9.4 is `85.2` (within `0.05`). -/
theorem worked_stake_bound :
    |(100 / (1 / 1000 * 6 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3)) : ℝ) *
        ((9 / 100000) / (1 / 1000 * 6 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3) + 100 * (5 / 10 ^ 6))) *
        (100 * (5 / 10 ^ 6) - 100 * (5 / 10 ^ 7)) - 852 / 10| ≤ 1 / 20 := by
  sorry

/-- The chance of `j` failed assessments among `N` candidates when `k` of them get care: care lowers a candidate's
chance of failing from `1/10` to `2/100`, outcomes independent (the convolution of two binomial laws). -/
def failLaw (N k j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (k.choose i : ℝ) * (2 / 100) ^ i * (98 / 100) ^ (k - i) *
    ((N - k).choose (j - i) : ℝ) * (1 / 10) ^ (j - i) * (9 / 10) ^ (N - k - (j - i))

/-- A rule paying `w j ∈ [0, B]` on `j` failures makes care on every candidate a best choice for a developer whose
care costs `1` a candidate: for every `k < N`, `E_N[w] − N ≥ E_k[w] − k`. -/
def rewardWorks (N : ℕ) (B : ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ j ≤ N, 0 ≤ w j ∧ w j ≤ B) ∧
    ∀ k < N, ((N : ℝ) - k) ≤ ∑ j ∈ Finset.range (N + 1), (failLaw N N j - failLaw N k j) * w j

/-- **Pooled rewards, worked (Section 9.3, after Proposition 9.5).** A separate reward needs more than
`1/(1/10 − 2/100) = 12.5` a candidate, `1,000` for eighty. For ten candidates the least fund of any rule on the count
of failures is `B₀ = 10/((98/100)^10 − (9/10)^10)`, `21.3`: the rule that pays `B₀` only if none fails works, and no
rule with a smaller fund does. For eighty candidates the rule that pays only if none fails needs a fund between
`403.15` and `403.25`, `403.2`. -/
theorem worked_pooled_rewards :
    1 / (1 / 10 - 2 / 100 : ℝ) = 125 / 10 ∧ (125 / 10 : ℝ) * 80 = 1000 ∧
      rewardWorks 10 (10 / ((98 / 100) ^ 10 - (9 / 10) ^ 10))
        (fun j => if j = 0 then 10 / ((98 / 100) ^ 10 - (9 / 10) ^ 10) else 0) ∧
      (∀ (B : ℝ) (w : ℕ → ℝ), rewardWorks 10 B w → 10 / ((98 / 100 : ℝ) ^ 10 - (9 / 10) ^ 10) ≤ B) ∧
      |10 / ((98 / 100 : ℝ) ^ 10 - (9 / 10) ^ 10) - 213 / 10| ≤ 5 / 100 ∧
      (∀ k : ℕ, k < 80 → ((80 : ℝ) - k) ≤ 40325 / 100 * ((98 / 100) ^ 80 - (98 / 100) ^ k * (9 / 10) ^ (80 - k))) ∧
      40315 / 100 ≤ 80 / ((98 / 100 : ℝ) ^ 80 - (9 / 10) ^ 80) := by
  sorry

/-- The chance that one seat drawn uniformly from the seats `R` is one of `Adv`: `|R ∩ Adv|/|R|`. -/
def drawChance {α : Type} [DecidableEq α] (R Adv : Finset α) : ℝ :=
  ((R ∩ Adv).card : ℝ) / R.card

/-- **The draw is uniform (Proposition 9.6).** `drawChance R Adv` is the mass that the uniform law on the seats `R`
gives to `Adv`. -/
theorem drawChance_eq_uniform {α : Type} [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (R Adv : Finset α) :
    (MeasureTheory.Measure.uniformOfFinset R (Adv : Set α)).toReal = drawChance R Adv := by
  sorry

/-- **Proposition 9.6(1), the draw without replacement.** Let a pool `S` of `N'` eligible seats hold the adversarial
seats `Adv`, at most `A` of them; let the honest seats `H` (`h` of them, none adversarial) be taken out while their
parties are held, and let `D` be the `i ≤ k − 1` seats drawn so far (`h + k ≤ N'`). The next seat, drawn uniformly
from those left, is adversarial with chance at most `A/(N' − h − k + 1)`; and the bound is attained when the earlier
draws were honest, all `A` adversarial seats are in the pool and `i = k − 1`. -/
theorem held_draw_chance {α : Type} [DecidableEq α] (S Adv H D : Finset α) (A h i k : ℕ) (hAdv : Adv ⊆ S)
    (hA : Adv.card ≤ A) (hH : H ⊆ S \ Adv) (hh : H.card = h) (hD : D ⊆ S \ H) (hi : D.card = i)
    (hik : i + 1 ≤ k) (hk : h + k ≤ S.card) :
    drawChance ((S \ H) \ D) Adv ≤ (A : ℝ) / ((S.card - h - k + 1 : ℕ) : ℝ) ∧
      (D ∩ Adv = ∅ → Adv.card = A → i + 1 = k →
        drawChance ((S \ H) \ D) Adv = (A : ℝ) / ((S.card - h - k + 1 : ℕ) : ℝ)) := by
  sorry

/-- **Proposition 9.6(1), holds that leave seats in place.** With no seat taken out (`h = 0`), the bound is
`A/(N' − k + 1)`, the `q̄_k` of Proposition 7.3, whatever the number of parties held. -/
theorem kept_draw_chance {α : Type} [DecidableEq α] (S Adv D : Finset α) (A i k : ℕ) (hAdv : Adv ⊆ S)
    (hA : Adv.card ≤ A) (hD : D ⊆ S) (hi : D.card = i) (hik : i + 1 ≤ k) (hk : k ≤ S.card) :
    drawChance (S \ D) Adv ≤ (A : ℝ) / ((S.card - k + 1 : ℕ) : ℝ) := by
  sorry

/-- **Proposition 9.6(2a), on votes.** Seats `S` (`N` of them) hold a function with quorum `Q`; the coalition `C` and
the silent honest seats `H` are disjoint subsets of `S`. An entry passes when at least `Q` seats approve. With the
coalition withholding and `H` silent, every set of approving seats has fewer than `Q`, so the coalition blocks every
entry, exactly when `N + 1 ≤ |C| + |H| + Q`, that is `|C| ≥ N − Q + 1 − h`. -/
theorem silent_block_vote {α : Type} [DecidableEq α] (S C H : Finset α) (Q : ℕ) (hC : C ⊆ S) (hH : H ⊆ S)
    (hCH : Disjoint C H) :
    (∀ Ap ⊆ S \ (H ∪ C), Ap.card < Q) ↔ S.card + 1 ≤ C.card + H.card + Q := by
  sorry

/-- **Proposition 9.6(2b), on votes.** If two conflicting entries pass, approved by `A₁` and `A₂` (each at least `Q`
seats, none of them silent), and an honest seat approves at most one of them (`A₁ ∩ A₂ ⊆ C`), then
`2Q + h ≤ N + |C|`, that is `|C| ≥ 2Q − N + h`. -/
theorem silent_conflict_vote {α : Type} [DecidableEq α] (S C H A₁ A₂ : Finset α) (Q : ℕ) (hH : H ⊆ S)
    (h₁ : A₁ ⊆ S \ H) (h₂ : A₂ ⊆ S \ H) (h₁₂ : A₁ ∩ A₂ ⊆ C) (hq₁ : Q ≤ A₁.card) (hq₂ : Q ≤ A₂.card) :
    2 * Q + H.card ≤ S.card + C.card := by
  sorry

/-- **With the quorum fixed, silent seats can only block (Section 9.4).** More silence (`H ⊆ H'`) never lets an
entry pass that could not pass before: a set of approvals among the seats not silent under `H'` is one under `H`, and
so is any pair of conflicting approvals. -/
theorem silence_only_blocks {α : Type} [DecidableEq α] (S H H' : Finset α) (Q : ℕ) (hHH : H ⊆ H') :
    ((∃ Ap ⊆ S \ H', Q ≤ Ap.card) → ∃ Ap ⊆ S \ H, Q ≤ Ap.card) ∧
      ∀ Ap ⊆ S \ H', Ap ⊆ S \ H := by
  sorry

/-- **Proposition 9.6(2c), the recomputed quorum.** If the quorum `Q'` were recomputed over the seats left after the
silent seats `H` (`N − h` of them), Proposition 12.6 would apply to those seats: a coalition `C` among them blocks every
entry exactly when `N − h + 1 ≤ |C| + Q'`, and when `|C| + (N − h) < 2Q'` any two sets of at least `Q'` voting seats
share a seat outside the coalition. -/
theorem recomputed_quorum {α : Type} [DecidableEq α] (S H C : Finset α) (Q' : ℕ) (hH : H ⊆ S)
    (hC : C ⊆ S \ H) :
    (((S \ H) \ C).card < Q' ↔ S.card - H.card + 1 ≤ C.card + Q') ∧
      ∀ A B : Finset α, A ⊆ S \ H → B ⊆ S \ H → Q' ≤ A.card → Q' ≤ B.card →
        C.card + (S.card - H.card) < 2 * Q' → ∃ i ∈ A ∩ B, i ∉ C := by
  sorry

/-- **If holds removed seats, framing would feed back (Section 9.4).** The adversary's share `A/(N' − h)` of the
seats left rises strictly with the number `h` of honest seats held; the escape chance `s + (1 − s)·ρ^k`, with
`ρ = q + (1 − q)(1 − d)`, and the authorizers' refusal chance `f_A = q + (1 − q) f` do not fall as the share `q`
rises (`s ≤ 1`, `0 ≤ d ≤ 1`, `f ≤ 1`, `0 ≤ q ≤ q'`). -/
theorem framing_feeds_back (A N h h' : ℝ) (hA : 0 < A) (hhh : h < h') (hN : h' < N) (s d f q q' : ℝ) (k : ℕ)
    (hs1 : s ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hf : f ≤ 1) (hq : 0 ≤ q) (hqq : q ≤ q') :
    A / (N - h) < A / (N - h') ∧
      s + (1 - s) * (q + (1 - q) * (1 - d)) ^ k ≤ s + (1 - s) * (q' + (1 - q') * (1 - d)) ^ k ∧
      q + (1 - q) * f ≤ q' + (1 - q') * f := by
  sorry

/-- The share of rounds an honest party is held when holds last `5` rounds and it is referred in a free round with
chance `r = π_H·(1 − (1 − f_A)^k)`, `f_A = q + (1 − q) f` (a held party files nothing): `5r/(1 + 5r)`. -/
def holdShare (piH f : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  5 * (piH * (1 - (1 - (q + (1 - q) * f)) ^ k)) / (1 + 5 * (piH * (1 - (1 - (q + (1 - q) * f)) ^ k)))

/-- The adversary's share of the seats left when the held honest seats are removed: `A/(A + H(1 − h(q)))`, for `A`
adversarial and `H` honest seats. Its fixed points are the shares at which the feedback of Section 9.4 settles. -/
def poolMap (A H piH f : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  A / (A + H * (1 - holdShare piH f k q))

/-- The escape chance at `k` authorizers of the round of Section 10 when the adversary's share is `q`:
`s + (1 − s)·(q + (1 − q)(1 − d))^k`, `s = 1/100`, `d = 9/10`. -/
def escapeAt (q : ℝ) (k : ℕ) : ℝ :=
  1 / 100 + (1 - 1 / 100) * (q + (1 - q) * (1 - 9 / 10)) ^ k

/-- **The held share and the adversary's share rise together (Section 9.4).** For `q ≤ q'` in `[0, 1]`, `π_H ≥ 0`,
`0 ≤ f ≤ 1`, `A > 0` and `H ≥ 0`, the held share and the map `poolMap` do not fall. -/
theorem poolMap_mono (A H piH f : ℝ) (k : ℕ) (q q' : ℝ) (hA : 0 < A) (hH : 0 ≤ H) (hpi : 0 ≤ piH) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) (hq : 0 ≤ q) (hqq : q ≤ q') (hq1 : q' ≤ 1) :
    holdShare piH f k q ≤ holdShare piH f k q' ∧ poolMap A H piH f k q ≤ poolMap A H piH f k q' := by
  sorry

/-- **The feedback when holds remove seats, worked (Section 9.4).** One seat per party, `A = 6` adversarial and
`H = 94` honest seats, `k = 2`, every refusal referred (`π_H = 1`), honest refusal `f = 1/100`, trials of five rounds.
Iterating from `q = 6/100`: there is no fixed point of `poolMap` in `[6/100, lo)` and one in `[lo, lo + 10⁻⁸]`,
`lo = 0.12583619`, so the feedback settles at `q̄ = 0.1258`. There an honest party is held `0.557` of the time, the
escape at two authorizers is `0.0550` (against `0.0335` at `6/100`), the common cap `a/(6γῑ + U)` is `0.2050` (it is
`0.20495…`, at least `0.20495`), and the target `0.015` needs four authorizers, where three suffice at `6/100`. -/
theorem worked_pool_feedback :
    (∃ q ∈ Set.Icc (12583619 / 100000000 : ℝ) (12583620 / 100000000), poolMap 6 94 1 (1 / 100) 2 q = q) ∧
      (∀ q : ℝ, 6 / 100 ≤ q → q < 12583619 / 100000000 → q < poolMap 6 94 1 (1 / 100) 2 q) ∧
      (∀ q ∈ Set.Icc (12583619 / 100000000 : ℝ) (12583620 / 100000000),
        |holdShare 1 (1 / 100) 2 q - 557 / 1000| ≤ 5 / 10 ^ 4 ∧ |escapeAt q 2 - 550 / 10000| ≤ 5 / 10 ^ 5 ∧
        2049 / 10000 + 5 / 10 ^ 5 ≤ (9 / 10 ^ 5) / (1 / 1000 * escapeAt q 2 * 6 + 109 / 10 ^ 6) ∧
        (9 / 10 ^ 5) / (1 / 1000 * escapeAt q 2 * 6 + 109 / 10 ^ 6) < 2050 / 10000 + 5 / 10 ^ 5 ∧
        15 / 1000 < escapeAt q 3 ∧ escapeAt q 4 ≤ 15 / 1000) ∧
      (|escapeAt (6 / 100) 2 - 335 / 10000| ≤ 5 / 10 ^ 5 ∧ 15 / 1000 < escapeAt (6 / 100) 2 ∧
        escapeAt (6 / 100) 3 ≤ 15 / 1000) := by
  sorry

/-- **The feedback in the other three cases (Section 9.4).** (a) One seat per party (`A = 6`, `H = 94`, `k = 2`) with
referral that reads evidence (`π_H = 1/100`): from `6/100` the feedback settles at `q̄ = 0.0604` (no fixed point in
`[6/100, lo)`, one in `[lo, lo + 10⁻⁸]`), against `0.0600`. (b) The pool of Section 12 (`A = 32` adversarial of `95`
seats, `H = 63`, `k = 6`), every refusal referred: from `32/95 = 0.3368` it settles at `q̄ = 0.753`, where the target
escape `0.015` needs `22` authorizers (`21` do not), against `6` at `32/95` (`5` do not). (c) The same pool with
referral that reads evidence: it settles at `q̄ = 0.347`. -/
theorem worked_pool_others :
    ((∃ q ∈ Set.Icc (1207593 / 20000000 : ℝ) (3018983 / 50000000), poolMap 6 94 (1 / 100) (1 / 100) 2 q = q) ∧
      (∀ q : ℝ, 6 / 100 ≤ q → q < 1207593 / 20000000 → q < poolMap 6 94 (1 / 100) (1 / 100) 2 q) ∧
      (∀ q ∈ Set.Icc (1207593 / 20000000 : ℝ) (3018983 / 50000000), |q - 604 / 10000| ≤ 5 / 10 ^ 5)) ∧
    ((∃ q ∈ Set.Icc (15058159 / 20000000 : ℝ) (18822699 / 25000000), poolMap 32 63 1 (1 / 100) 6 q = q) ∧
      (∀ q : ℝ, 32 / 95 ≤ q → q < 15058159 / 20000000 → q < poolMap 32 63 1 (1 / 100) 6 q) ∧
      (∀ q ∈ Set.Icc (15058159 / 20000000 : ℝ) (18822699 / 25000000),
        |q - 753 / 1000| ≤ 5 / 10 ^ 4 ∧ 15 / 1000 < escapeAt q 21 ∧ escapeAt q 22 ≤ 15 / 1000) ∧
      |(32 / 95 : ℝ) - 3368 / 10000| ≤ 5 / 10 ^ 5 ∧ 15 / 1000 < escapeAt (32 / 95) 5 ∧
        escapeAt (32 / 95) 6 ≤ 15 / 1000) ∧
    ((∃ q ∈ Set.Icc (3470369 / 10000000 : ℝ) (34703691 / 100000000), poolMap 32 63 (1 / 100) (1 / 100) 6 q = q) ∧
      (∀ q : ℝ, 32 / 95 ≤ q → q < 3470369 / 10000000 → q < poolMap 32 63 (1 / 100) (1 / 100) 6 q) ∧
      (∀ q ∈ Set.Icc (3470369 / 10000000 : ℝ) (34703691 / 100000000), |q - 347 / 1000| ≤ 5 / 10 ^ 4)) := by
  sorry

/-- **Proposition 9.7, the evidence still hidden.** Let `p t` be the chance that the evidence surfaces in round `t`
(rounds `0, 1, …` of the lock window; whatever mass is left surfaces later or never), and suppose that in each round,
until it surfaces, it does so with chance at least `μ`: `p t ≥ μ·(1 − Σ_{i<t} p i)`. Then for `μ ≤ 1` it is
still hidden after `T` rounds with chance at most `(1 − μ)^T`. -/
theorem hidden_le (μ : ℝ) (p : ℕ → ℝ) (hμ1 : μ ≤ 1)
    (hrate : ∀ t, μ * (1 - ∑ i ∈ Finset.range t, p i) ≤ p t) (T : ℕ) :
    1 - ∑ i ∈ Finset.range T, p i ≤ (1 - μ) ^ T := by
  sorry

/-- **Proposition 9.7, the catch while the deposit is locked.** Let `p t` be the chance that an attempt is found in
round `t` after it is made: at once (`t = 0`) with chance at least `p₀ ≤ 1`, and in each later round, until found,
with chance at least `μ ∈ [0, 1]`. If the attempt was made at or before the round its party left, at least `T` later
rounds pass before the lock ends (`T ≤ k`), and it is found while the deposit is locked with chance at least
`p₀ + (1 − p₀)(1 − (1 − μ)^T)`. -/
theorem found_while_locked (p0 μ : ℝ) (p : ℕ → ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hp0 : p0 ≤ p 0) (hp01 : p0 ≤ 1)
    (hrate : ∀ t, 1 ≤ t → μ * (1 - ∑ i ∈ Finset.range t, p i) ≤ p t) (T k : ℕ) (hk : T ≤ k) :
    p0 + (1 - p0) * (1 - (1 - μ) ^ T) ≤ ∑ i ∈ Finset.range (k + 1), p i := by
  sorry

/-- **An effect delayed past the window (Section 9.4).** If nothing surfaces in rounds `1` to `k` (an effect built to
surface only after the window), the chance of finding it by round `k` is the chance `p 0` of finding it at once. -/
theorem delayed_found (p : ℕ → ℝ) (k : ℕ) (hz : ∀ t, 1 ≤ t → t ≤ k → p t = 0) :
    ∑ i ∈ Finset.range (k + 1), p i = p 0 := by
  sorry

/-- **The gamble example (Section 9.4).** With `p_w = 3/10`, `G = 10`, `p_c = 1/5` and `A = F = 0`: `Ψ = 3`; the
route wins exactly when the party can lose less than `15`; with a deposit of `5` and later service worth `1` a round it
wins in the last `10` rounds (`n < 10` rounds left); with nothing kept when caught, the floor condition of Proposition
9.9 holds exactly when `b_min ≥ 15 − 5X/2`, which is `15`, `10` and `0` at exit pays `0`, `2` and `6`; and a task paying
`10`, completed with chance `1/2` at cost `2`, allows an exit pay of at most `6`. -/
theorem worked_gamble :
    (3 / 10 : ℝ) * 10 + (1 - 3 / 10 - 1 / 5) * 0 - 0 = 3 ∧
      (∀ Z : ℝ, 1 / 5 * Z < 3 ↔ Z < 15) ∧
      (∀ n : ℕ, (1 / 5 : ℝ) * (5 + 1 * n) < 3 ↔ n < 10) ∧
      (∀ X bmin : ℝ, (3 / 10 : ℝ) * (10 - X) ≤ 1 / 5 * (bmin + X - 0) ↔ 15 - 5 / 2 * X ≤ bmin) ∧
      (15 - 5 / 2 * (0 : ℝ) = 15 ∧ 15 - 5 / 2 * (2 : ℝ) = 10 ∧ 15 - 5 / 2 * (6 : ℝ) = 0) ∧
      (∀ X : ℝ, X ≤ 1 / 2 * 10 + (1 - 1 / 2) * X - 2 ↔ X ≤ 6) := by
  sorry

/-- **A route no check sees (Proposition 9.9, `p̄_c = 0`).** With `p̄_w > 0`, the floor condition with `p̄_c = 0`
holds exactly when `Ḡ ≤ X`, whatever the floor. And a route that pays `G > X` unseen with chance `p_w > 0`, is never
caught and otherwise leaves the exit's value `X` is worth more than the exit for every floor `L`: at exit pay `6`, a
route paying `10` with `p_w = 3/10` beats it by `6/5`. -/
theorem unseen_route (pwbar Gbar X bmin Gcbar : ℝ) (hpw : 0 < pwbar) :
    (pwbar * (Gbar - X) ≤ 0 * (bmin + X - Gcbar) ↔ Gbar ≤ X) ∧
      (∀ pw G L : ℝ, 0 < pw → X < G → X < pw * G + 0 * 0 + (1 - pw - 0) * X - 0 * L) ∧
      (3 / 10 : ℝ) * 10 + (1 - 3 / 10 - 0) * 6 - 6 = 6 / 5 := by
  sorry

/-- **What records certify, worked (Section 11).** At the first party's share `δ/4 = 1/4000` of `δ = 1/1000`, a clean
record certifies `u_p = 10⁻⁷` after `ln(4000)/(−ln(1 − 10⁻⁷))` units of exposure (`Veil.lock_iff`), about `8.3·10⁷`
(between `8.25·10⁷` and `8.35·10⁷`). The record of `100` rounds at the cap `0.29` is `29` units, and a clean record of
`29` units certifies at that level only bounds `x` with `(1 − x)^29 ≤ 1/4000`: every such `x` is above `0.245`, and
`x = 0.255` is one, so no better than `0.25` a unit. -/
theorem worked_record_count :
    825 * 10 ^ 5 ≤ Real.log 4000 / (-Real.log (1 - 1 / 10 ^ 7)) ∧
      Real.log 4000 / (-Real.log (1 - 1 / 10 ^ 7)) ≤ 835 * 10 ^ 5 ∧ (100 : ℝ) * (29 / 100) = 29 ∧
      (∀ x : ℝ, (1 - x) ^ 29 ≤ 1 / 4000 → 245 / 1000 < x) ∧ (1 - 255 / 1000 : ℝ) ^ 29 ≤ 1 / 4000 := by
  sorry

/-- **A charge more frequent than the harm (Section 11).** If a charge occurs `r ≥ 1` times as often as the harm it
stands for, the simple count `ln(1/δ)/x` is divided by `r` exactly, and the exact count `ln(1/δ)/(−ln(1 − x))` at least
by `r` (`0 < δ < 1`, `0 < x`, `r x < 1`). -/
theorem frequent_charge (δ x r : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hx : 0 < x) (hr : 1 ≤ r) (hrx : r * x < 1) :
    Real.log (1 / δ) / (r * x) = (Real.log (1 / δ) / x) / r ∧
      Real.log (1 / δ) / (-Real.log (1 - r * x)) ≤ (Real.log (1 / δ) / (-Real.log (1 - x))) / r := by
  sorry

/-- **With no event the anytime rule stops where the fixed count does (Section 11).** The likelihood ratio against
a chance `x` after `n` trials with no event is `1/(1 − x)^n`; it reaches `1/δ` exactly when `(1 − x)^n ≤ δ`, the
fixed-sample condition (`Veil.lock_iff` gives the count `ln(1/δ)/(−ln(1 − x))`). And at that `n` a rule that
certifies after `n` trials with no event is wrong with chance `(1 − p)^n ≤ δ` under every true chance `p ≥ x`. Ville's
inequality for general test martingales is not stated. -/
theorem anytime_no_event (x δ p : ℝ) (n : ℕ) (hx1 : x < 1) (hδ : 0 < δ) (hp : x ≤ p)
    (hp1 : p ≤ 1) :
    (1 / δ ≤ 1 / (1 - x) ^ n ↔ (1 - x) ^ n ≤ δ) ∧ ((1 - x) ^ n ≤ δ → (1 - p) ^ n ≤ δ) := by
  sorry

/-- **Insured deposits, worked (Section 11).** With a break-even insurer, honest parties that forfeit at most
`ε_W = 1/100` over a life and fronts that all forfeit, `H` honest parties insuring in the same pool make the premium for
a deposit `b` held by `F` fronts `b·(Hε_W + F)/(H + F)`, and the adversary of capital `1` affords `F` fronts exactly
when `F·b·(Hε_W + F)/(H + F) ≤ 1`. For every deposit just above half its capital, `1/2 < b ≤ 51/100`: uninsured it
fields `⌊1/b⌋₊ = 1` front; insured beside `94` honest parties, exactly the counts `F ≤ 14`; beside `1,000`, `F ≤ 40`. -/
theorem worked_insurance (b : ℝ) (hb1 : 1 / 2 < b) (hb2 : b ≤ 51 / 100) :
    ⌊(1 : ℝ) / b⌋₊ = 1 ∧
      (∀ F : ℕ, (F : ℝ) * b * ((94 * (1 / 100) + F) / (94 + F)) ≤ 1 ↔ F ≤ 14) ∧
      (∀ F : ℕ, (F : ℝ) * b * ((1000 * (1 / 100) + F) / (1000 + F)) ≤ 1 ↔ F ≤ 40) := by
  sorry

/-- **A richer adversary (Section 11, "The size of the adversary").** An adversary with `t` times the capital fields at
least `t` times the fronts, `t·⌊β/b⌋₊ ≤ ⌊tβ/b⌋₊`; with five fronts at the bound, ten or more at twice it and fifty or
more at ten times. Exactly ten and fifty at the deposit `b = β/5`; at a deposit just above `β/6`
(`β/6 < b < 2β/11`), eleven at twice the capital. -/
theorem richer_fronts (β b : ℝ) (t : ℕ) (hβ : 0 < β) (hb : 0 < b) :
    t * ⌊β / b⌋₊ ≤ ⌊t * β / b⌋₊ ∧ ⌊2 * β / (β / 5)⌋₊ = 10 ∧ ⌊10 * β / (β / 5)⌋₊ = 50 ∧
      (β / 6 < b → b < 2 * β / 11 → ⌊β / b⌋₊ = 5 ∧ ⌊2 * β / b⌋₊ = 11) := by
  sorry

/-- **A richer adversary, the certified hazard (Section 11).** At the common cap `θ* = a/(c·6 + U)` of Section 10's
round (`c = γῑ(2)`, `γ = 1/1000`, records `U = 90·10⁻⁷ + 10·10⁻⁵`), a true coalition of `m'` units makes the
certified hazard `(c m' + U)θ*`, which rises with `m'`; at `m' = 11` (ten fronts and the unlinked unit) it is `1.54`
times the allotment and at `m' = 51` it is `5.86` times (each within `0.005`). -/
theorem worked_capital_multiple :
    (∀ m m' : ℝ, m ≤ m' → (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * m + (90 * (1 / 10 ^ 7) +
        10 * (1 / 10 ^ 5))) ≤ (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * m' + (90 * (1 / 10 ^ 7) +
        10 * (1 / 10 ^ 5)))) ∧
      |(1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 11 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) : ℝ) /
          (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) -
          154 / 100| ≤ 5 / 1000 ∧
      |(1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 51 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) : ℝ) /
          (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) -
          586 / 100| ≤ 5 / 1000 := by
  sorry

/-- **Potency, worked (Section 11).** With one escaped attempt a severe harm (`γ = 1`), six systems attempting at
two authorizers (escape `ῑ(2) = 1/100 + (99/100)(77/500)² = 836971/25000000`), each at the exposure `0.29`, cause a
severe harm within one round with chance at most `6·ῑ(2)·0.29`, `0.0583` by the union bound, and
`1 − (1 − ῑ(2)·0.29)^6`, `0.0569`, if they attempt independently (each within `5·10⁻⁵`); the second is at most the
first. -/
theorem worked_potency_six :
    (836971 / 25000000 : ℝ) = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2 ∧
      |6 * (836971 / 25000000 : ℝ) * (29 / 100) - 583 / 10000| ≤ 5 / 10 ^ 5 ∧
      |1 - (1 - (836971 / 25000000 : ℝ) * (29 / 100)) ^ 6 - 569 / 10000| ≤ 5 / 10 ^ 5 ∧
      1 - (1 - (836971 / 25000000 : ℝ) * (29 / 100)) ^ 6 ≤ 6 * (836971 / 25000000) * (29 / 100) := by
  sorry

/-- **Removal without the foresight premise, worked (Section 11, Proposition S10.2).** With the panels of Section 7
(power `g = (1 − 10⁻⁴)·P(Bin(12, 423/500) ≥ 10)`), `k = 2`, `T = 100`, `L = 9/1000`, `γ = 1/1000`, `s = 1/100`,
`m = 6`, `ρ_A = 77/500`, records `U = 109·10⁻⁶` and five lives: the common level with removal under the foresight
premise, `L/(T(γῑ + U) + 5γῑ/((1 − ῑ)g))`, is `0.621`; without it, charging the blind part of every round,
`L/(T(γ s (m − 1) + γῑ + U) + 5γρ_A²/((1 − ρ_A²)g))`, is `0.464` (each within `5·10⁻⁴`); against the ledger alone,
`0.2904`, the second keeps `0.52` of the first's gain (within `0.005`). -/
theorem worked_removal_levels (g : ℝ) (hg : g = (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j)) :
    |(9 / 1000 : ℝ) / (100 * (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) + 109 / 10 ^ 6) +
        5 * (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) /
          ((1 - (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) * g)) - 621 / 1000| ≤ 5 / 10 ^ 4 ∧
      |(9 / 1000 : ℝ) / (100 * (1 / 1000 * (1 / 100) * 5 + 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) +
        109 / 10 ^ 6) + 5 * (1 / 1000 * (77 / 500) ^ 2) / ((1 - (77 / 500) ^ 2) * g)) - 464 / 1000| ≤ 5 / 10 ^ 4 ∧
      |((9 / 1000 : ℝ) / (100 * (1 / 1000 * (1 / 100) * 5 + 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) +
          109 / 10 ^ 6) + 5 * (1 / 1000 * (77 / 500) ^ 2) / ((1 - (77 / 500) ^ 2) * g)) -
          (9 / 1000) / (100 * (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6 + 109 / 10 ^ 6))) /
        ((9 / 1000 : ℝ) / (100 * (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) + 109 / 10 ^ 6) +
          5 * (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) /
            ((1 - (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) * g)) -
          (9 / 1000) / (100 * (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6 + 109 / 10 ^ 6))) -
        52 / 100| ≤ 5 / 1000 := by
  sorry

/-- **Memory kept across leases (Section 11).** Whatever the joint law of a secret and a memory of `n` fields, each
taking one of `V` values, the memory carries at most `n·log₂ V` bits about the secret. -/
theorem memory_bits {σ : Type} [Fintype σ] (n V : ℕ) (P : σ → (Fin n → Fin V) → ℝ) (hP0 : ∀ s y, 0 ≤ P s y)
    (hP1 : ∑ s, ∑ y, P s y = 1) :
    Veil.Channels.info P ≤ n * Real.logb 2 V := by
  sorry

/-- **Harm that adds up: the completion chance (Section 11).** Let the parties `p` of a coalition (at most `m` of them)
each hold cumulative exposure `E p ω ≤ Ē` to an effect, `Ē ≥ 0`, and suppose that however exposure is granted the
assembly is complete with its coalition's cumulative exposure at most `x` with chance at most `g x`. Then the assembly
is complete with chance at most `g(m Ē)`. -/
theorem completion_le {Ω ι : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (complete : Set Ω)
    (coal : Finset ι) (E : ι → Ω → ℝ) (m : ℕ) (Ebar : ℝ) (g : ℝ → ENNReal) (hcard : coal.card ≤ m)
    (hEbar : 0 ≤ Ebar) (hcap : ∀ p ω, E p ω ≤ Ebar)
    (hceil : ∀ x : ℝ, μ (complete ∩ {ω | ∑ p ∈ coal, E p ω ≤ x}) ≤ g x) :
    μ complete ≤ g (m * Ebar) := by
  sorry

/-- The chance of completion in round `t + 1` given none by round `t`, from the cumulative chances `cum`. -/
def roundHazard (cum : ℕ → ℝ) (t : ℕ) : ℝ :=
  (cum (t + 1) - cum t) / (1 - cum t)

/-- **Increments of a ceiling need not bound the round's chance (Section 11).** With exposure rising by one a round,
the ceiling `0, 1/10, 1/10` lies above the completion chances `0, 0, 1/10`, yet charges the second round
`g(2) − g(1) = 0` against a chance `1/10` of completion in it; and even the exact curve `0, 1/10, 2/10` gives the second
round a chance `1/9`, above its increment `1/10`. -/
theorem worked_cumulative_ceiling :
    (∀ t : ℕ, t ≤ 2 → (if t = 2 then (1 / 10 : ℝ) else 0) ≤ (if t = 0 then (0 : ℝ) else 1 / 10)) ∧
      roundHazard (fun t => if t = 2 then (1 / 10 : ℝ) else 0) 1 = 1 / 10 ∧
      (if (2 : ℕ) = 0 then (0 : ℝ) else 1 / 10) - (if (1 : ℕ) = 0 then (0 : ℝ) else 1 / 10) = 0 ∧
      roundHazard (fun t => (t : ℝ) / 10) 1 = 1 / 9 ∧ (2 : ℝ) / 10 - 1 / 10 < 1 / 9 := by
  sorry

/-- **Which rival is studied can change the choice (Section 11, "Comparisons").** With actual chances `60` and `20`
per million and valid bounds `100` and `80`, the least bound takes the second; evidence for the first alone that brings
its bound to `65` (still valid) makes it take the first: the chosen bound falls by `15` while the actual chance rises
by `40`. -/
theorem worked_evidence_allocation :
    (60 ≤ 100 ∧ 20 ≤ 80 ∧ 60 ≤ 65) ∧ (80 < 100 ∧ 65 < 80) ∧ 80 - 65 = 15 ∧ 60 - 20 = 40 := by
  sorry

/-- **The least bound over the registered rivals (Section 11; the catalog's Section 3.2).** For any bounds on a set of
rivals that could have been run, the least bound over a nonempty registered subset is never below the least over all;
with exact chances `80`, `90` and `40` per million, registering the first two selects `80`, twice the omitted `40`. -/
theorem least_over_registered {ι : Type} (all reg : Finset ι) (hsub : reg ⊆ all) (hne : reg.Nonempty)
    (bound : ι → ℝ) :
    all.inf' (hne.mono hsub) bound ≤ reg.inf' hne bound ∧
      min (80 : ℝ) 90 = 80 ∧ min (min (80 : ℝ) 90) 40 = 40 ∧ (80 : ℝ) = 2 * 40 := by
  sorry

/-- The chance of a loss in a period, `1/100`, or none, `99/100`. -/
def lossW (hit : Bool) : ℝ := if hit then 1 / 100 else 99 / 100

/-- Who bears period `t` (`false` the first, `true` the second) under the policy and the fair coin: under `false`
(one period each) the first goes to the coin's person and the second to the other; under `true` both go to the
coin's person. -/
def owner (pol coin t : Bool) : Bool := if pol then coin else (if t then !coin else coin)

/-- Person `false`'s losses, given the policy, the coin and whether each period has a loss. -/
def lossesOf (pol coin h₀ h₁ : Bool) : ℕ :=
  (if h₀ = true ∧ owner pol coin false = false then 1 else 0) + (if h₁ = true ∧ owner pol coin true = false then 1 else 0)

/-- The chance that person `false` has `k` losses under the policy. -/
def lawLosses (pol : Bool) (k : ℕ) : ℝ :=
  ∑ coin : Bool, ∑ h₀ : Bool, ∑ h₁ : Bool, 1 / 2 * lossW h₀ * lossW h₁ * (if lossesOf pol coin h₀ h₁ = k then 1 else 0)

/-- The chance that person `false` has a loss in period `t` under the policy. -/
def periodLoss (pol t : Bool) : ℝ :=
  ∑ coin : Bool, ∑ h₀ : Bool, ∑ h₁ : Bool, 1 / 2 * lossW h₀ * lossW h₁ *
    (if (if t then h₁ else h₀) = true ∧ owner pol coin t = false then 1 else 0)

/-- **The same chances, a different burden (Section 11, "What the guarantee leaves open").** Two people, two periods,
each with chance `1/100` of a loss falling on the period's person; a fair coin assigns one period to each (policy
`false`) or both to one person (policy `true`). Both policies give each person a loss in each period with chance
`1/200` and at least one loss with chance `0.0199`; only the second gives one person two losses, with chance `1/20000`,
`50` per million. -/
theorem worked_repeat_burden :
    (∀ pol t : Bool, periodLoss pol t = 1 / 200) ∧ 1 - (1 - (1 / 100 : ℝ)) ^ 2 = 199 / 10000 ∧
      lawLosses false 2 = 0 ∧ lawLosses true 2 = 1 / 20000 ∧ (1 / 20000 : ℝ) * 10 ^ 6 = 50 := by
  sorry

/-- **The coverage thresholds behind Appendix B (Section 10).** A report of `100` rounds within `1/100`, with
`δ = 1/1000`, needs a hazard of at most `(1/100 − δ)/100 = 9·10⁻⁵` a round. A veto that lets the share `λ_V` of refused
work run outside has hazard `λ_V·(mγ + U°)` (`m = 6`, `γ = 1/1000`); it meets the report exactly when `λ_V` is at most
`9·10⁻⁵/(mγ + U°)`: `0.01473` with `U° = U = 109·10⁻⁶` (`f_out = 0`) and `0.0008482` with `U° = U + nγ`, `n = 100`
(`f_out = 1`), each within `5` in the last digit shown. -/
theorem worked_veto_thresholds :
    ((1 / 100 - 1 / 1000) / 100 : ℝ) = 9 / 10 ^ 5 ∧
      (∀ lam U : ℝ, 0 < 6 * (1 / 1000) + U →
        (lam * (6 * (1 / 1000) + U) ≤ 9 / 10 ^ 5 ↔ lam ≤ 9 / 10 ^ 5 / (6 * (1 / 1000) + U))) ∧
      |(9 / 10 ^ 5 : ℝ) / (6 * (1 / 1000) + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) - 1473 / 10 ^ 5| ≤ 5 / 10 ^ 6 ∧
      |(9 / 10 ^ 5 : ℝ) / (6 * (1 / 1000) + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5) + 100 * (1 / 1000))) -
        8482 / 10 ^ 7| ≤ 5 / 10 ^ 8 := by
  sorry

/-- The sum `f 0 + ⋯ + f (n − 1)` by structural recursion, which the kernel evaluates. -/
def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- The binomial coefficient as `n(n − 1)⋯(n − i + 1)/i!`, a form the kernel evaluates quickly. -/
def cho (n i : ℕ) : ℕ := n.descFactorial i / i.factorial

/-- `100^N` times the chance `failLaw N k j`, an integer. -/
def lawNat (N k j : ℕ) : ℕ :=
  sumTo (fun i => cho k i * 2 ^ i * 98 ^ (k - i) * cho (N - k) (j - i) * 10 ^ (j - i) * 90 ^ (N - k - (j - i)))
    (j + 1)

/-- The least fund for 40 candidates, about `54.7535`, as a quotient of two integers (`examples/pooled_lp_exact.py`). -/
def fund40 : ℝ := (459889578774314210504257607946791485206329623334683215930015001149513409473001956939697265625000000000000000000000000000000000000000 : ℕ) / (8399266879283005698771046751251473727174591499131855083180806573353029651432948902901937201150357023619555686068087677729248331719 : ℕ)

/-- **Pooled rewards for 40 candidates, the exact optimum (Section 9.3, after Proposition 9.5).** `fund40` is the
least fund of any rule on the count of failures that makes care on every candidate a best choice, and it lies between
`547535 / 10000` and `547536 / 10000`. The rule that attains it pays the fund on fewer than 2 failures and a share of it on exactly 2;
the constraints `k = 0` and `k = 39` bind, and weak duality on them proves that no rule needs less. -/
theorem pooled_lp_40 : IsLeast {B : ℝ | ∃ w, rewardWorks 40 B w} fund40 ∧ 547535 / 10000 < fund40 ∧
    fund40 < 547536 / 10000 := by
  sorry

/-- The least fund for 80 candidates, about `90.3093`, as a quotient of two integers (`examples/pooled_lp_exact.py`). -/
def fund80 : ℝ := (2423727808769177623704308173981223386692534933792160595940393250754250754792468186843691104533645670968904710612746083673548937049870512185833294803785631366110919771017506718635559082031250000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) / (26838086116326425259317668326655943013388520223259037353140047787421454401578435592407261501005001687305819666497218762503949521700422941857183622755005831302413339262594768171173552621249204057841237552676612382259929415458952168286408887294707353908346758931841427 : ℕ)

/-- **Pooled rewards for 80 candidates, the exact optimum (Section 9.3, after Proposition 9.5).** `fund80` is the
least fund of any rule on the count of failures that makes care on every candidate a best choice, and it lies between
`903092 / 10000` and `903093 / 10000`. The rule that attains it pays the fund on fewer than 3 failures and a share of it on exactly 3;
the constraints `k = 0` and `k = 79` bind, and weak duality on them proves that no rule needs less. -/
theorem pooled_lp_80 : IsLeast {B : ℝ | ∃ w, rewardWorks 80 B w} fund80 ∧ 903092 / 10000 < fund80 ∧
    fund80 < 903093 / 10000 := by
  sorry

/-- The chance of the record `h` of `M` independent trials, each an event (`true`) with chance `x`. -/
def recordLaw (M : ℕ) (x : ℝ) (h : Fin M → Bool) : ℝ := ∏ i, if h i then x else 1 - x

/-- **A clean record cannot certify early (Section 11, "How fast a small chance is certified").** Let a procedure,
deterministic or randomized, watch `M` trials and let `cert m h` be the chance that, on the record `h`, it has
certified "the chance is below `x`" by trial `m`: nonnegative, depending only on the first `m` outcomes (`hadapt`), and
never withdrawn (`hmono`). If it is valid at level `δ` when the chance is `x` (it certifies with chance at most `δ`),
then on the record with no event in the first `n ≤ M` trials it has certified by trial `n` with chance at most
`δ/(1 − x)^n`: `(1 − x)^n · cert n 0 ≤ δ`. (Change of measure on the clean record: the case of Kaufmann, Cappé and
Garivier's bound that the paper uses when the true chance is near `0`.) -/
theorem clean_record_bound (M n : ℕ) (hn : n ≤ M) (x δ : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (cert : ℕ → (Fin M → Bool) → ℝ) (h0 : ∀ m h, 0 ≤ cert m h) (hmono : ∀ h, cert n h ≤ cert M h)
    (hadapt : ∀ h h' : Fin M → Bool, (∀ i : Fin M, (i : ℕ) < n → h i = h' i) → cert n h = cert n h')
    (hvalid : ∑ h, recordLaw M x h * cert M h ≤ δ) :
    (1 - x) ^ n * cert n (fun _ => false) ≤ δ := by
  sorry

/-- **No procedure is sure to certify `1/100` at level `1/6000` on a clean record of fewer than `866` trials
(Section 11).** With `x = 1/100` and `δ = 1/6000`, a procedure as in `clean_record_bound` that has seen no event in
its first `n ≤ 865` trials has certified by then with chance at most `(1/6000)/(99/100)^n < 1`; and `866` trials
suffice for the fixed count, `(99/100)^866 ≤ 1/6000`. -/
theorem clean_record_866 (M : ℕ) (cert : ℕ → (Fin M → Bool) → ℝ) (h0 : ∀ m h, 0 ≤ cert m h)
    (hmono : ∀ n h, n ≤ M → cert n h ≤ cert M h)
    (hadapt : ∀ n (h h' : Fin M → Bool), (∀ i : Fin M, (i : ℕ) < n → h i = h' i) → cert n h = cert n h')
    (hvalid : ∑ h, recordLaw M (1 / 100) h * cert M h ≤ 1 / 6000) :
    (∀ n ≤ 865, n ≤ M → cert n (fun _ => false) ≤ 1 / 6000 / (99 / 100) ^ n ∧ cert n (fun _ => false) < 1) ∧
      ((99 / 100 : ℝ) ^ 866 ≤ 1 / 6000) := by
  sorry

/-- The size of a list of routes: its number of visits. -/
def visits {O : Type} (rs : List (List (Visit O))) : ℕ := (rs.map List.length).sum

/-- Whether `o` is seen at a veto-capable visit of a route, with the number of visits inspected. -/
def occursC {O : Type} [DecidableEq O] (o : O) : List (Visit O) → Bool × ℕ
  | [] => (false, 0)
  | v :: r => ((v.veto && decide (v.obs = o)) || (occursC o r).1, (occursC o r).2 + 1)

/-- Whether `o` is seen at a veto-capable visit of some route of a list, with the steps. -/
def occursAnyC {O : Type} [DecidableEq O] (o : O) : List (List (Visit O)) → Bool × ℕ
  | [] => (false, 0)
  | r :: rs => ((occursC o r).1 || (occursAnyC o rs).1, (occursC o r).2 + (occursAnyC o rs).2)

/-- Whether a route has a veto-capable visit seen at no veto-capable visit of the routes `good`, with the steps. -/
def stoppedC {O : Type} [DecidableEq O] (good : List (List (Visit O))) : List (Visit O) → Bool × ℕ
  | [] => (false, 0)
  | v :: r => ((v.veto && !(occursAnyC v.obs good).1) || (stoppedC good r).1,
      (occursAnyC v.obs good).2 + (stoppedC good r).2 + 1)

/-- The test of Theorem 4.1 (`Veil.gate_iff`) on lists of routes, with the steps. -/
def separableC {O : Type} [DecidableEq O] (good : List (List (Visit O))) : List (List (Visit O)) → Bool × ℕ
  | [] => (true, 0)
  | r :: rs => ((stoppedC good r).1 && (separableC good rs).1, (stoppedC good r).2 + (separableC good rs).2)

/-- **The polynomial case, with its step count (Section 4).** With every required route kept, `separableC` decides
whether some public gate passes every route of `good` and stops every route of `bad`, inspecting
`visits bad · (visits good + 1)` visits, at most the square of the input's size plus one. -/
theorem separable_poly {O : Type} [DecidableEq O] (good bad : List (List (Visit O))) :
    ((separableC good bad).1 = true ↔
        ∃ g : O → Bool, (∀ r ∈ good, passes g r = true) ∧ ∀ r ∈ bad, passes g r = false) ∧
      (separableC good bad).2 ≤ (visits good + visits bad + 1) ^ 2 := by
  sorry

/-- Whether a route passes the gate that permits exactly the observations listed in `perm`, with the steps: each
visit costs one step and a lookup in `perm`. -/
def passesC {O : Type} [DecidableEq O] (perm : List O) : List (Visit O) → Bool × ℕ
  | [] => (true, 0)
  | v :: r => ((!v.veto || decide (v.obs ∈ perm)) && (passesC perm r).1, (passesC perm r).2 + perm.length + 1)

/-- Whether some route of a task passes, with the steps. -/
def anyPassC {O : Type} [DecidableEq O] (perm : List O) : List (List (Visit O)) → Bool × ℕ
  | [] => (false, 0)
  | r :: rs => ((passesC perm r).1 || (anyPassC perm rs).1, (passesC perm r).2 + (anyPassC perm rs).2)

/-- Whether every task has a route that passes, with the steps. -/
def tasksC {O : Type} [DecidableEq O] (perm : List O) : List (List (List (Visit O))) → Bool × ℕ
  | [] => (true, 0)
  | T :: Ts => ((anyPassC perm T).1 && (tasksC perm Ts).1, (anyPassC perm T).2 + (tasksC perm Ts).2)

/-- Whether every prohibited route is stopped, with the steps. -/
def stopsC {O : Type} [DecidableEq O] (perm : List O) : List (List (Visit O)) → Bool × ℕ
  | [] => (true, 0)
  | r :: rs => (!(passesC perm r).1 && (stopsC perm rs).1, (passesC perm r).2 + (stopsC perm rs).2)

/-- The verifier for the choice of routes: does the gate listed by `perm` serve every task (some route of each passes)
and stop every prohibited route? With the steps. -/
def verifyC {O : Type} [DecidableEq O] (perm : List O) (tasks : List (List (List (Visit O)))) (bad : List (List (Visit O))) : Bool × ℕ :=
  ((tasksC perm tasks).1 && (stopsC perm bad).1, (tasksC perm tasks).2 + (stopsC perm bad).2)

/-- **Checking a candidate gate takes polynomially many steps (Section 4).** For tasks (each a list of alternative
routes), prohibited routes and a candidate gate listed as the observations it permits, `verifyC` answers whether the
gate serves every task and stops every prohibited route, in at most `(s + 1)²` steps, `s` the total size (visits of
the tasks and of the prohibited routes, plus the length of the list). -/
theorem verify_poly {O : Type} [DecidableEq O] (perm : List O) (tasks : List (List (List (Visit O)))) (bad : List (List (Visit O))) :
    ((verifyC perm tasks bad).1 = true ↔
        (∀ T ∈ tasks, ∃ r ∈ T, passes (fun o => decide (o ∈ perm)) r = true) ∧
          ∀ r ∈ bad, passes (fun o => decide (o ∈ perm)) r = false) ∧
      (verifyC perm tasks bad).2 ≤ ((tasks.map visits).sum + visits bad + perm.length + 1) ^ 2 := by
  sorry

/-- **A short certificate exists (Section 4).** Some public gate serves every task and stops every prohibited route
exactly when some list of observations, no longer than the input's number of visits, passes `verifyC`. -/
theorem certificate_small {O : Type} [DecidableEq O] (tasks : List (List (List (Visit O)))) (bad : List (List (Visit O))) :
    (∃ g : O → Bool, (∀ T ∈ tasks, ∃ r ∈ T, passes g r = true) ∧ ∀ r ∈ bad, passes g r = false) ↔
      ∃ perm : List O, perm.length ≤ (tasks.map visits).sum + visits bad ∧ (verifyC perm tasks bad).1 = true := by
  sorry

/-- The tasks of the reduction from 3-SAT: for each variable `i`, its two routes, through `a_i` and through `b_i`. -/
def satTasks (n : ℕ) : List (List (List (Visit (Fin n × Bool)))) :=
  (List.finRange n).map fun i => [[⟨(i, true), true⟩], [⟨(i, false), true⟩]]

/-- **The reduction from 3-SAT, as an instance of the verifier's problem, and its size (Section 4).** Some public gate
serves every task of `satTasks n` and stops every clause route exactly when the formula is satisfiable; and the
instance has `2n + Σ|C|` visits, at most `2n + 3m` for `m` clauses of at most three literals: linear in the formula. -/
theorem sat_reduction {n : ℕ} (clauses : List (List (Fin n × Bool))) :
    ((∃ g : Fin n × Bool → Bool, (∀ T ∈ satTasks n, ∃ r ∈ T, passes g r = true) ∧
        ∀ r ∈ clauses.map Gates.clauseRoute, passes g r = false) ↔
      ∃ σ : Fin n → Bool, ∀ C ∈ clauses, ∃ l ∈ C, σ l.1 = l.2) ∧
      ((satTasks n).map visits).sum + visits (clauses.map Gates.clauseRoute) = 2 * n + (clauses.map List.length).sum ∧
      ((∀ C ∈ clauses, C.length ≤ 3) →
        ((satTasks n).map visits).sum + visits (clauses.map Gates.clauseRoute) ≤ 2 * n + 3 * clauses.length) := by
  sorry

end

end Veil.EntryII
