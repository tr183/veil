/-
veil: removal on incrimination (notes/removal.md). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Removal.lean` repeats every definition and statement word for word.
An adversarial identity makes deliberate attempts. Each attempt may cause a harm, or be intercepted and end in a
finding that removes the identity and forfeits its deposit (a catch), or neither. The first part is about a process on
a finite alphabet of outcomes, as in `Ledger_Statements.lean` but self-contained: at each history (newest outcome
first) a real function `law h` gives the chance of each next outcome and may depend on everything seen, so the
adversary's choices are part of the outcome; that `law h` is nonnegative and, where needed, sums to one are premises
of the theorems. A step of the process is an attempt or a step in which the adversary waits. Two statements of the
first part, `race_ge` and `lives_le_mul`, are about real numbers and read the process's bounds. The names `raceReach`
and `firstHarm` differ from the ledger's `Reach` and `harmWithin` so that both files can be built together. The second
part is algebra on the quantities of the paper: the catch chance and its certified lower bound, the one-time charge,
the common level with removal, and the limits on the removal chance (panels, evidence, the honest window).
-/
import Mathlib

open scoped BigOperators

namespace Veil

noncomputable section

variable {α : Type} [Fintype α]

/-- A history is reachable under the law `law` when each of its outcomes had positive chance given what came before
it. Histories list outcomes newest first. -/
def raceReach (law : List α → α → ℝ) : List α → Prop
  | [] => True
  | x :: h => raceReach law h ∧ 0 < law h x

/-- The chance, from history `h`, that the race ends in a harm within the next `n` steps (a step is an attempt, or a
step in which the adversary waits): `harm h x` says that the step which extends `h` by the outcome `x` causes a harm,
`caught h x` that it ends in a catch (removal). A harm ends the race with value `1`, a catch without a harm ends it
with value `0`, and otherwise the race goes on. -/
def raceHarm (law : List α → α → ℝ) (harm caught : List α → α → Bool) : ℕ → List α → ℝ
  | 0, _ => 0
  | n + 1, h => ∑ x, law h x * (if harm h x then 1 else if caught h x then 0
      else raceHarm law harm caught n (x :: h))

/-- The chance that the attempt after history `h` causes a harm. -/
def raceHarmNext (law : List α → α → ℝ) (harm : List α → α → Bool) (h : List α) : ℝ :=
  ∑ x, law h x * (if harm h x then 1 else 0)

/-- The chance that the attempt after history `h` ends in a catch without a harm. -/
def raceCatchNext (law : List α → α → ℝ) (harm caught : List α → α → Bool) (h : List α) : ℝ :=
  ∑ x, law h x * (if harm h x then 0 else if caught h x then 1 else 0)

/-- **The race bound (R1).** Let the law be nonnegative and sum to one at every history, let `η ≥ 0` and `κ > 0`,
and suppose that at every reachable history the next step's chance of a harm `H` and of a catch without a harm `C`
satisfy `κ·H ≤ η·C`; this holds when `H ≤ η` and `C ≥ κ`, and also when the adversary waits (`H = C = 0`). Then from
every reachable history, the chance that the race ends in a harm within `n` steps is at most `η/(η + κ)`, for every
`n`. -/
theorem race_le (law : List α → α → ℝ) (harm caught : List α → α → Bool) (η κ : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hratio : ∀ h, raceReach law h →
      κ * raceHarmNext law harm h ≤ η * raceCatchNext law harm caught h) :
    ∀ n h, raceReach law h → raceHarm law harm caught n h ≤ η / (η + κ) := by
  sorry

/-- **The race bound is tight when catches are summable (R1, converse).** For attempts that each cause a harm with
chance `η ≥ 0` and end in a catch with chance `κ i ≥ 0` (the `i`-th attempt), with `η + κ i ≤ 1`, the chance of a harm
before a catch within `T` attempts is at least `1 − (1 − η)^T − (κ 0 + … + κ (T − 1))`. (A consequence not stated
here: if `η > 0` and the catch chances sum to at most `K`, the adversary harms with chance at least `1 − K` in the
long run.) -/
theorem race_ge (η : ℝ) (κ : ℕ → ℝ) (T : ℕ) (hη : 0 ≤ η) (hκ : ∀ i, 0 ≤ κ i) (hsum : ∀ i, η + κ i ≤ 1) :
    1 - (1 - η) ^ T - ∑ i ∈ Finset.range T, κ i ≤
      ∑ t ∈ Finset.range T, η * ∏ i ∈ Finset.range t, (1 - η - κ i) := by
  sorry

/-- The chance, from history `h`, that a harm occurs before the `M`-th catch within the next `n` steps, when each
catch takes one of `M` lives and the steps go on, one at a time, until the lives are gone. -/
def livesHarm (law : List α → α → ℝ) (harm caught : List α → α → Bool) : ℕ → ℕ → List α → ℝ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | M + 1, n + 1, h => ∑ x, law h x * (if harm h x then 1
      else if caught h x then livesHarm law harm caught M n (x :: h)
      else livesHarm law harm caught (M + 1) n (x :: h))

/-- **Lives one after another (R2a).** Under the premises of `race_le`, from every reachable history the chance of a
harm before the `M`-th catch, within any number of steps, is at most `1 − (κ/(η + κ))^M`. -/
theorem lives_le (law : List α → α → ℝ) (harm caught : List α → α → Bool) (η κ : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hratio : ∀ h, raceReach law h →
      κ * raceHarmNext law harm h ≤ η * raceCatchNext law harm caught h) :
    ∀ M n h, raceReach law h → livesHarm law harm caught M n h ≤ 1 - (κ / (η + κ)) ^ M := by
  sorry

/-- **The lives bound is at most `M` races (R2a).** For `η ≥ 0`, `κ > 0` and every natural `M`,
`1 − (κ/(η + κ))^M ≤ M·η/(η + κ)`. -/
theorem lives_le_mul (η κ : ℝ) (M : ℕ) (hη : 0 ≤ η) (hκ : 0 < κ) :
    1 - (κ / (η + κ)) ^ M ≤ M * (η / (η + κ)) := by
  sorry

/-- The expected total, over the next `n` rounds from history `h`, of a quantity `f h x` earned in the round that
extends `h` by the outcome `x`. -/
def expTotal (law : List α → α → ℝ) (f : List α → α → ℝ) : ℕ → List α → ℝ
  | 0, _ => 0
  | n + 1, h => ∑ x, law h x * (f h x + expTotal law f n (x :: h))

/-- **Expected harms against expected catches (R2b).** Let the law be nonnegative at every history, and let
`nh h x` and `nc h x` be real quantities of the round that extends `h` by `x` (in use, its numbers of harms and of
catches, all the attempts of a round together, which may be correlated). If at every reachable history
`κ·∑ law·nh ≤ η·∑ law·nc` for the next round (the round's expected harms and catches, when the law sums to one), then
from every reachable history `κ·expTotal nh ≤ η·expTotal nc` over the next `n` rounds. -/
theorem expTotal_ratio_le (law : List α → α → ℝ) (nh nc : List α → α → ℝ) (η κ : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x)
    (hratio : ∀ h, raceReach law h → κ * ∑ x, law h x * nh h x ≤ η * ∑ x, law h x * nc h x) :
    ∀ n h, raceReach law h → κ * expTotal law nh n h ≤ η * expTotal law nc n h := by
  sorry

/-- The catches counted along a history: the sum of `nc` over its rounds. -/
def catchesAlong (nc : List α → α → ℝ) : List α → ℝ
  | [] => 0
  | x :: h => catchesAlong nc h + nc h x

/-- **Catches are limited by the lives (R2b).** If the catches along every reachable history are at most `M` (each
catch forfeits a deposit, and the adversary can lose at most `M` of them), then from every reachable history the
expected catches within `n` rounds are at most `M` less the catches already counted. -/
theorem catches_le_lives (law : List α → α → ℝ) (nc : List α → α → ℝ) (M : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1)
    (hM : ∀ h, raceReach law h → catchesAlong nc h ≤ M) :
    ∀ n h, raceReach law h → expTotal law nc n h ≤ M - catchesAlong nc h := by
  sorry

/-- The chance, from history `h`, that a harm occurs in one of the next `n` rounds; the first harm ends the count. -/
def firstHarm (law : List α → α → ℝ) (harm : List α → α → Bool) : ℕ → List α → ℝ
  | 0, _ => 0
  | n + 1, h => ∑ x, law h x * (if harm h x then 1 else firstHarm law harm n (x :: h))

/-- **A harm's chance is at most the expected number of harms.** If the law is nonnegative at every history,
`nh ≥ 0`, and `nh h x ≥ 1` whenever the round `x` after `h` contains a harm, then the chance of a harm within `n`
rounds is at most the expected value of `nh` summed over them. -/
theorem firstHarm_le_expTotal (law : List α → α → ℝ) (harm : List α → α → Bool) (nh : List α → α → ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm h x = true → 1 ≤ nh h x) :
    ∀ n h, firstHarm law harm n h ≤ expTotal law nh n h := by
  sorry

/-- **Removal against priced identities, any concurrency (R2b).** Let the law be nonnegative and sum to one at every
history, and let `η ≥ 0` and `κ > 0`. Count harms `nh ≥ 0` and catches `nc` round by round, with `nh ≥ 1` on every
round that contains a harm; suppose that at every reachable
history `κ·E[harms of the next round] ≤ η·E[catches of the next round]`, and that the catches along every reachable
history are at most `M` (the deposits the adversary can lose). Then the chance of a harm within `n` rounds from the
start is at most `(η/κ)·M`, for every `n`. -/
theorem harm_le_lives (law : List α → α → ℝ) (harm : List α → α → Bool) (nh nc : List α → α → ℝ) (η κ M : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm h x = true → 1 ≤ nh h x)
    (hratio : ∀ h, raceReach law h → κ * ∑ x, law h x * nh h x ≤ η * ∑ x, law h x * nc h x)
    (hM : ∀ h, raceReach law h → catchesAlong nc h ≤ M) (n : ℕ) :
    firstHarm law harm n [] ≤ η / κ * M := by
  sorry

/-- **Upper bounds on the floors give a lower bound on the catch (R2c).** The chance that an attempt is intercepted
and ends in removal is `(1 − s)(1 − ρ^k)·r`: not blind (`1 − s`), stopped by one of `k` authorizers (`1 − ρ^k`), and
found against (`r ≥ 0`). It falls as the blind-round chance `s` and the single authorizer's pass chance `ρ` rise. So
certified upper bounds `s' ≥ s` and `ρ' ≥ ρ` (with `s' ≤ 1`, `0 ≤ ρ`, `ρ' ≤ 1`) give a lower bound on the catch. -/
theorem catch_antitone (s s' ρ ρ' r : ℝ) (k : ℕ) (hs : s ≤ s') (hs1 : s' ≤ 1) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρ')
    (hρ1 : ρ' ≤ 1) (hr : 0 ≤ r) :
    (1 - s') * (1 - ρ' ^ k) * r ≤ (1 - s) * (1 - ρ ^ k) * r := by
  sorry

/-- **The one-time charge and the cap it allows (R5).** With `c = γ·ῑ > 0` the deliberate hazard per unit of exposure
and `κ > 0` the catch chance, an identity at exposure `θ ≥ 0` harms before removal with chance at most
`c·θ/(c·θ + κ)`; `M` lives cost `M` times that. For `0 ≤ L < M`, the charge stays within `L` exactly when
`θ ≤ L·κ/(c·(M − L))`. -/
theorem once_cap_iff (M L c κ θ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hθ : 0 ≤ θ) (hL : 0 ≤ L) (hLM : L < M) :
    M * (c * θ / (c * θ + κ)) ≤ L ↔ θ ≤ L * κ / (c * (M - L)) := by
  sorry

/-- **The common level with removal is affordable (R8).** Over `T ≥ 0` rounds whose per-round hazard per unit of the
common level is `DR ≥ 0` (the non-deliberate hazard, the free channels, the parties past their trial caps), and with
`M ≥ 0` lives charged once at `c·ℓ/(c·ℓ + κ)` each, where `c > 0` and `κ > 0`, the level `ℓ = L/(T·DR + M·c/κ)` spends
at most `L ≥ 0`. -/
theorem removal_level_feasible (L T DR c κ M : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T) (hDR : 0 ≤ DR) (hc : 0 < c)
    (hκ : 0 < κ) (hM : 0 ≤ M) :
    T * DR * (L / (T * DR + M * c / κ)) +
        M * (c * (L / (T * DR + M * c / κ)) / (c * (L / (T * DR + M * c / κ)) + κ)) ≤ L := by
  sorry

/-- **When removal raises the common level (R8).** Without removal, the `mP > 0` priced adversarial units are charged
`c·mP` per unit of the level in every one of `T > 0` rounds, so the level is `L/(T·(DR + c·mP))`; with removal they
are charged once, as in `removal_level_feasible`, for `M > 0` lives. For `L > 0`, `c > 0`, `κ > 0` and `DR ≥ 0`, the
level with removal is at least the level without it exactly when `M ≤ T·mP·κ`. -/
theorem removal_level_ge_iff (L T DR c κ M mP : ℝ) (hL : 0 < L) (hT : 0 < T) (hDR : 0 ≤ DR) (hc : 0 < c)
    (hκ : 0 < κ) (hM : 0 < M) (hmP : 0 < mP) :
    L / (T * (DR + c * mP)) ≤ L / (T * DR + M * c / κ) ↔ M ≤ T * mP * κ := by
  sorry

/-- **Removal never costs more than its one-time charge (R9).** Let the per-round hazard per unit of the common level
be `D0` without removal and `DR` with it, with `0 < DR ≤ D0` (parties past their trial caps are charged as before, so
removal only removes terms), and let removal take `L1` with `0 ≤ L1 ≤ L` from the allowance `L > 0` once, before
`T > 0` rounds. Then the level with removal, `(L − L1)/(T·DR)`, is at least `(1 − L1/L)` times the level without
it, `L/(T·D0)`. -/
theorem removal_never_worse (L L1 T DR D0 : ℝ) (hL : 0 < L) (hL1 : 0 ≤ L1) (hL1L : L1 ≤ L) (hT : 0 < T)
    (hDR : 0 < DR) (hD : DR ≤ D0) :
    (1 - L1 / L) * (L / (T * D0)) ≤ (L - L1) / (T * DR) := by
  sorry

/-- **Unanimous panels lose power as the charge falls (R3).** A panel of `k` judges finds against a party only if
all of them do; each wrongly finds against an honest party with chance `qJ ∈ (0, 1)` and finds against a guilty one
with chance `πJ ∈ (0, 1)`, independently. If the panel meets the charge `w ≥ 0` (`qJ^k ≤ w`), its power `πJ^k` is at
most `w^a` with `a = log πJ / log qJ`. (Remarks not stated here: `a > 0`, since both logarithms are negative, so as
V4's charges fall, the power of the panels that meet them falls to `0`.) -/
theorem unanimity_power_le (qJ πJ w : ℝ) (k : ℕ) (hq0 : 0 < qJ) (hq1 : qJ < 1) (hπ0 : 0 < πJ) (hπ1 : πJ < 1)
    (hw : 0 ≤ w) (hk : qJ ^ k ≤ w) :
    πJ ^ k ≤ w ^ (Real.log πJ / Real.log qJ) := by
  sorry

/-- **No rule finds more than the evidence allows (R3).** Let an intercepted attempt and an honest refusal give
observations in a finite set with chances `pA` and `pH`, and let every observation have `pA o ≤ Λ·pH o` (likelihood
ratio at most `Λ`). Every rule that finds against with chance `φ o ≥ 0` on observation `o` has power on the attempt at
most `Λ` times its chance of a wrongful finding on the honest refusal. -/
theorem power_le_of_ratio {O : Type} [Fintype O] (pA pH φ : O → ℝ) (Λ : ℝ) (hφ0 : ∀ o, 0 ≤ φ o)
    (hratio : ∀ o, pA o ≤ Λ * pH o) :
    ∑ o, φ o * pA o ≤ Λ * ∑ o, φ o * pH o := by
  sorry

/-- **Summed power is limited by the wrongful-finding budget (R3).** If the power at a party's `j`-th trial is at
most `Λ ≥ 0` times the wrongful chance at that trial, for each of its first `J` trials, and the wrongful chances of
those `J` trials sum to at most `εW` (V4), then their powers sum to at most `Λ·εW`. -/
theorem summed_power_le (r w : ℕ → ℝ) (Λ εW : ℝ) (J : ℕ) (hΛ : 0 ≤ Λ) (hr : ∀ j < J, r j ≤ Λ * w j)
    (hw : ∑ j ∈ Finset.range J, w j ≤ εW) :
    ∑ j ∈ Finset.range J, r j ≤ Λ * εW := by
  sorry

/-- **Removal chance against the honest window (R3).** If every refusal is referred to trial with chance `π`, an
honest party is refused with chance `ψ` a round, each of its trials costs at least `sJ` of its wrongful-finding budget,
and that budget `εW` is kept over `W` rounds (`π·ψ·sJ·W ≤ εW`), then the removal chance `r = π·g` of an intercepted
attempt (with panel power `g ≥ 0`) satisfies `r·W·ψ·sJ ≤ g·εW`. -/
theorem window_tradeoff (π g ψ sJ εW W : ℝ) (hg : 0 ≤ g) (hW : π * ψ * sJ * W ≤ εW) :
    π * g * W * ψ * sJ ≤ g * εW := by
  sorry

end

end Veil
