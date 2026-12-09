/-
veil: release 47, Sections 1, 12 and 13 of the paper (Introduction; Building the bottleneck; Attacks through the
defenses) in Lean. PROOFS, 9 December 2026.
The statements are those of statements/Building_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Veil.Effects
import Veil.Rule
import Veil.Horizon
import Veil.Streamline
import Veil.Ancestry
import Veil.Levers
import Veil.InBrief
import Veil.KernelCases

/-!
# Veil.Building: Sections 1, 12 and 13 of the paper, release 47

Claims of Section 1 ("Introduction"), Section 12 ("Building the bottleneck") and Section 13 ("Attacks through the
defenses") that no earlier release states. Section 1: the slot example, its three cases and the switch at `8%`
(`slot_rows`, `slot_switch`). Section 12, the registry's signed time: a count at least `27/40` of real time adds under
half the interval (`lapse_margin_le`, `lapse_readings`, `signed_lapse_half`); the lapse rule can stop a chip before its
term (`lapse_stops_early`); answers chained across servers that break causal order expose a wrong time
(`chained_answers_expose`). Item 1, a class closed because a bound failed: withdrawing service never raises the
certified term exactly when `λ ≤ ῑ`, while the true term can rise (`closing_term_iff`,
`closing_certified_falls_true_rises`, `worked_closing`). The kernel's trusted base: a settlement that names its own
loss, accepted from the party, keeps every invariant (`own_settlement_accepted`), and the partition of channels
excludes it (`partition_keeps_cases`, `own_settlement_refused`, `partitioned_keeps_invariants`). Views: a fork at `2Q − N`
seats (`fork_at_thirty_four`). Step-downs: the serving and refusing conditions of Proposition 10.7(c) at `λ_A = 0.04` and
`0.005` (`stepdown_conditions`, `stepdown_served`, `stepdown_refused`). Standbys meet a date four rounds out, not three
(`standby_date`). Seats rebuilt before they fail: each round brings `34` compromised seats with chance at least
`p^34`, so a capture comes with chance one (`capture_round_floor`, `capture_with_chance_one`). A floor promised to a
person: three misses in a row at most `1/1000` by the chain rule (`missRun_le`, `three_misses`). Changes to the rules:
a cycle needs at least four versions under a quorum of `67` of `100` (`cycle_bound`, `cycle_needs_four`). Section 13,
review under a flood: the arrival curve from quotas by party (`arrival_by_party`, `flood_by_party`), and the backlog
bound `66` and the wait are attained (`flood_attained`).
-/

open scoped BigOperators

namespace Veil.Building

open Veil

/-! ## A choice the ledger cannot make (Section 1) -/

/-- Expected wrong outcomes per request when the slot serves request A: A ends wrong with chance `1/100`, and B,
refused, ends wrong elsewhere with chance `r`; the two requests are averaged. -/
def serveA (r : ℚ) : ℚ := (1 / 100 + r) / 2

/-- Expected wrong outcomes per request when the slot serves request B: B ends wrong with chance `9/100`, and A,
refused, has a safe alternative. -/
def serveB : ℚ := (9 / 100 + 0) / 2

/-- Expected wrong outcomes per request under a fair lottery for the slot: the average of serving A and serving B. -/
def lottery (r : ℚ) : ℚ := (serveA r + serveB) / 2

/-- If a refused B never ends wrong, serving A gives `0.5%` expected wrong outcomes per request, a lottery `2.5%`, and
serving B `4.5%`; at `8%` the three tie at `4.5%`; at `12%` serving A gives `6.5%` and the lottery `5.5%` (Section 1,
"A choice the ledger cannot make"). -/
theorem slot_rows :
    (serveA 0 = 1 / 200 ∧ lottery 0 = 1 / 40 ∧ serveB = 9 / 200) ∧
    (serveA (8 / 100) = 9 / 200 ∧ lottery (8 / 100) = 9 / 200) ∧
    (serveA (12 / 100) = 13 / 200 ∧ lottery (12 / 100) = 11 / 200) := by
  simp only [serveA, serveB, lottery]
  norm_num

/-- Serving A has fewer expected wrong outcomes than serving B exactly when B's fallback ends wrong with chance below
`8%`, and more exactly when above, so whoever lets that fallback decay past `8%` takes the slot from A while every
input is measured correctly (Section 1, "A choice the ledger cannot make"). -/
theorem slot_switch (r : ℚ) : (serveA r < serveB ↔ r < 8 / 100) ∧ (serveB < serveA r ↔ 8 / 100 < r) := by
  simp only [serveA, serveB]
  constructor <;> constructor <;> intro h <;> linarith

/-! ## The registry: signed time (Section 12) -/

/-- With a count that runs at least at `27/40` of real time (a clock `32.5%` slow), the lapse's margin `I(1/r − 1)` is
at most `13/27` of the interval `I`, which is under half of it (Section 12, "The registry"). -/
theorem lapse_margin_le (r I : ℝ) (hr : 27 / 40 ≤ r) (hI : 0 ≤ I) :
    I * (1 / r - 1) ≤ I * (13 / 27) ∧ (13 / 27 : ℝ) < 1 / 2 := by
  refine ⟨mul_le_mul_of_nonneg_left ?_ hI, by norm_num⟩
  have h1 : 1 / r ≤ 40 / 27 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- The three readings of a clock `32.5%` slow (a count at `1 − 0.325`, at `1/1.15²`, and at `0.85²` of real time) give
margins of `13/27`, `129/400` and `111/289` of the interval, each under half (Section 12, "The registry";
`examples/clock_lapse.py`). -/
theorem lapse_readings :
    (1 : ℚ) / (27 / 40) - 1 = 13 / 27 ∧ (1 : ℚ) / (400 / 529) - 1 = 129 / 400 ∧
      (1 : ℚ) / (289 / 400) - 1 = 111 / 289 ∧ (13 / 27 : ℚ) < 1 / 2 ∧ (129 / 400 : ℚ) < 1 / 2 ∧
      (111 / 289 : ℚ) < 1 / 2 ∧ (1 : ℚ) - 325 / 1000 = 27 / 40 ∧ 1 / (115 / 100 : ℚ) ^ 2 = 400 / 529 ∧
      (85 / 100 : ℚ) ^ 2 = 289 / 400 := by
  norm_num

/-- With more than `f` answers, at most `f` of them from faulty servers, and a count that runs at least at `27/40` of
real time, every use the chip permits comes before `E + 2R + I/2`, the margin for a slowed clock being under half the
interval (Section 12, "The registry", from `Veil.InBrief.signed_time_lapse_servers`). -/
theorem signed_lapse_half {ι : Type*} (A F : Finset ι) (f : ℕ) (hA : f < A.card) (hF : F.card ≤ f)
    (M ρ σ : ι → ℝ) (R L t₀ E I r : ℝ) (c : ℝ → ℝ) (hρ : ∀ j ∈ A, ρ j ≤ R) (hL : ∀ j ∈ A, M j - ρ j ≤ L)
    (hhon : ∀ j ∈ A, j ∉ F → t₀ ≤ σ j ∧ σ j ≤ M j + ρ j) (hr : 27 / 40 ≤ r) (hr1 : r ≤ 1) (hI : 0 ≤ I)
    (hc : ∀ t, t₀ ≤ t → r * (t - t₀) ≤ c t) (t : ℝ) (ht : t₀ ≤ t) (huse : L + c t < E ∧ c t < I) :
    t < E + 2 * R + I / 2 := by
  have h1 := Veil.InBrief.signed_time_lapse_servers A F f hA hF M ρ σ R L t₀ E I r c hρ hL hhon
    (by linarith) hr1 hc t ht huse
  have h2 := (lapse_margin_le r I hr hI).1
  linarith

/-- The lapse rule can stop a chip before its term: with `E = 100`, the nonce sent at `90`, and an honest answer
signed at `96` with `M = 96` and `R = 1`, the chip goes by `L = 95`, reads `95 + 6 = 101` at `96` on a count from the
nonce, and permits no use from then on, though `96 < 100` (Section 12, "The registry"). -/
theorem lapse_stops_early :
    ((90 : ℝ) ≤ 96 ∧ (96 : ℝ) - 1 ≤ 96 ∧ (96 : ℝ) ≤ 96 + 1) ∧ (96 - 1 : ℝ) + (96 - 90) = 101 ∧
      (∀ t : ℝ, 96 ≤ t → ¬ ((96 - 1 : ℝ) + (t - 90) < 100)) ∧ (96 : ℝ) < 100 := by
  refine ⟨by norm_num, by norm_num, fun t ht h => ?_, by norm_num⟩
  linarith

/-- Two answers chained across servers, the second's nonce made from the first answer so that it is signed no
earlier, cannot both have their signing times within their signed intervals when the second interval ends before the
first begins: one of them sent a wrong time (Section 12, "The registry"). -/
theorem chained_answers_expose (σ₁ σ₂ M₁ M₂ R₁ R₂ : ℝ) (hσ : σ₁ ≤ σ₂) (hbreak : M₂ + R₂ < M₁ - R₁) :
    ¬ ((M₁ - R₁ ≤ σ₁ ∧ σ₁ ≤ M₁ + R₁) ∧ (M₂ - R₂ ≤ σ₂ ∧ σ₂ ≤ M₂ + R₂)) := by
  rintro ⟨⟨h1, -⟩, ⟨-, h2⟩⟩
  linarith

/-! ## A class closed because a bound failed (Section 12, item 1) -/

/-- The deliberate term `γ(ι e + λ(D − e))` of a party served `e` of its demand `D`, with escape chance `ι` inside,
chance `λ` that refused work runs outside, and potency `γ` on either route. -/
def deliberateTerm (γ ι lam D e : ℝ) : ℝ := γ * (ι * e + lam * (D - e))

/-- (helper) Lowering service from `e` to `e'` changes the deliberate term by `(λ − ι)·γ(e − e')`. -/
theorem deliberateTerm_sub (γ ι lam D e e' : ℝ) :
    deliberateTerm γ ι lam D e' - deliberateTerm γ ι lam D e = (lam - ι) * (γ * (e - e')) := by
  unfold deliberateTerm
  ring

/-- With `γ > 0`, withdrawing service from `e` to `e' < e` never raises the deliberate term exactly when `λ ≤ ι`; with
`ῑ = 1` for a closed class it never raises the certified term (Section 12, item 1; Proposition 10.7(c)). -/
theorem closing_term_iff (γ ι lam D e e' : ℝ) (hγ : 0 < γ) (he : e' < e) :
    deliberateTerm γ ι lam D e' ≤ deliberateTerm γ ι lam D e ↔ lam ≤ ι := by
  have key := deliberateTerm_sub γ ι lam D e e'
  have hpos : 0 < γ * (e - e') := mul_pos hγ (sub_pos.mpr he)
  constructor
  · intro hle
    by_contra hlt
    have : 0 < (lam - ι) * (γ * (e - e')) := mul_pos (sub_pos.mpr (not_le.mp hlt)) hpos
    linarith
  · intro hle
    have : (lam - ι) * (γ * (e - e')) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hpos.le
    linarith

/-- With `γ > 0`, withdrawing service from `e` to `e' < e` under `λ ≤ ῑ` never raises the certified term, while if the
true escape chance inside is below `λ` it strictly raises the term at the true inputs, so the certificate's direction
does not carry to the true hazard (Section 12, item 1). -/
theorem closing_certified_falls_true_rises (γ ιc ιt lam D e e' : ℝ) (hγ : 0 < γ) (he : e' < e) (hc : lam ≤ ιc)
    (ht : ιt < lam) :
    deliberateTerm γ ιc lam D e' ≤ deliberateTerm γ ιc lam D e ∧
      deliberateTerm γ ιt lam D e < deliberateTerm γ ιt lam D e' := by
  refine ⟨(closing_term_iff γ ιc lam D e e' hγ he).mpr hc, ?_⟩
  have h := (closing_term_iff γ ιt lam D e e' hγ he).not.mpr (not_le.mpr ht)
  exact not_le.mp h

/-- The worked closing: with potency `1/10`, demand `1` and a chance `1/2` that refused work runs outside, the
certified term falls from `1/10` (served, at `ῑ = 1`) to `1/20` (refused), while at the true escape chance `1/100` the
chance of a harm rises from `1/1000` to `1/20` (Section 12, item 1; `examples/scope_checks.py`, part C). -/
theorem worked_closing :
    deliberateTerm (1 / 10) 1 (1 / 2) 1 1 = 1 / 10 ∧ deliberateTerm (1 / 10) 1 (1 / 2) 1 0 = 1 / 20 ∧
      deliberateTerm (1 / 10) (1 / 100) (1 / 2) 1 1 = 1 / 1000 ∧
      deliberateTerm (1 / 10) (1 / 100) (1 / 2) 1 0 = 1 / 20 := by
  simp only [deliberateTerm]
  norm_num

/-! ## The kernel's trusted base: a party's own channel (Section 12) -/

/-- Who sent an event to the kernel: the one authenticated sender, or the channel of party `p`. -/
inductive Sender (n : ℕ) where
  | authenticated
  | party (p : Fin n)

/-- The events party `p`'s own channel may send: its own request for work (an admission for `p`) and its own exit. -/
def partyMay {n : ℕ} (p : Fin n) : Veil.KernelCases.Event n → Bool
  | .admit q _ => decide (q = p)
  | .exit q => decide (q = p)
  | _ => false

/-- A kernel that ignores who sent an event: every event, from any channel, goes to `Veil.KernelCases.step`. -/
def stepAny {n : ℕ} (P : Veil.KernelCases.Params n) (s : Veil.KernelCases.State n) (_snd : Sender n)
    (e : Veil.KernelCases.Event n) : Option (Veil.KernelCases.State n) :=
  Veil.KernelCases.step P s e

/-- A kernel that keeps the partition: an event from party `p`'s channel is refused unless it is `p`'s own request
for work or its exit; the authenticated sender's events go to `Veil.KernelCases.step`. -/
def stepPartitioned {n : ℕ} (P : Veil.KernelCases.Params n) (s : Veil.KernelCases.State n) :
    Sender n → Veil.KernelCases.Event n → Option (Veil.KernelCases.State n)
  | .authenticated, e => Veil.KernelCases.step P s e
  | .party p, e => if partyMay p e then Veil.KernelCases.step P s e else none

/-- A settlement that names its own loss, accepted from the party, closes a live obligation while every invariant of
the accounts still holds: a kernel that ignores the channel accepts party `p`'s own resolution of its outstanding case
`k`, the case is closed, the invariant holds and the allowance and what was allotted are unchanged, and if `k` was
`p`'s only case `p` may then exit (Section 12, the kernel's trusted base). -/
theorem own_settlement_accepted {n : ℕ} (P : Veil.KernelCases.Params n) (s : Veil.KernelCases.State n) (p : Fin n)
    (k : ℕ) (hI : Veil.KernelCases.Inv P s) (hk : k ∈ s.cases p) :
    ∃ s', stepAny P s (.party p) (.resolve p k) = some s' ∧ k ∉ s'.cases p ∧ Veil.KernelCases.Inv P s' ∧
      s'.remaining = s.remaining ∧ s'.spent = s.spent ∧
      (s.cases p = {k} → Veil.KernelCases.step P s' (.exit p) ≠ none) := by
  refine ⟨{ s with cases := Function.update s.cases p ((s.cases p).erase k) }, ?_, ?_, hI, rfl, rfl, ?_⟩
  · simp [stepAny, Veil.KernelCases.step, hk]
  · simp
  · intro hone
    simp [Veil.KernelCases.step, hone]

/-- Under the kernel that keeps the partition, no event from a party's own channel changes any party's outstanding
cases, the allowance, or what was allotted, so no party closes what it opened (Section 12, the kernel's trusted
base). -/
theorem partition_keeps_cases {n : ℕ} (P : Veil.KernelCases.Params n) (s s' : Veil.KernelCases.State n) (p : Fin n)
    (e : Veil.KernelCases.Event n) (h : stepPartitioned P s (.party p) e = some s') :
    s'.cases = s.cases ∧ s'.remaining = s.remaining ∧ s'.spent = s.spent := by
  simp only [stepPartitioned] at h
  split_ifs at h with hmay
  cases e with
  | newRound _ _ _ => simp [partyMay] at hmay
  | admit _ _ =>
    simp only [Veil.KernelCases.step] at h
    split_ifs at h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  | refer _ _ => simp [partyMay] at hmay
  | resolve _ _ => simp [partyMay] at hmay
  | exit _ =>
    simp only [Veil.KernelCases.step] at h
    split_ifs at h
    cases h
    exact ⟨rfl, rfl, rfl⟩

/-- The partitioned kernel refuses a resolution sent from any party's own channel and accepts the same resolution from
the authenticated sender exactly as `Veil.KernelCases.step` does (Section 12, the kernel's trusted base). -/
theorem own_settlement_refused {n : ℕ} (P : Veil.KernelCases.Params n) (s : Veil.KernelCases.State n) (p q : Fin n)
    (k : ℕ) :
    stepPartitioned P s (.party p) (.resolve q k) = none ∧
      stepPartitioned P s .authenticated (.resolve q k) = Veil.KernelCases.step P s (.resolve q k) := by
  simp [stepPartitioned, partyMay]

/-- Every event the partitioned kernel accepts keeps the kernel's invariant and its conservation of the allowance, as
`Veil.KernelCases.step_inv` and `step_conserves` state for the kernel (Section 12, the kernel's trusted base). -/
theorem partitioned_keeps_invariants {n : ℕ} (P : Veil.KernelCases.Params n) (s s' : Veil.KernelCases.State n)
    (snd : Sender n) (e : Veil.KernelCases.Event n) (hI : Veil.KernelCases.Inv P s)
    (h : stepPartitioned P s snd e = some s') :
    Veil.KernelCases.Inv P s' ∧ s'.remaining + s'.spent = s.remaining + s.spent ∧ s'.remaining ≤ s.remaining := by
  have hs : Veil.KernelCases.step P s e = some s' := by
    cases snd with
    | authenticated => exact h
    | party p =>
      simp only [stepPartitioned] at h
      split_ifs at h
      exact h
  exact ⟨Veil.KernelCases.step_inv P s s' e hI hs, Veil.KernelCases.step_conserves P s s' e hs⟩

/-! ## Views checked where they are used (Section 12) -/

/-- From `2Q − N` seats on a fork can be signed: at `N = 100` and `Q = 67` two conflicting states each signed by `67`
seats can share exactly `34` signers, so the bound of `Veil.Panels3.double_signers_ge` is attained (Section 12, "Every
function that could be captured"). -/
theorem fork_at_thirty_four :
    ∃ A B : Finset (Fin 100), 67 ≤ A.card ∧ 67 ≤ B.card ∧ (A ∩ B).card = 34 := by
  refine ⟨Finset.univ.filter (fun i : Fin 100 => i.val < 67), Finset.univ.filter (fun i : Fin 100 => 33 ≤ i.val),
    ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-! ## A step-down in a least plan (Section 12, after Proposition 12.14) -/

/-- (helper) The certified escape chance `ῑ_k = s + (1 − s)ρ_A^k` of the worked round of Section 10 with `k`
authorizers (`Veil.ThreeLinesII.iotaK`) is above the blind-round floor `s = 1/100`. -/
theorem iotaK_gt (k : ℕ) : 1 / 100 < Veil.ThreeLinesII.iotaK k := by
  unfold Veil.ThreeLinesII.iotaK
  have h : 0 < (1 - 1 / 100 : ℝ) * (77 / 500) ^ k := mul_pos (by norm_num) (pow_pos (by norm_num) k)
  linarith

/-- Against an adversary with `λ_A = 0.04` and `u° = 10⁻³`, four authorizers meet Proposition 10.7(c)'s condition for
serving at the worst record `u = 10⁻⁵` (`ῑ ≤ λ` and `u < λ u°`), while against one with `λ_A = 0.005`, below the
blind-round floor, no number of authorizers does, and its condition for refusing holds (Section 12, after Proposition
12.14). -/
theorem stepdown_conditions :
    (Veil.ThreeLinesII.iotaK 4 ≤ 4 / 100 ∧ (1 / 10 ^ 5 : ℝ) < 4 / 100 * (1 / 10 ^ 3)) ∧
      (∀ k, ¬ Veil.ThreeLinesII.iotaK k ≤ 5 / 1000) ∧ (∀ k, (5 / 1000 : ℝ) ≤ Veil.ThreeLinesII.iotaK k) ∧
      (5 / 1000 : ℝ) * (1 / 10 ^ 3) < 1 / 10 ^ 5 := by
  refine ⟨⟨?_, by norm_num⟩, fun k h => ?_, fun k => ?_, by norm_num⟩
  · unfold Veil.ThreeLinesII.iotaK
    norm_num
  · have := iotaK_gt k
    linarith
  · have := iotaK_gt k
    linarith

/-- In a round whose certified escape chance is that of four authorizers, a party with `λ = 0.04`, `u° = 10⁻³` and the
worst record `u = 10⁻⁵` is served in full by every least plan of Proposition 10.7's hazard (Section 12, after
Proposition 12.14, from `Veil.Rule.least_serves_full`). -/
theorem stepdown_served {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g : ℝ) (hg : 0 ≤ g)
    (lam u uo D e : ι → ℝ) (q : ι) (hlam : lam q = 4 / 100) (huo : uo q = 1 / 10 ^ 3) (hu : u q = 1 / 10 ^ 5)
    (hleast : Veil.Rule.LeastPlan m g (Veil.ThreeLinesII.iotaK 4) lam u uo D e) : e q = D q := by
  have h := stepdown_conditions.1
  exact Veil.Rule.least_serves_full m g (Veil.ThreeLinesII.iotaK 4) lam u uo D e q hg
    (by rw [hlam]; exact h.1) (by rw [hu, hlam, huo]; exact h.2) hleast

/-- With any number `k` of authorizers, a party with `λ = 0.005`, `u° = 10⁻³` and the worst record `u = 10⁻⁵` is
refused by every least plan of Proposition 10.7's hazard, so only inert relief is available to it (Section 12, after
Proposition 12.14, from `Veil.Rule.least_refuses`). -/
theorem stepdown_refused {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g : ℝ) (hg : 0 ≤ g)
    (lam u uo D e : ι → ℝ) (q : ι) (k : ℕ) (hlam : lam q = 5 / 1000) (huo : uo q = 1 / 10 ^ 3)
    (hu : u q = 1 / 10 ^ 5) (hleast : Veil.Rule.LeastPlan m g (Veil.ThreeLinesII.iotaK k) lam u uo D e) :
    e q = 0 := by
  have h := stepdown_conditions
  exact Veil.Rule.least_refuses m g (Veil.ThreeLinesII.iotaK k) lam u uo D e q hg
    (by rw [hlam]; exact h.2.2.1 k) (by rw [hu, hlam, huo]; exact h.2.2.2) hleast

/-! ## Standbys and a useful date (Section 12, after Proposition 12.15) -/

/-- With a window of two rounds, a switch of one, and a decision of one, some trigger on the clock meets a useful date
four rounds out and none meets one three rounds out (Section 12, after Proposition 12.15, from
`Veil.Levers.clock_trigger_iff`). -/
theorem standby_date :
    (∃ tr, Veil.Levers.Discharges tr (2 + 1) 1 4) ∧ ¬ ∃ tr, Veil.Levers.Discharges tr (2 + 1) 1 3 := by
  refine ⟨(Veil.Levers.clock_trigger_iff _ _ _).mpr (by norm_num), fun h => ?_⟩
  have := (Veil.Levers.clock_trigger_iff _ _ _).mp h
  omega

/-! ## Seats rebuilt before they fail (Section 12) -/

/-- If each of `100` seats is compromised in a round with chance `p`, independently, then `34` or more are compromised
in that round with chance at least `p^34` (Section 12, "Seats rebuilt before they fail"). -/
theorem capture_round_floor (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 34 ≤ ∑ ω : Fin 100 → Bool, Veil.Effects.bernWeight (fun _ => p) ω *
      (if 34 ≤ (Finset.univ.filter (fun i => ω i = true)).card then 1 else 0) := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 100))) (n := 34) (by simp)
  set g : Fin 100 → Bool → ℝ := fun i b => if i ∈ S then (if b = true then 1 else 0) else 1 with hg
  have hprod : ∏ i : Fin 100, (p * g i true + (1 - p) * g i false) = p ^ 34 := by
    have e : ∀ i : Fin 100, (p * g i true + (1 - p) * g i false) = if i ∈ S then p else 1 := by
      intro i
      by_cases hi : i ∈ S <;> simp [hg, hi]
    rw [Finset.prod_congr rfl (fun i _ => e i), Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hS]
  have hle : ∀ ω : Fin 100 → Bool,
      ∏ i, g i (ω i) ≤ (if 34 ≤ (Finset.univ.filter (fun i => ω i = true)).card then 1 else 0) := by
    intro ω
    by_cases hall : ∀ i ∈ S, ω i = true
    · have hsub : S ⊆ Finset.univ.filter (fun i => ω i = true) := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i hi⟩
      have hcard : 34 ≤ (Finset.univ.filter (fun i => ω i = true)).card := by
        rw [← hS]
        exact Finset.card_le_card hsub
      rw [ite_eq_left hcard]
      apply Finset.prod_le_one₀
      · intro i _
        simp only [hg]
        split_ifs <;> norm_num
      · intro i _
        simp only [hg]
        split_ifs <;> norm_num
    · push Not at hall
      obtain ⟨i, hiS, hi⟩ := hall
      have h0 : ∏ j, g j (ω j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hg, hiS, hi])
      rw [h0]
      split_ifs <;> norm_num
  have hw : ∀ ω : Fin 100 → Bool, 0 ≤ Veil.Effects.bernWeight (fun _ => p) ω := by
    intro ω
    unfold Veil.Effects.bernWeight
    apply Finset.prod_nonneg
    intro i _
    dsimp only
    split_ifs <;> linarith
  calc p ^ 34 = ∑ ω : Fin 100 → Bool, Veil.Effects.bernWeight (fun _ => p) ω * ∏ i, g i (ω i) :=
        ((Veil.Effects.sum_bern_prod (fun _ => p) g).trans hprod).symm
    _ ≤ _ := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hle ω) (hw ω)

/-- With `p > 0` fixed, if every round, whatever came before, brings `34` compromised seats at once with chance at
least `p^34`, the chance `S t` that no such capture has come by round `t` falls below any `1 − L`, so over an
unbounded horizon a capture comes with chance one (Section 12, "Seats rebuilt before they fail"; Proposition 10.8(a),
from `Veil.harm_exceeds_budget`). -/
theorem capture_with_chance_one (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (S : ℕ → ℝ) (hS0 : S 0 ≤ 1)
    (hstep : ∀ t, S (t + 1) ≤ (1 - p ^ 34) * S t) (L : ℝ) (hL : L < 1) : ∃ t : ℕ, L < 1 - S t := by
  exact Veil.harm_exceeds_budget S (p ^ 34) L (pow_pos hp0 34) (pow_le_one₀ hp0.le hp1) hS0 hstep hL

/-! ## Service the kernel can check (Section 12) -/

/-- The chance, after the history `h`, that each of the next `k` windows misses: by the chain rule, the law of the next
window's outcome times, on a miss, the chance that the remaining `k − 1` windows miss after it. -/
noncomputable def missRun {α : Type} [Fintype α] (P : Veil.Process α) (miss : List α → α → Bool) :
    ℕ → List α → ℝ
  | 0, _ => 1
  | k + 1, h => ∑ x, P.law h x * (if miss h x then missRun P miss k (x :: h) else 0)

/-- If after every history the chance of a miss in the next window is at most `q`, then after any history the chance
that the next `k` windows all miss is at most `q^k`, by the chain rule with no independence asked (Section 12, "Service
the kernel can check"). -/
theorem missRun_le {α : Type} [Fintype α] (P : Veil.Process α) (miss : List α → α → Bool) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : ∀ h, Veil.harmNext P miss h ≤ q) : ∀ k h, missRun P miss k h ≤ q ^ k := by
  intro k
  induction k with
  | zero =>
    intro h
    simp [missRun]
  | succ k ih =>
    intro h
    calc missRun P miss (k + 1) h = ∑ x, P.law h x * (if miss h x then missRun P miss k (x :: h) else 0) := rfl
      _ ≤ ∑ x, P.law h x * (if miss h x then q ^ k else 0) := by
          apply Finset.sum_le_sum
          intro x _
          apply mul_le_mul_of_nonneg_left _ (P.nonneg h x)
          split_ifs
          · exact ih (x :: h)
          · exact le_rfl
      _ = q ^ k * Veil.harmNext P miss h := by
          unfold Veil.harmNext
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          split_ifs <;> ring
      _ ≤ q ^ k * q := mul_le_mul_of_nonneg_left (hq h) (pow_nonneg hq0 k)
      _ = q ^ (k + 1) := (pow_succ q k).symm

/-- If every outstanding request is served in each window with chance at least `9/10` given everything before, three
misses in a row have chance at most `1/1000` (Section 12, "Service the kernel can check"). -/
theorem three_misses {α : Type} [Fintype α] (P : Veil.Process α) (miss : List α → α → Bool)
    (hq : ∀ h, Veil.harmNext P miss h ≤ 1 / 10) (h : List α) : missRun P miss 3 h ≤ 1 / 1000 := by
  calc missRun P miss 3 h ≤ (1 / 10) ^ 3 := missRun_le P miss (1 / 10) (by norm_num) hq 3 h
    _ = 1 / 1000 := by norm_num

/-! ## Changes to the rules: cycles (Section 12) -/

/-- (helper) A ranking of the `k + 1` versions of a cycle does not agree with every step: at a version it ranks best,
the next version is not ranked above it. -/
theorem exists_step_disagrees {k : ℕ} (rank : Fin (k + 1) → ℕ) : ∃ i : Fin (k + 1), ¬ rank (i + 1) < rank i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ rank Finset.univ_nonempty
  exact ⟨i, fun h => absurd (hi (i + 1) (Finset.mem_univ _)) (not_le.mpr h)⟩

/-- If each of the `k + 1` steps of a cycle among `k + 1` versions (version `i` to version `i + 1`, the last to the
first) is approved by at least `Q` of `N` seats, each seat ranking the versions, then `Q(k + 1) ≤ Nk`: a ranking
agrees with at most `k` of the `k + 1` steps (Section 12, "Changes to the rules"). -/
theorem cycle_bound (N Q k : ℕ) (rank : Fin N → Fin (k + 1) → ℕ)
    (hstep : ∀ i : Fin (k + 1), Q ≤ (Finset.univ.filter (fun s => rank s (i + 1) < rank s i)).card) :
    Q * (k + 1) ≤ N * k := by
  have h1 : ∀ s : Fin N, (Finset.univ.filter (fun i : Fin (k + 1) => rank s (i + 1) < rank s i)).card ≤ k := by
    intro s
    obtain ⟨i, hi⟩ := exists_step_disagrees (rank s)
    have hss : Finset.univ.filter (fun i : Fin (k + 1) => rank s (i + 1) < rank s i) ⊂ Finset.univ :=
      Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ _, hi⟩
    have := Finset.card_lt_card hss
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  have h2 : ∑ i : Fin (k + 1), (Finset.univ.filter (fun s : Fin N => rank s (i + 1) < rank s i)).card =
      ∑ s : Fin N, (Finset.univ.filter (fun i : Fin (k + 1) => rank s (i + 1) < rank s i)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc Q * (k + 1) = ∑ _i : Fin (k + 1), Q := by simp [mul_comm]
    _ ≤ ∑ i : Fin (k + 1), (Finset.univ.filter (fun s : Fin N => rank s (i + 1) < rank s i)).card :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = ∑ s : Fin N, (Finset.univ.filter (fun i : Fin (k + 1) => rank s (i + 1) < rank s i)).card := h2
    _ ≤ ∑ _s : Fin N, k := Finset.sum_le_sum fun s _ => h1 s
    _ = N * k := by simp

/-- With a quorum of `67` of `100` seats on every step, a cycle needs at least four versions (Section 12, "Changes to
the rules"). -/
theorem cycle_needs_four (k : ℕ) (rank : Fin 100 → Fin (k + 1) → ℕ)
    (hstep : ∀ i : Fin (k + 1), 67 ≤ (Finset.univ.filter (fun s => rank s (i + 1) < rank s i)).card) :
    4 ≤ k + 1 := by
  have := cycle_bound 100 67 k rank hstep
  omega

/-! ## Review under a flood (Section 13) -/

/-- If each party's admitted work over every stretch of rounds is within its quota, a burst `b p` plus a rate `r p` a
round, then the work admitted to the honest parties `H` and to an adversary's `m` units `A` over any `x` rounds is at
most `Y₀ + Y₁x`, where `Y₀` and `Y₁` add the honest parties' bursts and rates to the sum of the `m` largest quotas
(Section 13, "Review under a flood"). -/
theorem arrival_by_party {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (H A : Finset ι)
    (hHA : Disjoint H A) (hA : A.card ≤ m) (adm : ι → ℕ → ℝ) (b r : ι → ℝ) (hb : ∀ p, 0 ≤ b p) (hr : ∀ p, 0 ≤ r p)
    (hquota : ∀ p s t, s ≤ t → ∑ j ∈ Finset.Ico s t, adm p j ≤ b p + r p * ((t : ℝ) - s)) (s t : ℕ) (hst : s ≤ t) :
    ∑ j ∈ Finset.Ico s t, ∑ p ∈ H ∪ A, adm p j ≤
      (∑ p ∈ H, b p + topSum m b) + (∑ p ∈ H, r p + topSum m r) * ((t : ℝ) - s) := by
  have hx : (0 : ℝ) ≤ (t : ℝ) - s := by
    have : (s : ℝ) ≤ t := by exact_mod_cast hst
    linarith
  have hAb := Veil.Ancestry.sum_le_topSum m hm b hb A hA
  have hAr := Veil.Ancestry.sum_le_topSum m hm r hr A hA
  calc ∑ j ∈ Finset.Ico s t, ∑ p ∈ H ∪ A, adm p j = ∑ p ∈ H ∪ A, ∑ j ∈ Finset.Ico s t, adm p j :=
        Finset.sum_comm
    _ = ∑ p ∈ H, ∑ j ∈ Finset.Ico s t, adm p j + ∑ p ∈ A, ∑ j ∈ Finset.Ico s t, adm p j :=
        Finset.sum_union hHA
    _ ≤ ∑ p ∈ H, (b p + r p * ((t : ℝ) - s)) + ∑ p ∈ A, (b p + r p * ((t : ℝ) - s)) :=
        add_le_add (Finset.sum_le_sum fun p _ => hquota p s t hst) (Finset.sum_le_sum fun p _ => hquota p s t hst)
    _ = (∑ p ∈ H, b p + ∑ p ∈ A, b p) + (∑ p ∈ H, r p + ∑ p ∈ A, r p) * ((t : ℝ) - s) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        ring
    _ ≤ (∑ p ∈ H, b p + topSum m b) + (∑ p ∈ H, r p + topSum m r) * ((t : ℝ) - s) := by
        have := mul_le_mul_of_nonneg_right hAr hx
        nlinarith

/-- With quotas by party as in `arrival_by_party`, review that over every stretch starting with nothing waiting
completes at least `Ω` a round after a delay `T`, and `Y₁ ≤ Ω`, the backlog never exceeds `Y₀ + Y₁T` and work admitted
by round `u` is completed by round `u + 1 + T + Y₀/Ω` (Section 13, "Review under a flood", Proposition 13.1, from
`Veil.Streamline.review_under_flood`). -/
theorem flood_by_party {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (H A : Finset ι)
    (hHA : Disjoint H A) (hA : A.card ≤ m) (adm : ι → ℕ → ℝ) (hadm : ∀ p j, 0 ≤ adm p j) (b r : ι → ℝ)
    (hb : ∀ p, 0 ≤ b p) (hr : ∀ p, 0 ≤ r p)
    (hquota : ∀ p s t, s ≤ t → ∑ j ∈ Finset.Ico s t, adm p j ≤ b p + r p * ((t : ℝ) - s))
    (c Q : ℕ → ℝ) (Ω T : ℝ) (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + ∑ p ∈ H ∪ A, adm p j - c j)
    (hQnn : ∀ j, 0 ≤ Q j)
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hΩ0 : 0 < Ω) (hΩ : ∑ p ∈ H, r p + topSum m r ≤ Ω) :
    (∀ t, Q t ≤ (∑ p ∈ H, b p + topSum m b) + (∑ p ∈ H, r p + topSum m r) * T) ∧
      ∀ u t : ℕ, (u : ℝ) + 1 + T + (∑ p ∈ H, b p + topSum m b) / Ω ≤ t →
        ∑ j ∈ Finset.range (u + 1), ∑ p ∈ H ∪ A, adm p j ≤ ∑ j ∈ Finset.range t, c j := by
  have hY1 : 0 ≤ ∑ p ∈ H, r p + topSum m r := by
    have h1 : 0 ≤ ∑ p ∈ H, r p := Finset.sum_nonneg fun p _ => hr p
    have h2 := Veil.Ancestry.sum_le_topSum m hm r hr ∅ (by simp)
    simp only [Finset.sum_empty] at h2
    linarith
  exact Veil.Streamline.review_under_flood (fun j => ∑ p ∈ H ∪ A, adm p j) c Q (∑ p ∈ H, b p + topSum m b)
    (∑ p ∈ H, r p + topSum m r) Ω T hQ0 hQ hQnn
    (fun j => Finset.sum_nonneg fun p _ => hadm p j)
    (fun s t hst => arrival_by_party m hm H A hHA hA adm b r hb hr hquota s t hst) hserv hΩ0 hY1 hΩ

/-- Work admitted in the worked flood: `66` units in round `0` (an honest burst of `20` and six adversarial units at a
burst of `5` each, `50`, plus one round's rate of `16`) and none after. -/
noncomputable def floodA (j : ℕ) : ℝ := if j = 0 then 66 else 0

/-- Work completed in the worked flood under the slowest service the premise allows (`Ω = 20` a round after a delay of
one round): `0`, then `20`, `20`, `20`, then the remaining `6`, then nothing. -/
noncomputable def floodC (j : ℕ) : ℝ := if j = 0 then 0 else if j ≤ 3 then 20 else if j = 4 then 6 else 0

/-- The backlog in the worked flood: `0`, `66`, `46`, `26`, `6`, then `0`. -/
noncomputable def floodQ (j : ℕ) : ℝ := if j = 0 then 0 else if j ≤ 4 then 86 - 20 * j else 0

/-- (helper) The work admitted in the worked flood over the rounds `[s, t)` is `66` if the stretch contains round `0`
and nothing otherwise. -/
theorem floodA_sum (s t : ℕ) : ∑ j ∈ Finset.Ico s t, floodA j = if s ≤ 0 ∧ 0 < t then 66 else 0 := by
  unfold floodA
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_Ico]

/-- (helper) The worked flood's backlog in rounds `1` to `4` is `86 − 20j`. -/
theorem floodQ_mid (j : ℕ) (h0 : 0 < j) (h4 : j ≤ 4) : floodQ j = 86 - 20 * (j : ℝ) := by
  unfold floodQ
  rw [ite_eq_right (show ¬ (j = 0) by omega), ite_eq_left h4]

/-- (helper) The worked flood's backlog from round `5` on is `0`. -/
theorem floodQ_late (j : ℕ) (h5 : 5 ≤ j) : floodQ j = 0 := by
  unfold floodQ
  rw [ite_eq_right (show ¬ (j = 0) by omega), ite_eq_right (show ¬ (j ≤ 4) by omega)]

/-- (helper) The worked flood admits nothing after round `0`. -/
theorem floodA_late (j : ℕ) (h0 : 0 < j) : floodA j = 0 := by
  unfold floodA
  rw [ite_eq_right (show ¬ (j = 0) by omega)]

/-- (helper) The worked flood completes nothing from round `5` on. -/
theorem floodC_late (j : ℕ) (h5 : 5 ≤ j) : floodC j = 0 := by
  unfold floodC
  rw [ite_eq_right (show ¬ (j = 0) by omega), ite_eq_right (show ¬ (j ≤ 3) by omega), ite_eq_right (show ¬ (j = 4) by omega)]

/-- The backlog bound of Proposition 13.1 is attained: the worked flood (`Y₀ = 50`, `Y₁ = 16`, `Ω = 20`, `T = 1`)
meets every premise of `Veil.Streamline.review_under_flood` and reaches a backlog of `66 = Y₀ + Y₁T` in round `1`; the
work of round `0` is not completed by round `4` and is by round `5`, the first round at or after `0 + 1 + T + Y₀/Ω =
4.5` (Section 13, "Review under a flood"). -/
theorem flood_attained :
    floodQ 0 = 0 ∧ (∀ j, floodQ (j + 1) = floodQ j + floodA j - floodC j) ∧ (∀ j, 0 ≤ floodQ j) ∧
      (∀ j, 0 ≤ floodA j) ∧
      (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, floodA j ≤ 50 + 16 * ((t : ℝ) - s)) ∧
      (∀ s t, s ≤ t → floodQ s = 0 → (∀ j, s < j → j ≤ t → 0 < floodQ j) →
        20 * max 0 (((t : ℝ) - s) - 1) ≤ ∑ j ∈ Finset.Ico s t, floodC j) ∧
      floodQ 1 = 50 + 16 * 1 ∧
      ∑ j ∈ Finset.range 4, floodC j < ∑ j ∈ Finset.range (0 + 1), floodA j ∧
      ∑ j ∈ Finset.range (0 + 1), floodA j ≤ ∑ j ∈ Finset.range 5, floodC j ∧
      (0 : ℝ) + 1 + 1 + 50 / 20 = 4.5 := by
  refine ⟨by simp [floodQ], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro j
    rcases Nat.lt_or_ge j 5 with hj | hj
    · interval_cases j <;> norm_num [floodQ, floodA, floodC]
    · rw [floodQ_late (j + 1) (by omega), floodQ_late j hj, floodA_late j (by omega), floodC_late j hj]
      norm_num
  · intro j
    unfold floodQ
    split_ifs with h0 h4
    · exact le_rfl
    · have : (j : ℝ) ≤ 4 := by exact_mod_cast h4
      linarith
    · exact le_rfl
  · intro j
    unfold floodA
    split_ifs <;> norm_num
  · intro s t hst
    rw [floodA_sum]
    have : (s : ℝ) ≤ t := by exact_mod_cast hst
    split_ifs with h
    · have ht1 : 1 ≤ t := by omega
      have ht : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      have hs0 : s = 0 := by omega
      rw [hs0, Nat.cast_zero]
      linarith
    · linarith
  · intro s t hst hQs hpos
    by_cases hs0 : s = 0
    · subst hs0
      have ht : t ≤ 4 := by
        by_contra hgt
        have h5 := hpos 5 (by norm_num) (by omega)
        rw [floodQ_late 5 le_rfl] at h5
        exact lt_irrefl 0 h5
      rw [Nat.Ico_zero_eq_range]
      interval_cases t <;> norm_num [floodC, Finset.sum_range_succ, max_def]
    · have hs5 : 5 ≤ s := by
        by_contra hlt
        have h1 : s ≤ 4 := by omega
        rw [floodQ_mid s (by omega) h1] at hQs
        have h4 : (s : ℝ) ≤ 4 := by exact_mod_cast h1
        linarith
      have hts : t = s := by
        by_contra hne
        have h := hpos (s + 1) (by omega) (by omega)
        rw [floodQ_late (s + 1) (by omega)] at h
        exact lt_irrefl 0 h
      subst hts
      norm_num [max_def]
  · norm_num [floodQ]
  · norm_num [floodA, floodC, Finset.sum_range_succ]
  · norm_num [floodA, floodC, Finset.sum_range_succ]

end Veil.Building
