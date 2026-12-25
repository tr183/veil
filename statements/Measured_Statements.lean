/-
veil: the ledger on what the bottleneck observes, and what records certify (Section 5, Corollary 5.2; supplement Section S10, Propositions S10.1, S10.4 and S10.5). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Measured.lean` repeats every definition and statement word for word.
Definitions are the package's: `Veil.Process`, `Reach`, `harmWithin`, `failWithin`, `harmNext`, `remaining`
(`Veil.Ledger`) and `Veil.hazard m c u e = c·Top_m(e) + Σ_p u p·e p` (`Veil.Round`). One round given what the controller
has observed is a finite set of outcomes with weights; over time, the tree of a process on a finite alphabet of WORLD
outcomes (newest first), of which the bottleneck sees the image under `obs`.
Relation to `Veil.Effects`: `Veil.Effects.ledger_observed` states Corollary 5.2's FIRST form, in which what the
bottleneck sees includes the harm and certificate flags; it stays true. `ledger_joint_cover` below is the SECOND form,
in which neither flag need be seen. `mass` here is `Veil.Effects.pathWeight`, and `wealth` repeats
`Veil.Records.wealth`; this module imports neither, so the definitions are repeated.
-/
import Veil.Round
import Veil.Guarantee

open scoped BigOperators

namespace Veil.Measured

open Veil

noncomputable section

/-! ## Corollary 5.2, second form: cover of the joint event, given what the bottleneck observes -/

section Observed

variable {α : Type} [Fintype α]

/-- (definition) The chance of the world history `h` (newest outcome first): the product of the laws along it. -/
def mass (P : Process α) : List α → ℝ
  | [] => 1
  | x :: h => mass P h * P.law h x

/-- (definition) The chance that the first `t` rounds are seen by the bottleneck as the observed history `o`: the
total chance of the world histories of length `t` whose image under `obs` is `o`. -/
def obsMass {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (t : ℕ) (o : List β) : ℝ :=
  ∑ f : Fin t → α, if (List.ofFn f).map obs = o then mass P (List.ofFn f) else 0

/-- (definition) The chance that the first `t` rounds are seen as `o`, the certificate event `G` holds after them,
and the next round brings a harm. -/
def jointHarm {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (harm : List α → α → Bool)
    (G : List α → Bool) (t : ℕ) (o : List β) : ℝ :=
  ∑ f : Fin t → α, if (List.ofFn f).map obs = o then
    mass P (List.ofFn f) * (if G (List.ofFn f) then harmNext P harm (List.ofFn f) else 0) else 0

/-- **Corollary 5.2, second form (the ledger on what the bottleneck observes).** The world is a process on a finite
alphabet; the bottleneck sees of each outcome only its image under `obs`, and neither the certificate event `G` nor,
unless `obs` shows it, the harm. Let the allotment `a o` be a function of the observed history `o`. Suppose that for
every observed history, the chance, given it, that the certificates hold and the next round brings a harm is at most
the allotment (stated without division: the joint chance is at most the allotment times the chance of the observed
history); and that along every reachable world history the allotment does not exceed what remains of the allowance
`L₀`. Then, if `G` holds at the start, the chance of a harm within `T` rounds is at most the chance that `G` fails
within them plus `L₀`. Nothing is conditioned on `G`, which the bottleneck does not observe. -/
theorem ledger_joint_cover {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (harm : List α → α → Bool)
    (G : List α → Bool) (L₀ : ℝ) (a : List β → ℝ)
    (hcover : ∀ (t : ℕ) (o : List β), jointHarm P obs harm G t o ≤ a o * obsMass P obs t o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) (T : ℕ) :
    harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  sorry

/-- **Cover given the observations does not give cover given the observations and the certificate flag (Section 5, after
Corollary 5.2).** Two equally likely states of the world that the bottleneck cannot tell apart; the certificates hold in
one of them, and a harm follows exactly there. The chance of the harm is `1/2`, its chance together with the
certificates holding is `1/2`, and its chance given that they hold is `1`. -/
theorem observed_cover_not_augmented :
    ∃ (w : Bool → ℝ) (cert harm : Bool → Bool), (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧
      ∑ ω, w ω * (if harm ω then 1 else 0) = 1 / 2 ∧
      ∑ ω, w ω * (if cert ω && harm ω then 1 else 0) = 1 / 2 ∧
      (∑ ω, w ω * (if cert ω && harm ω then 1 else 0)) / (∑ ω, w ω * (if cert ω then 1 else 0)) = 1 := by
  sorry

end Observed

/-! ## Proposition S10.1 with the certificate event inside the chance -/

section OneRound

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- **Proposition S10.1, one round, joint form.** Given what the controller has observed, the round's outcome `ω` (its
state, whether the certificates hold, `cert ω`, and everything the adversary knows) has weights `P` summing to one. The
round is blind while the certificates hold with chance at most `s̄`. Where the certificates hold, the adversary holds at
most `m` parties, an escape harms with chance at most `γ·e p`, and in a round that is not blind an attempt passes all
its authorizers with chance at most `ρ_k` (a bound on the joint verdict: `ρ_A^k` when the verdicts are independent given
the state, the bound of Proposition 7.3(a) otherwise). The adversary attempts through party `p` with chance
`att ω p ∈ [0, 1]`, any function of what it knows. If the chance of a harm through the bottleneck while the certificates
hold is at most the union bound over the adversary's parties plus the parties' own term, it is at most
`γ·ῑ·Top_m(e) + Σ_p u p·e p` with `ῑ = s̄ + (1 − s̄)·ρ_k`. -/
theorem foresight_cover_joint (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Ω → ℝ) (blind cert : Ω → Bool)
    (A : Ω → Finset ι) (att esc hm : Ω → ι → ℝ) (u e : ι → ℝ)
    (hm_le : m ≤ Fintype.card ι) (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (hs : ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar)
    (hγ : 0 ≤ γ) (hρ0 : 0 ≤ ρk) (hρ1 : ρk ≤ 1) (he : ∀ p, 0 ≤ e p)
    (hA : ∀ ω, cert ω = true → (A ω).card ≤ m)
    (hatt0 : ∀ ω p, 0 ≤ att ω p) (hatt1 : ∀ ω p, att ω p ≤ 1)
    (hesc0 : ∀ ω p, 0 ≤ esc ω p) (hesc1 : ∀ ω p, esc ω p ≤ 1)
    (hdraw : ∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk)
    (hhm0 : ∀ ω p, 0 ≤ hm ω p) (hhm : ∀ ω p, cert ω = true → hm ω p ≤ γ * e p)
    (hown : own ≤ ∑ p, u p * e p)
    (hS : pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own) :
    pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  sorry

/-- **Each verdict at most `ρ` does not bound the joint verdict by `ρ^k` (Proposition S10.1's premise).** Two authorizers
whose verdicts always agree each pass with chance `1/2` and both pass with chance `1/2 > (1/2)^2`. -/
theorem agreeing_verdicts_exceed_product :
    ∃ (w : Bool → ℝ) (v₁ v₂ : Bool → Bool), (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧
      ∑ ω, w ω * (if v₁ ω then 1 else 0) = 1 / 2 ∧ ∑ ω, w ω * (if v₂ ω then 1 else 0) = 1 / 2 ∧
      (1 / 2 : ℝ) ^ 2 < ∑ ω, w ω * (if v₁ ω && v₂ ω then 1 else 0) := by
  sorry

end OneRound

section ObservedLedger

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- **Proposition S10.1 with Corollary 5.2's second form.** On the world's histories, with exposures `e o` and records
`u o` functions of the observed history `o`: if at every observed history the chance, given it, of a harm through the
bottleneck while the certificates hold is at most the certified hazard `γ·ῑ·Top_m(e o) + Σ_p u o p·e o p`,
`ῑ = s̄ + (1 − s̄)·ρ_k` (the conclusion of `foresight_cover_joint`), the allotment covers that hazard, and it is within
what remains of `L₀` along every reachable history, then the chance of a harm within `T` rounds is at most the chance
that the certificates fail within them plus `L₀`, whatever the adversary knows. -/
theorem foresight_ledger_joint {β : Type} [DecidableEq β] (P : Process α) (obs : α → β)
    (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List β → ℝ) (m : ℕ) (γ ρk sbar : ℝ)
    (u e : List β → ι → ℝ)
    (hjoint : ∀ (t : ℕ) (o : List β), jointHarm P obs harm G t o ≤
      hazard m (γ * (sbar + (1 - sbar) * ρk)) (u o) (e o) * obsMass P obs t o)
    (hcap : ∀ o, hazard m (γ * (sbar + (1 - sbar) * ρk)) (u o) (e o) ≤ a o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) (T : ℕ) :
    harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  sorry

end ObservedLedger

/-! ## supplement Section S10, item 1: a battery drawn by the rule understates blind rounds -/

/-- **A plant battery can understate shared blindness (supplement Section S10; Section 7).** Ten seats, one adversarial, every round
blind, batteries of two distinct seats: both pass a plant with chance `C(9,2)/C(10,2) = 4/5 < 1`, the chance of a blind
round; divided by `(1 − q̄_2)^2`, `q̄_2 = 1/9` (Proposition 7.3(b)), it is `81/80 ≥ 1`. -/
theorem battery_understates_blind :
    ((Nat.choose 9 2 : ℝ) / (Nat.choose 10 2 : ℝ) = 4 / 5) ∧ (4 / 5 : ℝ) < 1 ∧
      (4 / 5 : ℝ) / (1 - 1 / 9) ^ 2 = 81 / 80 ∧ (1 : ℝ) ≤ 81 / 80 := by
  sorry

/-! ## supplement Section S10, item 4, and Proposition S10.4: the test's null, selection and transport -/

section Sequential

variable {α : Type} [Fintype α]

/-- (definition) **Item 4, the test's wealth.** Along a history (newest first), the wealth starts at `1` and each step
multiplies it by `1 + λ_h·(x₀ − X_h(x))`: the bet `λ_h` is fixed at the history `h`, before the next rate `X_h(x)` is
seen. (The definition of `Veil.Records.wealth`, repeated.) -/
def wealth (x0 : ℝ) (lam : List α → ℝ) (X : List α → α → ℝ) : List α → ℝ
  | [] => 1
  | x :: h => wealth x0 lam X h * (1 + lam h * (x0 - X h x))

/-- **Item 4 and Proposition S10.4 as repaired: the test on selected observations, with transport.** Each step's rate
`X ∈ [0, 1]`; the bet satisfies `0 ≤ λ_h ≤ 1/(1 − x₀)` (`x₀ < 1`) and is `0` at every step that is not selected,
selection being fixed at the history; and `π*` is the chance to be certified (the largest chance, at the loads and
states the change can induce, that the `k` authorizers all pass). Premise of transport: at every selected step the
rate's mean GIVEN THE PAST is at least `π*`. Then, if `π* ≥ x₀`, the chance that the wealth ever reaches `1/δ` within
`n` steps is at most `δ`: certifying `π* < x₀` at that crossing errs with chance at most `δ`, however often it is
checked. -/
theorem transport_test_valid (P : Process α) (sel : List α → Bool) (lam : List α → ℝ) (X : List α → α → ℝ)
    (x0 δ pistar : ℝ) (hx0 : x0 < 1) (hδ : 0 < δ) (hX0 : ∀ h x, 0 ≤ X h x) (hX1 : ∀ h x, X h x ≤ 1)
    (hlam0 : ∀ h, 0 ≤ lam h) (hlam1 : ∀ h, lam h ≤ 1 / (1 - x0)) (hsel : ∀ h, sel h = false → lam h = 0)
    (htransport : ∀ h, Reach P h → sel h = true → pistar ≤ ∑ x, P.law h x * X h x)
    (hnull : x0 ≤ pistar) (n : ℕ) :
    harmWithin P (fun h x => decide (1 / δ ≤ wealth x0 lam X (x :: h))) n [] ≤ δ := by
  sorry

/-- **The mean of each observation alone is not the test's null.** There is a process on two outcomes (one fair bit,
repeated) in which the rate `X` (the bit) has mean `1/2` at every step, taken over the whole past, and the test with
`x₀ = 1/2` and the bet `2 = 1/(1 − x₀)` reaches the wealth `20 = 1/δ` within five steps with chance `1/2`, ten times
`δ = 1/20`. -/
theorem marginal_null_insufficient :
    ∃ P : Process Bool,
      (∀ t : ℕ, ∑ f : Fin t → Bool, mass P (List.ofFn f) *
          ∑ x, P.law (List.ofFn f) x * (if x then (1 : ℝ) else 0) = 1 / 2) ∧
      harmWithin P (fun h x => decide ((20 : ℝ) ≤
          wealth (1 / 2) (fun _ => 2) (fun _ x => if x then (1 : ℝ) else 0) (x :: h))) 5 [] = 1 / 2 := by
  sorry

end Sequential

section Selection

variable {Ω R : Type} [Fintype Ω] [DecidableEq R]

/-- **Proposition S10.4 as repaired: selection by the seats drawn, a seat without an answer counted as passing.** Each
plant's record `r` (its class, the load of its round, the seats drawn, `seats r`) is fixed before any seat sees the
plant; the plants selected are those whose record passes `sel` (class `j`, a load the change can induce, at least `k`
seats drawn). `pass ω i` is what seat `i` would answer and `ans ω i` whether it answers; the record shows `pass` only
where the seat answered. Let `π r` be the chance, given the record `r`, that `k` seats drawn uniformly from the plant's
seats would all pass (the bottleneck's rule). Then the estimate `C(c, k)/C(n, k)`, with `n` seats drawn and `c` of them
passing or not answering, has mean over the selected plants at least that of `π`: it never understates, whatever decides
which seats answer. -/
theorem drawn_seats_conservative (N k : ℕ) (P : Ω → ℝ) (rec : Ω → R) (seats : R → Finset (Fin N)) (sel : R → Bool)
    (pass ans : Ω → Fin N → Bool) (π : R → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (hsel : ∀ r, sel r = true → k ≤ (seats r).card)
    (hdraw : ∀ r, sel r = true →
      ∑ K ∈ (seats r).powersetCard k,
          ∑ ω, P ω * (if rec ω = r ∧ ∀ i ∈ K, pass ω i = true then 1 else 0) =
        ((seats r).card.choose k : ℝ) * π r * ∑ ω, P ω * (if rec ω = r then 1 else 0)) :
    ∑ ω, P ω * (if sel (rec ω) then π (rec ω) else 0) ≤
      ∑ ω, P ω * (if sel (rec ω) then
        ((((seats (rec ω)).filter (fun i => pass ω i = true ∨ ans ω i = false)).card.choose k : ℕ) : ℝ) /
          (((seats (rec ω)).card.choose k : ℕ) : ℝ) else 0) := by
  sorry

end Selection

/-- **Selecting on the number of answers biases the estimate (Proposition S10.4, "at least `k` answers").** Two seats are
drawn; each would pass with chance `1/2`, independently; a seat that would pass answers with chance `1/2` and one that
would refuse always answers. Both answer with chance `9/16`, both answer and pass with chance `1/16`, so among the
plants with two answers both pass with chance `1/9`, against the rule's chance `1/4`. -/
theorem answers_selection_biased :
    ((1 / 2 : ℝ) * (1 / 2) + 1 / 2) ^ 2 = 9 / 16 ∧ ((1 / 2 : ℝ) * (1 / 2)) ^ 2 = 1 / 16 ∧
      (1 / 16 : ℝ) / (9 / 16) = 1 / 9 ∧ (1 / 9 : ℝ) < (1 / 2) ^ 2 := by
  sorry

/-- **A band's recorded mixture does not bound the chance at the load a change induces (Proposition S10.4).** Two loads in
one band; all `k` pass with chance `0` at the lower and `1` at the higher. Recorded plants spend `1/100` of their rounds
at the higher load, so the mean of their chances is `1/100 < 2/100`; the change runs every round at the higher load,
where the chance is `1`. -/
theorem band_mixture_misses_change :
    (1 / 100 : ℝ) * 1 + (1 - 1 / 100) * 0 = 1 / 100 ∧ (1 / 100 : ℝ) < 2 / 100 ∧ (2 / 100 : ℝ) < 1 := by
  sorry

/-! ## Proposition S10.5: what a contrast inside a pool identifies; unresolved work; follow-up in two phases -/

/-- (definition) The worked example's escape chance with `k` authorizers when honest seats miss with chance `x`:
`s + (1 − s)·(q̄ + (1 − q̄)·x)^k`, `s = 1/100`, `q̄ = 6/100` (Section 7). -/
def iotaW (k : ℕ) (x : ℝ) : ℝ := 1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * x) ^ k

/-- (definition) The worked round's deliberate hazard per unit of exposure and of `γ` when a third authorizer is given
to a share `r` of the class that holds half of every party's exposure, and honest seats miss with chance `x` at the
load that this induces. -/
def rolloutHazard (r x : ℝ) : ℝ := 1 / 2 * (r * iotaW 3 x + (1 - r) * iotaW 2 x) + 1 / 2 * iotaW 2 x

/-- **Proposition S10.5, the worked numbers.** At the honest miss chance `1/10`: a request with the third authorizer
escapes with chance `0.013616`, one without it `0.033479`, so inside a pool at any share the contrast favors the
change; the plan in force has hazard `0.033479`; the change at its full extent has `0.023547` if the miss chance stays
`1/10` at its load and `0.047995` if it is `1/5` there; and it raises the hazard exactly when the miss chance at its
load exceeds a threshold that is `0.1478` to four decimals. -/
theorem worked_rollout :
    |iotaW 3 (1 / 10) - 13616 / 1000000| ≤ 1 / 2000000 ∧ |iotaW 2 (1 / 10) - 33479 / 1000000| ≤ 1 / 2000000 ∧
      iotaW 3 (1 / 10) < iotaW 2 (1 / 10) ∧
      rolloutHazard 0 (1 / 10) = iotaW 2 (1 / 10) ∧
      |rolloutHazard 1 (1 / 10) - 23547 / 1000000| ≤ 1 / 2000000 ∧
      |rolloutHazard 1 (1 / 5) - 47995 / 1000000| ≤ 1 / 2000000 ∧
      rolloutHazard 1 (1 / 10) < rolloutHazard 0 (1 / 10) ∧ rolloutHazard 0 (1 / 10) < rolloutHazard 1 (1 / 5) ∧
      rolloutHazard 1 (1477 / 10000) < rolloutHazard 0 (1 / 10) ∧
      rolloutHazard 0 (1 / 10) < rolloutHazard 1 (1479 / 10000) := by
  sorry

/-- **Proposition S10.5 (a contrast inside a pool does not identify the change).** Loads are in units of the present
load: the change at share `r` induces the load `1 + r/4`, so `9/8` at `r = 1/2` and `5/4` at its full extent. Let the
record of every trial run at shares up to `1/2` be any function `rec` of the load response `x` (the honest miss chance
at each load) that depends on it only through the loads up to `9/8`. Then no verdict computed from that record says,
for every load response, whether the change at its full extent lowers the round's hazard below that of the plan in
force. -/
theorem rollout_not_identified {R : Type} (rec : (ℝ → ℝ) → R)
    (hrec : ∀ x x' : ℝ → ℝ, (∀ l, l ≤ 9 / 8 → x l = x' l) → rec x = rec x') :
    ¬ ∃ verdict : R → Bool, ∀ x : ℝ → ℝ, (∀ l, 0 ≤ x l ∧ x l ≤ 1) →
      (verdict (rec x) = true ↔ rolloutHazard 1 (x (5 / 4)) < rolloutHazard 0 (x 1)) := by
  sorry

/-- **Unresolved work at the worst case (supplement Section S10, after Proposition S10.5).** Under plan `k ∈ {0, 1}` let `a_k` be the
share of pool-rounds with a known event and `m_k ≥ 0` the share whose event is not resolved, so that the true share
`p_k` lies in `[a_k, a_k + m_k]`. Then `p_1 − p_0 ≤ a_1 + m_1 − a_0`, and the bound is attained. -/
theorem unresolved_difference_le (a₀ a₁ m₀ m₁ : ℝ) (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) :
    (∀ p₀ p₁ : ℝ, a₀ ≤ p₀ → p₀ ≤ a₀ + m₀ → a₁ ≤ p₁ → p₁ ≤ a₁ + m₁ → p₁ - p₀ ≤ a₁ + m₁ - a₀) ∧
      ∃ p₀ p₁ : ℝ, a₀ ≤ p₀ ∧ p₀ ≤ a₀ + m₀ ∧ a₁ ≤ p₁ ∧ p₁ ≤ a₁ + m₁ ∧ p₁ - p₀ = a₁ + m₁ - a₀ := by
  sorry

/-- **Following refused work in two phases (Section 10, "Who runs refused work, and on what").** Of refused units a
share `a` is seen to run elsewhere and a share `v` is not resolved; of the unresolved, traced, a share `a₂` is seen to
run elsewhere and a share `v₂` is still unresolved, of which an unknown share `w ∈ [0, v₂]` ran elsewhere. Then the
share that ran elsewhere, `λ_H = a + v·(a₂ + w)`, lies between `a + v·a₂` and `a + v·(a₂ + v₂)`: an interval of width
`v·v₂` inside the first phase's `[a, a + v]` (given `a₂ + v₂ ≤ 1`). -/
theorem two_phase_bounds (a v a₂ v₂ w : ℝ) (hv : 0 ≤ v) (ha₂ : 0 ≤ a₂) (hw0 : 0 ≤ w) (hw : w ≤ v₂)
    (h1 : a₂ + v₂ ≤ 1) :
    a + v * a₂ ≤ a + v * (a₂ + w) ∧ a + v * (a₂ + w) ≤ a + v * (a₂ + v₂) ∧
      a ≤ a + v * a₂ ∧ a + v * (a₂ + v₂) ≤ a + v ∧
      (a + v * (a₂ + v₂)) - (a + v * a₂) = v * v₂ := by
  sorry

end

end Veil.Measured
