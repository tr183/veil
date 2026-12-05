/-
veil: the admission kernel with a limit for each party, checked by the linear-programming form of Top_m (Section 13).
STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/KernelLimits.lean` repeats every definition and statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each
proof with `sorry`.
`Veil.Kernel` opens a round with one common cap `θ`, checked by `capCost`, and admits a party up to `min (D p) θ`. It
therefore admits Proposition 10.1's plan, and a least-hazard plan that refuses a party (given as a demand of zero), but
it refuses a least-hazard plan of Proposition 10.6 that serves some parties in full above the common level: safe, but
service is lost. This module is the variant the paper names. A round opens with a limit `e p` for each party and a
threshold `θ`, which serves only as the certificate's witness, and is checked by the linear-programming form of Top_m
(Ogryczak and Tamir 2003): `c·(m·θ + Σ_p (e p − θ)⁺) + Σ_p u p · e p ≤ a`, with `(e p − θ)⁺` natural subtraction. A
party is admitted up to `min (D p) (e p)`. The parameters are `Veil.Kernel.Params`, and every quantity is a natural
number in fixed units, as in `Veil.Kernel`. The hold is `Veil.Kernel`'s one bit for each party (`Veil.KernelCases`
states holds by case; the two changes are independent).
The results: the conservation and invariant of `Veil.Kernel` (items 1 and 2), the cover (item 3), the hold and exit
(item 4); the certificate is sound (it bounds `c·Top_m(e) + Σ_p u p e p`, by `Veil.topSum_le_lp`) and complete (every
limit vector whose true cost is within the allotment passes at the `m`-th largest limit), so a three-tier plan of
Proposition 10.6 is admitted; and every trace `Veil.Kernel` accepts is accepted here, with the common cap's limits.
-/
import Veil.Kernel
import Veil.TopSum

open scoped BigOperators

namespace Veil.KernelLimits

open Veil.Kernel (Params)

variable {n : ℕ}

/-- **The certificate.** What a round with limits `e` costs at most, read at the threshold `θ`: `c·(m·θ + Σ_p (e p −
θ)⁺)` for the deliberate term (the linear-programming form of Top_m, an upper bound on the most that `m` parties hold at
every `θ`) plus `Σ_p u p · e p` for the parties' own hazard. Subtraction is natural, so `e p - θ` is `(e p − θ)⁺`. -/
def lpCost (P : Params n) (θ : ℕ) (e : Fin n → ℕ) : ℕ :=
  P.c * (P.m * θ + ∑ p, (e p - θ)) + ∑ p, P.u p * e p

/-- The kernel's state: what remains of the allowance, what has been allotted so far, the round's allotment, threshold,
limits and stated demands, the exposure admitted to each party this round, and which parties are held or gone. -/
structure State (n : ℕ) where
  remaining : ℕ
  spent : ℕ
  allot : ℕ
  thr : ℕ
  lim : Fin n → ℕ
  dem : Fin n → ℕ
  exp : Fin n → ℕ
  held : Fin n → Bool
  gone : Fin n → Bool

/-- The events a broker may submit. A round opens with an allotment `a`, a threshold `θ`, a limit `e p` and a stated
demand `D p` for each party. There is no event that credits the ledger. -/
inductive Event (n : ℕ) where
  | newRound (a θ : ℕ) (e D : Fin n → ℕ)
  | admit (p : Fin n) (x : ℕ)
  | refer (p : Fin n)
  | resolve (p : Fin n)
  | exit (p : Fin n)

/-- One step: `none` is a refusal, and a refused event changes nothing. -/
def step (P : Params n) (s : State n) : Event n → Option (State n)
  | .newRound a θ e D =>
      if a ≤ s.remaining ∧ lpCost P θ e ≤ a then
        some { s with remaining := s.remaining - a, spent := s.spent + a, allot := a, thr := θ, lim := e, dem := D,
                      exp := fun _ => 0 }
      else none
  | .admit p x =>
      if s.held p = false ∧ s.gone p = false ∧ s.exp p + x ≤ min (s.dem p) (s.lim p) then
        some { s with exp := Function.update s.exp p (s.exp p + x) }
      else none
  | .refer p => some { s with held := Function.update s.held p true }
  | .resolve p => some { s with held := Function.update s.held p false }
  | .exit p => if s.held p = false then some { s with gone := Function.update s.gone p true } else none

/-- A trace is accepted when every event in it is; the run stops at the first refusal. -/
def run (P : Params n) : State n → List (Event n) → Option (State n)
  | s, [] => some s
  | s, e :: es =>
    match step P s e with
    | none => none
    | some s' => run P s' es

/-- The kernel's invariant: every party within its demand and its limit, and the limits' certificate, at the round's
threshold, within the allotment. -/
def Inv (P : Params n) (s : State n) : Prop :=
  (∀ p, s.exp p ≤ min (s.dem p) (s.lim p)) ∧ lpCost P s.thr s.lim ≤ s.allot

/-! ### What every accepted step and trace keeps -/

/-- **Item 1 (step).** No step raises what remains of the allowance, and a step moves allowance only into what has been
allotted. -/
theorem step_conserves (P : Params n) (s s' : State n) (e : Event n) (h : step P s e = some s') :
    s'.remaining + s'.spent = s.remaining + s.spent ∧ s'.remaining ≤ s.remaining := by
  sorry

/-- **Item 1 (the ledger).** Along every accepted trace the allowance is conserved between what remains and what has
been allotted, and what remains never rises: no restart, no earning back, no refund. -/
theorem run_conserves (P : Params n) : ∀ (es : List (Event n)) (s s' : State n), run P s es = some s' →
    s'.remaining + s'.spent = s.remaining + s.spent ∧ s'.remaining ≤ s.remaining := by
  sorry

/-- **Item 1 (spend).** From a fresh ledger with allowance `L₀`, every accepted trace allots at most `L₀` in all. -/
theorem run_spent_le (P : Params n) (es : List (Event n)) (s s' : State n) (h0 : s.spent = 0)
    (h : run P s es = some s') : s'.spent ≤ s.remaining := by
  sorry

/-- **Item 2 (step).** Every accepted step keeps the invariant. -/
theorem step_inv (P : Params n) (s s' : State n) (e : Event n) (hI : Inv P s) (h : step P s e = some s') :
    Inv P s' := by
  sorry

/-- **Item 2 (trace).** Every accepted trace keeps the invariant. -/
theorem run_inv (P : Params n) : ∀ (es : List (Event n)) (s s' : State n), Inv P s → run P s es = some s' →
    Inv P s' := by
  sorry

/-! ### The cover -/

/-- **Item 3 (cover's arithmetic).** In every state the kernel keeps, any set of at most `m` parties carries a certified
deliberate hazard that, added to every party's own, is within the round's allotment. -/
theorem cover_nat (P : Params n) (s : State n) (hI : Inv P s) (A : Finset (Fin n)) (hA : A.card ≤ P.m) :
    P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot := by
  sorry

/-- **Item 3 (cover).** With premise (H) for the round, the adversary holding a set `A` of at most `m` parties and the
routes outside the bottleneck left out, the chance of a severe harm in the round is within its allotment. The integers
are read in a unit `scale > 0`. -/
theorem cover_real (P : Params n) (s : State n) (hI : Inv P s) (A : Finset (Fin n)) (hA : A.card ≤ P.m)
    (scale harm : ℝ) (hscale : 0 < scale)
    (hH : harm ≤ ((P.c : ℝ) * ∑ p ∈ A, (s.exp p : ℝ) + ∑ p, (P.u p : ℝ) * (s.exp p : ℝ)) / scale) :
    harm ≤ (s.allot : ℝ) / scale := by
  sorry

/-- **Item 3 (cover along a trace).** Along every accepted trace from a fresh ledger, any set of at most `m` parties
carries, with every party's own hazard, at most the round's allotment. -/
theorem run_cover (P : Params n) (es : List (Event n)) (s s' : State n) (hthr : s.thr = 0) (hlim : ∀ p, s.lim p = 0)
    (hexp : ∀ p, s.exp p = 0) (h : run P s es = some s') (A : Finset (Fin n)) (hA : A.card ≤ P.m) :
    P.c * ∑ p ∈ A, s'.exp p + ∑ p, P.u p * s'.exp p ≤ s'.allot := by
  sorry

/-! ### Holds and exits -/

/-- **Item 4 (the hold).** A held party is admitted no new work and cannot exit, while at most one referral against the
party is outstanding: the hold is one bit for each party, as in `Veil.Kernel` (`Veil.KernelCases` states the general
case). -/
theorem held_blocks (P : Params n) (s : State n) (p : Fin n) (hp : s.held p = true) (x : ℕ) :
    step P s (.admit p x) = none ∧ step P s (.exit p) = none := by
  sorry

/-- **Item 4 (exit).** A party that has exited is admitted no new work. -/
theorem gone_blocks (P : Params n) (s : State n) (p : Fin n) (hp : s.gone p = true) (x : ℕ) :
    step P s (.admit p x) = none := by
  sorry

/-! ### The certificate is sound and complete -/

/-- **The certificate is sound.** At every threshold `θ`, the certificate is at least the true certified hazard of the
limits, `c·Top_m(e) + Σ_p u p · e p` (by `Veil.topSum_le_lp` for `m ≤ n`; for `m > n`, Top_m is `0` by convention). -/
theorem lpCost_sound (P : Params n) (θ : ℕ) (e : Fin n → ℕ) :
    (P.c : ℝ) * topSum P.m (fun p => (e p : ℝ)) + ∑ p, (P.u p : ℝ) * (e p : ℝ) ≤ ((lpCost P θ e : ℕ) : ℝ) := by
  sorry

/-- **The certificate is complete.** For `m ≤ n`, every limit vector whose true certified hazard
`c·Top_m(e) + Σ_p u p · e p` is within the allotment `a` passes the certificate at some natural threshold. -/
theorem lp_complete (P : Params n) (hm : P.m ≤ n) (e : Fin n → ℕ) (a : ℕ)
    (h : (P.c : ℝ) * topSum P.m (fun p => (e p : ℝ)) + ∑ p, (P.u p : ℝ) * (e p : ℝ) ≤ (a : ℝ)) :
    ∃ θ, lpCost P θ e ≤ a := by
  sorry

/-- **The certificate is complete at the `m`-th largest limit.** For `0 < m ≤ n`, the threshold can be taken to be the
`m`-th largest limit: fewer than `m` parties have a limit above it, and at least `m` have a limit at least it. -/
theorem lp_complete_mth (P : Params n) (hm0 : 0 < P.m) (hm : P.m ≤ n) (e : Fin n → ℕ) (a : ℕ)
    (h : (P.c : ℝ) * topSum P.m (fun p => (e p : ℝ)) + ∑ p, (P.u p : ℝ) * (e p : ℝ) ≤ (a : ℝ)) :
    ∃ θ, lpCost P θ e ≤ a ∧ (Finset.univ.filter (fun p => θ < e p)).card < P.m ∧
      P.m ≤ (Finset.univ.filter (fun p => θ ≤ e p)).card := by
  sorry

/-- **The certificate is exact.** For `m ≤ n`, a limit vector passes the certificate at some threshold exactly when its
true certified hazard `c·Top_m(e) + Σ_p u p · e p` is within the allotment. -/
theorem lp_exact (P : Params n) (hm : P.m ≤ n) (e : Fin n → ℕ) (a : ℕ) :
    (∃ θ, lpCost P θ e ≤ a) ↔
      (P.c : ℝ) * topSum P.m (fun p => (e p : ℝ)) + ∑ p, (P.u p : ℝ) * (e p : ℝ) ≤ (a : ℝ) := by
  sorry

/-! ### Every plan within the allotment is admitted -/

/-- **Every plan within the allotment is admitted.** For `m ≤ n`, with every party free (not held, not gone), an
allotment within what remains, and limits `e ≤ D` whose true certified hazard `c·Top_m(e) + Σ_p u p · e p` is within
the allotment, some threshold opens the round, and admitting each party its whole limit is then accepted: the trace
ends with every party's exposure at its limit and the allotment debited. -/
theorem plan_admitted (P : Params n) (hm : P.m ≤ n) (s : State n) (a : ℕ) (e D : Fin n → ℕ)
    (hfree : ∀ p, s.held p = false ∧ s.gone p = false) (he : ∀ p, e p ≤ D p) (ha : a ≤ s.remaining)
    (h : (P.c : ℝ) * topSum P.m (fun p => (e p : ℝ)) + ∑ p, (P.u p : ℝ) * (e p : ℝ) ≤ (a : ℝ)) :
    ∃ θ s', run P s (.newRound a θ e D :: (List.finRange n).map fun p => .admit p (e p)) = some s' ∧
      (∀ p, s'.exp p = e p) ∧ s'.remaining = s.remaining - a := by
  sorry

/-- **A three-tier plan (Proposition 10.6's shape).** Parties in `Z` get nothing, parties in `F` (and not in `Z`) are
served in full, `D p`, and the rest share the common level `ν`, `min (D p) ν`. -/
def tierPlan (F Z : Finset (Fin n)) (ν : ℕ) (D : Fin n → ℕ) : Fin n → ℕ :=
  fun p => if p ∈ Z then 0 else if p ∈ F then D p else min (D p) ν

/-- **A three-tier plan within the allotment is admitted.** For `m ≤ n`, with every party free and an allotment within
what remains, a three-tier plan (full service for `F`, the common level `ν` for the rest, nothing for `Z`) whose true
certified hazard is within the allotment is admitted in full: some threshold opens the round with the plan as limits,
and admitting each party its tier is then accepted. `Veil.Kernel`, with one common cap, refuses such a plan when the
full-service tier is above the level the allotment pays for at a common cap (`seeded_kernel_refuses_tiers`). -/
theorem tiered_admitted (P : Params n) (hm : P.m ≤ n) (s : State n) (a ν : ℕ) (F Z : Finset (Fin n))
    (D : Fin n → ℕ) (hfree : ∀ p, s.held p = false ∧ s.gone p = false) (ha : a ≤ s.remaining)
    (h : (P.c : ℝ) * topSum P.m (fun p => (tierPlan F Z ν D p : ℝ)) +
      ∑ p, (P.u p : ℝ) * (tierPlan F Z ν D p : ℝ) ≤ (a : ℝ)) :
    ∃ θ s', run P s (.newRound a θ (tierPlan F Z ν D) D ::
        (List.finRange n).map fun p => .admit p (tierPlan F Z ν D p)) = some s' ∧
      (∀ p, s'.exp p = tierPlan F Z ν D p) ∧ s'.remaining = s.remaining - a := by
  sorry

/-! ### Everything `Veil.Kernel` admits is admitted -/

/-- **A common cap passes the certificate at the same cost.** The limits `min (D p) θ` of a common-cap round, read at
threshold `θ`, cost exactly `Veil.Kernel.capCost`. -/
theorem lpCost_common (P : Params n) (θ : ℕ) (D : Fin n → ℕ) :
    lpCost P θ (fun p => min (D p) θ) = Kernel.capCost P θ D := by
  sorry

/-- **A common-cap round of `Veil.Kernel` passes the certificate.** Whenever `Veil.Kernel`'s check `capCost P θ D ≤ a`
passes, the certificate of the limits `min (D p) θ` at threshold `θ` passes. -/
theorem common_cap_passes (P : Params n) (θ a : ℕ) (D : Fin n → ℕ) (h : Kernel.capCost P θ D ≤ a) :
    lpCost P θ (fun p => min (D p) θ) ≤ a := by
  sorry

/-- A state of `Veil.Kernel` read as a state of this kernel: threshold the cap, each party's limit `min (D p) θ`. -/
def embed (s : Kernel.State n) : State n :=
  ⟨s.remaining, s.spent, s.allot, s.cap, fun p => min (s.dem p) s.cap, s.dem, s.exp, s.held, s.gone⟩

/-- An event of `Veil.Kernel` read as an event of this kernel: a round at cap `θ` opens with limits `min (D p) θ`. -/
def embedEvent : Kernel.Event n → Event n
  | .newRound a θ D => .newRound a θ (fun p => min (D p) θ) D
  | .admit p x => .admit p x
  | .refer p => .refer p
  | .resolve p => .resolve p
  | .exit p => .exit p

/-- **The embedding, one step.** Every step `Veil.Kernel` accepts is accepted here, read through `embed`, and ends in
the state `Veil.Kernel` ends in. -/
theorem embed_step (P : Params n) (s s' : Kernel.State n) (e : Kernel.Event n) (h : Kernel.step P s e = some s') :
    step P (embed s) (embedEvent e) = some (embed s') := by
  sorry

/-- **The embedding.** Every trace `Veil.Kernel` accepts is accepted here, read through `embed` and `embedEvent`, and
ends in the state `Veil.Kernel` ends in: this kernel admits everything the common-cap kernel admits. -/
theorem embed_run (P : Params n) : ∀ (es : List (Kernel.Event n)) (s s' : Kernel.State n),
    Kernel.run P s es = some s' → run P (embed s) (es.map embedEvent) = some (embed s') := by
  sorry

/-- **The embedding keeps the invariant.** A state within `Veil.Kernel`'s invariant is, read through `embed`, within
this kernel's. -/
theorem embed_inv (P : Params n) (s : Kernel.State n) (hI : Kernel.Inv P s) : Inv P (embed s) := by
  sorry

/-! ### Seeded: a three-tier plan `Veil.Kernel` refuses and this kernel admits, and the faults it refuses -/

/-- Four parties; `m = 2`, `c = 2`, `u = (1, 1, 1, 4)`. -/
def P1 : Params 4 := ⟨2, 2, ![1, 1, 1, 4]⟩

/-- A fresh ledger with allowance 100. -/
def s1 : State 4 := ⟨100, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩

/-- The same fresh ledger for `Veil.Kernel`. -/
def ks1 : Kernel.State 4 := ⟨100, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩

/-- Stated demands. -/
def D2 : Fin 4 → ℕ := ![6, 4, 4, 5]

/-- The three-tier plan: party 0 in full (6), parties 1 and 2 at the common level 2, party 3 nothing. -/
def E2 : Fin 4 → ℕ := ![6, 2, 2, 0]

-- True cost: Top_2(6, 2, 2, 0) = 8, so 2·8 + (6 + 2 + 2 + 0) = 26. The certificate at θ = 2 (the 2nd largest limit):
-- 2·(2·2 + (4 + 0 + 0 + 0)) + 10 = 26. At θ = 0 it is 2·(0 + 10) + 10 = 30.

theorem seeded_tiers : tierPlan {0} {3} 2 D2 = E2 := by
  sorry

theorem seeded_lpCost : lpCost P1 2 E2 = 26 := by
  sorry

theorem seeded_lpCost_zero : lpCost P1 0 E2 = 30 := by
  sorry

/-- The tiered plan is admitted: allot 26 at threshold 2, admit each party its tier. Accepted, with 74 remaining. -/
theorem seeded_tiered_admitted :
    (run P1 s1 [.newRound 26 2 E2 D2, .admit 0 6, .admit 1 2, .admit 2 2]).map (·.remaining) = some 74 := by
  sorry

/-- `Veil.Kernel` refuses the tiered plan at the same allotment, at every cap and with every stated demand: to admit `6`
to party 0 the cap must be at least `6`, and then the round costs at least `2·2·6 + 1·6 = 30 > 26`. -/
theorem seeded_kernel_refuses_tiers (θ : ℕ) (D : Fin 4 → ℕ) :
    (Kernel.run P1 ks1 [.newRound 26 θ D, .admit 0 6, .admit 1 2, .admit 2 2]).isNone = true := by
  sorry

/-- Fault 1, overspend: a second round of 80 when 74 remains. Refused. -/
theorem seeded_overspend : (run P1 s1 [.newRound 26 2 E2 D2, .newRound 80 2 E2 D2]).isNone = true := by
  sorry

/-- Fault 2, a certificate outside the allotment: allot 25 for the plan (cost 26 at its best threshold). Refused. -/
theorem seeded_cert_outside : (run P1 s1 [.newRound 25 2 E2 D2]).isNone = true := by
  sorry

/-- The threshold is checked as given: the plan at threshold 0 costs 30 and is refused at 26. -/
theorem seeded_wrong_threshold : (run P1 s1 [.newRound 26 0 E2 D2]).isNone = true := by
  sorry

/-- Fault 3, exposure beyond a party's limit though within its demand: party 1 has limit 2 and demand 4. Refused. -/
theorem seeded_beyond_limit : (run P1 s1 [.newRound 26 2 E2 D2, .admit 1 3]).isNone = true := by
  sorry

/-- Fault 3, a party excluded by a zero limit is admitted nothing, though its demand is 5. Refused. -/
theorem seeded_excluded : (run P1 s1 [.newRound 26 2 E2 D2, .admit 3 1]).isNone = true := by
  sorry

/-- Fault 4, exit while a referral is pending. Refused; after resolution, exit is accepted. -/
theorem seeded_exit_pending : (run P1 s1 [.newRound 26 2 E2 D2, .refer 1, .exit 1]).isNone = true := by
  sorry

theorem seeded_exit_after_resolve :
    (run P1 s1 [.newRound 26 2 E2 D2, .refer 1, .resolve 1, .exit 1]).isSome = true := by
  sorry

/-- `Veil.Kernel`'s sound round, read through the embedding, is accepted here with the same 40 remaining. -/
theorem seeded_embed_sound_round :
    (run Kernel.P0 (embed Kernel.s0) ([.newRound 60 4 Kernel.D1, .admit 0 4, .admit 1 4, .admit 2 4].map
      embedEvent)).map (·.remaining) = some 40 := by
  sorry

end Veil.KernelLimits
