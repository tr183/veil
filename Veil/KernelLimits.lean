/-
veil: the admission kernel with a limit for each party, checked by the linear-programming form of Top_m (Section 12).
PROOFS, 4 December 2026.
The definitions and statements are those of statements/KernelLimits_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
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
  cases e with
  | newRound a θ e D =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; simp only; omega
  | admit p x =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; simp
  | refer p => simp only [step, Option.some.injEq] at h; cases h; simp
  | resolve p => simp only [step, Option.some.injEq] at h; cases h; simp
  | exit p =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; simp

/-- **Item 1 (the ledger).** Along every accepted trace the allowance is conserved between what remains and what has
been allotted, and what remains never rises: no restart, no earning back, no refund. -/
theorem run_conserves (P : Params n) : ∀ (es : List (Event n)) (s s' : State n), run P s es = some s' →
    s'.remaining + s'.spent = s.remaining + s.spent ∧ s'.remaining ≤ s.remaining := by
  intro es
  induction es with
  | nil => intro s s' h; simp only [run, Option.some.injEq] at h; subst h; exact ⟨rfl, le_rfl⟩
  | cons e es ih =>
    intro s s' h
    simp only [run] at h
    cases hs : step P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      obtain ⟨h1, h2⟩ := step_conserves P s s1 e hs
      obtain ⟨h3, h4⟩ := ih s1 s' h
      exact ⟨by omega, by omega⟩

/-- **Item 1 (spend).** From a fresh ledger with allowance `L₀`, every accepted trace allots at most `L₀` in all. -/
theorem run_spent_le (P : Params n) (es : List (Event n)) (s s' : State n) (h0 : s.spent = 0)
    (h : run P s es = some s') : s'.spent ≤ s.remaining := by
  have := (run_conserves P es s s' h).1
  omega

/-- **Item 2 (step).** Every accepted step keeps the invariant. -/
theorem step_inv (P : Params n) (s s' : State n) (e : Event n) (hI : Inv P s) (h : step P s e = some s') :
    Inv P s' := by
  obtain ⟨hexp, hcost⟩ := hI
  cases e with
  | newRound a θ e D =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h
      exact ⟨fun p => Nat.zero_le _, hg.2⟩
  | admit p x =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h
      refine ⟨fun q => ?_, hcost⟩
      by_cases hq : q = p
      · subst hq; simp only [Function.update_self]; exact hg.2.2
      · simp only [Function.update_of_ne hq]; exact hexp q
  | refer p => simp only [step, Option.some.injEq] at h; cases h; exact ⟨hexp, hcost⟩
  | resolve p => simp only [step, Option.some.injEq] at h; cases h; exact ⟨hexp, hcost⟩
  | exit p =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; exact ⟨hexp, hcost⟩

/-- **Item 2 (trace).** Every accepted trace keeps the invariant. -/
theorem run_inv (P : Params n) : ∀ (es : List (Event n)) (s s' : State n), Inv P s → run P s es = some s' →
    Inv P s' := by
  intro es
  induction es with
  | nil => intro s s' hI h; simp only [run, Option.some.injEq] at h; subst h; exact hI
  | cons e es ih =>
    intro s s' hI h
    simp only [run] at h
    cases hs : step P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 => rw [hs] at h; exact ih s1 s' (step_inv P s s1 e hI hs) h

/-! ### The cover -/

/-- (helper) The linear-programming form bounds every set of at most `m` parties, in natural numbers and at every
threshold: `Σ_{p ∈ A} e p ≤ m·θ + Σ_p (e p − θ)⁺` when `|A| ≤ m`. -/
theorem sum_le_lp (m θ : ℕ) (e : Fin n → ℕ) (A : Finset (Fin n)) (hA : A.card ≤ m) :
    ∑ p ∈ A, e p ≤ m * θ + ∑ p, (e p - θ) := by
  calc ∑ p ∈ A, e p ≤ ∑ p ∈ A, (θ + (e p - θ)) := Finset.sum_le_sum fun p _ => by omega
    _ = A.card * θ + ∑ p ∈ A, (e p - θ) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ m * θ + ∑ p, (e p - θ) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Finset.sum_le_sum_of_subset (Finset.subset_univ A))

/-- **Item 3 (cover's arithmetic).** In every state the kernel keeps, any set of at most `m` parties carries a certified
deliberate hazard that, added to every party's own, is within the round's allotment. -/
theorem cover_nat (P : Params n) (s : State n) (hI : Inv P s) (A : Finset (Fin n)) (hA : A.card ≤ P.m) :
    P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot := by
  obtain ⟨hexp, hcost⟩ := hI
  have h0 : ∀ p, s.exp p ≤ s.lim p := fun p => le_trans (hexp p) (min_le_right _ _)
  have h1 : ∑ p ∈ A, s.exp p ≤ P.m * s.thr + ∑ p, (s.lim p - s.thr) :=
    le_trans (Finset.sum_le_sum fun p _ => h0 p) (sum_le_lp P.m s.thr s.lim A hA)
  have h2 : ∑ p, P.u p * s.exp p ≤ ∑ p, P.u p * s.lim p :=
    Finset.sum_le_sum fun p _ => Nat.mul_le_mul_left _ (h0 p)
  have h3 := Nat.mul_le_mul_left P.c h1
  unfold lpCost at hcost
  omega

/-- **Item 3 (cover).** With premise (H) for the round, the adversary holding a set `A` of at most `m` parties and the
routes outside the bottleneck left out, the chance of a severe harm in the round is within its allotment. The integers
are read in a unit `scale > 0`. -/
theorem cover_real (P : Params n) (s : State n) (hI : Inv P s) (A : Finset (Fin n)) (hA : A.card ≤ P.m)
    (scale harm : ℝ) (hscale : 0 < scale)
    (hH : harm ≤ ((P.c : ℝ) * ∑ p ∈ A, (s.exp p : ℝ) + ∑ p, (P.u p : ℝ) * (s.exp p : ℝ)) / scale) :
    harm ≤ (s.allot : ℝ) / scale := by
  have h := cover_nat P s hI A hA
  have hc : ((P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p : ℕ) : ℝ) ≤ (s.allot : ℝ) := by exact_mod_cast h
  push_cast at hc
  exact le_trans hH (div_le_div_of_nonneg_right hc hscale.le)

/-- (helper) A fresh ledger, with threshold `0`, every limit `0` and nothing admitted, satisfies the invariant (the
certificate of zero limits at threshold `0` is `0`). -/
theorem fresh_inv (P : Params n) (s : State n) (hthr : s.thr = 0) (hlim : ∀ p, s.lim p = 0)
    (hexp : ∀ p, s.exp p = 0) : Inv P s := by
  refine ⟨fun p => by rw [hexp p]; exact Nat.zero_le _, ?_⟩
  simp [lpCost, hthr, hlim]

/-- **Item 3 (cover along a trace).** Along every accepted trace from a fresh ledger, any set of at most `m` parties
carries, with every party's own hazard, at most the round's allotment. -/
theorem run_cover (P : Params n) (es : List (Event n)) (s s' : State n) (hthr : s.thr = 0) (hlim : ∀ p, s.lim p = 0)
    (hexp : ∀ p, s.exp p = 0) (h : run P s es = some s') (A : Finset (Fin n)) (hA : A.card ≤ P.m) :
    P.c * ∑ p ∈ A, s'.exp p + ∑ p, P.u p * s'.exp p ≤ s'.allot := by
  exact cover_nat P s' (run_inv P es s s' (fresh_inv P s hthr hlim hexp) h) A hA

/-! ### Holds and exits -/

/-- **Item 4 (the hold).** A held party is admitted no new work and cannot exit, while at most one referral against the
party is outstanding: the hold is one bit for each party, as in `Veil.Kernel` (`Veil.KernelCases` states the general
case). -/
theorem held_blocks (P : Params n) (s : State n) (p : Fin n) (hp : s.held p = true) (x : ℕ) :
    step P s (.admit p x) = none ∧ step P s (.exit p) = none := by
  constructor <;> simp [step, hp]

/-- **Item 4 (exit).** A party that has exited is admitted no new work. -/
theorem gone_blocks (P : Params n) (s : State n) (p : Fin n) (hp : s.gone p = true) (x : ℕ) :
    step P s (.admit p x) = none := by
  simp [step, hp]

/-! ### The certificate is sound and complete -/

/-- (helper) The certificate read in the reals: natural subtraction is `max (· − θ) 0`. -/
theorem lpCost_cast (P : Params n) (θ : ℕ) (e : Fin n → ℕ) :
    ((lpCost P θ e : ℕ) : ℝ) =
      (P.c : ℝ) * ((P.m : ℝ) * (θ : ℝ) + ∑ p, max ((e p : ℝ) - (θ : ℝ)) 0) + ∑ p, (P.u p : ℝ) * (e p : ℝ) := by
  have h : ∀ p, ((e p - θ : ℕ) : ℝ) = max ((e p : ℝ) - (θ : ℝ)) 0 := by
    intro p
    rcases le_total θ (e p) with h | h
    · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]
  unfold lpCost
  push_cast
  rw [Finset.sum_congr rfl fun p _ => h p]

/-- **The certificate is sound.** At every threshold `θ`, the certificate is at least the true certified hazard of the
limits, `c·Top_m(e) + Σ_p u p · e p` (by `Veil.topSum_le_lp` for `m ≤ n`; for `m > n`, Top_m is `0` by convention). -/
theorem lpCost_sound (P : Params n) (θ : ℕ) (e : Fin n → ℕ) :
    (P.c : ℝ) * topSum P.m (fun p => (e p : ℝ)) + ∑ p, (P.u p : ℝ) * (e p : ℝ) ≤ ((lpCost P θ e : ℕ) : ℝ) := by
  rw [lpCost_cast]
  have hc : (0 : ℝ) ≤ (P.c : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt P.m n with hm | hm
  · have h := topSum_le_lp P.m (fun p => (e p : ℝ)) (θ : ℝ) (by simpa using hm)
    have := mul_le_mul_of_nonneg_left h hc
    linarith
  · rw [topSum_of_lt _ (by simpa using hm)]
    have h1 : (0 : ℝ) ≤ (P.m : ℝ) * (θ : ℝ) + ∑ p, max ((e p : ℝ) - (θ : ℝ)) 0 :=
      add_nonneg (by positivity) (Finset.sum_nonneg fun p _ => le_max_right _ _)
    have := mul_nonneg hc h1
    linarith

/-- (helper) For `m ≤ n`, a natural threshold attains the linear-programming form of Top_m of a natural vector: for
`0 < m` the least entry of a largest set of `m` parties, which is the `m`-th largest entry (fewer than `m` entries
exceed it and at least `m` reach it); for `m = 0` the sum of the entries. -/
theorem exists_nat_lp (m : ℕ) (e : Fin n → ℕ) (hm : m ≤ n) :
    ∃ θ : ℕ, topSum m (fun p => (e p : ℝ)) = (m : ℝ) * (θ : ℝ) + ∑ p, max ((e p : ℝ) - (θ : ℝ)) 0 ∧
      (0 < m → (Finset.univ.filter (fun p => θ < e p)).card < m ∧
        m ≤ (Finset.univ.filter (fun p => θ ≤ e p)).card) := by
  obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m (fun p => (e p : ℝ)) (by simpa using hm)
  -- a party outside a largest set has a limit at most every party's inside it (else swap them)
  have hex : ∀ p ∉ A, ∀ q ∈ A, e p ≤ e q := by
    intro p hp q hq
    have hpq : p ∉ A.erase q := fun h => hp (Finset.mem_of_mem_erase h)
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨q, hq⟩
    have hcard : (insert p (A.erase q)).card = m := by
      rw [Finset.card_insert_of_notMem hpq, Finset.card_erase_of_mem hq]
      omega
    have h1 := le_topSum m (fun p => (e p : ℝ)) _ hcard
    have h2 := Finset.sum_erase_add A (fun p => (e p : ℝ)) hq
    rw [Finset.sum_insert hpq] at h1
    have : (e p : ℝ) ≤ e q := by linarith
    exact_mod_cast this
  rcases A.eq_empty_or_nonempty with h0 | hne
  · -- `m = 0`: a threshold at least every limit
    have hm0 : m = 0 := by rw [← hA, h0, Finset.card_empty]
    refine ⟨∑ p, e p, ?_, fun h => absurd h (by omega)⟩
    have hz : ∀ p, max ((e p : ℝ) - ((∑ q, e q : ℕ) : ℝ)) 0 = 0 := by
      intro p
      have h1 : e p ≤ ∑ q, e q := Finset.single_le_sum (f := e) (fun q _ => Nat.zero_le _) (Finset.mem_univ p)
      have h2 : (e p : ℝ) ≤ ((∑ q, e q : ℕ) : ℝ) := by exact_mod_cast h1
      exact max_eq_right (by linarith)
    rw [Finset.sum_eq_zero fun p _ => hz p, ← hAe, h0, Finset.sum_empty, hm0]
    simp
  · -- `m > 0`: the least limit in a largest set
    obtain ⟨q₀, hq₀, hmin⟩ := Finset.exists_min_image A e hne
    have hout : ∀ p ∉ A, e p ≤ e q₀ := fun p hp => hex p hp q₀ hq₀
    refine ⟨e q₀, ?_, fun _ => ⟨?_, ?_⟩⟩
    · have hsplit : ∑ p ∈ A, max ((e p : ℝ) - e q₀) 0 + ∑ p ∈ Aᶜ, max ((e p : ℝ) - e q₀) 0 =
          ∑ p, max ((e p : ℝ) - e q₀) 0 := Finset.sum_add_sum_compl A _
      have hAin : ∑ p ∈ A, max ((e p : ℝ) - e q₀) 0 = ∑ p ∈ A, ((e p : ℝ) - e q₀) :=
        Finset.sum_congr rfl fun p hp => max_eq_left (by
          have : (e q₀ : ℝ) ≤ e p := by exact_mod_cast hmin p hp
          linarith)
      have hAout : ∑ p ∈ Aᶜ, max ((e p : ℝ) - e q₀) 0 = 0 :=
        Finset.sum_eq_zero fun p hp => max_eq_right (by
          have : (e p : ℝ) ≤ e q₀ := by exact_mod_cast hout p (Finset.mem_compl.mp hp)
          linarith)
      have hc : ∑ p ∈ A, ((e p : ℝ) - e q₀) = ∑ p ∈ A, (e p : ℝ) - (m : ℝ) * e q₀ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hA, nsmul_eq_mul]
      rw [← hAe]
      linarith
    · have hsub : Finset.univ.filter (fun p => e q₀ < e p) ⊆ A.erase q₀ := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_erase]
        refine ⟨fun h => by rw [h] at hp; exact lt_irrefl _ hp.2, ?_⟩
        by_contra hpA
        exact absurd (hout p hpA) (not_le.mpr hp.2)
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hq₀, hA] at this
      have hpos : 0 < m := by rw [← hA]; exact Finset.card_pos.mpr hne
      omega
    · have hsub : A ⊆ Finset.univ.filter (fun p => e q₀ ≤ e p) := by
        intro p hp
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ p, hmin p hp⟩
      have := Finset.card_le_card hsub
      rw [hA] at this
      exact this

/-- **The certificate is complete.** For `m ≤ n`, every limit vector whose true certified hazard
`c·Top_m(e) + Σ_p u p · e p` is within the allotment `a` passes the certificate at some natural threshold. -/
theorem lp_complete (P : Params n) (hm : P.m ≤ n) (e : Fin n → ℕ) (a : ℕ)
    (h : (P.c : ℝ) * topSum P.m (fun p => (e p : ℝ)) + ∑ p, (P.u p : ℝ) * (e p : ℝ) ≤ (a : ℝ)) :
    ∃ θ, lpCost P θ e ≤ a := by
  obtain ⟨θ, hθ, -⟩ := exists_nat_lp P.m e hm
  refine ⟨θ, ?_⟩
  have : ((lpCost P θ e : ℕ) : ℝ) ≤ (a : ℝ) := by rw [lpCost_cast, ← hθ]; exact h
  exact_mod_cast this

/-- **The certificate is complete at the `m`-th largest limit.** For `0 < m ≤ n`, the threshold can be taken to be the
`m`-th largest limit: fewer than `m` parties have a limit above it, and at least `m` have a limit at least it. -/
theorem lp_complete_mth (P : Params n) (hm0 : 0 < P.m) (hm : P.m ≤ n) (e : Fin n → ℕ) (a : ℕ)
    (h : (P.c : ℝ) * topSum P.m (fun p => (e p : ℝ)) + ∑ p, (P.u p : ℝ) * (e p : ℝ) ≤ (a : ℝ)) :
    ∃ θ, lpCost P θ e ≤ a ∧ (Finset.univ.filter (fun p => θ < e p)).card < P.m ∧
      P.m ≤ (Finset.univ.filter (fun p => θ ≤ e p)).card := by
  obtain ⟨θ, hθ, hmth⟩ := exists_nat_lp P.m e hm
  refine ⟨θ, ?_, hmth hm0⟩
  have : ((lpCost P θ e : ℕ) : ℝ) ≤ (a : ℝ) := by rw [lpCost_cast, ← hθ]; exact h
  exact_mod_cast this

/-- **The certificate is exact.** For `m ≤ n`, a limit vector passes the certificate at some threshold exactly when its
true certified hazard `c·Top_m(e) + Σ_p u p · e p` is within the allotment. -/
theorem lp_exact (P : Params n) (hm : P.m ≤ n) (e : Fin n → ℕ) (a : ℕ) :
    (∃ θ, lpCost P θ e ≤ a) ↔
      (P.c : ℝ) * topSum P.m (fun p => (e p : ℝ)) + ∑ p, (P.u p : ℝ) * (e p : ℝ) ≤ (a : ℝ) := by
  constructor
  · rintro ⟨θ, hθ⟩
    exact le_trans (lpCost_sound P θ e) (by exact_mod_cast hθ)
  · exact lp_complete P hm e a

/-! ### Every plan within the allotment is admitted -/

/-- (helper) Admitting distinct free parties, each within its demand and limit, is accepted, and adds to each its
amount and to no other party; what remains of the allowance is unchanged. -/
theorem run_admits (P : Params n) (x : Fin n → ℕ) : ∀ (l : List (Fin n)) (s : State n), l.Nodup →
    (∀ p ∈ l, s.held p = false ∧ s.gone p = false ∧ s.exp p + x p ≤ min (s.dem p) (s.lim p)) →
    ∃ s', run P s (l.map fun p => Event.admit p (x p)) = some s' ∧ s'.remaining = s.remaining ∧
      (∀ p ∈ l, s'.exp p = s.exp p + x p) ∧ (∀ p, p ∉ l → s'.exp p = s.exp p) := by
  intro l
  induction l with
  | nil =>
    intro s _ _
    exact ⟨s, rfl, rfl, fun p hp => absurd hp (by simp), fun _ _ => rfl⟩
  | cons q l ih =>
    intro s hnd hall
    have hq := hall q (List.mem_cons_self)
    have hql : q ∉ l := (List.nodup_cons.mp hnd).1
    set s1 : State n := ⟨s.remaining, s.spent, s.allot, s.thr, s.lim, s.dem,
      Function.update s.exp q (s.exp q + x q), s.held, s.gone⟩ with hs1
    have hstep : step P s (.admit q (x q)) = some s1 := by
      simp only [step, hq, and_self, ↓reduceIte]
      rfl
    have hall1 : ∀ p ∈ l, s1.held p = false ∧ s1.gone p = false ∧ s1.exp p + x p ≤ min (s1.dem p) (s1.lim p) := by
      intro p hp
      have hpq : p ≠ q := fun h => hql (h ▸ hp)
      have := hall p (List.mem_cons_of_mem q hp)
      simp only [hs1, Function.update_of_ne hpq]
      exact this
    obtain ⟨s', hrun, hrem, hin, hout⟩ := ih s1 (List.nodup_cons.mp hnd).2 hall1
    refine ⟨s', ?_, hrem, ?_, ?_⟩
    · simp only [List.map_cons, run, hstep]
      exact hrun
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rw [hout p hql, hs1]
        simp
      · have hpq : p ≠ q := fun h => hql (h ▸ hp')
        rw [hin p hp', hs1]
        simp [Function.update_of_ne hpq]
    · intro p hp
      have hpq : p ≠ q := fun h => hp (h ▸ List.mem_cons_self)
      have hpl : p ∉ l := fun h => hp (List.mem_cons_of_mem q h)
      rw [hout p hpl, hs1]
      simp [Function.update_of_ne hpq]

/-- **Every plan within the allotment is admitted.** For `m ≤ n`, with every party free (not held, not gone), an
allotment within what remains, and limits `e ≤ D` whose true certified hazard `c·Top_m(e) + Σ_p u p · e p` is within
the allotment, some threshold opens the round, and admitting each party its whole limit is then accepted: the trace
ends with every party's exposure at its limit and the allotment debited. -/
theorem plan_admitted (P : Params n) (hm : P.m ≤ n) (s : State n) (a : ℕ) (e D : Fin n → ℕ)
    (hfree : ∀ p, s.held p = false ∧ s.gone p = false) (he : ∀ p, e p ≤ D p) (ha : a ≤ s.remaining)
    (h : (P.c : ℝ) * topSum P.m (fun p => (e p : ℝ)) + ∑ p, (P.u p : ℝ) * (e p : ℝ) ≤ (a : ℝ)) :
    ∃ θ s', run P s (.newRound a θ e D :: (List.finRange n).map fun p => .admit p (e p)) = some s' ∧
      (∀ p, s'.exp p = e p) ∧ s'.remaining = s.remaining - a := by
  obtain ⟨θ, hθ⟩ := lp_complete P hm e a h
  set s1 : State n := ⟨s.remaining - a, s.spent + a, a, θ, e, D, fun _ => 0, s.held, s.gone⟩ with hs1
  have hstep : step P s (.newRound a θ e D) = some s1 := by
    simp only [step]
    split_ifs with hc
    · rfl
    · exact absurd ⟨ha, hθ⟩ hc
  have hall : ∀ p ∈ List.finRange n, s1.held p = false ∧ s1.gone p = false ∧
      s1.exp p + e p ≤ min (s1.dem p) (s1.lim p) := by
    intro p _
    refine ⟨(hfree p).1, (hfree p).2, ?_⟩
    simp only [hs1]
    have := he p
    omega
  obtain ⟨s', hrun, hrem, hin, -⟩ := run_admits P e (List.finRange n) s1 (List.nodup_finRange n) hall
  refine ⟨θ, s', ?_, fun p => ?_, ?_⟩
  · simp only [run, hstep]
    exact hrun
  · rw [hin p (List.mem_finRange p)]
    simp [hs1]
  · rw [hrem]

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
  have he : ∀ p, tierPlan F Z ν D p ≤ D p := by
    intro p
    unfold tierPlan
    split_ifs <;> omega
  exact plan_admitted P hm s a (tierPlan F Z ν D) D hfree he ha h

/-! ### Everything `Veil.Kernel` admits is admitted -/

/-- **A common cap passes the certificate at the same cost.** The limits `min (D p) θ` of a common-cap round, read at
threshold `θ`, cost exactly `Veil.Kernel.capCost`. -/
theorem lpCost_common (P : Params n) (θ : ℕ) (D : Fin n → ℕ) :
    lpCost P θ (fun p => min (D p) θ) = Kernel.capCost P θ D := by
  unfold lpCost Kernel.capCost
  have h : ∀ p, min (D p) θ - θ = 0 := fun p => Nat.sub_eq_zero_of_le (min_le_right _ _)
  simp only [h, Finset.sum_const_zero, add_zero]
  ring

/-- **A common-cap round of `Veil.Kernel` passes the certificate.** Whenever `Veil.Kernel`'s check `capCost P θ D ≤ a`
passes, the certificate of the limits `min (D p) θ` at threshold `θ` passes. -/
theorem common_cap_passes (P : Params n) (θ a : ℕ) (D : Fin n → ℕ) (h : Kernel.capCost P θ D ≤ a) :
    lpCost P θ (fun p => min (D p) θ) ≤ a := by
  rw [lpCost_common]
  exact h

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
  cases e with
  | newRound a θ D =>
    simp only [Kernel.step] at h
    split_ifs at h with hg
    · cases h
      simp only [embedEvent, step]
      split_ifs with hc
      · rfl
      · exact absurd ⟨hg.1, common_cap_passes P θ a D hg.2⟩ hc
  | admit p x =>
    simp only [Kernel.step] at h
    split_ifs at h with hg
    · cases h
      have hmm : min (s.dem p) (min (s.dem p) s.cap) = min (s.dem p) s.cap := by omega
      simp only [embedEvent, step]
      split_ifs with hc
      · rfl
      · exact absurd ⟨hg.1, hg.2.1, show s.exp p + x ≤ min (s.dem p) (min (s.dem p) s.cap) by rw [hmm]; exact hg.2.2⟩ hc
  | refer p => simp only [Kernel.step, Option.some.injEq] at h; cases h; rfl
  | resolve p => simp only [Kernel.step, Option.some.injEq] at h; cases h; rfl
  | exit p =>
    simp only [Kernel.step] at h
    split_ifs at h with hg
    · cases h
      simp only [embedEvent, step]
      split_ifs with hc
      · rfl
      · exact absurd hg hc

/-- **The embedding.** Every trace `Veil.Kernel` accepts is accepted here, read through `embed` and `embedEvent`, and
ends in the state `Veil.Kernel` ends in: this kernel admits everything the common-cap kernel admits. -/
theorem embed_run (P : Params n) : ∀ (es : List (Kernel.Event n)) (s s' : Kernel.State n),
    Kernel.run P s es = some s' → run P (embed s) (es.map embedEvent) = some (embed s') := by
  intro es
  induction es with
  | nil => intro s s' h; simp only [Kernel.run, Option.some.injEq] at h; subst h; rfl
  | cons e es ih =>
    intro s s' h
    simp only [Kernel.run] at h
    cases hs : Kernel.step P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      simp only [List.map_cons, run, embed_step P s s1 e hs]
      exact ih s1 s' h

/-- **The embedding keeps the invariant.** A state within `Veil.Kernel`'s invariant is, read through `embed`, within
this kernel's. -/
theorem embed_inv (P : Params n) (s : Kernel.State n) (hI : Kernel.Inv P s) : Inv P (embed s) := by
  obtain ⟨hexp, hcost⟩ := hI
  refine ⟨fun p => ?_, ?_⟩
  · have := hexp p
    simp only [embed]
    omega
  · simp only [embed]
    exact common_cap_passes P s.cap s.allot s.dem hcost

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
  decide

theorem seeded_lpCost : lpCost P1 2 E2 = 26 := by
  decide

theorem seeded_lpCost_zero : lpCost P1 0 E2 = 30 := by
  decide

/-- The tiered plan is admitted: allot 26 at threshold 2, admit each party its tier. Accepted, with 74 remaining. -/
theorem seeded_tiered_admitted :
    (run P1 s1 [.newRound 26 2 E2 D2, .admit 0 6, .admit 1 2, .admit 2 2]).map (·.remaining) = some 74 := by
  decide

/-- `Veil.Kernel` refuses the tiered plan at the same allotment, at every cap and with every stated demand: to admit `6`
to party 0 the cap must be at least `6`, and then the round costs at least `2·2·6 + 1·6 = 30 > 26`. -/
theorem seeded_kernel_refuses_tiers (θ : ℕ) (D : Fin 4 → ℕ) :
    (Kernel.run P1 ks1 [.newRound 26 θ D, .admit 0 6, .admit 1 2, .admit 2 2]).isNone = true := by
  simp only [Kernel.run, Kernel.step, ks1]
  by_cases hg : Kernel.capCost P1 θ D ≤ 26
  · have hc := hg
    simp [Kernel.capCost, P1, Fin.sum_univ_four] at hc
    have h6 : ¬ (6 ≤ D 0 ∧ 6 ≤ θ) := by omega
    simp [hg, h6]
  · simp [hg]

/-- Fault 1, overspend: a second round of 80 when 74 remains. Refused. -/
theorem seeded_overspend : (run P1 s1 [.newRound 26 2 E2 D2, .newRound 80 2 E2 D2]).isNone = true := by
  decide

/-- Fault 2, a certificate outside the allotment: allot 25 for the plan (cost 26 at its best threshold). Refused. -/
theorem seeded_cert_outside : (run P1 s1 [.newRound 25 2 E2 D2]).isNone = true := by
  decide

/-- The threshold is checked as given: the plan at threshold 0 costs 30 and is refused at 26. -/
theorem seeded_wrong_threshold : (run P1 s1 [.newRound 26 0 E2 D2]).isNone = true := by
  decide

/-- Fault 3, exposure beyond a party's limit though within its demand: party 1 has limit 2 and demand 4. Refused. -/
theorem seeded_beyond_limit : (run P1 s1 [.newRound 26 2 E2 D2, .admit 1 3]).isNone = true := by
  decide

/-- Fault 3, a party excluded by a zero limit is admitted nothing, though its demand is 5. Refused. -/
theorem seeded_excluded : (run P1 s1 [.newRound 26 2 E2 D2, .admit 3 1]).isNone = true := by
  decide

/-- Fault 4, exit while a referral is pending. Refused; after resolution, exit is accepted. -/
theorem seeded_exit_pending : (run P1 s1 [.newRound 26 2 E2 D2, .refer 1, .exit 1]).isNone = true := by
  decide

theorem seeded_exit_after_resolve :
    (run P1 s1 [.newRound 26 2 E2 D2, .refer 1, .resolve 1, .exit 1]).isSome = true := by
  decide

/-- `Veil.Kernel`'s sound round, read through the embedding, is accepted here with the same 40 remaining. -/
theorem seeded_embed_sound_round :
    (run Kernel.P0 (embed Kernel.s0) ([.newRound 60 4 Kernel.D1, .admit 0 4, .admit 1 4, .admit 2 4].map
      embedEvent)).map (·.remaining) = some 40 := by
  decide

end Veil.KernelLimits
