/-
veil: the guarantee assembled, and the counts behind removal (Sections 2, 5, 7, 9 and 10). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Guarantee.lean` repeats every definition and statement word for word.
The process, histories (newest first), `Reach`, `harmWithin`, `failWithin`, `harmNext` and `remaining` are those of
`Veil.Ledger`; `firstHarm`, `expTotal` and `catchesAlong` are those of `Veil.Removal` (`firstHarm P.law` is
`harmWithin P` under another name). This file states: that harms of two kinds add on the tree; the guarantee with
removal of Section 10 ("Split the harms ...; add"); the general form of the restart example of Section 5 and of the
retry count of Section 2; Ville's inequality for the pooled finding rule of Section 7; the long-run form of the converse
of Proposition 7.19, the race; the expected rounds to a trial cap; the threshold panels' error bound; and two counts of
Section 9.1.
-/
import Veil.Ledger
import Veil.Removal

open scoped BigOperators

namespace Veil.Guarantee

variable {α : Type} [Fintype α]

/-- **Harms of two kinds add (the union bound on the tree).** From every history, the chance of a harm of either kind
within `n` rounds is at most the chance of a harm of the first kind within them plus the chance of one of the second
kind. -/
theorem harmWithin_or_le (P : Process α) (harm₁ harm₂ : List α → α → Bool) :
    ∀ n h, harmWithin P (fun h x => harm₁ h x || harm₂ h x) n h ≤
      harmWithin P harm₁ n h + harmWithin P harm₂ n h := by
  sorry

/-- **The guarantee with removal (Section 10, the guarantee with removal).** Split the harms into deliberate attempts in
the removal-backed class (`harm₁`) and all others (`harm₂`). The others are covered by allotments `a` debited from the
allowance `L₀` (the premises of `Veil.ledger`, for `harm₂` only). For the attempts, count harms `nh ≥ 0` (at least `1`
on a round with a harm of the first kind) and catches `nc ≥ 0` round by round; in the round after a reachable history
with `t` rounds behind it, `κ t·E[harms] ≤ η t·E[catches]` with `κ t > 0` and `η t/κ t ≤ ρ`, where `ρ ≥ 0` (Proposition
7.20, part 2: any concurrency); and the adversary can have lost at most `M₀ + λ 0 + … + λ (t − 1)` lives along any
reachable history of `t ≤ T` rounds (`M₀` at the start, `λ s ≥ 0` added in round `s`). Then, with the certificates
holding at the start, the chance of a harm within `T` rounds is at most the chance that they fail within `T` rounds,
plus `(M₀ + Σ_{t<T} λ t)·ρ`, plus `L₀`. -/
theorem guarantee_with_removal (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
    (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h)
    (hG : G [] = true)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x)
    (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ) (hρ : ∀ t, η t / κ t ≤ ρ)
    (hratio : ∀ h, Reach P h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
    (hlam : ∀ t, 0 ≤ lam t)
    (hlives : ∀ h, Reach P h → h.length ≤ T → catchesAlong nc h ≤ M₀ + ∑ t ∈ Finset.range h.length, lam t) :
    harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
      failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  sorry

/-- **Restarting the allowance, in general (Section 5, "Why the allowance is debited").** If at every reachable history
the next round harms with chance exactly `a`, the chance of a harm within `n` rounds is exactly `1 − (1 − a)^n`. So a
fresh allotment of `a` that covers every round (`harmNext ≤ a`) does not bound the chance over `T` rounds by `a`. -/
theorem harmWithin_const (P : Process α) (harm : List α → α → Bool) (a : ℝ)
    (ha : ∀ h, Reach P h → harmNext P harm h = a) :
    ∀ n h, Reach P h → harmWithin P harm n h = 1 - (1 - a) ^ n := by
  sorry

/-- **Covered rounds and free retries (Sections 2 and 5).** If at every reachable history the next round (or the next
try) harms with chance at most `a ≤ 1`, the chance of a harm within `n` rounds is at most `1 − (1 − a)^n`; with
`harmWithin_const`, this is the most it can be. An attempt retried `r` times with escape chance at most `ῑ` per try
escapes with chance at most `1 − (1 − ῑ)^r`. -/
theorem harmWithin_le_restart (P : Process α) (harm : List α → α → Bool) (a : ℝ) (ha1 : a ≤ 1)
    (ha : ∀ h, Reach P h → harmNext P harm h ≤ a) :
    ∀ n h, Reach P h → harmWithin P harm n h ≤ 1 - (1 - a) ^ n := by
  sorry

/-- **The pooled finding rule meets the budget (Section 7, before Proposition 7.18; Ville's inequality on the tree).**
Under the law of an honest party, let `Mg` be nonnegative at reachable histories and a supermartingale: at every
reachable history its expected next value is at most its value. For `c > 0`, the chance that `Mg` reaches `c` within `n`
rounds is at most `Mg h / c`. With `Mg [] = 1` and `c = 1/ε_W`, a rule that finds against the party when its test
supermartingale reaches `1/ε_W` finds against an honest party with chance at most `ε_W`, over any horizon. -/
theorem ville_first_crossing (P : Process α) (Mg : List α → ℝ) (c : ℝ) (hc : 0 < c)
    (hM0 : ∀ h, Reach P h → 0 ≤ Mg h)
    (hsuper : ∀ h, Reach P h → ∑ x, P.law h x * Mg (x :: h) ≤ Mg h) :
    ∀ n h, Reach P h → harmWithin P (fun h x => decide (c ≤ Mg (x :: h))) n h ≤ Mg h / c := by
  sorry

/-- **The race's converse in the long run (Proposition 7.19, the converse).** Let the attempts of an identity harm with
chance `η > 0` and end in a catch with chance `κ i ≥ 0` (the `i`-th attempt), `η + κ i ≤ 1`, and let the catch chances
sum to at most `K` however many attempts are counted. The chance of a harm before a catch within `T` attempts is
`Σ_{t<T} η·∏_{i<t} (1 − η − κ i)`; for every `ε > 0` it is at least `1 − K − ε` for all large `T`. -/
theorem race_long_run (η K ε : ℝ) (κ : ℕ → ℝ) (hη : 0 < η) (hκ : ∀ i, 0 ≤ κ i) (hsum : ∀ i, η + κ i ≤ 1)
    (hK : ∀ T, ∑ i ∈ Finset.range T, κ i ≤ K) (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, 1 - K - ε ≤ ∑ t ∈ Finset.range T, η * ∏ i ∈ Finset.range t, (1 - η - κ i) := by
  sorry

/-- **Rounds to the trial cap (Section 7, "Laundering, and the rule that closes it").** A party referred to a trial with
chance `p ∈ (0, 1]` each round, independently, has its `J`-th trial (`J > 0`) at round `t ≥ J` with chance
`C(t − 1, J − 1)·p^J·(1 − p)^(t − J)` (the negative binomial law). These chances sum to one, and the expected round is
`J/p`. With `p = ψ·π_H` and `J = J̄`: an honest party reaches its cap after `J̄/(ψπ_H)` rounds in expectation. -/
theorem cap_rounds_mean (J : ℕ) (p : ℝ) (hJ : 0 < J) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun t : ℕ => if J ≤ t then ((t - 1).choose (J - 1) : ℝ) * p ^ J * (1 - p) ^ (t - J) else 0) 1 ∧
      HasSum (fun t : ℕ => if J ≤ t then (t : ℝ) * ((t - 1).choose (J - 1) : ℝ) * p ^ J * (1 - p) ^ (t - J) else 0)
        ((J : ℝ) / p) := by
  sorry

/-- **Threshold panels keep both errors small (Section 7, after Proposition 7.20; Hoeffding's inequality).** A panel of
`n` judges deciding independently finds against when at least the midpoint fraction `(π + q)/2` of them find against.
Each judge finds against an honest party with chance `q` and against an intercepted attempt with chance `π > q`. If
`n ≥ 2·ln(1/w)/(π − q)^2` with `0 < w ≤ 1`, the panel finds against an honest party with chance at most `w`, and fails
to find against an intercepted attempt with chance at most `w`. -/
theorem threshold_panel_errors (n : ℕ) (q π w : ℝ) (hq0 : 0 ≤ q) (hqπ : q < π) (hπ1 : π ≤ 1) (hw0 : 0 < w)
    (hw1 : w ≤ 1) (hn : 2 * Real.log (1 / w) / (π - q) ^ 2 ≤ n) :
    (∑ x ∈ Finset.range (n + 1),
        if (π + q) / 2 * n ≤ x then (n.choose x : ℝ) * q ^ x * (1 - q) ^ (n - x) else 0) ≤ w ∧
      (∑ x ∈ Finset.range (n + 1),
        if (x : ℝ) < (π + q) / 2 * n then (n.choose x : ℝ) * π ^ x * (1 - π) ^ (n - x) else 0) ≤ w := by
  sorry

/-- **Entry through the room: how many can qualify (Section 9.1, "Entry through the room").** Newcomers `i` (a finite
type) hold exposure `x i t ≥ 0` in the room in round `t`, and the room holds at most `R` a round. Over rounds
`0, …, T − 1`, the newcomers whose exposure-rounds reach `q_E > 0` number at most `R·T/q_E`. -/
theorem room_entry_count {ν : Type} [Fintype ν] (x : ν → ℕ → ℝ) (R qE : ℝ) (T : ℕ)
    (hx : ∀ i t, 0 ≤ x i t) (hR : ∀ t < T, ∑ i, x i t ≤ R) (hq : 0 < qE) :
    ((Finset.univ.filter (fun i => qE ≤ ∑ t ∈ Finset.range T, x i t)).card : ℝ) ≤ R * T / qE := by
  sorry

/-- **Entry through the room: how long it takes (Section 9.1, "Entry through the room").** Under the premises of
`room_entry_count` with `R > 0`, an adversary with `K₀` units past entry that reaches `m` units by qualifying newcomers
within `T` rounds has `T ≥ (m − K₀)·q_E/R`. -/
theorem room_entry_time {ν : Type} [Fintype ν] (x : ν → ℕ → ℝ) (R qE : ℝ) (T K₀ m : ℕ)
    (hx : ∀ i t, 0 ≤ x i t) (hR : ∀ t < T, ∑ i, x i t ≤ R) (hq : 0 < qE) (hRpos : 0 < R)
    (hm : m ≤ K₀ + (Finset.univ.filter (fun i => qE ≤ ∑ t ∈ Finset.range T, x i t)).card) :
    ((m : ℝ) - K₀) * qE / R ≤ T := by
  sorry

/-- **The cap bought by the one-time charge grows with the deposit (Section 9.1, the deposit with removal).** With
lifetime funds `B`, a deposit `b > 0` prices `M = ⌊B/b⌋` lives, and the one-time charge buys the cap
`θ_R = L·κ/(c·(M − L))` (`Veil.once_cap_iff`). For `b ≤ b'`, with `c > 0`, `κ ≥ 0`, `L > 0` and `L < ⌊B/b'⌋`, the cap at
`b'` is at least the cap at `b`. -/
theorem lives_cap_grows (B b b' L κ c : ℝ) (hb : 0 < b) (hbb : b ≤ b') (hL : 0 < L) (hκ : 0 ≤ κ) (hc : 0 < c)
    (hLM : L < ((⌊B / b'⌋₊ : ℕ) : ℝ)) :
    L * κ / (c * (((⌊B / b⌋₊ : ℕ) : ℝ) - L)) ≤ L * κ / (c * (((⌊B / b'⌋₊ : ℕ) : ℝ) - L)) := by
  sorry

end Veil.Guarantee
