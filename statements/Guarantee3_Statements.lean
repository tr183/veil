/-
veil: W19, the record that can be afforded once more and the welfare frontier (Section 10: Proposition 10.17 parts 2
and 5, Proposition 10.21(b); Appendix B, round 5). STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Guarantee3.lean` repeats every definition and statement word for
word. Its helper lemmas are not stated here. This file was made from the proof file by replacing each proof with
`sorry`.
Part A: Proposition 10.17(2) as restated on 5 December. A sequence of bounds valid for every `n` at once is modelled
with records `ℕ → Bool` (`true` an event) and every finite horizon: for every horizon `H` and rate `x`, the records of
`H` draws on which some bound up to `H` lies below `x` have chance at most `δ`. That holds for all `H` exactly when the
infinite-sequence statement does (the events increase with `H`). The sequence `1 − δ^(1/n)` while clean and `1` after
an event is proved valid in this sense directly (no martingale is needed for it); its running minimum is valid, equal
on clean records and keeps `1 − δ` after a clean draw and an event; and the price of recovery,
`(1 − x)^N ≤ δ − x^k (1 − x)^(m − k)`, is proved with the paper's worked counts. Part B: Proposition 10.17(5), the
honest seats' contribution not identified by the plant records (two installations with the same verdicts), and the
renewal chance against every adaptive conduct at least the binomial chance at `h + q̄`, with the worked figures of
Appendix B, round 5. The binomial machinery (`binCdf`, `binBelow`, `binAcc` and their lemmas) is `Veil.Final`'s
(release 28), exported under this namespace since the integration of release 33. Part C: Proposition
10.21(b) with `W` upper semicontinuous on the box and `H` convex and finite on `ℝⁿ` (W13's unreleased
`Veil.Frontier.welfare_frontier` takes `W` continuous; this module states the paper's weaker premise), and the
paper's counterexample: concavity alone does not give a least plan.
-/
import Mathlib
import Veil.Final

open scoped BigOperators

namespace Veil.Guarantee3

noncomputable section

/-! ## A. Proposition 10.17(2): the running minimum and the price of recovery -/

/-- The chance of a record `r` of `H` independent draws, each an event with chance `x`. -/
def recProb {H : ℕ} (x : ℝ) (r : Fin H → Bool) : ℝ :=
  ∏ i, if r i then x else 1 - x

/-- A record of `H` draws as a sequence, read as clean after its last draw. -/
def ext {H : ℕ} (r : Fin H → Bool) : ℕ → Bool :=
  fun i => if h : i < H then r ⟨i, h⟩ else false

/-- A sequence of bounds `U n` reads the record through its first `n` draws only. -/
def Adapted (U : ℕ → (ℕ → Bool) → ℝ) : Prop :=
  ∀ n (r r' : ℕ → Bool), (∀ i < n, r i = r' i) → U n r = U n r'

/-- **Valid for every `n` at once, at level `δ`.** For every horizon `H` and every rate `x ∈ (0, 1)`, the records of
`H` draws on which some bound `U n`, `n ≤ H`, lies below `x` have chance at most `δ`. -/
def AnytimeValid (δ : ℝ) (U : ℕ → (ℕ → Bool) → ℝ) : Prop :=
  ∀ (H : ℕ) (x : ℝ), 0 < x → x < 1 →
    ∑ r : Fin H → Bool, (if ∃ n ≤ H, U n (ext r) < x then recProb x r else 0) ≤ δ

/-- **The sequence of part 2.** `1 − δ^(1/n)` while the record of `n ≥ 1` draws is clean, and `1` at `n = 0` and from
the first event on. -/
def partSeq (δ : ℝ) : ℕ → (ℕ → Bool) → ℝ :=
  fun n r => if 0 < n ∧ ∀ i < n, r i = false then 1 - δ ^ ((n : ℝ)⁻¹) else 1

/-- **The running minimum** `min_{j ≤ n} U j` of a sequence of bounds. -/
def runMin (U : ℕ → (ℕ → Bool) → ℝ) (n : ℕ) (r : ℕ → Bool) : ℝ :=
  (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j => U j r)

/-- The number of events among the first `m` draws of a record. -/
def evCount (h : ℕ → Bool) (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => h i = true)).card

/-- **The sequence of part 2 reads the record through its first `n` draws.** -/
theorem partSeq_adapted (δ : ℝ) : Adapted (partSeq δ) := by
  sorry

/-- **Proposition 10.17(2), the sequence is valid for every `n` at once.** For `0 < δ < 1`, the bounds `1 − δ^(1/n)`
while the record is clean and `1` from its first event on lie below any rate `x ∈ (0, 1)` at some `n ≤ H`, for any
horizon `H`, with chance at most `δ`. -/
theorem partSeq_valid (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) : AnytimeValid δ (partSeq δ) := by
  sorry

/-- **Proposition 10.17(2), the sequence reaches the counts of part 1 on a clean record.** For `n ≥ 1`, `0 < δ < 1`
and `x ≤ 1`, the clean record's bound `1 − δ^(1/n)` lies below `x` exactly when `(1 − x)^n < δ`. -/
theorem partSeq_clean_below_iff (δ x : ℝ) (hδ0 : 0 < δ) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    partSeq δ n (fun _ => false) < x ↔ (1 - x) ^ n < δ := by
  sorry

/-- **The running minimum lies below `x` at some `n ≤ H` exactly when the sequence does.** -/
theorem runMin_crosses_iff (U : ℕ → (ℕ → Bool) → ℝ) (H : ℕ) (x : ℝ) (r : ℕ → Bool) :
    (∃ n ≤ H, runMin U n r < x) ↔ ∃ n ≤ H, U n r < x := by
  sorry

/-- **The running minimum of an adapted sequence is adapted.** -/
theorem runMin_adapted (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) : Adapted (runMin U) := by
  sorry

/-- **Proposition 10.17(2), the running minimum is valid for every `n` at once when the sequence is.** -/
theorem runMin_valid (U : ℕ → (ℕ → Bool) → ℝ) (δ : ℝ) (hV : AnytimeValid δ U) : AnytimeValid δ (runMin U) := by
  sorry

/-- **Proposition 10.17(2), on a clean record the running minimum is the sequence**, when the sequence's clean values
do not rise with `n`. -/
theorem runMin_clean (U : ℕ → (ℕ → Bool) → ℝ) (hanti : Antitone fun n => U n (fun _ => false)) (n : ℕ) :
    runMin U n (fun _ => false) = U n (fun _ => false) := by
  sorry

/-- **The clean values `1 − δ^(1/n)` of part 2 fall with `n`** (`1` at `n = 0`), for `0 < δ ≤ 1`. -/
theorem partSeq_clean_antitone (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Antitone fun n => partSeq δ n (fun _ => false) := by
  sorry

/-- **Proposition 10.17(2), the running minimum keeps after an event what the clean record had reached.** After one
clean draw and an event at the second, the running minimum of the sequence of part 2 is `1 − δ < 1` at every
`n ≥ 1`, where the sequence itself returns to `1`. -/
theorem runMin_keeps (δ : ℝ) (hδ0 : 0 < δ) (r : ℕ → Bool) (h0 : r 0 = false) (h1 : r 1 = true) {n : ℕ}
    (hn : 1 ≤ n) : runMin (partSeq δ) n r = 1 - δ ∧ 1 - δ < 1 ∧ (2 ≤ n → partSeq δ n r = 1) := by
  sorry

/-- **Proposition 10.17(2), the price of recovery.** Let `U` be adapted and valid for every `n` at once at level `δ`,
and `0 < x < 1`. If the clean record's bound lies below `x` at `N`, and the bound lies below `x` after `m` draws on a
record `h` whose first event comes before draw `N + 1` (at an index `i < N`, `i < m`), then, with `k ≥ 1` the events
among `h`'s first `m` draws, `(1 − x)^N ≤ δ − x^k (1 − x)^(m − k)`. -/
theorem recovery_price (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hV : AnytimeValid δ U) (N m : ℕ) (h : ℕ → Bool) (hclean : U N (fun _ => false) < x) (hrec : U m h < x)
    (hfirst : ∃ i < N, i < m ∧ h i = true) :
    1 ≤ evCount h m ∧ (1 - x) ^ N ≤ δ - x ^ evCount h m * (1 - x) ^ (m - evCount h m) := by
  sorry

/-- **Proposition 10.17's worked recovery counts (`examples/recovery_price.py`, part C).** At
`x = u₀ = δ_c = 1/1000`, after an event at the first draw, recovery by draw `m` needs `(1 − x)^N ≤ δ − x(1 − x)^(m−1)`
of the clean count `N`; the least such `N` is `9,265` at `m = 100`, `7,838` at `500`, `7,364` at `1,000`, `7,050` at
`2,000` and `6,912` at `5,000` (each holds at `N` and fails at `N − 1`). -/
theorem worked_recovery :
    ((1 - (1 : ℝ) / 1000) ^ 9265 ≤ 1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ (100 - 1) ∧
      1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ (100 - 1) < (1 - (1 : ℝ) / 1000) ^ 9264) ∧
    ((1 - (1 : ℝ) / 1000) ^ 7838 ≤ 1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ (500 - 1) ∧
      1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ (500 - 1) < (1 - (1 : ℝ) / 1000) ^ 7837) ∧
    ((1 - (1 : ℝ) / 1000) ^ 7364 ≤ 1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ (1000 - 1) ∧
      1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ (1000 - 1) < (1 - (1 : ℝ) / 1000) ^ 7363) ∧
    ((1 - (1 : ℝ) / 1000) ^ 7050 ≤ 1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ (2000 - 1) ∧
      1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ (2000 - 1) < (1 - (1 : ℝ) / 1000) ^ 7049) ∧
    ((1 - (1 : ℝ) / 1000) ^ 6912 ≤ 1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ (5000 - 1) ∧
      1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ (5000 - 1) < (1 - (1 : ℝ) / 1000) ^ 6911) := by
  sorry

/-- **Proposition 10.17(2) at the worked values: what recovery costs.** At `x = δ = 1/1000`, a sequence valid for every
`n` at once that lies below `x` on the clean record at `N` and, after an event at the first draw, by draw `100` (resp.
`2,000`) has `N ≥ 9,265` (resp. `N ≥ 7,050`); the clean record of part 1 needs only `6,905`. -/
theorem recovery_counts (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (hV : AnytimeValid (1 / 1000) U) (N : ℕ)
    (hclean : U N (fun _ => false) < 1 / 1000) (h : ℕ → Bool) (h0 : h 0 = true) (hrest : ∀ i, 0 < i → h i = false) :
    (U 100 h < 1 / 1000 → 9265 ≤ N) ∧ (U 2000 h < 1 / 1000 → 7050 ≤ N) := by
  sorry

/-- **The uniform mixture after an event at the first draw.** `∫₀¹ q (1 − q)^(m−1) dq = 1/(m(m + 1))` for `m ≥ 1`; so
after an event at the first draw and `m − 1` clean draws the mixture of the likelihood ratios at the rate `x` is
`1/(m(m + 1) x (1 − x)^(m−1))`. -/
theorem mixture_event_first (m : ℕ) (hm : 1 ≤ m) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (∫ q in (0 : ℝ)..1, q * (1 - q) ^ (m - 1)) = 1 / (m * (m + 1)) ∧
    (∫ q in (0 : ℝ)..1, (q / x) * ((1 - q) / (1 - x)) ^ (m - 1)) = 1 / (m * (m + 1) * x * (1 - x) ^ (m - 1)) := by
  sorry

/-- **The uniform mixture's recovery count (`examples/recovery_price.py`, part D).** At `x = u₀ = δ = 1/1000`, the
mixture after an event at the first draw exceeds `1/δ` at `u₀` first at draw `19,776`:
`m(m + 1)(999/1000)^(m−1) < 1` at `m = 19,776` and not at `19,775`; and the pair (`16,618` clean, `19,776` after the
event) meets the price of recovery: `(1 − x)^16618 + x(1 − x)^19775 ≤ δ`. -/
theorem worked_mixture_recovery :
    (19776 * 19777 : ℝ) * (999 / 1000) ^ 19775 < 1 ∧ 1 ≤ (19775 * 19776 : ℝ) * (999 / 1000) ^ 19774 ∧
    (1 - (1 : ℝ) / 1000) ^ 16618 ≤ 1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ 19775 := by
  sorry

/-- **The uniform mixture's value** after an event at the first draw and `m − 1` clean draws, at the rate `x`:
`1/(m(m + 1) x (1 − x)^(m−1))` (`mixture_event_first`). The mixture's bound rejects the rate `x` when this value
exceeds `1/δ`. -/
def mixEv (m : ℕ) (x : ℝ) : ℝ := 1 / (m * (m + 1) * x * (1 - x) ^ (m - 1))

/-- **Proposition 10.17(2), the uniform mixture recovers by draw `19,776` and not before.** At `u₀ = δ = 1/1000`,
after an event at the first draw and `19,775` clean draws, the mixture's value exceeds `1/δ = 1,000` at every rate
`x ∈ [u₀, 1)` (it rises with the rate there, `x(1 − x)^19775` falling on `[1/19776, 1]`), so its bound lies below
`u₀`; after an event at the first draw and `m − 1` clean draws with `1 ≤ m ≤ 19,775`, its value at `u₀` is at most
`1,000`, so `u₀` is not rejected and the bound is not below `u₀`. -/
theorem mixture_recovers :
    (∀ x : ℝ, 1 / 1000 ≤ x → x < 1 → 1000 < mixEv 19776 x) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 19775 → mixEv m (1 / 1000) ≤ 1000) := by
  sorry

/-! ## B. Proposition 10.17(5): the honest contribution, and renewal against every conduct -/

/-- **An installation of `N` seats** in which each seat passes every plant or none: the adversary's seats, the honest
seats' verdicts, and the adversary's conduct. -/
structure Installation (N : ℕ) where
  adv : Finset (Fin N)
  honestPass : Fin N → Bool
  conduct : Fin N → Bool

/-- A seat's verdict on every plant it grades: the adversary's conduct on its own seats, the honest verdict elsewhere. -/
def verdict {N : ℕ} (I : Installation N) (s : Fin N) : Bool :=
  if s ∈ I.adv then I.conduct s else I.honestPass s

/-- **The honest seats' contribution `π⁰₁`** to the pass chance of a plant graded by a seat the beacon draws
uniformly: the share of seats that are honest and pass. -/
def honestShare {N : ℕ} (I : Installation N) : ℝ :=
  ((Finset.univ.filter fun s => s ∉ I.adv ∧ I.honestPass s = true).card : ℝ) / N

/-- The adversary's seats' contribution to the pass chance. -/
def advShare {N : ℕ} (I : Installation N) : ℝ :=
  ((Finset.univ.filter fun s => s ∈ I.adv ∧ I.conduct s = true).card : ℝ) / N

/-- **The law of a plant record of `n` plants**, seat identities included: each plant's seat drawn by the beacon
uniformly from the `N` seats, independently of who holds them, and graded with that seat's verdict. -/
def recordLaw {N n : ℕ} (I : Installation N) (rec : Fin n → Fin N × Bool) : ℝ :=
  ∏ i, (1 / (N : ℝ)) * (if (rec i).2 = verdict I (rec i).1 then 1 else 0)

/-- The chance that a plan, certifying with chance `plan rec` on the record `rec`, certifies. -/
def certifyChance {N n : ℕ} (I : Installation N) (plan : (Fin n → Fin N × Bool) → ℝ) : ℝ :=
  ∑ rec, recordLaw I rec * plan rec

/-- **A plan valid for a bound at or below `x` on `π⁰₁`, at level `δ`, against a share `q̄`.** In every installation
with at most `q̄N` adversarial seats whose honest contribution exceeds `x`, it certifies with chance at most `δ`. (Only
installations whose seats pass every plant or none are asked, so this is weaker than validity over all conduct.) -/
def ValidPlan {N n : ℕ} (qbar x δ : ℝ) (plan : (Fin n → Fin N × Bool) → ℝ) : Prop :=
  ∀ I : Installation N, (I.adv.card : ℝ) ≤ qbar * N → x < honestShare I → certifyChance I plan ≤ δ

/-- **Proposition 10.17(5a), the honest contribution is not identified.** Let `N > 0` seats, `h = H/N`, `a = A/N`,
`q̄ = Q/N` with `A ≤ Q`, `H + A + Q ≤ N` and `x < h + a`. There are two installations, each with at most `Q`
adversarial seats: in the first the honest seats contribute `h` and the adversary's `a`; in the second the honest seats
contribute `h + a` and the adversary's nothing. Every seat gives the same verdict in both, so every plant record, seat
identities included, has the same law; and a plan valid for a bound at or below `x` on `π⁰₁` certifies in the first
with chance at most `δ`. -/
theorem honest_not_identified (N H A Q : ℕ) (hN : 0 < N) (hAQ : A ≤ Q) (hfit : H + A + Q ≤ N) (x δ : ℝ)
    (hx : x < ((H + A : ℕ) : ℝ) / N) :
    ∃ I₁ I₂ : Installation N, I₁.adv.card ≤ Q ∧ I₂.adv.card ≤ Q ∧
      honestShare I₁ = (H : ℝ) / N ∧ advShare I₁ = (A : ℝ) / N ∧
      honestShare I₂ = ((H + A : ℕ) : ℝ) / N ∧ advShare I₂ = 0 ∧
      (∀ s, verdict I₁ s = verdict I₂ s) ∧
      (∀ n (rec : Fin n → Fin N × Bool), recordLaw I₁ rec = recordLaw I₂ rec) ∧
      ∀ n (plan : (Fin n → Fin N × Bool) → ℝ), ValidPlan ((Q : ℝ) / N) x δ plan → certifyChance I₁ plan ≤ δ := by
  sorry

/-- **Proposition 10.17(5), a promise at an honest value needs `h + q̄ < x`.** With `N > 0` seats, honest value
`h = H/N`, share `q̄ = Q/N`, `H + 2Q ≤ N` and `h + q̄ > x`, there is an installation in which the honest seats contribute
`h`, the adversary holds `Q` seats and passes every plant they grade, and every plan valid for a bound at or below `x`
on `π⁰₁` at level `δ` certifies (renews) with chance at most `δ`. -/
theorem promise_needs_margin (N H Q : ℕ) (hN : 0 < N) (hfit : H + 2 * Q ≤ N) (x δ : ℝ)
    (hx : x < ((H + Q : ℕ) : ℝ) / N) :
    ∃ I : Installation N, I.adv.card ≤ Q ∧ honestShare I = (H : ℝ) / N ∧ advShare I = (Q : ℝ) / N ∧
      ∀ n (plan : (Fin n → Fin N × Bool) → ℝ), ValidPlan ((Q : ℝ) / N) x δ plan → certifyChance I plan ≤ δ := by
  sorry

/-- **The law of a plant record when the beacon draws seat `s` with chance `w s`** (`w ≥ 0`, summing to `1`), each
plant graded with its seat's verdict. With `w = 1/N` at every seat it is `recordLaw` (`recordLaw_eq_weighted`). -/
def wRecordLaw {M n : ℕ} (w : Fin M → ℝ) (I : Installation M) (rec : Fin n → Fin M × Bool) : ℝ :=
  ∏ i, w (rec i).1 * (if (rec i).2 = verdict I (rec i).1 then 1 else 0)

/-- The adversary's share of the beacon's draws. -/
def wAdvWeight {M : ℕ} (w : Fin M → ℝ) (I : Installation M) : ℝ :=
  ∑ s ∈ I.adv, w s

/-- **The honest seats' contribution `π⁰₁`** when seats are drawn with chances `w`. -/
def wHonestShare {M : ℕ} (w : Fin M → ℝ) (I : Installation M) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => s ∉ I.adv ∧ I.honestPass s = true), w s

/-- The adversary's seats' contribution when seats are drawn with chances `w`. -/
def wAdvShare {M : ℕ} (w : Fin M → ℝ) (I : Installation M) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => s ∈ I.adv ∧ I.conduct s = true), w s

/-- The chance that a plan certifies, seats drawn with chances `w`. -/
def wCertifyChance {M n : ℕ} (w : Fin M → ℝ) (I : Installation M) (plan : (Fin n → Fin M × Bool) → ℝ) : ℝ :=
  ∑ rec, wRecordLaw w I rec * plan rec

/-- **A plan valid for a bound at or below `x` on `π⁰₁` at level `δ`, seats drawn with chances `w`, against an
adversary holding at most a share `q̄` of the draws.** -/
def ValidPlanW {M n : ℕ} (w : Fin M → ℝ) (qbar x δ : ℝ) (plan : (Fin n → Fin M × Bool) → ℝ) : Prop :=
  ∀ I : Installation M, wAdvWeight w I ≤ qbar → x < wHonestShare w I → wCertifyChance w I plan ≤ δ

/-- **The uniform draw is the case of equal chances.** -/
theorem recordLaw_eq_weighted {N n : ℕ} (I : Installation N) (rec : Fin n → Fin N × Bool) :
    recordLaw I rec = wRecordLaw (fun _ => 1 / (N : ℝ)) I rec := by
  sorry

/-- The draw chances of the five-seat installation of `honest_not_identified_real`. -/
def wFive (h a qbar : ℝ) : Fin 5 → ℝ := ![h, a, qbar - a, a, 1 - h - a - qbar]

/-- The verdicts of the five seats: the first two pass every plant, the others none. -/
def passFive : Fin 5 → Bool := ![true, true, false, false, false]

/-- **Proposition 10.17(5a) for real `h`, `a`, `q̄`.** Let `h ≥ 0`, `0 ≤ a ≤ q̄`, `h + a + q̄ ≤ 1` and `x < h + a`, and
let the beacon draw seats with chances `w` (nonnegative, summing to `1`), the adversary holding at most a share `q̄` of
the draws. There are such chances and two installations, in the first of which the honest seats contribute `h` and
the adversary's `a`, and in the second `h + a` and nothing, with the same verdict at every seat, so every plant record,
seat identities included, has the same law; a plan valid for a bound at or below `x` on `π⁰₁` certifies in the first
with chance at most `δ`. -/
theorem honest_not_identified_real (h a qbar x δ : ℝ) (hh : 0 ≤ h) (ha : 0 ≤ a) (haq : a ≤ qbar)
    (hfit : h + a + qbar ≤ 1) (hx : x < h + a) :
    ∃ w : Fin 5 → ℝ, (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 ∧ ∃ I₁ I₂ : Installation 5,
      wAdvWeight w I₁ ≤ qbar ∧ wAdvWeight w I₂ ≤ qbar ∧
      wHonestShare w I₁ = h ∧ wAdvShare w I₁ = a ∧ wHonestShare w I₂ = h + a ∧ wAdvShare w I₂ = 0 ∧
      (∀ s, verdict I₁ s = verdict I₂ s) ∧
      (∀ n (rec : Fin n → Fin 5 × Bool), wRecordLaw w I₁ rec = wRecordLaw w I₂ rec) ∧
      ∀ n (plan : (Fin n → Fin 5 × Bool) → ℝ), ValidPlanW w qbar x δ plan → wCertifyChance w I₁ plan ≤ δ := by
  sorry

/-- **Proposition 10.17(5), a promise at an honest value needs `h + q̄ < x`, for real values.** With seats drawn with
chances, `h ≥ 0`, `q̄ ≥ 0`, `h + 2q̄ ≤ 1` and `h + q̄ > x`, there are draw chances and an installation in which the
honest seats contribute `h`, the adversary holds a share `q̄` of the draws and passes every plant its seats grade, and
every plan valid for a bound at or below `x` on `π⁰₁` certifies (renews) with chance at most `δ`. -/
theorem promise_needs_margin_real (h qbar x δ : ℝ) (hh : 0 ≤ h) (hq : 0 ≤ qbar) (hfit : h + 2 * qbar ≤ 1)
    (hx : x < h + qbar) :
    ∃ w : Fin 5 → ℝ, (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 ∧ ∃ I : Installation 5,
      wAdvWeight w I ≤ qbar ∧ wHonestShare w I = h ∧ wAdvShare w I = qbar ∧
      ∀ n (plan : (Fin n → Fin 5 × Bool) → ℝ), ValidPlanW w qbar x δ plan → wCertifyChance w I plan ≤ δ := by
  sorry

/-- The paper's seats `1` to `10` (indices `0` to `9`) pass every plant. -/
def passTen : Fin 100 → Bool := fun s => decide ((s : ℕ) < 10)

/-- The first installation of Appendix B, round 5: the adversary holds seats `1` to `5` and `11`. -/
def instA : Installation 100 :=
  ⟨Finset.univ.filter fun s => (s : ℕ) < 5 ∨ (s : ℕ) = 10, passTen, passTen⟩

/-- The second: the adversary holds seats `11` to `16`. -/
def instB : Installation 100 :=
  ⟨Finset.univ.filter fun s => 10 ≤ (s : ℕ) ∧ (s : ℕ) < 16, passTen, passTen⟩

/-- **Appendix B, round 5, the two installations (`examples/renewal_identify.py`, part A).** Among `100` seats of
which seats `1` to `10` pass every plant, the adversary holding seats `1` to `5` and `11`, or seats `11` to `16`, six
seats either way, gives the same verdict at every seat, so the same records, seat identities included; the honest
contributions are `1/20` and `1/10`, the second above `47/500`; the adversary's are `1/20` and `0`; and a plan valid at
`1/80,000` for a bound at or below `47/500` against the share `6/100` certifies in the first with chance at most
`1.25 × 10⁻⁵`. -/
theorem worked_two_installations :
    instA.adv.card = 6 ∧ instB.adv.card = 6 ∧ (∀ s, verdict instA s = verdict instB s) ∧
    honestShare instA = 1 / 20 ∧ advShare instA = 1 / 20 ∧ honestShare instB = 1 / 10 ∧ advShare instB = 0 ∧
    (47 / 500 : ℝ) < 1 / 10 ∧
    ∀ n (plan : (Fin n → Fin 100 × Bool) → ℝ), ValidPlan (6 / 100) (47 / 500) (1 / 80000) plan →
      certifyChance instA plan ≤ 1 / 80000 := by
  sorry

/-! The binomial chance `binCdf` and its machinery are `Veil.Final`'s (release 28), exported here. -/
export Veil.Final (binCdf binBelow binTerm_succ binBelow_succ binBelow_mono binAcc binAcc_step binAcc_eq
  binCdf_eq_binAcc binCdf_lt_of_nat binCdf_ge_of_nat)

/-- **The renewal chance of a plan grading `k` more plants and renewing on at most `c` passes**, when, given the past
`hist` (the verdicts so far), the next plant is passed with chance `p hist`. -/
def renewChance (p : List Bool → ℝ) : ℕ → ℕ → List Bool → ℝ
  | 0, _, _ => 1
  | k + 1, 0, hist => (1 - p hist) * renewChance p k 0 (hist ++ [false])
  | k + 1, c + 1, hist =>
      p hist * renewChance p k c (hist ++ [true]) + (1 - p hist) * renewChance p k (c + 1) (hist ++ [false])

/-- **Proposition 10.17(5b), renewal against every conduct.** Let a plan grade `n` plants once and renew on at most
`c` passes. If, given the past, a plant is passed with chance `hon + adv`, at most `h` through an honest seat
(`0 ≤ hon ≤ h`) and at most `q̄` through one of the adversary's (`0 ≤ adv ≤ q̄`), with `h + q̄ ≤ 1`, the plan renews
with chance at least `P(Bin(n, h + q̄) ≤ c)`, whatever the adversary's seats do; with equality when the chance is
`h + q̄` at every step. -/
theorem renew_ge_binom (hon adv : List Bool → ℝ) (h qbar : ℝ) (hh : ∀ s, 0 ≤ hon s ∧ hon s ≤ h)
    (hq : ∀ s, 0 ≤ adv s ∧ adv s ≤ qbar) (hhq : h + qbar ≤ 1) (n c : ℕ) :
    binCdf n c (h + qbar) ≤ renewChance (fun s => hon s + adv s) n c [] ∧
    renewChance (fun _ => h + qbar) n c [] = binCdf n c (h + qbar) := by
  sorry

/-- **Appendix B, round 5, renewal at an honest value (`examples/renewal_identify.py`, parts B and D).** At an honest
value of `1/20` with the adversary's six seats in a hundred passing every plant, the plant passes with chance
`1/20 + 6/100 = 11/100`, and the plan of `1,080` plants renewing on at most `63` passes renews with chance
`P(Bin(1080, 11/100) ≤ 63)`, between `2.752 × 10⁻⁹` and `2.753 × 10⁻⁹` (printed `2.8 × 10⁻⁹`). The plan of `12,384`
plants renewing on at most `1,029` passes renews with chance at least `0.9000065` at an honest value of `1/50`, whatever
the adversary's seats (share at most `6/100`) do, since `1/50 + 6/100 = 2/25`. And `47/500 − 6/100 = 17/500 = 0.034`:
an honest value `h` is coverable against every conduct only when `h + 6/100 < 47/500`. -/
theorem worked_renewal_identify :
    renewChance (fun _ => (1 / 20 : ℝ) + 6 / 100) 1080 63 [] = binCdf 1080 63 (11 / 100) ∧
    2752 / 10 ^ 12 ≤ binCdf 1080 63 (11 / 100) ∧ binCdf 1080 63 (11 / 100) < 2753 / 10 ^ 12 ∧
    (∀ hon adv : List Bool → ℝ, (∀ s, 0 ≤ hon s ∧ hon s ≤ 1 / 50) → (∀ s, 0 ≤ adv s ∧ adv s ≤ 6 / 100) →
      9000065 / 10 ^ 7 ≤ renewChance (fun s => hon s + adv s) 12384 1029 []) ∧
    (47 / 500 : ℝ) - 6 / 100 = 17 / 500 ∧ (17 / 500 : ℝ) = 0.034 := by
  sorry

/-! ## C. Proposition 10.21(b): the least hazard under a welfare constraint -/

section Welfare

variable {ι : Type*} [Fintype ι]

/-- **The box of plans** `0 ≤ e ≤ D`. -/
def planBox (D : ι → ℝ) : Set (ι → ℝ) := {e | ∀ p, 0 ≤ e p ∧ e p ≤ D p}

/-- **`H*_W(w)`**, the least hazard over the plans of the box with welfare at least `w`. -/
def welfareLeast (H W : (ι → ℝ) → ℝ) (D : ι → ℝ) (w : ℝ) : ℝ :=
  sInf (H '' {e | e ∈ planBox D ∧ w ≤ W e})

/-- **`H*`**, the least hazard over the box. -/
def leastHazardBox (H : (ι → ℝ) → ℝ) (D : ι → ℝ) : ℝ :=
  sInf (H '' planBox D)

omit [Fintype ι] in
/-- **Proposition 10.21(b), the most welfare on the box is attained.** `W` upper semicontinuous on the box `0 ≤ e ≤ D`,
`D ≥ 0`: some plan `ē` has `W e ≤ W ē = w̄` for every plan `e` of the box. -/
theorem welfare_max_exists (W : (ι → ℝ) → ℝ) (D : ι → ℝ) (hD : ∀ p, 0 ≤ D p)
    (hW : UpperSemicontinuousOn W (planBox D)) : ∃ ebar ∈ planBox D, ∀ e ∈ planBox D, W e ≤ W ebar := by
  sorry

/-- **Proposition 10.21(b), the least hazard under the welfare constraint exists.** With `H` convex and finite on
`ℝⁿ` and `W` upper semicontinuous on the box, for every `w` at most the welfare of some plan of the box (`w ≤ w̄`),
some plan `e` of the box with `W e ≥ w` has the least hazard among them, and `H*_W(w) = H(e)`. -/
theorem welfare_least_exists (H W : (ι → ℝ) → ℝ) (D : ι → ℝ) (hH : ConvexOn ℝ Set.univ H)
    (hW : UpperSemicontinuousOn W (planBox D)) (w : ℝ) (hw : ∃ e ∈ planBox D, w ≤ W e) :
    ∃ e ∈ planBox D, w ≤ W e ∧ (∀ f ∈ planBox D, w ≤ W f → H e ≤ H f) ∧ welfareLeast H W D w = H e := by
  sorry

/-- **Proposition 10.21(b), `H*_W` is nondecreasing.** For `w₁ ≤ w₂ ≤ w̄`, `H*_W(w₁) ≤ H*_W(w₂)`. -/
theorem welfareLeast_mono (H W : (ι → ℝ) → ℝ) (D : ι → ℝ) (hH : ConvexOn ℝ Set.univ H)
    (hW : UpperSemicontinuousOn W (planBox D)) (w₁ w₂ : ℝ) (h12 : w₁ ≤ w₂) (hw : ∃ e ∈ planBox D, w₂ ≤ W e) :
    welfareLeast H W D w₁ ≤ welfareLeast H W D w₂ := by
  sorry

/-- **Proposition 10.21(b), `H*_W` is convex where `W` is concave**, on the levels `w ≤ w̄` that some plan meets. -/
theorem welfareLeast_convex (H W : (ι → ℝ) → ℝ) (D : ι → ℝ) (hH : ConvexOn ℝ Set.univ H)
    (hW : UpperSemicontinuousOn W (planBox D)) (hWc : ConcaveOn ℝ (planBox D) W) :
    ConvexOn ℝ {w | ∃ e ∈ planBox D, w ≤ W e} (welfareLeast H W D) := by
  sorry

/-- **Proposition 10.21(b), the frontier.** With `H` convex and finite on `ℝⁿ`, `W` upper semicontinuous on the box
and `D ≥ 0`: a least plan `e*` of most welfare `w* = W e*` among the least plans exists; `H*_W(w) = H*` for `w ≤ w*`,
and `H*_W(w) > H*` for `w* < w ≤ w̄` (levels some plan meets). -/
theorem welfare_frontier_usc (H W : (ι → ℝ) → ℝ) (D : ι → ℝ) (hD : ∀ p, 0 ≤ D p) (hH : ConvexOn ℝ Set.univ H)
    (hW : UpperSemicontinuousOn W (planBox D)) :
    ∃ estar ∈ planBox D, IsMinOn H (planBox D) estar ∧
      (∀ e ∈ planBox D, IsMinOn H (planBox D) e → W e ≤ W estar) ∧
      (∀ w, w ≤ W estar → welfareLeast H W D w = leastHazardBox H D) ∧
      (∀ w, W estar < w → (∃ e ∈ planBox D, w ≤ W e) → leastHazardBox H D < welfareLeast H W D w) := by
  sorry

end Welfare

/-- **Proposition 10.21(b), concavity alone does not give a least plan.** On `[0, 1]` with `H(e) = e`, `W(0) = 0` and
`W(e) = 1` for `e > 0`: `W` is concave on `[0, 1]`, the plans with `W ≥ 1` are `(0, 1]`, and `H` has no least value
on them. -/
theorem welfare_concave_not_enough :
    let W : ℝ → ℝ := fun e => if e = 0 then 0 else 1
    ConcaveOn ℝ (Set.Icc 0 1) W ∧ {e ∈ Set.Icc (0 : ℝ) 1 | 1 ≤ W e} = Set.Ioc 0 1 ∧
      ¬ ∃ e ∈ Set.Icc (0 : ℝ) 1, 1 ≤ W e ∧ ∀ f ∈ Set.Icc (0 : ℝ) 1, 1 ≤ W f → e ≤ f := by
  sorry

end

end Veil.Guarantee3
