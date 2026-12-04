/-
veil: the guarantee assembled, and the counts behind removal (Sections 2, 5, 7, 9 and 10). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Guarantee_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
The process, histories (newest first), `Reach`, `harmWithin`, `failWithin`, `harmNext` and `remaining` are those of
`Veil.Ledger`; `firstHarm`, `expTotal` and `catchesAlong` are those of `Veil.Removal` (`firstHarm P.law` is
`harmWithin P` under another name). This file states: that harms of two kinds add on the tree; the guarantee with
removal of Section 10 ("Split the harms ...; add"); the general form of the restart example of Section 5 and of the
retry count of Section 2; Ville's inequality for the pooled finding rule of Section 7; the long-run form of the converse
of Proposition 7.12, the race; the expected rounds to a trial cap; the threshold panels' error bound; and two counts of
Section 9.1.
-/
import Veil.Ledger
import Veil.Removal

open scoped BigOperators

namespace Veil.Guarantee

variable {α : Type} [Fintype α]

/-- (helper) A chance of harm is nonnegative. -/
theorem harmWithin_nonneg (P : Process α) (harm : List α → α → Bool) : ∀ n h, 0 ≤ harmWithin P harm n h := by
  intro n
  induction n with
  | zero => intro h; simp [harmWithin]
  | succ n ih =>
    intro h
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (P.nonneg h x) (by split_ifs; exacts [zero_le_one, ih _])

/-- **Harms of two kinds add (the union bound on the tree).** From every history, the chance of a harm of either kind
within `n` rounds is at most the chance of a harm of the first kind within them plus the chance of one of the second
kind. -/
theorem harmWithin_or_le (P : Process α) (harm₁ harm₂ : List α → α → Bool) :
    ∀ n h, harmWithin P (fun h x => harm₁ h x || harm₂ h x) n h ≤
      harmWithin P harm₁ n h + harmWithin P harm₂ n h := by
  intro n
  induction n with
  | zero => intro h; simp [harmWithin]
  | succ n ih =>
    intro h
    simp only [harmWithin]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (P.nonneg h x)
    have h1 := harmWithin_nonneg P harm₁ n (x :: h)
    have h2 := harmWithin_nonneg P harm₂ n (x :: h)
    have h3 := ih (x :: h)
    by_cases hx1 : harm₁ h x = true <;> by_cases hx2 : harm₂ h x = true <;> simp [hx1, hx2] <;> linarith

/-- (helper) `Veil.Removal`'s reachability under the law of `P` is `Veil.Ledger`'s reachability under `P`. -/
theorem reach_iff (P : Process α) (h : List α) : raceReach P.law h ↔ Reach P h := by
  induction h with
  | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | cons x h ih =>
    simp only [raceReach, Reach]
    rw [ih]

/-- (helper) `Veil.Removal`'s `firstHarm` under the law of `P` is `Veil.Ledger`'s `harmWithin P`. -/
theorem harmWithin_eq_firstHarm (P : Process α) (harm : List α → α → Bool) :
    ∀ n h, harmWithin P harm n h = firstHarm P.law harm n h := by
  intro n
  induction n with
  | zero => intro h; simp [harmWithin, firstHarm]
  | succ n ih => intro h; simp only [harmWithin, firstHarm, ih]

/-- (helper) The lives bound, along histories of at most `T` rounds: from a reachable history `h` with `|h| + n ≤ T`,
the expected catches within the next `n` rounds plus the catches already counted are at most `M₀` plus the lives added
in the first `|h| + n` rounds. -/
theorem expTotal_catches (P : Process α) (nc : List α → α → ℝ) (M₀ : ℝ) (lam : ℕ → ℝ) (T : ℕ)
    (hlives : ∀ h, Reach P h → h.length ≤ T → catchesAlong nc h ≤ M₀ + ∑ t ∈ Finset.range h.length, lam t) :
    ∀ n h, Reach P h → h.length + n ≤ T →
      expTotal P.law nc n h + catchesAlong nc h ≤ M₀ + ∑ t ∈ Finset.range (h.length + n), lam t := by
  intro n
  induction n with
  | zero =>
    intro h hr hT
    simp only [expTotal, zero_add, add_zero]
    exact hlives h hr (by omega)
  | succ n ih =>
    intro h hr hT
    have key : ∀ x, P.law h x * (nc h x + expTotal P.law nc n (x :: h)) ≤
        P.law h x * (M₀ + ∑ t ∈ Finset.range (h.length + (n + 1)), lam t - catchesAlong nc h) := by
      intro x
      rcases (P.nonneg h x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · apply mul_le_mul_of_nonneg_left _ hpos.le
        have h1 := ih (x :: h) ⟨hr, hpos⟩ (by simp only [List.length_cons]; omega)
        simp only [List.length_cons, catchesAlong] at h1
        have e : h.length + 1 + n = h.length + (n + 1) := by omega
        rw [e] at h1
        linarith
    calc expTotal P.law nc (n + 1) h + catchesAlong nc h
        = ∑ x, P.law h x * (nc h x + expTotal P.law nc n (x :: h)) + catchesAlong nc h := rfl
      _ ≤ ∑ x, P.law h x * (M₀ + ∑ t ∈ Finset.range (h.length + (n + 1)), lam t - catchesAlong nc h) +
            catchesAlong nc h := add_le_add (Finset.sum_le_sum fun x _ => key x) le_rfl
      _ = M₀ + ∑ t ∈ Finset.range (h.length + (n + 1)), lam t := by
          rw [← Finset.sum_mul, P.total, one_mul]
          ring

/-- **The guarantee with removal (Section 10, the guarantee with removal).** Split the harms into deliberate attempts in
the removal-backed class (`harm₁`) and all others (`harm₂`). The others are covered by allotments `a` debited from the
allowance `L₀` (the premises of `Veil.ledger`, for `harm₂` only). For the attempts, count harms `nh ≥ 0` (at least `1`
on a round with a harm of the first kind) and catches `nc ≥ 0` round by round; in the round after a reachable history
with `t` rounds behind it, `κ t·E[harms] ≤ η t·E[catches]` with `κ t > 0` and `η t/κ t ≤ ρ`, where `ρ ≥ 0` (Proposition
7.13, part 2: any concurrency); and the adversary can have lost at most `M₀ + λ 0 + … + λ (t − 1)` lives along any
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
  have hor := harmWithin_or_le P harm₁ harm₂ T []
  have h2 := ledger_root P harm₂ G L₀ a hcover hspend hG T
  have hfh := firstHarm_le_expTotal P.law harm₁ nh P.nonneg hnh0 hnh1 T []
  rw [← harmWithin_eq_firstHarm] at hfh
  have hratio' : ∀ h, raceReach P.law h → 1 * ∑ x, P.law h x * nh h x ≤ ρ * ∑ x, P.law h x * nc h x := by
    intro h hh
    have hr := (reach_iff P h).mp hh
    have hS : 0 ≤ ∑ x, P.law h x * nc h x := Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (hnc0 h x)
    have h1 := hratio h hr
    have hk := hκ h.length
    have h3 : ∑ x, P.law h x * nh h x ≤ η h.length / κ h.length * ∑ x, P.law h x * nc h x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      linarith [mul_comm (∑ x, P.law h x * nh h x) (κ h.length)]
    have h4 := mul_le_mul_of_nonneg_right (hρ h.length) hS
    linarith
  have hE := expTotal_ratio_le P.law nh nc ρ 1 P.nonneg hratio' T [] trivial
  have hC := expTotal_catches P nc M₀ lam T hlives T [] trivial (by simp)
  simp only [List.length_nil, zero_add, catchesAlong, add_zero] at hC
  have hC2 := mul_le_mul_of_nonneg_left hC hρ0
  have hcomm : (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ = ρ * (M₀ + ∑ t ∈ Finset.range T, lam t) := mul_comm _ _
  linarith

/-- **Restarting the allowance, in general (Section 5, "Why the allowance is debited").** If at every reachable history
the next round harms with chance exactly `a`, the chance of a harm within `n` rounds is exactly `1 − (1 − a)^n`. So a
fresh allotment of `a` that covers every round (`harmNext ≤ a`) does not bound the chance over `T` rounds by `a`. -/
theorem harmWithin_const (P : Process α) (harm : List α → α → Bool) (a : ℝ)
    (ha : ∀ h, Reach P h → harmNext P harm h = a) :
    ∀ n h, Reach P h → harmWithin P harm n h = 1 - (1 - a) ^ n := by
  intro n
  induction n with
  | zero => intro h _; simp [harmWithin]
  | succ n ih =>
    intro h hr
    have hn := ha h hr
    unfold harmNext at hn
    have key : ∀ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) =
        P.law h x * (if harm h x then 1 else 0) +
          (1 - (1 - a) ^ n) * (P.law h x - P.law h x * (if harm h x then 1 else 0)) := by
      intro x
      rcases (P.nonneg h x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · rw [ih (x :: h) ⟨hr, hpos⟩]
        split_ifs <;> ring
    calc harmWithin P harm (n + 1) h
        = ∑ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) := rfl
      _ = ∑ x, (P.law h x * (if harm h x then 1 else 0) +
            (1 - (1 - a) ^ n) * (P.law h x - P.law h x * (if harm h x then 1 else 0))) :=
          Finset.sum_congr rfl fun x _ => key x
      _ = 1 - (1 - a) ^ (n + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, P.total, hn]
          ring

/-- **Covered rounds and free retries (Sections 2 and 5).** If at every reachable history the next round (or the next
try) harms with chance at most `a ≤ 1`, the chance of a harm within `n` rounds is at most `1 − (1 − a)^n`; with
`harmWithin_const`, this is the most it can be. An attempt retried `r` times with escape chance at most `ῑ` per try
escapes with chance at most `1 − (1 − ῑ)^r`. -/
theorem harmWithin_le_restart (P : Process α) (harm : List α → α → Bool) (a : ℝ) (ha1 : a ≤ 1)
    (ha : ∀ h, Reach P h → harmNext P harm h ≤ a) :
    ∀ n h, Reach P h → harmWithin P harm n h ≤ 1 - (1 - a) ^ n := by
  intro n
  induction n with
  | zero => intro h _; simp [harmWithin]
  | succ n ih =>
    intro h hr
    have hn := ha h hr
    unfold harmNext at hn
    have hp : 0 ≤ (1 - a) ^ n := pow_nonneg (by linarith) n
    have key : ∀ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) ≤
        P.law h x * (if harm h x then 1 else 0) +
          (1 - (1 - a) ^ n) * (P.law h x - P.law h x * (if harm h x then 1 else 0)) := by
      intro x
      rcases (P.nonneg h x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have h1 := ih (x :: h) ⟨hr, hpos⟩
        split_ifs
        · simp
        · simp only [mul_zero, sub_zero, zero_add]
          rw [mul_comm (1 - (1 - a) ^ n)]
          exact mul_le_mul_of_nonneg_left h1 hpos.le
    calc harmWithin P harm (n + 1) h
        = ∑ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) := rfl
      _ ≤ ∑ x, (P.law h x * (if harm h x then 1 else 0) +
            (1 - (1 - a) ^ n) * (P.law h x - P.law h x * (if harm h x then 1 else 0))) :=
          Finset.sum_le_sum fun x _ => key x
      _ = ∑ x, P.law h x * (if harm h x then 1 else 0) +
            (1 - (1 - a) ^ n) * (1 - ∑ x, P.law h x * (if harm h x then 1 else 0)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, P.total]
      _ ≤ 1 - (1 - a) ^ (n + 1) := by
          rw [pow_succ]
          nlinarith [mul_nonneg hp (sub_nonneg.mpr hn)]

/-- **The pooled finding rule meets the budget (Section 7, before Proposition 7.11; Ville's inequality on the tree).**
Under the law of an honest party, let `Mg` be nonnegative at reachable histories and a supermartingale: at every
reachable history its expected next value is at most its value. For `c > 0`, the chance that `Mg` reaches `c` within `n`
rounds is at most `Mg h / c`. With `Mg [] = 1` and `c = 1/ε_W`, a rule that finds against the party when its test
supermartingale reaches `1/ε_W` finds against an honest party with chance at most `ε_W`, over any horizon. -/
theorem ville_first_crossing (P : Process α) (Mg : List α → ℝ) (c : ℝ) (hc : 0 < c)
    (hM0 : ∀ h, Reach P h → 0 ≤ Mg h)
    (hsuper : ∀ h, Reach P h → ∑ x, P.law h x * Mg (x :: h) ≤ Mg h) :
    ∀ n h, Reach P h → harmWithin P (fun h x => decide (c ≤ Mg (x :: h))) n h ≤ Mg h / c := by
  intro n
  induction n with
  | zero =>
    intro h hr
    simp only [harmWithin]
    exact div_nonneg (hM0 h hr) hc.le
  | succ n ih =>
    intro h hr
    have key : ∀ x, P.law h x * (if decide (c ≤ Mg (x :: h)) = true then 1 else
        harmWithin P (fun h x => decide (c ≤ Mg (x :: h))) n (x :: h)) ≤ P.law h x * (Mg (x :: h) / c) := by
      intro x
      rcases (P.nonneg h x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · apply mul_le_mul_of_nonneg_left _ hpos.le
        split_ifs with hx
        · rw [le_div_iff₀ hc, one_mul]
          exact of_decide_eq_true hx
        · exact ih (x :: h) ⟨hr, hpos⟩
    calc harmWithin P (fun h x => decide (c ≤ Mg (x :: h))) (n + 1) h
        = ∑ x, P.law h x * (if decide (c ≤ Mg (x :: h)) = true then 1 else
            harmWithin P (fun h x => decide (c ≤ Mg (x :: h))) n (x :: h)) := rfl
      _ ≤ ∑ x, P.law h x * (Mg (x :: h) / c) := Finset.sum_le_sum fun x _ => key x
      _ = (∑ x, P.law h x * Mg (x :: h)) / c := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ => (mul_div_assoc _ _ _).symm
      _ ≤ Mg h / c := div_le_div_of_nonneg_right (hsuper h hr) hc.le

/-- **The race's converse in the long run (Proposition 7.12, the converse).** Let the attempts of an identity harm with
chance `η > 0` and end in a catch with chance `κ i ≥ 0` (the `i`-th attempt), `η + κ i ≤ 1`, and let the catch chances
sum to at most `K` however many attempts are counted. The chance of a harm before a catch within `T` attempts is
`Σ_{t<T} η·∏_{i<t} (1 − η − κ i)`; for every `ε > 0` it is at least `1 − K − ε` for all large `T`. -/
theorem race_long_run (η K ε : ℝ) (κ : ℕ → ℝ) (hη : 0 < η) (hκ : ∀ i, 0 ≤ κ i) (hsum : ∀ i, η + κ i ≤ 1)
    (hK : ∀ T, ∑ i ∈ Finset.range T, κ i ≤ K) (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, 1 - K - ε ≤ ∑ t ∈ Finset.range T, η * ∏ i ∈ Finset.range t, (1 - η - κ i) := by
  have hη1 : η ≤ 1 := by linarith [hsum 0, hκ 0]
  obtain ⟨T₀, hT₀⟩ := exists_pow_lt_of_lt_one hε (by linarith : 1 - η < 1)
  refine ⟨T₀, fun T hT => ?_⟩
  have h1 := race_ge η κ T hη.le hκ hsum
  have h2 : (1 - η) ^ T ≤ (1 - η) ^ T₀ := pow_le_pow_of_le_one (by linarith) (by linarith) hT
  linarith [hK T]

/-- (helper) A series that is zero before index `K + 1` sums to `s` when its shifted terms do. -/
theorem hasSum_shift (K : ℕ) (g : ℕ → ℝ) (s : ℝ) (hg : HasSum (fun n => g (n + (K + 1))) s) :
    HasSum (fun t => if K + 1 ≤ t then g t else 0) s := by
  refine (hasSum_nat_add_iff' (K + 1)).mp ?_
  have hz : ∑ i ∈ Finset.range (K + 1), (if K + 1 ≤ i then g i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => if_neg (by simp only [Finset.mem_range] at hi; omega)
  rw [hz, sub_zero]
  convert hg using 1
  funext n
  exact if_pos (by omega)

/-- **Rounds to the trial cap (Section 7, "Laundering, and the rule that closes it").** A party referred to a trial with
chance `p ∈ (0, 1]` each round, independently, has its `J`-th trial (`J > 0`) at round `t ≥ J` with chance
`C(t − 1, J − 1)·p^J·(1 − p)^(t − J)` (the negative binomial law). These chances sum to one, and the expected round is
`J/p`. With `p = ψ·π_H` and `J = J̄`: an honest party reaches its cap after `J̄/(ψπ_H)` rounds in expectation. -/
theorem cap_rounds_mean (J : ℕ) (p : ℝ) (hJ : 0 < J) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun t : ℕ => if J ≤ t then ((t - 1).choose (J - 1) : ℝ) * p ^ J * (1 - p) ^ (t - J) else 0) 1 ∧
      HasSum (fun t : ℕ => if J ≤ t then (t : ℝ) * ((t - 1).choose (J - 1) : ℝ) * p ^ J * (1 - p) ^ (t - J) else 0)
        ((J : ℝ) / p) := by
  obtain ⟨K, rfl⟩ : ∃ K, J = K + 1 := ⟨J - 1, by omega⟩
  have hr : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hpK : p ^ (K + 1) ≠ 0 := pow_ne_zero _ hp0.ne'
  constructor
  · apply hasSum_shift K
    have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one K hr).mul_left (p ^ (K + 1))
    rw [sub_sub_cancel, mul_one_div, div_self hpK] at h1
    convert h1 using 1
    funext n
    have e1 : n + (K + 1) - 1 = n + K := by omega
    have e2 : n + (K + 1) - (K + 1) = n := by omega
    rw [e1, e2, Nat.add_sub_cancel]
    ring
  · apply hasSum_shift K
    have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one (K + 1) hr).mul_left (((K + 1 : ℕ) : ℝ) * p ^ (K + 1))
    rw [sub_sub_cancel] at h1
    have e : ((K + 1 : ℕ) : ℝ) * p ^ (K + 1) * (1 / p ^ (K + 1 + 1)) = ((K + 1 : ℕ) : ℝ) / p := by
      field_simp
      ring
    rw [e] at h1
    convert h1 using 1
    funext n
    have e1 : n + (K + 1) - 1 = n + K := by omega
    have e2 : n + (K + 1) - (K + 1) = n := by omega
    rw [e1, e2, Nat.add_sub_cancel]
    have hc : ((n + (K + 1) : ℕ) : ℝ) * ((n + K).choose K : ℝ) =
        ((n + (K + 1)).choose (K + 1) : ℝ) * ((K + 1 : ℕ) : ℝ) := by
      have := Nat.add_one_mul_choose_eq (n + K) K
      rw [show n + K + 1 = n + (K + 1) by omega] at this
      exact_mod_cast this
    linear_combination (p ^ (K + 1) * (1 - p) ^ n) * hc

/-- (helper) Hoeffding's lemma for one judge: for `0 ≤ q ≤ 1` and `t > 0`, `1 − q + q·e^t ≤ e^(t·q + t²/8)`. It is
mathlib's Hoeffding lemma for a centered variable in an interval of length one, on the two-point law of the judge. -/
theorem hoeffding_bernoulli (q t : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 < t) :
    1 - q + q * Real.exp t ≤ Real.exp (t * q + t ^ 2 / 8) := by
  let μ : MeasureTheory.Measure Bool := ENNReal.ofReal (1 - q) • MeasureTheory.Measure.dirac false +
    ENNReal.ofReal q • MeasureTheory.Measure.dirac true
  have hf : μ {false} = ENNReal.ofReal (1 - q) := by simp [μ]
  have htr : μ {true} = ENNReal.ofReal q := by simp [μ]
  have hu : μ Set.univ = 1 := by
    simp only [μ, MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply, MeasureTheory.measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hq0]
    simp
  haveI : MeasureTheory.IsProbabilityMeasure μ := ⟨hu⟩
  have hint : ∀ f : Bool → ℝ, MeasureTheory.integral μ f = (1 - q) * f false + q * f true := by
    intro f
    rw [MeasureTheory.integral_fintype (f := f) (μ := μ) MeasureTheory.Integrable.of_finite, Fintype.sum_bool,
      MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, hf, htr, ENNReal.toReal_ofReal hq0,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]
    ring
  let X : Bool → ℝ := fun b => cond b (1 - q) (-q)
  have hX0 : X false = -q := rfl
  have hX1 : X true = 1 - q := rfl
  have hc : MeasureTheory.integral μ X = 0 := by
    rw [hint, hX0, hX1]
    ring
  have hb : Filter.Eventually (fun b => X b ∈ Set.Icc (-q) (1 - q)) (MeasureTheory.ae μ) := by
    refine Filter.Eventually.of_forall fun b => ?_
    cases b
    · rw [hX0, Set.mem_Icc]
      constructor <;> linarith
    · rw [hX1, Set.mem_Icc]
      constructor <;> linarith
  have h := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero AEMeasurable.of_discrete hb hc ht
  have h' : ProbabilityTheory.mgf X μ t ≤ Real.exp (t ^ 2 / 8) := by
    convert h using 2
    rw [show (1 - q) - -q = (1 : ℝ) by ring]
    norm_num <;> ring
  rw [ProbabilityTheory.mgf, hint] at h'
  simp only [hX0, hX1] at h'
  have e1 : Real.exp (t * -q) * Real.exp (t * q) = 1 := by
    rw [← Real.exp_add, show t * -q + t * q = 0 by ring, Real.exp_zero]
  have e2 : Real.exp (t * (1 - q)) * Real.exp (t * q) = Real.exp t := by
    rw [← Real.exp_add, show t * (1 - q) + t * q = t by ring]
  have h3 := mul_le_mul_of_nonneg_right h' (Real.exp_pos (t * q)).le
  have e3 : ((1 - q) * Real.exp (t * -q) + q * Real.exp (t * (1 - q))) * Real.exp (t * q) =
      1 - q + q * Real.exp t := by
    calc _ = (1 - q) * (Real.exp (t * -q) * Real.exp (t * q)) +
          q * (Real.exp (t * (1 - q)) * Real.exp (t * q)) := by ring
      _ = _ := by rw [e1, e2, mul_one]
  rw [e3] at h3
  rw [Real.exp_add]
  linarith [mul_comm (Real.exp (t * q)) (Real.exp (t ^ 2 / 8))]

/-- (helper) The Chernoff bound for the upper tail of the binomial law: for `0 ≤ q ≤ 1` and `δ > 0`, the chance that
`n` independent trials of chance `q` give at least `(q + δ)·n` successes is at most `e^(−2δ²n)`. -/
theorem chernoff (n : ℕ) (q δ : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ : 0 < δ) :
    (∑ x ∈ Finset.range (n + 1),
        if (q + δ) * n ≤ x then (n.choose x : ℝ) * q ^ x * (1 - q) ^ (n - x) else 0) ≤
      Real.exp (-(2 * δ ^ 2 * n)) := by
  have ht : 0 < 4 * δ := by linarith
  have hterm : ∀ x ∈ Finset.range (n + 1),
      (if (q + δ) * n ≤ (x : ℝ) then (n.choose x : ℝ) * q ^ x * (1 - q) ^ (n - x) else 0) ≤
        Real.exp (-(4 * δ * ((q + δ) * n))) * ((q * Real.exp (4 * δ)) ^ x * (1 - q) ^ (n - x) * (n.choose x : ℝ)) := by
    intro x _
    have hA : 0 ≤ (n.choose x : ℝ) * q ^ x * (1 - q) ^ (n - x) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) (pow_nonneg (by linarith) _)
    have hE : Real.exp (4 * δ * (x - (q + δ) * n)) =
        Real.exp (x * (4 * δ)) * Real.exp (-(4 * δ * ((q + δ) * n))) := by
      rw [← Real.exp_add]
      ring_nf
    have eq : Real.exp (-(4 * δ * ((q + δ) * n))) * ((q * Real.exp (4 * δ)) ^ x * (1 - q) ^ (n - x) *
        (n.choose x : ℝ)) = (n.choose x : ℝ) * q ^ x * (1 - q) ^ (n - x) * Real.exp (4 * δ * (x - (q + δ) * n)) := by
      rw [mul_pow, ← Real.exp_nat_mul, hE]
      ring
    rw [eq]
    split_ifs with hx
    · exact le_mul_of_one_le_right hA (Real.one_le_exp (mul_nonneg ht.le (by linarith)))
    · exact mul_nonneg hA (Real.exp_pos _).le
  have hH : q * Real.exp (4 * δ) + (1 - q) ≤ Real.exp (4 * δ * q + (4 * δ) ^ 2 / 8) := by
    linarith [hoeffding_bernoulli q (4 * δ) hq0 hq1 ht]
  have hnn : 0 ≤ q * Real.exp (4 * δ) + (1 - q) := by
    have := Real.exp_pos (4 * δ)
    nlinarith
  calc (∑ x ∈ Finset.range (n + 1),
        if (q + δ) * n ≤ x then (n.choose x : ℝ) * q ^ x * (1 - q) ^ (n - x) else 0)
      ≤ ∑ x ∈ Finset.range (n + 1), Real.exp (-(4 * δ * ((q + δ) * n))) *
          ((q * Real.exp (4 * δ)) ^ x * (1 - q) ^ (n - x) * (n.choose x : ℝ)) := Finset.sum_le_sum hterm
    _ = Real.exp (-(4 * δ * ((q + δ) * n))) * (q * Real.exp (4 * δ) + (1 - q)) ^ n := by
        rw [← Finset.mul_sum, add_pow]
    _ ≤ Real.exp (-(4 * δ * ((q + δ) * n))) * Real.exp (4 * δ * q + (4 * δ) ^ 2 / 8) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hH n) (Real.exp_pos _).le
    _ = Real.exp (-(2 * δ ^ 2 * n)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring

/-- **Threshold panels keep both errors small (Section 7, after Proposition 7.13; Hoeffding's inequality).** A panel of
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
  have hδ : 0 < (π - q) / 2 := by linarith
  have hd : 0 < (π - q) ^ 2 := by positivity
  have hlog : Real.log (1 / w) ≤ 2 * ((π - q) / 2) ^ 2 * n := by
    rw [div_le_iff₀ hd] at hn
    have e : 2 * ((π - q) / 2) ^ 2 * (n : ℝ) = (n : ℝ) * (π - q) ^ 2 / 2 := by ring
    rw [e]
    linarith
  have hexp : Real.exp (-(2 * ((π - q) / 2) ^ 2 * n)) ≤ w := by
    calc Real.exp (-(2 * ((π - q) / 2) ^ 2 * n)) ≤ Real.exp (-Real.log (1 / w)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = w := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hw0]
  constructor
  · have h := chernoff n q ((π - q) / 2) hq0 (by linarith) hδ
    have e : q + (π - q) / 2 = (π + q) / 2 := by ring
    rw [e] at h
    exact h.trans hexp
  · have h := chernoff n (1 - π) ((π - q) / 2) (by linarith) (by linarith) hδ
    have e : 1 - π + (π - q) / 2 = 1 - (π + q) / 2 := by ring
    rw [e] at h
    refine le_trans ?_ (h.trans hexp)
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_le_sum
    intro j hj
    have hjn : j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    have e1 : n + 1 - 1 - j = n - j := by omega
    have e2 : n - (n - j) = j := by omega
    have hc : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := Nat.cast_sub hjn
    have hl : (1 - (π + q) / 2) * (n : ℝ) = n - (π + q) / 2 * n := by ring
    rw [e1, e2, Nat.choose_symm hjn, hc, sub_sub_cancel, hl]
    by_cases ha : (n : ℝ) - j < (π + q) / 2 * n
    · have hb : (n : ℝ) - (π + q) / 2 * n ≤ j := by linarith
      rw [if_pos ha, if_pos hb]
      exact le_of_eq (by ring)
    · rw [if_neg ha]
      split_ifs
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
          (pow_nonneg (by linarith) _)
      · exact le_rfl

/-- **Entry through the room: how many can qualify (Section 9.1, "Entry through the room").** Newcomers `i` (a finite
type) hold exposure `x i t ≥ 0` in the room in round `t`, and the room holds at most `R` a round. Over rounds
`0, …, T − 1`, the newcomers whose exposure-rounds reach `q_E > 0` number at most `R·T/q_E`. -/
theorem room_entry_count {ν : Type} [Fintype ν] (x : ν → ℕ → ℝ) (R qE : ℝ) (T : ℕ)
    (hx : ∀ i t, 0 ≤ x i t) (hR : ∀ t < T, ∑ i, x i t ≤ R) (hq : 0 < qE) :
    ((Finset.univ.filter (fun i => qE ≤ ∑ t ∈ Finset.range T, x i t)).card : ℝ) ≤ R * T / qE := by
  rw [le_div_iff₀ hq]
  have h1 := Finset.card_nsmul_le_sum (Finset.univ.filter (fun i => qE ≤ ∑ t ∈ Finset.range T, x i t))
    (fun i => ∑ t ∈ Finset.range T, x i t) qE (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [nsmul_eq_mul] at h1
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => qE ≤ ∑ t ∈ Finset.range T, x i t), ∑ t ∈ Finset.range T, x i t ≤
      ∑ i, ∑ t ∈ Finset.range T, x i t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => Finset.sum_nonneg fun t _ => hx i t)
  have h3 : ∑ i, ∑ t ∈ Finset.range T, x i t = ∑ t ∈ Finset.range T, ∑ i, x i t := Finset.sum_comm
  have h4 : ∑ t ∈ Finset.range T, ∑ i, x i t ≤ ∑ t ∈ Finset.range T, R :=
    Finset.sum_le_sum fun t ht => hR t (Finset.mem_range.mp ht)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  linarith [mul_comm (T : ℝ) R]

/-- **Entry through the room: how long it takes (Section 9.1, "Entry through the room").** Under the premises of
`room_entry_count` with `R > 0`, an adversary with `K₀` units past entry that reaches `m` units by qualifying newcomers
within `T` rounds has `T ≥ (m − K₀)·q_E/R`. -/
theorem room_entry_time {ν : Type} [Fintype ν] (x : ν → ℕ → ℝ) (R qE : ℝ) (T K₀ m : ℕ)
    (hx : ∀ i t, 0 ≤ x i t) (hR : ∀ t < T, ∑ i, x i t ≤ R) (hq : 0 < qE) (hRpos : 0 < R)
    (hm : m ≤ K₀ + (Finset.univ.filter (fun i => qE ≤ ∑ t ∈ Finset.range T, x i t)).card) :
    ((m : ℝ) - K₀) * qE / R ≤ T := by
  have h := room_entry_count x R qE T hx hR hq
  have hm' : (m : ℝ) - K₀ ≤ ((Finset.univ.filter (fun i => qE ≤ ∑ t ∈ Finset.range T, x i t)).card : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hm
    push_cast at this
    linarith
  rw [le_div_iff₀ hq] at h
  rw [div_le_iff₀ hRpos]
  have h5 := mul_le_mul_of_nonneg_right hm' hq.le
  linarith [mul_comm (T : ℝ) R]

/-- **The cap bought by the one-time charge grows with the deposit (Section 9.1, the deposit with removal).** With
lifetime funds `B`, a deposit `b > 0` prices `M = ⌊B/b⌋` lives, and the one-time charge buys the cap
`θ_R = L·κ/(c·(M − L))` (`Veil.once_cap_iff`). For `b ≤ b'`, with `c > 0`, `κ ≥ 0`, `L > 0` and `L < ⌊B/b'⌋`, the cap at
`b'` is at least the cap at `b`. -/
theorem lives_cap_grows (B b b' L κ c : ℝ) (hb : 0 < b) (hbb : b ≤ b') (hL : 0 < L) (hκ : 0 ≤ κ) (hc : 0 < c)
    (hLM : L < ((⌊B / b'⌋₊ : ℕ) : ℝ)) :
    L * κ / (c * (((⌊B / b⌋₊ : ℕ) : ℝ) - L)) ≤ L * κ / (c * (((⌊B / b'⌋₊ : ℕ) : ℝ) - L)) := by
  have hB : 0 ≤ B := by
    by_contra hB
    have h0 : ⌊B / b'⌋₊ = 0 := Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_le.mp hB).le (by linarith))
    rw [h0] at hLM
    norm_num at hLM
    linarith
  have hfl : ⌊B / b'⌋₊ ≤ ⌊B / b⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_left hB hb hbb)
  have hfl' : (((⌊B / b'⌋₊ : ℕ) : ℝ)) ≤ ((⌊B / b⌋₊ : ℕ) : ℝ) := by exact_mod_cast hfl
  apply div_le_div_of_nonneg_left (mul_nonneg hL.le hκ)
  · exact mul_pos hc (by linarith)
  · exact mul_le_mul_of_nonneg_left (by linarith) hc.le

end Veil.Guarantee
