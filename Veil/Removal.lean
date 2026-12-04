/-
veil: removal on incrimination. PROOFS, 4 December 2026.
The definitions and statements are those of statements/Removal_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`.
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

/-- (helper) The chance of a harm, of a catch without a harm, and of neither add up to the law's total. -/
theorem race_three_way (law : List α → α → ℝ) (harm caught : List α → α → Bool) (h : List α) :
    raceHarmNext law harm h + raceCatchNext law harm caught h +
      ∑ x, law h x * (if harm h x then 0 else if caught h x then 0 else 1) = ∑ x, law h x := by
  unfold raceHarmNext raceCatchNext
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

/-- (helper) The algebra of one step of the race bound: with `H + C + N = 1`, `κ·H ≤ η·C` and
`(η + κ)·p = η`, `H + p·N ≤ p`. -/
theorem race_step_alg (η κ p H C N : ℝ) (hηκ : 0 < η + κ) (hp : (η + κ) * p = η)
    (hsum : H + C + N = 1) (hr : κ * H ≤ η * C) : H + p * N ≤ p := by
  have h1 : (η + κ) * (H + p * N) ≤ (η + κ) * p := by
    have e : (η + κ) * (H + p * N) = (η + κ) * H + (η + κ) * p * N := by ring
    rw [e, hp]
    have e2 : η * H + η * C + η * N = η := by
      rw [← mul_add, ← mul_add, hsum, mul_one]
    linarith
  exact le_of_mul_le_mul_left h1 hηκ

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
  have hηκ : 0 < η + κ := by linarith
  have hne : η + κ ≠ 0 := hηκ.ne'
  have hp0 : 0 ≤ η / (η + κ) := div_nonneg hη hηκ.le
  have hp : (η + κ) * (η / (η + κ)) = η := by field_simp
  intro n
  induction n with
  | zero =>
    intro h _
    simp only [raceHarm]
    exact hp0
  | succ n ih =>
    intro h hh
    have key : ∀ x, law h x * (if harm h x then 1 else if caught h x then 0
        else raceHarm law harm caught n (x :: h)) ≤
        law h x * (if harm h x then 1 else 0) +
          η / (η + κ) * (law h x * (if harm h x then 0 else if caught h x then 0 else 1)) := by
      intro x
      rcases (hlaw0 h x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have r := mul_le_mul_of_nonneg_left (ih (x :: h) ⟨hh, hpos⟩) (hlaw0 h x)
        split_ifs
        · simp
        · simp
        · linarith
    have hsum := race_three_way law harm caught h
    rw [hlaw1 h] at hsum
    calc raceHarm law harm caught (n + 1) h
        = ∑ x, law h x * (if harm h x then 1 else if caught h x then 0
            else raceHarm law harm caught n (x :: h)) := by rw [raceHarm]
      _ ≤ ∑ x, (law h x * (if harm h x then 1 else 0) +
            η / (η + κ) * (law h x * (if harm h x then 0 else if caught h x then 0 else 1))) :=
          Finset.sum_le_sum (fun x _ => key x)
      _ = raceHarmNext law harm h + η / (η + κ) *
            ∑ x, law h x * (if harm h x then 0 else if caught h x then 0 else 1) := by
          unfold raceHarmNext
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ η / (η + κ) := race_step_alg η κ _ _ _ _ hηκ hp hsum (hratio h hh)

/-- **The race bound is tight when catches are summable (R1, converse).** For attempts that each cause a harm with
chance `η ≥ 0` and end in a catch with chance `κ i ≥ 0` (the `i`-th attempt), with `η + κ i ≤ 1`, the chance of a harm
before a catch within `T` attempts is at least `1 − (1 − η)^T − (κ 0 + … + κ (T − 1))`. (A consequence not stated
here: if `η > 0` and the catch chances sum to at most `K`, the adversary harms with chance at least `1 − K` in the
long run.) -/
theorem race_ge (η : ℝ) (κ : ℕ → ℝ) (T : ℕ) (hη : 0 ≤ η) (hκ : ∀ i, 0 ≤ κ i) (hsum : ∀ i, η + κ i ≤ 1) :
    1 - (1 - η) ^ T - ∑ i ∈ Finset.range T, κ i ≤
      ∑ t ∈ Finset.range T, η * ∏ i ∈ Finset.range t, (1 - η - κ i) := by
  have hid : ∀ T : ℕ, ∑ t ∈ Finset.range T, (η + κ t) * ∏ i ∈ Finset.range t, (1 - η - κ i) =
      1 - ∏ i ∈ Finset.range T, (1 - η - κ i) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
      ring
  have hf0 : ∀ i, 0 ≤ 1 - η - κ i := fun i => by linarith [hsum i]
  have hP1 : ∀ t, ∏ i ∈ Finset.range t, (1 - η - κ i) ≤ 1 := fun t =>
    Finset.prod_le_one₀ (fun i _ => hf0 i) (fun i _ => by linarith [hκ i])
  have hPT : ∏ i ∈ Finset.range T, (1 - η - κ i) ≤ (1 - η) ^ T := by
    calc ∏ i ∈ Finset.range T, (1 - η - κ i) ≤ ∏ i ∈ Finset.range T, (1 - η) :=
          Finset.prod_le_prod₀ (fun i _ => hf0 i) (fun i _ => by linarith [hκ i])
      _ = (1 - η) ^ T := by rw [Finset.prod_const, Finset.card_range]
  have hK : ∑ t ∈ Finset.range T, κ t * ∏ i ∈ Finset.range t, (1 - η - κ i) ≤
      ∑ i ∈ Finset.range T, κ i :=
    Finset.sum_le_sum (fun t _ => mul_le_of_le_one_right (hκ t) (hP1 t))
  have hsplit : ∑ t ∈ Finset.range T, (η + κ t) * ∏ i ∈ Finset.range t, (1 - η - κ i) =
      ∑ t ∈ Finset.range T, η * ∏ i ∈ Finset.range t, (1 - η - κ i) +
      ∑ t ∈ Finset.range T, κ t * ∏ i ∈ Finset.range t, (1 - η - κ i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  have h1 := hid T
  linarith

/-- The chance, from history `h`, that a harm occurs before the `M`-th catch within the next `n` steps, when each
catch takes one of `M` lives and the steps go on, one at a time, until the lives are gone. -/
def livesHarm (law : List α → α → ℝ) (harm caught : List α → α → Bool) : ℕ → ℕ → List α → ℝ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | M + 1, n + 1, h => ∑ x, law h x * (if harm h x then 1
      else if caught h x then livesHarm law harm caught M n (x :: h)
      else livesHarm law harm caught (M + 1) n (x :: h))

/-- (helper) The algebra of one step of the lives bound: with `H + C + N = 1`, `κ·H ≤ η·C`,
`q·(η + κ) = κ` and `Q ≥ 0`, `H + ((1 − Q)·C + (1 − Q·q)·N) ≤ 1 − Q·q`. -/
theorem lives_step_alg (η κ q Q H C N : ℝ) (hηκ : 0 < η + κ) (hq : q * (η + κ) = κ) (hQ : 0 ≤ Q)
    (hsum : H + C + N = 1) (hr : κ * H ≤ η * C) :
    H + ((1 - Q) * C + (1 - Q * q) * N) ≤ 1 - Q * q := by
  have key : (η + κ) * (1 - Q * q - (H + ((1 - Q) * C + (1 - Q * q) * N))) = Q * (η * C - κ * H) := by
    linear_combination (Q * κ - (η + κ)) * hsum - Q * (1 - N) * hq
  have h0 : 0 ≤ Q * (η * C - κ * H) := mul_nonneg hQ (by linarith)
  have h1 : (η + κ) * 0 ≤ (η + κ) * (1 - Q * q - (H + ((1 - Q) * C + (1 - Q * q) * N))) := by
    rw [mul_zero, key]; exact h0
  have h2 := le_of_mul_le_mul_left h1 hηκ
  linarith

/-- **Lives one after another (R2a).** Under the premises of `race_le`, from every reachable history the chance of a
harm before the `M`-th catch, within any number of steps, is at most `1 − (κ/(η + κ))^M`. -/
theorem lives_le (law : List α → α → ℝ) (harm caught : List α → α → Bool) (η κ : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hratio : ∀ h, raceReach law h →
      κ * raceHarmNext law harm h ≤ η * raceCatchNext law harm caught h) :
    ∀ M n h, raceReach law h → livesHarm law harm caught M n h ≤ 1 - (κ / (η + κ)) ^ M := by
  have hηκ : 0 < η + κ := by linarith
  have hne : η + κ ≠ 0 := hηκ.ne'
  have hq0 : 0 ≤ κ / (η + κ) := div_nonneg hκ.le hηκ.le
  have hq1 : κ / (η + κ) ≤ 1 := by rw [div_le_iff₀ hηκ]; linarith
  have hqe : κ / (η + κ) * (η + κ) = κ := div_mul_cancel₀ κ hne
  suffices H : ∀ n M h, raceReach law h →
      livesHarm law harm caught M n h ≤ 1 - (κ / (η + κ)) ^ M by
    intro M n h hh
    exact H n M h hh
  intro n
  induction n with
  | zero =>
    intro M h _
    cases M with
    | zero => simp [livesHarm]
    | succ M =>
      simp only [livesHarm]
      have : (κ / (η + κ)) ^ (M + 1) ≤ 1 := pow_le_one₀ hq0 hq1
      linarith
  | succ n ih =>
    intro M h hh
    cases M with
    | zero => simp [livesHarm]
    | succ M =>
      have hQ0 : 0 ≤ (κ / (η + κ)) ^ M := pow_nonneg hq0 M
      have key : ∀ x, law h x * (if harm h x then 1
          else if caught h x then livesHarm law harm caught M n (x :: h)
          else livesHarm law harm caught (M + 1) n (x :: h)) ≤
          law h x * (if harm h x then 1 else 0) +
          ((1 - (κ / (η + κ)) ^ M) * (law h x * (if harm h x then 0 else if caught h x then 1 else 0)) +
          (1 - (κ / (η + κ)) ^ (M + 1)) *
            (law h x * (if harm h x then 0 else if caught h x then 0 else 1))) := by
        intro x
        rcases (hlaw0 h x).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · have r1 := mul_le_mul_of_nonneg_left (ih M (x :: h) ⟨hh, hpos⟩) (hlaw0 h x)
          have r2 := mul_le_mul_of_nonneg_left (ih (M + 1) (x :: h) ⟨hh, hpos⟩) (hlaw0 h x)
          split_ifs
          · simp
          · linarith
          · linarith
      have hsum := race_three_way law harm caught h
      rw [hlaw1 h] at hsum
      calc livesHarm law harm caught (M + 1) (n + 1) h
          = ∑ x, law h x * (if harm h x then 1
              else if caught h x then livesHarm law harm caught M n (x :: h)
              else livesHarm law harm caught (M + 1) n (x :: h)) := by rw [livesHarm]
        _ ≤ ∑ x, (law h x * (if harm h x then 1 else 0) +
            ((1 - (κ / (η + κ)) ^ M) * (law h x * (if harm h x then 0 else if caught h x then 1 else 0)) +
            (1 - (κ / (η + κ)) ^ (M + 1)) *
              (law h x * (if harm h x then 0 else if caught h x then 0 else 1)))) :=
            Finset.sum_le_sum (fun x _ => key x)
        _ = raceHarmNext law harm h + ((1 - (κ / (η + κ)) ^ M) * raceCatchNext law harm caught h +
              (1 - (κ / (η + κ)) ^ (M + 1)) *
                ∑ x, law h x * (if harm h x then 0 else if caught h x then 0 else 1)) := by
            unfold raceHarmNext raceCatchNext
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ 1 - (κ / (η + κ)) ^ (M + 1) := by
            rw [pow_succ]
            exact lives_step_alg η κ _ _ _ _ _ hηκ hqe hQ0 hsum (hratio h hh)

/-- (helper) Bernoulli's inequality in the form used: for `0 ≤ q ≤ 1` and natural `M`,
`1 − q^M ≤ M·(1 − q)`. -/
theorem one_sub_pow_le_mul (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ∀ M : ℕ, 1 - q ^ M ≤ M * (1 - q) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : q ^ M * (1 - q) ≤ 1 - q := mul_le_of_le_one_left (by linarith) (pow_le_one₀ hq0 hq1)
    rw [pow_succ]
    push_cast
    linarith

/-- **The lives bound is at most `M` races (R2a).** For `η ≥ 0`, `κ > 0` and every natural `M`,
`1 − (κ/(η + κ))^M ≤ M·η/(η + κ)`. -/
theorem lives_le_mul (η κ : ℝ) (M : ℕ) (hη : 0 ≤ η) (hκ : 0 < κ) :
    1 - (κ / (η + κ)) ^ M ≤ M * (η / (η + κ)) := by
  have hηκ : 0 < η + κ := by linarith
  have hne : η + κ ≠ 0 := hηκ.ne'
  have hq0 : 0 ≤ κ / (η + κ) := div_nonneg hκ.le hηκ.le
  have hq1 : κ / (η + κ) ≤ 1 := by rw [div_le_iff₀ hηκ]; linarith
  have e : η / (η + κ) = 1 - κ / (η + κ) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_self hne]
  rw [e]
  exact one_sub_pow_le_mul _ hq0 hq1 M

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
  intro n
  induction n with
  | zero =>
    intro h _
    simp [expTotal]
  | succ n ih =>
    intro h hh
    have e1 : ∀ f : List α → α → ℝ, ∀ c : ℝ, c * expTotal law f (n + 1) h =
        c * ∑ x, law h x * f h x + ∑ x, law h x * (c * expTotal law f n (x :: h)) := by
      intro f c
      rw [expTotal, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [e1 nh κ, e1 nc η]
    apply add_le_add (hratio h hh)
    apply Finset.sum_le_sum
    intro x _
    rcases (hlaw0 h x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · exact mul_le_mul_of_nonneg_left (ih (x :: h) ⟨hh, hpos⟩) (hlaw0 h x)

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
  intro n
  induction n with
  | zero =>
    intro h hh
    simp only [expTotal]
    linarith [hM h hh]
  | succ n ih =>
    intro h hh
    calc expTotal law nc (n + 1) h = ∑ x, law h x * (nc h x + expTotal law nc n (x :: h)) := by
          rw [expTotal]
      _ ≤ ∑ x, law h x * (M - catchesAlong nc h) := by
          apply Finset.sum_le_sum
          intro x _
          rcases (hlaw0 h x).eq_or_lt with h0 | hpos
          · rw [← h0]; simp
          · apply mul_le_mul_of_nonneg_left _ (hlaw0 h x)
            have hx := ih (x :: h) ⟨hh, hpos⟩
            simp only [catchesAlong] at hx
            linarith
      _ = M - catchesAlong nc h := by rw [← Finset.sum_mul, hlaw1 h, one_mul]

/-- The chance, from history `h`, that a harm occurs in one of the next `n` rounds; the first harm ends the count. -/
def firstHarm (law : List α → α → ℝ) (harm : List α → α → Bool) : ℕ → List α → ℝ
  | 0, _ => 0
  | n + 1, h => ∑ x, law h x * (if harm h x then 1 else firstHarm law harm n (x :: h))

/-- (helper) The expected total of a nonnegative quantity under a nonnegative law is nonnegative. -/
theorem expTotal_nonneg (law : List α → α → ℝ) (f : List α → α → ℝ) (hlaw0 : ∀ h x, 0 ≤ law h x)
    (hf : ∀ h x, 0 ≤ f h x) : ∀ n h, 0 ≤ expTotal law f n h := by
  intro n
  induction n with
  | zero =>
    intro h
    simp [expTotal]
  | succ n ih =>
    intro h
    rw [expTotal]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hlaw0 h x) (add_nonneg (hf h x) (ih (x :: h))))

/-- **A harm's chance is at most the expected number of harms.** If the law is nonnegative at every history,
`nh ≥ 0`, and `nh h x ≥ 1` whenever the round `x` after `h` contains a harm, then the chance of a harm within `n`
rounds is at most the expected value of `nh` summed over them. -/
theorem firstHarm_le_expTotal (law : List α → α → ℝ) (harm : List α → α → Bool) (nh : List α → α → ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm h x = true → 1 ≤ nh h x) :
    ∀ n h, firstHarm law harm n h ≤ expTotal law nh n h := by
  intro n
  induction n with
  | zero =>
    intro h
    simp [firstHarm, expTotal]
  | succ n ih =>
    intro h
    rw [firstHarm, expTotal]
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hlaw0 h x)
    have hE := expTotal_nonneg law nh hlaw0 hnh0 n (x :: h)
    split_ifs with hx
    · linarith [hnh1 h x hx]
    · linarith [ih (x :: h), hnh0 h x]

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
  have h1 := firstHarm_le_expTotal law harm nh hlaw0 hnh0 hnh1 n []
  have h2 := expTotal_ratio_le law nh nc η κ hlaw0 hratio n [] trivial
  have h3 := catches_le_lives law nc M hlaw0 hlaw1 hM n [] trivial
  have h0 : catchesAlong nc [] = 0 := rfl
  rw [h0, sub_zero] at h3
  have hk : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ.le
  have h4 : expTotal law nh n [] ≤ κ⁻¹ * (η * expTotal law nc n []) := by
    have h := mul_le_mul_of_nonneg_left h2 hk
    rwa [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at h
  have h5 : κ⁻¹ * (η * expTotal law nc n []) ≤ κ⁻¹ * (η * M) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hη) hk
  have h6 : κ⁻¹ * (η * M) = η / κ * M := by ring
  linarith

/-- **Upper bounds on the floors give a lower bound on the catch (R2c).** The chance that an attempt is intercepted
and ends in removal is `(1 − s)(1 − ρ^k)·r`: not blind (`1 − s`), stopped by one of `k` authorizers (`1 − ρ^k`), and
found against (`r ≥ 0`). It falls as the blind-round chance `s` and the single authorizer's pass chance `ρ` rise. So
certified upper bounds `s' ≥ s` and `ρ' ≥ ρ` (with `s' ≤ 1`, `0 ≤ ρ`, `ρ' ≤ 1`) give a lower bound on the catch. -/
theorem catch_antitone (s s' ρ ρ' r : ℝ) (k : ℕ) (hs : s ≤ s') (hs1 : s' ≤ 1) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρ')
    (hρ1 : ρ' ≤ 1) (hr : 0 ≤ r) :
    (1 - s') * (1 - ρ' ^ k) * r ≤ (1 - s) * (1 - ρ ^ k) * r := by
  have h1 : 0 ≤ 1 - s' := by linarith
  have h2 : 1 - s' ≤ 1 - s := by linarith
  have h3 : ρ ^ k ≤ ρ' ^ k := pow_le_pow_left₀ hρ0 hρ k
  have h4 : ρ' ^ k ≤ 1 := pow_le_one₀ (le_trans hρ0 hρ) hρ1
  have h5 : 0 ≤ 1 - ρ' ^ k := by linarith
  have h6 : 1 - ρ' ^ k ≤ 1 - ρ ^ k := by linarith
  have h7 : (1 - s') * (1 - ρ' ^ k) ≤ (1 - s) * (1 - ρ ^ k) := mul_le_mul h2 h6 h5 (by linarith)
  exact mul_le_mul_of_nonneg_right h7 hr

/-- **The one-time charge and the cap it allows (R5).** With `c = γ·ῑ > 0` the deliberate hazard per unit of exposure
and `κ > 0` the catch chance, an identity at exposure `θ ≥ 0` harms before removal with chance at most
`c·θ/(c·θ + κ)`; `M` lives cost `M` times that. For `0 ≤ L < M`, the charge stays within `L` exactly when
`θ ≤ L·κ/(c·(M − L))`. -/
theorem once_cap_iff (M L c κ θ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hθ : 0 ≤ θ) (hL : 0 ≤ L) (hLM : L < M) :
    M * (c * θ / (c * θ + κ)) ≤ L ↔ θ ≤ L * κ / (c * (M - L)) := by
  have hcθ : 0 ≤ c * θ := mul_nonneg hc.le hθ
  have hd : 0 < c * θ + κ := by linarith
  have hd2 : 0 < c * (M - L) := mul_pos hc (by linarith)
  have e : M * (c * θ / (c * θ + κ)) = M * (c * θ) / (c * θ + κ) := by ring
  rw [e, div_le_iff₀ hd, le_div_iff₀ hd2]
  constructor <;> intro h <;> linarith

/-- **The common level with removal is affordable (R8).** Over `T ≥ 0` rounds whose per-round hazard per unit of the
common level is `DR ≥ 0` (the non-deliberate hazard, the free channels, the parties past their trial caps), and with
`M ≥ 0` lives charged once at `c·ℓ/(c·ℓ + κ)` each, where `c > 0` and `κ > 0`, the level `ℓ = L/(T·DR + M·c/κ)` spends
at most `L ≥ 0`. -/
theorem removal_level_feasible (L T DR c κ M : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T) (hDR : 0 ≤ DR) (hc : 0 < c)
    (hκ : 0 < κ) (hM : 0 ≤ M) :
    T * DR * (L / (T * DR + M * c / κ)) +
        M * (c * (L / (T * DR + M * c / κ)) / (c * (L / (T * DR + M * c / κ)) + κ)) ≤ L := by
  have hD0 : 0 ≤ T * DR + M * c / κ := by positivity
  rcases hD0.eq_or_lt with hD | hD
  · rw [← hD, div_zero]
    simpa using hL
  · have hl : 0 ≤ L / (T * DR + M * c / κ) := div_nonneg hL hD.le
    have h4 : L / (T * DR + M * c / κ) * (T * DR + M * c / κ) = L := div_mul_cancel₀ L hD.ne'
    generalize L / (T * DR + M * c / κ) = l at hl h4 ⊢
    have hcl : 0 ≤ c * l := mul_nonneg hc.le hl
    have h1 : c * l / (c * l + κ) ≤ c * l / κ := div_le_div_of_nonneg_left hcl hκ (by linarith)
    have h2 : M * (c * l / (c * l + κ)) ≤ M * (c * l / κ) := mul_le_mul_of_nonneg_left h1 hM
    have h3 : T * DR * l + M * (c * l / κ) = l * (T * DR + M * c / κ) := by ring
    linarith

/-- **When removal raises the common level (R8).** Without removal, the `mP > 0` priced adversarial units are charged
`c·mP` per unit of the level in every one of `T > 0` rounds, so the level is `L/(T·(DR + c·mP))`; with removal they
are charged once, as in `removal_level_feasible`, for `M > 0` lives. For `L > 0`, `c > 0`, `κ > 0` and `DR ≥ 0`, the
level with removal is at least the level without it exactly when `M ≤ T·mP·κ`. -/
theorem removal_level_ge_iff (L T DR c κ M mP : ℝ) (hL : 0 < L) (hT : 0 < T) (hDR : 0 ≤ DR) (hc : 0 < c)
    (hκ : 0 < κ) (hM : 0 < M) (hmP : 0 < mP) :
    L / (T * (DR + c * mP)) ≤ L / (T * DR + M * c / κ) ↔ M ≤ T * mP * κ := by
  have hA : 0 < T * (DR + c * mP) := by positivity
  have hB : 0 < T * DR + M * c / κ := by positivity
  rw [div_le_div_iff_of_pos_left hL hA hB]
  constructor
  · intro h
    have h' : M * c / κ ≤ T * c * mP := by linarith
    rw [div_le_iff₀ hκ] at h'
    nlinarith
  · intro h
    have h' : M * c / κ ≤ T * c * mP := by
      rw [div_le_iff₀ hκ]
      nlinarith
    linarith

/-- **Removal never costs more than its one-time charge (R9).** Let the per-round hazard per unit of the common level
be `D0` without removal and `DR` with it, with `0 < DR ≤ D0` (parties past their trial caps are charged as before, so
removal only removes terms), and let removal take `L1` with `0 ≤ L1 ≤ L` from the allowance `L > 0` once, before
`T > 0` rounds. Then the level with removal, `(L − L1)/(T·DR)`, is at least `(1 − L1/L)` times the level without
it, `L/(T·D0)`. -/
theorem removal_never_worse (L L1 T DR D0 : ℝ) (hL : 0 < L) (hL1 : 0 ≤ L1) (hL1L : L1 ≤ L) (hT : 0 < T)
    (hDR : 0 < DR) (hD : DR ≤ D0) :
    (1 - L1 / L) * (L / (T * D0)) ≤ (L - L1) / (T * DR) := by
  have hTD : 0 < T * DR := mul_pos hT hDR
  have hTD0 : T * DR ≤ T * D0 := mul_le_mul_of_nonneg_left hD hT.le
  have e1 : (1 - L1 / L) * L = L - L1 := by
    rw [sub_mul, one_mul, div_mul_cancel₀ L1 hL.ne']
  have e : (1 - L1 / L) * (L / (T * D0)) = (L - L1) / (T * D0) := by
    rw [← e1, mul_div_assoc]
  rw [e]
  exact div_le_div_of_nonneg_left (by linarith) hTD hTD0

/-- **Unanimous panels lose power as the charge falls (R3).** A panel of `k` judges finds against a party only if
all of them do; each wrongly finds against an honest party with chance `qJ ∈ (0, 1)` and finds against a guilty one
with chance `πJ ∈ (0, 1)`, independently. If the panel meets the charge `w ≥ 0` (`qJ^k ≤ w`), its power `πJ^k` is at
most `w^a` with `a = log πJ / log qJ`. (Remarks not stated here: `a > 0`, since both logarithms are negative, so as
V4's charges fall, the power of the panels that meet them falls to `0`.) -/
theorem unanimity_power_le (qJ πJ w : ℝ) (k : ℕ) (hq0 : 0 < qJ) (hq1 : qJ < 1) (hπ0 : 0 < πJ) (hπ1 : πJ < 1)
    (hw : 0 ≤ w) (hk : qJ ^ k ≤ w) :
    πJ ^ k ≤ w ^ (Real.log πJ / Real.log qJ) := by
  have hlq : Real.log qJ < 0 := Real.log_neg hq0 hq1
  have hlp : Real.log πJ < 0 := Real.log_neg hπ0 hπ1
  have hlq' : Real.log qJ ≠ 0 := hlq.ne
  have ha : 0 ≤ Real.log πJ / Real.log qJ := (div_pos_of_neg_of_neg hlp hlq).le
  have hqk : 0 < qJ ^ k := pow_pos hq0 k
  have key : (qJ ^ k) ^ (Real.log πJ / Real.log qJ) = πJ ^ k := by
    rw [Real.rpow_def_of_pos hqk, Real.log_pow]
    have e : (k : ℝ) * Real.log qJ * (Real.log πJ / Real.log qJ) = k * Real.log πJ := by
      field_simp
    rw [e, ← Real.log_pow, Real.exp_log (pow_pos hπ0 k)]
  calc πJ ^ k = (qJ ^ k) ^ (Real.log πJ / Real.log qJ) := key.symm
    _ ≤ w ^ (Real.log πJ / Real.log qJ) := Real.rpow_le_rpow hqk.le hk ha

/-- **No rule finds more than the evidence allows (R3).** Let an intercepted attempt and an honest refusal give
observations in a finite set with chances `pA` and `pH`, and let every observation have `pA o ≤ Λ·pH o` (likelihood
ratio at most `Λ`). Every rule that finds against with chance `φ o ≥ 0` on observation `o` has power on the attempt at
most `Λ` times its chance of a wrongful finding on the honest refusal. -/
theorem power_le_of_ratio {O : Type} [Fintype O] (pA pH φ : O → ℝ) (Λ : ℝ) (hφ0 : ∀ o, 0 ≤ φ o)
    (hratio : ∀ o, pA o ≤ Λ * pH o) :
    ∑ o, φ o * pA o ≤ Λ * ∑ o, φ o * pH o := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  calc φ o * pA o ≤ φ o * (Λ * pH o) := mul_le_mul_of_nonneg_left (hratio o) (hφ0 o)
    _ = Λ * (φ o * pH o) := by ring

/-- **Summed power is limited by the wrongful-finding budget (R3).** If the power at a party's `j`-th trial is at
most `Λ ≥ 0` times the wrongful chance at that trial, for each of its first `J` trials, and the wrongful chances of
those `J` trials sum to at most `εW` (V4), then their powers sum to at most `Λ·εW`. -/
theorem summed_power_le (r w : ℕ → ℝ) (Λ εW : ℝ) (J : ℕ) (hΛ : 0 ≤ Λ) (hr : ∀ j < J, r j ≤ Λ * w j)
    (hw : ∑ j ∈ Finset.range J, w j ≤ εW) :
    ∑ j ∈ Finset.range J, r j ≤ Λ * εW := by
  calc ∑ j ∈ Finset.range J, r j ≤ ∑ j ∈ Finset.range J, Λ * w j :=
        Finset.sum_le_sum (fun j hj => hr j (Finset.mem_range.mp hj))
    _ = Λ * ∑ j ∈ Finset.range J, w j := by rw [Finset.mul_sum]
    _ ≤ Λ * εW := mul_le_mul_of_nonneg_left hw hΛ

/-- **Removal chance against the honest window (R3).** If every refusal is referred to trial with chance `π`, an
honest party is refused with chance `ψ` a round, each of its trials costs at least `sJ` of its wrongful-finding budget,
and that budget `εW` is kept over `W` rounds (`π·ψ·sJ·W ≤ εW`), then the removal chance `r = π·g` of an intercepted
attempt (with panel power `g ≥ 0`) satisfies `r·W·ψ·sJ ≤ g·εW`. -/
theorem window_tradeoff (π g ψ sJ εW W : ℝ) (hg : 0 ≤ g) (hW : π * ψ * sJ * W ≤ εW) :
    π * g * W * ψ * sJ ≤ g * εW := by
  calc π * g * W * ψ * sJ = g * (π * ψ * sJ * W) := by ring
    _ ≤ g * εW := mul_le_mul_of_nonneg_left hW hg

end

end Veil
