/-
veil: continuation allowances (V1 in expected form). PROOFS, 4 December 2026.
The statements are those of statements/Continuation_Statements.lean, word for word. The model is that of `Veil/Ledger.lean`. The form follows Theorem 4 ("Continuation of the original contract")
of the outside AI-built package "Governing AI at Enforceable Bottlenecks" (ChatGPT, 4 December 2026), restated here
for the first-harm charge with a certificate event, and compared with the pathwise ledger of V1.
-/
import Veil.Ledger

open scoped BigOperators

namespace Veil

noncomputable section

variable {α : Type} [Fintype α]

/-- The chance, from history `h`, of a harm in one of the next `n` rounds while the certificate event `G` holds. A
harm counts when it occurs in a round entered with `G` holding; the count stops at the first harm or at the first
failure of `G`. It is meant to be used at histories where `G` holds, as `failWithin` is; at a history where `G` fails
it still counts a harm in the first round. -/
def harmBeforeFail (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) : ℕ → List α → ℝ
  | 0, _ => 0
  | n + 1, h => ∑ x, P.law h x * (if harm h x then 1 else if G (x :: h) then harmBeforeFail P harm G n (x :: h) else 0)

/-- A continuation allowance: `c n h` is the allowance for the `n` rounds after history `h`. At every reachable
history where `G` holds, the allowance for no rounds is nonnegative, and for every `n` the allowance for `n + 1`
rounds covers the chance of a harm in the next round plus the allowance for `n` rounds at the next history, expected
over the outcomes that bring no harm and keep `G` (an outcome that brings a harm or ends `G` carries nothing
forward). -/
def IsAllowance (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (c : ℕ → List α → ℝ) : Prop :=
  ∀ h, Reach P h → G h = true →
    0 ≤ c 0 h ∧
      ∀ n, harmNext P harm h + ∑ x, P.law h x * (if harm h x then 0 else if G (x :: h) then c n (x :: h) else 0)
        ≤ c (n + 1) h

/-! ### Helper lemmas (proofs only) -/

/-- The chances of a harm while `G` holds meet the local condition of a continuation allowance with equality. -/
theorem before_step (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (n : ℕ) (h : List α) :
    harmNext P harm h + ∑ x, P.law h x * (if harm h x then 0 else if G (x :: h) then harmBeforeFail P harm G n (x :: h) else 0)
      = harmBeforeFail P harm G (n + 1) h := by
  show _ = ∑ x, P.law h x * (if harm h x then 1 else if G (x :: h) then harmBeforeFail P harm G n (x :: h) else 0)
  rw [harmNext, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : harm h x = true <;> simp [hx]

/-- The chances of a harm while `G` holds are a continuation allowance. -/
theorem before_isAllowance (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) :
    IsAllowance P harm G (harmBeforeFail P harm G) :=
  fun h _ _ => ⟨by simp [harmBeforeFail], fun n => (before_step P harm G n h).le⟩

/-- **A harm needs a certificate failure or a harm while certified.** From every history, the chance of a harm
within `n` rounds is at most the chance that `G` fails within them plus the chance of a harm within them while `G`
holds (as computed by `harmBeforeFail`, which at a history where `G` fails still counts a first-round harm). -/
theorem harmWithin_le_fail_add_before (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) :
    ∀ n h, harmWithin P harm n h ≤ failWithin P G n h + harmBeforeFail P harm G n h := by
  intro n
  induction n with
  | zero => intro h; simp [harmWithin, failWithin, harmBeforeFail]
  | succ n ih =>
    intro h
    have key : ∀ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) ≤
        P.law h x * (if G (x :: h) then failWithin P G n (x :: h) else 1) +
          P.law h x * (if harm h x then 1 else if G (x :: h) then harmBeforeFail P harm G n (x :: h) else 0) := by
      intro x
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (P.nonneg h x)
      have hf0 : 0 ≤ (if G (x :: h) then failWithin P G n (x :: h) else 1) := by
        split_ifs
        · exact failWithin_nonneg P G n (x :: h)
        · norm_num
      by_cases hx : harm h x = true
      · simp only [hx, ite_true]
        linarith
      · by_cases hg : G (x :: h) = true
        · simp only [hx, hg, Bool.false_eq_true, ite_true, ite_false]
          exact ih (x :: h)
        · simp only [hx, hg, Bool.false_eq_true, ite_false]
          linarith [harmWithin_le_one P harm n (x :: h)]
    calc harmWithin P harm (n + 1) h
        = ∑ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) := rfl
      _ ≤ ∑ x, (P.law h x * (if G (x :: h) then failWithin P G n (x :: h) else 1) +
            P.law h x * (if harm h x then 1 else if G (x :: h) then harmBeforeFail P harm G n (x :: h) else 0)) :=
          Finset.sum_le_sum fun x _ => key x
      _ = failWithin P G (n + 1) h + harmBeforeFail P harm G (n + 1) h := by
          rw [Finset.sum_add_distrib]; rfl

/-- **Continuation allowances bound the harm (V1, expected form).** If `c` is a continuation allowance, then from
every reachable history where `G` holds, the chance of a harm within `n` rounds while `G` holds is at most
`c n h`. -/
theorem before_le_allowance (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (c : ℕ → List α → ℝ)
    (hc : IsAllowance P harm G c) :
    ∀ n h, Reach P h → G h = true → harmBeforeFail P harm G n h ≤ c n h := by
  intro n
  induction n with
  | zero =>
    intro h hr hG
    simpa [harmBeforeFail] using (hc h hr hG).1
  | succ n ih =>
    intro h hr hG
    obtain ⟨-, hstep⟩ := hc h hr hG
    rw [← before_step]
    refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_)) (hstep n)
    rcases (P.nonneg h x).lt_or_eq with hpos | hzero
    · apply mul_le_mul_of_nonneg_left _ (P.nonneg h x)
      split_ifs with hx hg
      · exact le_rfl
      · exact ih (x :: h) ⟨hr, hpos⟩ hg
      · exact le_rfl
    · rw [← hzero]; simp

/-- **The bound with certificate failures.** If `c` is a continuation allowance, then from every reachable history
where `G` holds, the chance of a harm within `n` rounds is at most the chance that `G` fails within them plus
`c n h`. -/
theorem allowance_bound (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (c : ℕ → List α → ℝ)
    (hc : IsAllowance P harm G c) :
    ∀ n h, Reach P h → G h = true → harmWithin P harm n h ≤ failWithin P G n h + c n h := by
  intro n h hr hG
  have h1 := harmWithin_le_fail_add_before P harm G n h
  have h2 := before_le_allowance P harm G c hc n h hr hG
  linarith

/-- **Exactness.** If `G` holds at the start, a continuation allowance whose value at the start for `T` rounds is at
most `L` exists exactly when the chance of a harm within `T` rounds while `G` holds is at most `L`. -/
theorem allowance_exists_iff (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (hG : G [] = true)
    (T : ℕ) (L : ℝ) :
    (∃ c, IsAllowance P harm G c ∧ c T [] ≤ L) ↔ harmBeforeFail P harm G T [] ≤ L := by
  constructor
  · rintro ⟨c, hc, hcL⟩
    exact (before_le_allowance P harm G c hc T [] (by simp [Reach]) hG).trans hcL
  · intro hL
    exact ⟨harmBeforeFail P harm G, before_isAllowance P harm G, hL⟩

/-- **Substituting a policy.** Let `P'` be another process on the same outcomes (the rounds under a revised
policy). If the chances of a harm while `G` holds under `P` form a continuation allowance for `P'`, then from every
history reachable under `P'` where `G` holds, the chance of a harm within `n` rounds while `G` holds is no larger
under `P'` than under `P`. -/
theorem substitute_le (P P' : Process α) (harm : List α → α → Bool) (G : List α → Bool)
    (hsub : IsAllowance P' harm G (harmBeforeFail P harm G)) :
    ∀ n h, Reach P' h → G h = true → harmBeforeFail P' harm G n h ≤ harmBeforeFail P harm G n h := by
  exact before_le_allowance P' harm G (harmBeforeFail P harm G) hsub

/-- **V1 is the pathwise special case.** Under the premises of `ledger`, what remains of the allowance, taken the
same for every number of rounds, is a continuation allowance. -/
theorem ledger_is_allowance (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
    (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h) :
    IsAllowance P harm G (fun _ h => remaining L₀ a h) := by
  intro h hr hG
  have hc := hcover h hr hG
  have hs := hspend h hr hG
  have h0 : 0 ≤ harmNext P harm h :=
    Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs <;> norm_num)
  have hrem : 0 ≤ remaining L₀ a h - a h := by linarith
  refine ⟨?_, fun n => ?_⟩
  · dsimp only
    linarith
  · dsimp only
    have key : ∀ x, P.law h x * (if harm h x then 0 else if G (x :: h) then remaining L₀ a (x :: h) else 0) ≤
        P.law h x * (remaining L₀ a h - a h) := by
      intro x
      apply mul_le_mul_of_nonneg_left _ (P.nonneg h x)
      have hrx : remaining L₀ a (x :: h) = remaining L₀ a h - a h := rfl
      split_ifs <;> linarith
    have hsum : ∑ x, P.law h x * (if harm h x then 0 else if G (x :: h) then remaining L₀ a (x :: h) else 0) ≤
        remaining L₀ a h - a h := by
      calc _ ≤ ∑ x, P.law h x * (remaining L₀ a h - a h) := Finset.sum_le_sum fun x _ => key x
        _ = remaining L₀ a h - a h := by rw [← Finset.sum_mul, P.total, one_mul]
    linarith

/-- The example's law on three outcomes: `0` and `1` are quiet, `2` is a harm. In the first round the outcome is
`0` with chance 9/10 and `1` with chance 1/10. After the history `[1]` alone, the next round is a harm for certain.
After any other history the round is quiet (`0`) for certain. -/
def earnLaw (h : List (Fin 3)) (x : Fin 3) : ℝ :=
  if h = [] then (if x = 0 then 9 / 10 else if x = 1 then 1 / 10 else 0)
  else if h = [1] then (if x = 2 then 1 else 0)
  else (if x = 0 then 1 else 0)

/-- In the example, a round is a harm when its outcome is `2`. -/
def earnHarm (_ : List (Fin 3)) (x : Fin 3) : Bool := decide (x = 2)

/-- The example's law is the law of a process. -/
theorem earn_process_exists : ∃ P : Process (Fin 3), P.law = earnLaw := by
  refine ⟨⟨earnLaw, ?_, ?_⟩, rfl⟩
  · intro h x
    unfold earnLaw
    split_ifs <;> norm_num
  · intro h
    by_cases h0 : h = [] <;> by_cases h1 : h = [1] <;>
      simp [earnLaw, Fin.sum_univ_three, h0, h1] <;> norm_num

/-- **An expected allowance can earn back; a ledger cannot.** In the example, with `G` always holding, the chance of
a harm within two rounds is 1/10, and a continuation allowance worth exactly 1/10 at the start for two rounds exists;
yet no allotment meets the premises of `ledger` with the allowance `L₀ = 1/10`, since after the rare quiet outcome the
next round's chance of a harm is 1. -/
theorem earn_back (P : Process (Fin 3)) (hP : P.law = earnLaw) :
    harmWithin P earnHarm 2 [] = 1 / 10 ∧
      (∃ c, IsAllowance P earnHarm (fun _ => true) c ∧ c 2 [] = 1 / 10) ∧
      ¬ ∃ a : List (Fin 3) → ℝ,
        (∀ h, Reach P h → harmNext P earnHarm h ≤ a h) ∧ (∀ h, Reach P h → a h ≤ remaining (1 / 10) a h) := by
  have hl : ∀ h x, P.law h x = earnLaw h x := fun h x => by rw [hP]
  refine ⟨?_, ⟨harmBeforeFail P earnHarm (fun _ => true), before_isAllowance P earnHarm _, ?_⟩, ?_⟩
  · norm_num [harmWithin, Fin.sum_univ_three, hl, earnLaw, earnHarm]
  · norm_num [harmBeforeFail, Fin.sum_univ_three, hl, earnLaw, earnHarm]
  · rintro ⟨a, hcov, hsp⟩
    have r0 : Reach P [] := by simp [Reach]
    have r1 : Reach P [1] := ⟨r0, by rw [hl]; norm_num [earnLaw]⟩
    have c0 := hcov [] r0
    have c1 := hcov [1] r1
    have s1 := hsp [1] r1
    have hn0 : harmNext P earnHarm [] = 0 := by
      norm_num [harmNext, Fin.sum_univ_three, hl, earnLaw, earnHarm]
    have hn1 : harmNext P earnHarm [1] = 1 := by
      norm_num [harmNext, Fin.sum_univ_three, hl, earnLaw, earnHarm]
    have hr1 : remaining (1 / 10) a [1] = 1 / 10 - a [] := rfl
    rw [hn0] at c0
    rw [hn1] at c1
    rw [hr1] at s1
    linarith

/-- The example's law with the rare quiet outcome made common: in the first round the outcome is `0` or `1` with
chance 1/2 each; after any other history the law is `earnLaw`. -/
def fragileLaw (h : List (Fin 3)) (x : Fin 3) : ℝ :=
  if h = [] then (if x = 0 then 1 / 2 else if x = 1 then 1 / 2 else 0)
  else earnLaw h x

/-- The changed law is the law of a process. -/
theorem fragile_process_exists : ∃ P : Process (Fin 3), P.law = fragileLaw := by
  refine ⟨⟨fragileLaw, ?_, ?_⟩, rfl⟩
  · intro h x
    unfold fragileLaw earnLaw
    split_ifs <;> norm_num
  · intro h
    by_cases h0 : h = [] <;> by_cases h1 : h = [1] <;>
      simp [fragileLaw, earnLaw, Fin.sum_univ_three, h0, h1] <;> norm_num

/-- **An expected allowance is checked against one law.** Take the allowance of `earn_back`, the chances of a harm
under `earnLaw`, worth 1/10 at the start for two rounds. Under `fragileLaw`, which changes only the chances of the
two quiet outcomes of the first round, it is no longer a continuation allowance, and the chance of a harm within two
rounds is 1/2. -/
theorem earn_back_fragile (P P' : Process (Fin 3)) (hP : P.law = earnLaw) (hP' : P'.law = fragileLaw) :
    harmBeforeFail P earnHarm (fun _ => true) 2 [] = 1 / 10 ∧
      ¬ IsAllowance P' earnHarm (fun _ => true) (harmBeforeFail P earnHarm (fun _ => true)) ∧
      harmWithin P' earnHarm 2 [] = 1 / 2 := by
  have hl : ∀ h x, P.law h x = earnLaw h x := fun h x => by rw [hP]
  have hl' : ∀ h x, P'.law h x = fragileLaw h x := fun h x => by rw [hP']
  refine ⟨?_, ?_, ?_⟩
  · norm_num [harmBeforeFail, Fin.sum_univ_three, hl, earnLaw, earnHarm]
  · intro hA
    obtain ⟨-, hstep⟩ := hA [] (by simp [Reach]) rfl
    have := hstep 1
    norm_num [harmNext, harmBeforeFail, Fin.sum_univ_three, hl, hl', earnLaw, fragileLaw, earnHarm] at this
  · norm_num [harmWithin, Fin.sum_univ_three, hl', fragileLaw, earnLaw, earnHarm]

end

end Veil
