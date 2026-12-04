/-
veil: the guarantee with removal, stopped at the certificate's failure, and the form η/(η + κ) (Section 10; Proposition 7.13). PROOFS, 4 December 2026.
The definitions and statements are those of statements/GuaranteeStopped_Statements.lean, word for word. Helper lemmas
carry docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and
before any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a
build, the axiom audit and a replay.
The process, histories (newest first), `Reach`, `harmWithin`, `failWithin`, `harmNext` and `remaining` are those of
`Veil.Ledger`; `raceHarmNext`, `raceCatchNext` and `catchesAlong` are those of `Veil.Removal`.
`Veil.Guarantee.guarantee_with_removal` asks its ratio `κ t · E[harms] ≤ η t · E[catches]` and its bound on lives at
EVERY reachable history, and it is the form `η/κ` (Proposition 7.13, part 2). The paper's rates are certified bounds,
which hold only on the certificate event, and the paper also quotes the form `η/(η + κ)` (Proposition 7.13, part 3).
This module states: A. the guarantee with every premise asked only while the certificate has held (the process stopped
at the certificate's first failure, which is charged once), the lives bound holding through the round in which it fails;
and that the lives bound is needed there; B. the form `η/(η + κ)`: one race for each deposit, a union over the deposits,
the ledger for the other harms, the certificate's failure charged once; C. that both forms count a life as a deposit
that backs one identity at a time: two identities on one deposit, each meeting the premise of the race, harm with chance
above `η/κ`.
-/
import Veil.Ledger
import Veil.Removal

open scoped BigOperators

namespace Veil.GuaranteeStopped

open Classical

variable {α : Type} [Fintype α]

/-- The certificate has held so far: `G` holds at the history `h` and at every earlier history (the start
included). -/
def certHeld (G : List α → Bool) : List α → Prop
  | [] => G [] = true
  | x :: h => certHeld G h ∧ G (x :: h) = true

/-- Whether a catch has been recorded along the history `h`: `caught h x` says that the round which extends `h` by the
outcome `x` ends in a finding that forfeits the deposit. -/
def forfeited (caught : List α → α → Bool) : List α → Bool
  | [] => false
  | x :: h => forfeited caught h || caught h x

/-! ## A. Premises only while the certificate holds -/

/-- (helper) A chance of harm is nonnegative. -/
theorem harm_nonneg (P : Process α) (harm : List α → α → Bool) : ∀ n h, 0 ≤ harmWithin P harm n h := by
  intro n
  induction n with
  | zero => intro h; simp [harmWithin]
  | succ n ih =>
    intro h
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (P.nonneg h x) (by split_ifs; exacts [zero_le_one, ih _])

/-- (helper) `harmWithin` is at most the value of a step that ends in `1` on a harm. -/
theorem harm_le_ite (P : Process α) (harm : List α → α → Bool) (n : ℕ) (h : List α) (b : Bool) :
    harmWithin P harm n h ≤ (if b then 1 else harmWithin P harm n h) := by
  split_ifs
  · exact harmWithin_le_one P harm n h
  · exact le_rfl

/-- (helper) The union bound on the tree: if every harm of the kind `F` is a harm of one of the kinds `f c` or of the
kind `g`, then from every history the chance of an `F` harm within `n` rounds is at most the sum of the chances of the
others. -/
theorem harm_union {ι : Type} [Fintype ι] (P : Process α) (F g : List α → α → Bool)
    (f : ι → List α → α → Bool)
    (hF : ∀ h x, F h x = true → (∃ c, f c h x = true) ∨ g h x = true) :
    ∀ n h, harmWithin P F n h ≤ ∑ c, harmWithin P (f c) n h + harmWithin P g n h := by
  intro n
  induction n with
  | zero => intro h; simp [harmWithin]
  | succ n ih =>
    intro h
    simp only [harmWithin]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (P.nonneg h x)
    have hnn : ∀ (b : Bool) (k : List α → α → Bool),
        0 ≤ (if b then (1 : ℝ) else harmWithin P k n (x :: h)) := by
      intro b k; split_ifs; exacts [zero_le_one, harm_nonneg P k n _]
    by_cases hx : F h x = true
    · rw [if_pos hx]
      rcases hF h x hx with ⟨c, hc⟩ | hg
      · have h1 : (if f c h x then (1 : ℝ) else harmWithin P (f c) n (x :: h)) ≤
            ∑ c', (if f c' h x then (1 : ℝ) else harmWithin P (f c') n (x :: h)) :=
          Finset.single_le_sum (f := fun c' => if f c' h x then (1 : ℝ) else harmWithin P (f c') n (x :: h))
            (fun c' _ => hnn _ _) (Finset.mem_univ c)
        rw [if_pos hc] at h1
        linarith [hnn (g h x) g]
      · rw [if_pos hg]
        linarith [Finset.sum_nonneg fun c' (_ : c' ∈ Finset.univ) => hnn (f c' h x) (f c')]
    · rw [if_neg hx]
      calc harmWithin P F n (x :: h)
          ≤ ∑ c, harmWithin P (f c) n (x :: h) + harmWithin P g n (x :: h) := ih (x :: h)
        _ ≤ _ := add_le_add (Finset.sum_le_sum fun c _ => harm_le_ite P (f c) n _ _) (harm_le_ite P g n _ _)

/-- (helper) `Veil.Removal`'s reachability under the law of `P` is `Veil.Ledger`'s reachability under `P`. -/
theorem reach_iff' (P : Process α) (h : List α) : raceReach P.law h ↔ Reach P h := by
  induction h with
  | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | cons x h ih =>
    simp only [raceReach, Reach]
    rw [ih]

/-- (helper) `Veil.Removal`'s `firstHarm` under the law of `P` is `Veil.Ledger`'s `harmWithin P`. -/
theorem harmWithin_eq_firstHarm' (P : Process α) (harm : List α → α → Bool) :
    ∀ n h, harmWithin P harm n h = firstHarm P.law harm n h := by
  intro n
  induction n with
  | zero => intro h; simp [harmWithin, firstHarm]
  | succ n ih => intro h; simp only [harmWithin, firstHarm, ih]

/-- (helper) The certificate seen as a test on histories: it has held throughout. -/
noncomputable def heldB (G : List α → Bool) (h : List α) : Bool := decide (certHeld G h)

/-- (helper) From a history where the certificate has held, the chance that it fails within `n` rounds is the same
whether the test is `G` or "`G` has held throughout". -/
theorem fail_heldB (P : Process α) (G : List α → Bool) :
    ∀ n h, certHeld G h → failWithin P (heldB G) n h = failWithin P G n h := by
  intro n
  induction n with
  | zero => intro h _; simp [failWithin]
  | succ n ih =>
    intro h hh
    simp only [failWithin]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : G (x :: h) = true
    · have hc : certHeld G (x :: h) := ⟨hh, hx⟩
      have hb : heldB G (x :: h) = true := by simp [heldB, hc]
      rw [if_pos hb, if_pos hx, ih (x :: h) hc]
    · have hc : ¬ certHeld G (x :: h) := fun hc => hx hc.2
      have hb : heldB G (x :: h) = false := by simp [heldB, hc]
      rw [if_neg (by simp [hb]), if_neg hx]

/-- (helper) The ledger with every premise asked only where the certificate has held: the chance of a harm of the
kind `k` within `T` rounds is at most the chance that `G` fails within them plus `L₀`, if `k` agrees with `harm₂` at
every history where `G` has held. -/
theorem ledger_held (P : Process α) (harm₂ k : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ)
    (T : ℕ) (hk : ∀ h x, certHeld G h → k h x = harm₂ h x)
    (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h)
    (hG : G [] = true) :
    harmWithin P k T [] ≤ failWithin P G T [] + L₀ := by
  have hheld : ∀ h, heldB G h = true → certHeld G h := fun h hb => by simpa [heldB] using hb
  have hcov : ∀ h, Reach P h → heldB G h = true → harmNext P k h ≤ a h := by
    intro h hr hb
    have e : harmNext P k h = harmNext P harm₂ h := by
      unfold harmNext
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hk h x (hheld h hb)]
    rw [e]
    exact hcover h hr (hheld h hb)
  have hsp : ∀ h, Reach P h → heldB G h = true → a h ≤ remaining L₀ a h :=
    fun h hr hb => hspend h hr (hheld h hb)
  have hG' : heldB G [] = true := by simp [heldB, certHeld, hG]
  have h1 := ledger_root P k (heldB G) L₀ a hcov hsp hG' T
  rwa [fail_heldB P G T [] (show certHeld G [] from hG)] at h1

/-- (helper) The certificate has held at every earlier history if it has held at a later one. -/
theorem certHeld_tail (G : List α → Bool) (x : α) (h : List α) (hh : certHeld G (x :: h)) : certHeld G h := hh.1

/-- (helper) Catches counted only while the certificate has held agree with all catches along a history where it has
held. -/
theorem catches_held (G : List α → Bool) (nc : List α → α → ℝ) :
    ∀ h, certHeld G h →
      catchesAlong (fun h x => if certHeld G h then nc h x else 0) h = catchesAlong nc h := by
  intro h
  induction h with
  | nil => intro _; rfl
  | cons x h ih =>
    intro hh
    simp only [catchesAlong]
    rw [ih hh.1, if_pos hh.1]

/-- (helper) (The proof of `Veil.Guarantee.expTotal_catches`, release 9.) The lives bound, along histories of at most
`T` rounds: from a reachable history `h` with `|h| + n ≤ T`, the expected catches within the next `n` rounds plus the
catches already counted are at most `M₀` plus the lives added in the first `|h| + n` rounds. -/
theorem expTotal_catches' (P : Process α) (nc : List α → α → ℝ) (M₀ : ℝ) (lam : ℕ → ℝ) (T : ℕ)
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

/-- **The guarantee with removal, on the certificate event (Section 10, the guarantee with removal; Proposition 7.13,
part 2).** As `Veil.Guarantee.guarantee_with_removal`, with every premise asked only at reachable histories at which
the certificate has held throughout (`certHeld`): the cover and the spend of the ledger for the harms `harm₂`; the
ratio `κ t · E[harms] ≤ η t · E[catches]` for the removal-backed class `harm₁`. The bound on lives is asked through the
round that follows such a history, whether or not the certificate holds after it: along `x :: h`, with `certHeld G h`
and `h` of fewer than `T` rounds, the catches are at most `M₀ + λ 0 + … + λ |h|`. Then, with the certificate holding
at the start, the chance of a harm within `T` rounds is at most the chance that the certificate fails within `T`
rounds, plus `(M₀ + Σ_{t<T} λ t) · ρ`, plus `L₀`. The certificate's failure is charged once. -/
theorem guarantee_with_removal_stopped (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool)
    (L₀ : ℝ) (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
    (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h)
    (hG : G [] = true)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x)
    (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ) (hρ : ∀ t, η t / κ t ≤ ρ)
    (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
    (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀)
    (hlives : ∀ h x, Reach P (x :: h) → certHeld G h → h.length < T →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range (h.length + 1), lam t) :
    harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
      failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  set nh' : List α → α → ℝ := fun h x => if certHeld G h then nh h x else 0 with hnh'
  set nc' : List α → α → ℝ := fun h x => if certHeld G h then nc h x else 0 with hnc'
  set k₁ : List α → α → Bool := fun h x => harm₁ h x && heldB G h with hk₁
  set k₂ : List α → α → Bool := fun h x => harm₂ h x || (harm₁ h x && !heldB G h) with hk₂
  -- the union bound
  have hU := harm_union (ι := Unit) P (fun h x => harm₁ h x || harm₂ h x) k₂ (fun _ => k₁) (by
    intro h x hx
    by_cases hb : heldB G h = true <;> by_cases h1 : harm₁ h x = true <;>
      simp_all [hk₁, hk₂]) T []
  simp only [Finset.univ_unique, Finset.sum_singleton] at hU
  -- the ledger for the second kind, enlarged by the first kind after a failure
  have hL := ledger_held P harm₂ k₂ G L₀ a T (by
    intro h x hh
    have hb : heldB G h = true := by simp [heldB, hh]
    simp [hk₂, hb]) hcover hspend hG
  -- the first kind while the certificate holds: harms against catches
  have hnh'0 : ∀ h x, 0 ≤ nh' h x := fun h x => by simp only [hnh']; split_ifs; exacts [hnh0 h x, le_rfl]
  have hnh'1 : ∀ h x, k₁ h x = true → 1 ≤ nh' h x := by
    intro h x hx
    simp only [hk₁, Bool.and_eq_true] at hx
    have hh : certHeld G h := by simpa [heldB] using hx.2
    simp only [hnh', if_pos hh]
    exact hnh1 h x hx.1
  have hfh := firstHarm_le_expTotal P.law k₁ nh' P.nonneg hnh'0 hnh'1 T []
  rw [← harmWithin_eq_firstHarm'] at hfh
  have hratio' : ∀ h, raceReach P.law h → 1 * ∑ x, P.law h x * nh' h x ≤ ρ * ∑ x, P.law h x * nc' h x := by
    intro h hh
    have hr := (reach_iff' P h).mp hh
    by_cases hc : certHeld G h
    · simp only [hnh', hnc', if_pos hc]
      have hS : 0 ≤ ∑ x, P.law h x * nc h x := Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (hnc0 h x)
      have h1 := hratio h hr hc
      have hk := hκ h.length
      have h3 : ∑ x, P.law h x * nh h x ≤ η h.length / κ h.length * ∑ x, P.law h x * nc h x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hk]
        linarith [mul_comm (∑ x, P.law h x * nh h x) (κ h.length)]
      have h4 := mul_le_mul_of_nonneg_right (hρ h.length) hS
      linarith
    · simp [hnh', hnc', hc]
  have hE := expTotal_ratio_le P.law nh' nc' ρ 1 P.nonneg hratio' T [] trivial
  -- the lives, for the catches counted while the certificate holds
  have hlv : ∀ h, Reach P h → h.length ≤ T →
      catchesAlong nc' h ≤ M₀ + ∑ t ∈ Finset.range h.length, lam t := by
    intro h
    induction h with
    | nil => intro _ _; simpa [catchesAlong] using hM₀
    | cons x h ih =>
      intro hr hT
      simp only [List.length_cons] at hT ⊢
      by_cases hc : certHeld G h
      · have e : catchesAlong nc' (x :: h) = catchesAlong nc (x :: h) := by
          simp only [catchesAlong, hnc', if_pos hc]
          rw [catches_held G nc h hc]
        rw [e]
        exact hlives h x hr hc (by omega)
      · have h1 := ih hr.1 (by omega)
        have e : catchesAlong nc' (x :: h) = catchesAlong nc' h := by
          simp [catchesAlong, hnc', hc]
        rw [e, Finset.sum_range_succ]
        linarith [hlam h.length]
  have hC := expTotal_catches' P nc' M₀ lam T hlv T [] trivial (by simp)
  simp only [List.length_nil, zero_add, catchesAlong, add_zero] at hC
  have hC2 := mul_le_mul_of_nonneg_left hC hρ0
  have hcomm : (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ = ρ * (M₀ + ∑ t ∈ Finset.range T, lam t) := mul_comm _ _
  linarith

/-- **The lives bound is needed through the round in which the certificate fails (control).** There is a process of
one round in which the ratio holds with `η/κ = 1/2` at every history where the certificate has held, no catch is
counted along any such history (so the lives bound holds there with `M₀ = 0`), and the chance of a harm within one
round, `1/2`, exceeds the chance `1/1000` that the certificate fails: the catches that pay for the ratio are counted
in the round in which the certificate fails. -/
theorem stopped_needs_lives_through_failure :
    ∃ (P : Process (Fin 3)) (harm₁ : List (Fin 3) → Fin 3 → Bool) (G : List (Fin 3) → Bool)
      (nh nc : List (Fin 3) → Fin 3 → ℝ),
      G [] = true ∧ (∀ h x, 0 ≤ nh h x) ∧ (∀ h x, harm₁ h x = true → 1 ≤ nh h x) ∧ (∀ h x, 0 ≤ nc h x) ∧
      (∀ h, Reach P h → certHeld G h → 2 * ∑ x, P.law h x * nh h x ≤ 1 * ∑ x, P.law h x * nc h x) ∧
      (∀ h, Reach P h → certHeld G h → catchesAlong nc h ≤ 0) ∧
      failWithin P G 1 [] + (0 : ℝ) * (1 / 2) + 0 < harmWithin P (fun h x => harm₁ h x || false) 1 [] := by
  refine ⟨⟨fun h x => if h = [] then ![1 / 2, 1 / 1000, 499 / 1000] x else ![1, 0, 0] x, ?_, ?_⟩,
    fun h x => decide (h = [] ∧ x = 0), fun h => decide (h ≠ [1]),
    fun h x => if h = [] ∧ x = 0 then 1 else 0, fun h x => if h = [] ∧ x = 1 then 1000 else 0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h x; split_ifs <;> fin_cases x <;> norm_num
  · intro h; split_ifs <;> simp [Fin.sum_univ_three] <;> norm_num
  · simp
  · intro h x; dsimp only; split_ifs <;> norm_num
  · intro h x hx; simp only [decide_eq_true_eq] at hx; simp [hx]
  · intro h x; dsimp only; split_ifs <;> norm_num
  · intro h _ _
    rcases h with _ | ⟨y, h⟩
    · norm_num [Fin.sum_univ_three]
    · simp
  · intro h hr hc
    clear hr
    induction h with
    | nil => simp [catchesAlong]
    | cons y h ih =>
      simp only [catchesAlong]
      have h1 := ih hc.1
      by_cases hy : h = [] ∧ y = 1
      · obtain ⟨rfl, rfl⟩ := hy
        exact absurd hc.2 (by simp)
      · simp only [hy, ite_false]; linarith
  · simp [failWithin, harmWithin, Fin.sum_univ_three]; norm_num

/-! ## B. The form `η/(η + κ)` -/

/-- (helper) Once forfeited, a deposit stays forfeited. -/
theorem forfeited_cons (caught : List α → α → Bool) (x : α) (h : List α) (hf : forfeited caught h = true) :
    forfeited caught (x :: h) = true := by
  simp [forfeited, hf]

/-- (helper) A chain whose deposit is forfeited harms no more. -/
theorem chain_zero (P : Process α) (k caught : List α → α → Bool)
    (hk : ∀ h x, forfeited caught h = true → k h x = false) :
    ∀ n h, forfeited caught h = true → harmWithin P k n h = 0 := by
  intro n
  induction n with
  | zero => intro h _; simp [harmWithin]
  | succ n ih =>
    intro h hf
    simp only [harmWithin]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hk h x hf, ih (x :: h) (forfeited_cons caught x h hf)]
    simp

/-- (helper) A chain's harm on the tree is at most its race: after a catch its deposit is forfeited and it harms no
more. -/
theorem chain_le_race (P : Process α) (k caught : List α → α → Bool)
    (hk : ∀ h x, forfeited caught h = true → k h x = false) :
    ∀ n h, harmWithin P k n h ≤ raceHarm P.law k caught n h := by
  intro n
  induction n with
  | zero => intro h; simp [harmWithin, raceHarm]
  | succ n ih =>
    intro h
    simp only [harmWithin, raceHarm]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg h x)
    by_cases h1 : k h x = true
    · simp [h1]
    · by_cases h2 : caught h x = true
      · have hf : forfeited caught (x :: h) = true := by simp [forfeited, h2]
        simp [h1, h2, chain_zero P k caught hk n (x :: h) hf]
      · simp only [h1, h2, Bool.false_eq_true, ite_false]
        exact ih (x :: h)

/-- (helper) The step of the composition: `κ H ≤ η C` with `η ≥ 0`, `κ > 0`, `H, C ≥ 0` and `η/(η + κ) ≤ ρ` gives
`(1 − ρ) H ≤ ρ C`, the premise of the race with the constant rates `ρ` and `1 − ρ`. -/
theorem rate_step (η κ ρ H C : ℝ) (hη : 0 ≤ η) (hκ : 0 < κ) (hρ : η / (η + κ) ≤ ρ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hr : κ * H ≤ η * C) : (1 - ρ) * H ≤ ρ * C := by
  have hpos : 0 < η + κ := by linarith
  have hp : η ≤ ρ * (η + κ) := by rwa [div_le_iff₀ hpos] at hρ
  have h1 : η * (H + C) ≤ ρ * (η + κ) * (H + C) := mul_le_mul_of_nonneg_right hp (by linarith)
  have key : (η + κ) * H ≤ (η + κ) * (ρ * (H + C)) := by nlinarith
  have := le_of_mul_le_mul_left key hpos
  linarith

/-- **The guarantee with removal when each deposit backs one identity at a time (Section 10, the guarantee with
removal; Proposition 7.13, part 3).** Index the deposits the adversary can lose within the horizon by a finite type
`ι` (`M₀` at the start and those added later; a deposit not yet added, or between two identities, waits). For the
deposit `c`, `harm c h x` says that the identity it backs causes a harm in the round that extends `h` by `x`, and
`caught c h x` that the round ends in a finding against that identity, which forfeits the deposit and ends its chain.
Suppose that at every reachable history at which the certificate has held and the deposit `c` is not yet forfeited,
the next round's chances `H` of a harm by its identity and `C` of a finding without a harm satisfy
`κ t · H ≤ η t · C`, with `η t ≥ 0`, `κ t > 0` and `η t / (η t + κ t) ≤ ρ` (the premise of Proposition 7.12, given
the whole past, the other deposits' outcomes included; any number of identities may act in one round). Let the other
harms `harm₂` meet the ledger's cover and spend while the certificate has held. Then, with the certificate holding at
the start, the chance within `T` rounds of a harm by an identity whose deposit is not yet forfeited, or of a harm of
the other kind, is at most the chance that the certificate fails within `T` rounds, plus `ρ` for each deposit, plus
`L₀`. -/
theorem guarantee_one_identity_per_deposit {ι : Type} [Fintype ι] (P : Process α)
    (harm caught : ι → List α → α → Bool) (harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
    (a : List α → ℝ) (η κ : ℕ → ℝ) (ρ : ℝ) (T : ℕ)
    (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h)
    (hG : G [] = true)
    (hη : ∀ t, 0 ≤ η t) (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ)
    (hratio : ∀ c h, Reach P h → certHeld G h → forfeited (caught c) h = false →
      κ h.length * raceHarmNext P.law (harm c) h ≤ η h.length * raceCatchNext P.law (harm c) (caught c) h) :
    harmWithin P
        (fun h x => decide (∃ c, forfeited (caught c) h = false ∧ harm c h x = true) || harm₂ h x) T [] ≤
      failWithin P G T [] + (Fintype.card ι : ℝ) * ρ + L₀ := by
  have hρ0 : 0 ≤ ρ := le_trans (div_nonneg (hη 0) (by linarith [hη 0, hκ 0])) (hρ 0)
  set k : ι → List α → α → Bool := fun c h x => heldB G h && !forfeited (caught c) h && harm c h x with hk
  set k₂ : List α → α → Bool := fun h x =>
    harm₂ h x || (!heldB G h && decide (∃ c, forfeited (caught c) h = false ∧ harm c h x = true)) with hk₂
  have hU := harm_union P
    (fun h x => decide (∃ c, forfeited (caught c) h = false ∧ harm c h x = true) || harm₂ h x) k₂ k (by
      intro h x hx
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
      rcases hx with ⟨c, hc1, hc2⟩ | h2
      · by_cases hb : heldB G h = true
        · left; exact ⟨c, by simp [hk, hb, hc1, hc2]⟩
        · right; simp only [hk₂, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          exact Or.inr ⟨by simpa using hb, c, hc1, hc2⟩
      · right; simp [hk₂, h2]) T []
  have hL := ledger_held P harm₂ k₂ G L₀ a T (by
    intro h x hh
    have hb : heldB G h = true := by simp [heldB, hh]
    simp [hk₂, hb]) hcover hspend hG
  have hchain : ∀ c, harmWithin P (k c) T [] ≤ ρ := by
    intro c
    rcases le_or_gt 1 ρ with h1 | h1
    · exact (harmWithin_le_one P (k c) T []).trans h1
    · have hkf : ∀ h x, forfeited (caught c) h = true → k c h x = false := by
        intro h x hf; simp [hk, hf]
      have hrace : ∀ h, raceReach P.law h →
          (1 - ρ) * raceHarmNext P.law (k c) h ≤ ρ * raceCatchNext P.law (k c) (caught c) h := by
        intro h hh
        have hC0 : ∀ kk : List α → α → Bool, 0 ≤ raceCatchNext P.law kk (caught c) h := fun kk =>
          Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs <;> norm_num)
        by_cases hb : heldB G h = true ∧ forfeited (caught c) h = false
        · have e : k c h = harm c h := by
            funext x; simp [hk, hb.1, hb.2]
          have hH0 : 0 ≤ raceHarmNext P.law (harm c) h :=
            Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs <;> norm_num)
          have hh' : certHeld G h := by simpa [heldB] using hb.1
          have := hratio c h ((reach_iff' P h).mp hh) hh' hb.2
          unfold raceHarmNext raceCatchNext at this ⊢
          rw [e]
          exact rate_step _ _ ρ _ _ (hη _) (hκ _) (hρ _) hH0 (hC0 (harm c)) this
        · have e : k c h = fun _ => false := by
            funext x
            by_cases h1 : heldB G h = true
            · have h2 : forfeited (caught c) h = true := by
                simpa using fun h3 => hb ⟨h1, h3⟩
              simp [hk, h2]
            · simp [hk, h1]
          have hz : raceHarmNext P.law (k c) h = 0 := by
            unfold raceHarmNext; rw [e]; simp
          rw [hz, mul_zero]
          exact mul_nonneg hρ0 (hC0 (k c))
      have h2 := race_le P.law (k c) (caught c) ρ (1 - ρ) P.nonneg P.total hρ0 (by linarith) hrace T [] trivial
      have e : ρ / (ρ + (1 - ρ)) = ρ := by rw [add_sub_cancel, div_one]
      rw [e] at h2
      exact (chain_le_race P (k c) (caught c) hkf T []).trans h2
  have hsum : ∑ c, harmWithin P (k c) T [] ≤ (Fintype.card ι : ℝ) * ρ := by
    calc ∑ c, harmWithin P (k c) T [] ≤ ∑ _c : ι, ρ := Finset.sum_le_sum fun c _ => hchain c
      _ = (Fintype.card ι : ℝ) * ρ := by simp
  linarith

/-! ## C. A life is a deposit that backs one identity at a time -/

/-- **One deposit that backs two identities at once (control).** There is a process of one round with two identities
whose attempts each meet the premise of Proposition 7.12 with `η = 3/10` and `κ = 7/10` at every history, and in which
the chance of a harm within one round exceeds `η/κ = 3/7` (it is `51/100`). So if one deposit backed both, an
adversary able to forfeit one deposit would exceed both `M η/κ` and `M η/(η + κ)` with `M = 1`: the lives of
Proposition 7.13 count removals, and a removal costs a deposit only when each deposit backs one identity at a time. -/
theorem shared_deposit_exceeds :
    ∃ (P : Process (Bool × Bool)) (harm caught : Bool → List (Bool × Bool) → Bool × Bool → Bool),
      (∀ c h, (7 / 10 : ℝ) * raceHarmNext P.law (harm c) h ≤
        3 / 10 * raceCatchNext P.law (harm c) (caught c) h) ∧
      harmWithin P (fun h x => harm true h x || harm false h x) 1 [] = 51 / 100 ∧
      (1 : ℝ) * ((3 / 10) / (7 / 10)) < harmWithin P (fun h x => harm true h x || harm false h x) 1 [] := by
  have hv : harmWithin ⟨fun _ x => (if x.1 then (3 / 10 : ℝ) else 7 / 10) * (if x.2 then 3 / 10 else 7 / 10),
      fun _ x => by split_ifs <;> norm_num, fun _ => by simp [Fintype.sum_prod_type]; norm_num⟩
      (fun h x => (fun c (_ : List (Bool × Bool)) (x : Bool × Bool) => if c then x.1 else x.2) true h x ||
        (fun c (_ : List (Bool × Bool)) (x : Bool × Bool) => if c then x.1 else x.2) false h x) 1 [] = 51 / 100 := by
    simp [harmWithin, Fintype.sum_prod_type]; norm_num
  refine ⟨⟨fun _ x => (if x.1 then (3 / 10 : ℝ) else 7 / 10) * (if x.2 then 3 / 10 else 7 / 10),
      fun _ x => by split_ifs <;> norm_num, fun _ => by simp [Fintype.sum_prod_type]; norm_num⟩,
    fun c _ x => if c then x.1 else x.2, fun c h x => !(if c then x.1 else x.2), ?_, hv, ?_⟩
  · intro c h
    cases c <;> simp [raceHarmNext, raceCatchNext, Fintype.sum_prod_type] <;> norm_num
  · rw [hv]; norm_num

end Veil.GuaranteeStopped
