/-
veil: wrongful findings, the three claims and the premise each needs (Proposition 7.11(1), Proposition 7.15(b), Appendix B). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Trials_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
A. Proposition 7.11(1). A floor `s_J` under every trial's chance gives a limit that is necessary: a lifetime tolerance
kept by the union bound allows at most `ε_W / s_J` trials (`Veil.trials_cap_union`). It does not make that many trials
safe. What covers `J` trials is an upper certificate `w` on each trial's chance with `J w ≤ ε_W`; with the paper's
panels `w > s_J`, so `ε_W / s_J` is never reached.
B. Appendix B, on findings. The lifetime floor `1 − (1 − s_J)^J` needs the floor `s_J` given every past with no wrongful
finding so far (independent trials are a case). A cause that persists gives every trial the chance `s_J` and the
lifetime chance `s_J`.
C. Proposition 7.15(b). The bound `w E[N_t]` holds for the trials counted under the rule in force. The count does not
depend on the cap only when a party that exits returns at once: with any delay before return a larger cap gives more
trials in the same rounds.
-/
import Mathlib
import Veil.Ledger
import Veil.Removal

open scoped BigOperators

namespace Veil.Trials

/-! ## A. Proposition 7.11(1): the certificate covers the trials, the floor only limits them -/

/-- **Proposition 7.11(1), the count an upper certificate covers.** If each of the first `J` trials finds wrongly with
chance (or charge) at most `w`, and `J w ≤ ε_W`, the chances sum to at most `ε_W`: by the union bound the lifetime
chance of a wrongful finding is within the tolerance, whatever the dependence between trials. -/
theorem trials_cap_sufficient (w εW : ℝ) (p : ℕ → ℝ) (J : ℕ) (hp : ∀ j < J, p j ≤ w) (hJ : (J : ℝ) * w ≤ εW) :
    ∑ j ∈ Finset.range J, p j ≤ εW := by
  calc ∑ j ∈ Finset.range J, p j ≤ ∑ _j ∈ Finset.range J, w :=
        Finset.sum_le_sum fun j hj => hp j (Finset.mem_range.mp hj)
    _ = (J : ℝ) * w := by simp
    _ ≤ εW := hJ

/-- (helper) The chance of the event in the next round is nonnegative. -/
theorem harmNext_nonneg' {α : Type} [Fintype α] (P : Veil.Process α) (wrong : List α → α → Bool) (h : List α) :
    0 ≤ Veil.harmNext P wrong h :=
  Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs <;> norm_num)

/-- **Proposition 7.11(1), the same for a process.** Trials follow a process of `Veil.Ledger`, one trial a round;
`wrong h x` says that the trial extending history `h` by `x` finds wrongly. If at every reachable history the next
trial finds wrongly with chance at most `w`, the chance of a wrongful finding within `J` trials is at most `J w`. -/
theorem wrongful_le_of_certificate {α : Type} [Fintype α] (P : Veil.Process α) (wrong : List α → α → Bool) (w : ℝ)
    (hw : ∀ h, Veil.Reach P h → Veil.harmNext P wrong h ≤ w) (J : ℕ) :
    Veil.harmWithin P wrong J [] ≤ (J : ℝ) * w := by
  have hw0 : 0 ≤ w := le_trans (harmNext_nonneg' P wrong []) (hw [] trivial)
  have key : ∀ n h, Veil.Reach P h → Veil.harmWithin P wrong n h ≤ (n : ℝ) * w := by
    intro n
    induction n with
    | zero => intro h _; simp [Veil.harmWithin]
    | succ n ih =>
      intro h hr
      have hnw : 0 ≤ (n : ℝ) * w := mul_nonneg (Nat.cast_nonneg n) hw0
      have step : ∀ x, P.law h x * (if wrong h x then 1 else Veil.harmWithin P wrong n (x :: h)) ≤
          P.law h x * (if wrong h x then 1 else 0) + P.law h x * ((n : ℝ) * w) := by
        intro x
        rcases (P.nonneg h x).lt_or_eq with hpos | hzero
        · rw [← mul_add]
          apply mul_le_mul_of_nonneg_left _ (P.nonneg h x)
          split_ifs
          · linarith
          · have := ih (x :: h) ⟨hr, hpos⟩
            linarith
        · rw [← hzero]; simp
      calc Veil.harmWithin P wrong (n + 1) h
          = ∑ x, P.law h x * (if wrong h x then 1 else Veil.harmWithin P wrong n (x :: h)) := rfl
        _ ≤ ∑ x, (P.law h x * (if wrong h x then 1 else 0) + P.law h x * ((n : ℝ) * w)) :=
            Finset.sum_le_sum fun x _ => step x
        _ = Veil.harmNext P wrong h + (n : ℝ) * w := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, P.total, one_mul]; rfl
        _ ≤ ((n + 1 : ℕ) : ℝ) * w := by
            have := hw h hr
            push_cast
            linarith
  exact key J [] trivial

/-- **Control for Proposition 7.11(1): the floor's count is not safe.** With floor `s_J = 1/1000` and tolerance
`ε_W = 1/100`, ten trials are `ε_W / s_J`. Ten independent trials that each find wrongly with chance `2/1000`, above
the floor, have a lifetime chance `1 − (1 − 2/1000)^10` of a wrongful finding, which is `0.019821` to six places and
exceeds the tolerance. -/
theorem floor_count_not_safe :
    (10 : ℝ) * (1 / 1000) ≤ 1 / 100 ∧ (1 / 1000 : ℝ) ≤ 2 / 1000 ∧
      (1 / 100 : ℝ) < 1 - (1 - 2 / 1000) ^ 10 ∧ |1 - (1 - 2 / 1000 : ℝ) ^ 10 - 19821 / 10 ^ 6| ≤ 1 / 10 ^ 6 := by
  norm_num [abs_le]

/-- **Proposition 7.11, a panel's chance is above the floor.** With a common failure of chance `s_J < 1` and judges who
are otherwise wrong independently with chance `q_J > 0`, a panel of `k` finds wrongly with chance
`s_J + (1 − s_J) q_J^k`, strictly above `s_J` for every `k`. -/
theorem panel_above_floor (sJ qJ : ℝ) (hs1 : sJ < 1) (hq : 0 < qJ) (k : ℕ) :
    sJ < sJ + (1 - sJ) * qJ ^ k := by
  have : 0 < (1 - sJ) * qJ ^ k := mul_pos (by linarith) (pow_pos hq k)
  linarith

/-- **Proposition 7.11(1), the count stays below `ε_W / s_J`.** With `s_J ∈ (0, 1)` and `q_J > 0`, any number `J ≥ 1`
of trials that panels of `k` cover by the union bound, `J (s_J + (1 − s_J) q_J^k) ≤ ε_W`, is strictly below
`ε_W / s_J`. -/
theorem trials_below_ratio (sJ qJ εW : ℝ) (hs0 : 0 < sJ) (hs1 : sJ < 1) (hq : 0 < qJ) (k J : ℕ) (hJ : 0 < J)
    (hcov : (J : ℝ) * (sJ + (1 - sJ) * qJ ^ k) ≤ εW) :
    (J : ℝ) < εW / sJ := by
  rw [lt_div_iff₀ hs0]
  have h1 : 0 < (1 - sJ) * qJ ^ k := mul_pos (by linarith) (pow_pos hq k)
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  nlinarith [mul_pos hJ' h1]

/-- **The worked trial counts (Section 7, after Proposition 7.11).** With `s_J = 10⁻⁶`, `q_J = 1/4` and
`ε_W = 1/100` (`ε_W / s_J = 10,000`): panels of ten have a chance within `2 s_J`, so `5,000` trials at the charge
`2 s_J` spend exactly the tolerance; at their own chance panels of ten cover `5,118` trials and not `5,119`; panels of
sixteen do not cover `9,998`; panels of seventeen cover `9,999`. -/
theorem worked_panel_counts :
    (1 / 10 ^ 6 + (1 - 1 / 10 ^ 6) * (1 / 4 : ℝ) ^ 10 ≤ 2 * (1 / 10 ^ 6)) ∧
      ((5000 : ℝ) * (2 * (1 / 10 ^ 6)) = 1 / 100) ∧
      ((5118 : ℝ) * (1 / 10 ^ 6 + (1 - 1 / 10 ^ 6) * (1 / 4 : ℝ) ^ 10) ≤ 1 / 100) ∧
      ((1 / 100 : ℝ) < 5119 * (1 / 10 ^ 6 + (1 - 1 / 10 ^ 6) * (1 / 4 : ℝ) ^ 10)) ∧
      ((1 / 100 : ℝ) < 9998 * (1 / 10 ^ 6 + (1 - 1 / 10 ^ 6) * (1 / 4 : ℝ) ^ 16)) ∧
      ((9999 : ℝ) * (1 / 10 ^ 6 + (1 - 1 / 10 ^ 6) * (1 / 4 : ℝ) ^ 17) ≤ 1 / 100) := by
  norm_num

/-! ## B. Appendix B "Findings": the lifetime floor and the premise it needs -/

/-- (definition) No wrongful finding along the history `h` (newest outcome first): `wrong h' x` is false at every
step. The same predicate as `Veil.Panels.clean` and `Veil.Turnover.Free`. -/
def noneSoFar {α : Type} (wrong : List α → α → Bool) : List α → Prop
  | [] => True
  | x :: h => noneSoFar wrong h ∧ wrong h x = false

/-- **Appendix B "Findings", the lifetime floor.** Trials follow a process of `Veil.Ledger`. If, given every reachable
history with no wrongful finding so far, the next trial finds wrongly with chance at least `s_J ∈ [0, 1]`, the chance
of a wrongful finding within `J` trials is at least `1 − (1 − s_J)^J`. Independent trials satisfy the premise; a floor
on each trial's chance taken alone does not (`persistent_cause`). -/
theorem lifetime_floor_of_conditional {α : Type} [Fintype α] (P : Veil.Process α) (wrong : List α → α → Bool)
    (sJ : ℝ) (hs0 : 0 ≤ sJ) (hs1 : sJ ≤ 1)
    (hfloor : ∀ h, Veil.Reach P h → noneSoFar wrong h → sJ ≤ Veil.harmNext P wrong h) (J : ℕ) :
    1 - (1 - sJ) ^ J ≤ Veil.harmWithin P wrong J [] := by
  have key : ∀ n h, Veil.Reach P h → noneSoFar wrong h →
      1 - Veil.harmWithin P wrong n h ≤ (1 - sJ) ^ n := by
    intro n
    induction n with
    | zero => intro h _ _; simp [Veil.harmWithin]
    | succ n ih =>
      intro h hr hc
      have hpow : 0 ≤ (1 - sJ) ^ n := pow_nonneg (by linarith) n
      have e1 : 1 - Veil.harmWithin P wrong (n + 1) h =
          ∑ x, P.law h x * (if wrong h x then 0 else 1 - Veil.harmWithin P wrong n (x :: h)) := by
        have e0 : Veil.harmWithin P wrong (n + 1) h =
            ∑ x, P.law h x * (if wrong h x then 1 else Veil.harmWithin P wrong n (x :: h)) := rfl
        have e2 : ∑ x, P.law h x * (if wrong h x then 0 else 1 - Veil.harmWithin P wrong n (x :: h)) =
            ∑ x, P.law h x - ∑ x, P.law h x * (if wrong h x then 1 else Veil.harmWithin P wrong n (x :: h)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro x _
          split_ifs <;> ring
        rw [e2, P.total h, e0]
      have step : ∀ x, P.law h x * (if wrong h x then 0 else 1 - Veil.harmWithin P wrong n (x :: h)) ≤
          (1 - sJ) ^ n * P.law h x - (1 - sJ) ^ n * (P.law h x * (if wrong h x then 1 else 0)) := by
        intro x
        rcases (P.nonneg h x).lt_or_eq with hpos | hzero
        · by_cases hx : wrong h x = true
          · simp [hx]
          · have hx' : wrong h x = false := by simpa using hx
            have := ih (x :: h) ⟨hr, hpos⟩ ⟨hc, hx'⟩
            simp only [hx', Bool.false_eq_true, ite_false, mul_zero, sub_zero]
            nlinarith [P.nonneg h x]
        · rw [← hzero]; simp
      calc 1 - Veil.harmWithin P wrong (n + 1) h
          = ∑ x, P.law h x * (if wrong h x then 0 else 1 - Veil.harmWithin P wrong n (x :: h)) := e1
        _ ≤ ∑ x, ((1 - sJ) ^ n * P.law h x - (1 - sJ) ^ n * (P.law h x * (if wrong h x then 1 else 0))) :=
            Finset.sum_le_sum fun x _ => step x
        _ = (1 - sJ) ^ n * (1 - Veil.harmNext P wrong h) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.total]
            unfold Veil.harmNext
            ring
        _ ≤ (1 - sJ) ^ n * (1 - sJ) := mul_le_mul_of_nonneg_left (by linarith [hfloor h hr hc]) hpow
        _ = (1 - sJ) ^ (n + 1) := by ring
  have := key J [] trivial trivial
  linarith

/-- (helper) The law of a cause drawn once: the first outcome is `true` with chance `s`, and every later outcome
repeats the first. -/
noncomputable def onceLaw (s : ℝ) : List Bool → Bool → ℝ
  | [], x => if x = true then s else 1 - s
  | y :: _, x => if x = y then 1 else 0

/-- (helper) The cause drawn once as a process, for `s ∈ [0, 1]`. -/
noncomputable def onceProc (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Veil.Process Bool where
  law := onceLaw s
  nonneg := by
    intro h x
    cases h with
    | nil => cases x <;> simp [onceLaw] <;> linarith
    | cons y h => cases x <;> cases y <;> simp [onceLaw]
  total := by
    intro h
    cases h with
    | nil => simp [onceLaw, Fintype.sum_bool]
    | cons y h => cases y <;> simp [onceLaw, Fintype.sum_bool]

/-- (helper) After the first outcome `y`, the expected number of `true` outcomes over `n` rounds is `n` if `y` is
`true` and `0` otherwise. -/
theorem onceProc_expTotal (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ n (y : Bool) (h : List Bool), Veil.expTotal (onceProc s hs0 hs1).law
      (fun _ x => if x = true then (1 : ℝ) else 0) n (y :: h) = n * (if y = true then 1 else 0) := by
  intro n
  induction n with
  | zero => intro y h; simp [Veil.expTotal]
  | succ n ih =>
    intro y h
    rw [Veil.expTotal, Fintype.sum_bool, ih, ih]
    cases y <;> simp [onceProc, onceLaw] <;> ring

/-- (helper) After a first outcome `false`, nothing more happens. -/
theorem onceProc_harm_false (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ n (h : List Bool), Veil.harmWithin (onceProc s hs0 hs1) (fun _ x => x) n (false :: h) = 0 := by
  intro n
  induction n with
  | zero => intro h; simp [Veil.harmWithin]
  | succ n ih =>
    intro h
    rw [Veil.harmWithin, Fintype.sum_bool, ih]
    simp [onceProc, onceLaw]

/-- **Control for Appendix B "Findings": a cause that persists.** For `s_J ∈ (0, 1)` there is a process on `Bool`
(`true`: the trial finds wrongly) in which every trial finds wrongly with chance exactly `s_J` (the expected number of
wrongful findings in the first `t + 1` trials exceeds that in the first `t` by `s_J`), and the chance of a wrongful
finding within `J` trials is `s_J` for every `J ≥ 1`, below `1 − (1 − s_J)^J` for every `J ≥ 2`: the cause is drawn
once and every judge is wrong at every trial or at none. -/
theorem persistent_cause (sJ : ℝ) (hs0 : 0 < sJ) (hs1 : sJ < 1) :
    ∃ P : Veil.Process Bool,
      (∀ t : ℕ, Veil.expTotal P.law (fun _ x => if x = true then (1 : ℝ) else 0) (t + 1) [] -
          Veil.expTotal P.law (fun _ x => if x = true then (1 : ℝ) else 0) t [] = sJ) ∧
        ∀ J : ℕ, 1 ≤ J → Veil.harmWithin P (fun _ x => x) J [] = sJ ∧ (2 ≤ J → sJ < 1 - (1 - sJ) ^ J) := by
  refine ⟨onceProc sJ hs0.le hs1.le, ?_, ?_⟩
  · have hT : ∀ t : ℕ, Veil.expTotal (onceProc sJ hs0.le hs1.le).law
        (fun _ x => if x = true then (1 : ℝ) else 0) t [] = sJ * t := by
      intro t
      cases t with
      | zero => simp [Veil.expTotal]
      | succ t =>
        rw [Veil.expTotal, Fintype.sum_bool, onceProc_expTotal, onceProc_expTotal]
        simp only [onceProc, onceLaw, eq_self_iff_true, Bool.false_eq_true, ↓reduceIte, Nat.cast_add,
          Nat.cast_one]
        ring
    intro t
    rw [hT, hT]
    push_cast
    ring
  · intro J hJ
    obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    have hW : Veil.harmWithin (onceProc sJ hs0.le hs1.le) (fun _ x => x) (J' + 1) [] = sJ := by
      rw [Veil.harmWithin, Fintype.sum_bool, onceProc_harm_false]
      simp [onceProc, onceLaw]
    refine ⟨hW, fun h2 => ?_⟩
    have hlt := pow_lt_pow_right_of_lt_one₀ (by linarith : (0 : ℝ) < 1 - sJ) (by linarith : 1 - sJ < 1)
      (by omega : 1 < J' + 1)
    rw [pow_one] at hlt
    linarith

/-! ## C. Proposition 7.15(b): the count of trials depends on the cap unless return is immediate -/

/-- (definition) The rounds, among the first `t`, in which a party is tried, when it is referred in every round it is
present, exits after `J` trials (its trial cap) and is away for `d` rounds before it returns as a newcomer: the rounds
`i < t` with `i mod (J + d) < J`. -/
def onRounds (J d t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun i => i % (J + d) < J)).card

/-- (helper) One more round adds one trial exactly when that round is one in which the party is tried. -/
theorem onRounds_succ (J d t : ℕ) :
    onRounds J d (t + 1) = onRounds J d t + (if t % (J + d) < J then 1 else 0) := by
  unfold onRounds
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

/-- **Proposition 7.15(b), immediate return.** If a party that exits at its cap returns at once (`d = 0`), it is tried
in every round, whatever the cap `J ≥ 1`: the cap changes how often it exits, not how often it is tried. -/
theorem onRounds_no_delay (J t : ℕ) (hJ : 0 < J) :
    onRounds J 0 t = t := by
  induction t with
  | zero => simp [onRounds]
  | succ t ih =>
    rw [onRounds_succ, ih, if_pos (by simpa using Nat.mod_lt t hJ)]

/-- (helper) Within the first period, the party is tried in the first `J` rounds. -/
theorem onRounds_first (J d : ℕ) (hp : 0 < J + d) : ∀ r, r ≤ J + d → onRounds J d r = min r J := by
  intro r
  induction r with
  | zero => intro _; simp [onRounds]
  | succ r ih =>
    intro hr
    rw [onRounds_succ, ih (by omega), Nat.mod_eq_of_lt (by omega : r < J + d)]
    split_ifs with h <;> omega

/-- (helper) The count over a full period and then `r` rounds is the count over the period plus that over `r`. -/
theorem onRounds_shift (J d : ℕ) (hp : 0 < J + d) :
    ∀ q r, onRounds J d ((J + d) * q + r) = J * q + onRounds J d r := by
  have h0 : onRounds J d 0 = 0 := by simp [onRounds]
  have hstep : ∀ s r, (J + d) ∣ s → onRounds J d (s + r) = onRounds J d s + onRounds J d r := by
    intro s r hs
    induction r with
    | zero => rw [add_zero, h0, add_zero]
    | succ r ih =>
      have hm : (s + r) % (J + d) = r % (J + d) := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hs, zero_add, Nat.mod_mod]
      rw [← add_assoc, onRounds_succ, ih, onRounds_succ, hm]
      ring
  have hper : onRounds J d (J + d) = J := by
    rw [onRounds_first J d hp (J + d) le_rfl]; omega
  intro q
  induction q with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    have hq0 : onRounds J d ((J + d) * q) = J * q := by
      have := ih 0
      rwa [add_zero, h0, add_zero] at this
    have e : (J + d) * (q + 1) + r = (J + d) * q + (J + d) + r := by ring
    rw [e, hstep _ r (dvd_add (dvd_mul_right _ _) (dvd_refl _)), hstep _ _ (dvd_mul_right _ _), hq0, hper]
    ring

/-- (helper) The count in closed form: `J ⌊t/(J+d)⌋ + min(t mod (J+d), J)`. -/
theorem onRounds_formula (J d t : ℕ) (hp : 0 < J + d) :
    onRounds J d t = J * (t / (J + d)) + min (t % (J + d)) J := by
  conv_lhs => rw [← Nat.div_add_mod t (J + d)]
  rw [onRounds_shift J d hp, onRounds_first J d hp _ (Nat.mod_lt _ hp).le]

/-- (helper) The count is at most `max(k J, t − k d)` for every `k`. -/
theorem onRounds_le_max (J d t k : ℕ) (hp : 0 < J + d) :
    onRounds J d t ≤ max (k * J) (t - k * d) := by
  rw [onRounds_formula J d t hp]
  have ht := Nat.div_add_mod t (J + d)
  generalize t / (J + d) = q at ht ⊢
  generalize t % (J + d) = r at ht ⊢
  have h2 : (J + d) * q = J * q + d * q := by ring
  rw [h2] at ht
  rcases le_or_gt k q with hk | hk
  · apply le_max_of_le_right
    have h1 : d * k ≤ d * q := Nat.mul_le_mul_left d hk
    have h3 : k * d = d * k := by ring
    rw [h3]
    generalize d * k = A at h1 ⊢
    generalize d * q = B at h1 ht
    generalize J * q = C at ht ⊢
    omega
  · apply le_max_of_le_left
    have h1 : J * (q + 1) ≤ J * k := Nat.mul_le_mul_left J hk
    have h4 : J * (q + 1) = J * q + J := by ring
    have h3 : k * J = J * k := by ring
    rw [h3]
    generalize J * k = A at h1 ⊢
    generalize J * (q + 1) = B at h1 h4
    generalize J * q = C at h4 ht ⊢
    omega

/-- (helper) The bound `max(k J, t − k d)` is attained at some `k`. -/
theorem onRounds_eq_max (J d t : ℕ) (hp : 0 < J + d) :
    ∃ k, onRounds J d t = max (k * J) (t - k * d) := by
  rw [onRounds_formula J d t hp]
  have ht := Nat.div_add_mod t (J + d)
  have hr := Nat.mod_lt t hp
  generalize t / (J + d) = q at ht ⊢
  generalize t % (J + d) = r at ht hr ⊢
  have h2 : (J + d) * q = J * q + d * q := by ring
  rw [h2] at ht
  rcases le_or_gt r J with hrJ | hrJ
  · refine ⟨q, ?_⟩
    have h3 : q * J = J * q := by ring
    have h4 : q * d = d * q := by ring
    rw [h3, h4]
    generalize J * q = C at ht ⊢
    generalize d * q = B at ht ⊢
    omega
  · refine ⟨q + 1, ?_⟩
    have h3 : (q + 1) * J = J * q + J := by ring
    have h4 : (q + 1) * d = d * q + d := by ring
    rw [h3, h4]
    generalize J * q = C at ht ⊢
    generalize d * q = B at ht ⊢
    omega

/-- **Proposition 7.15(b), with a delay a larger cap gives at least as many trials.** For every delay `d` before
return and every number of rounds `t`, the trials counted under the cap `J` are at most those under a larger cap
`J'`. -/
theorem onRounds_mono (J J' d t : ℕ) (hJ : J ≤ J') :
    onRounds J d t ≤ onRounds J' d t := by
  rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
  · subst hJ0
    have : onRounds 0 d t = 0 := by simp [onRounds]
    omega
  · obtain ⟨k, hk⟩ := onRounds_eq_max J' d t (by omega)
    calc onRounds J d t ≤ max (k * J) (t - k * d) := onRounds_le_max J d t k (by omega)
      _ ≤ max (k * J') (t - k * d) := max_le_max (Nat.mul_le_mul_left k hJ) le_rfl
      _ = onRounds J' d t := hk.symm

/-- **Proposition 7.15(b), the count depends on the cap.** With one round away before return, four rounds hold `2`
trials at cap `1`, `3` at cap `2` and `4` at cap `4`. So "a larger cap costs the honest no wrongful findings" needs
immediate return: under a delay the bound `w E[N_t]` is larger at a larger cap. -/
theorem worked_onRounds :
    onRounds 1 1 4 = 2 ∧ onRounds 2 1 4 = 3 ∧ onRounds 4 1 4 = 4 := by
  decide

end Veil.Trials
