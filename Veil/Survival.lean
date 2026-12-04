/-
veil: a hazard floor on the tree of histories, and what is and is not a floor (Proposition 10.8(a), its proof, and the times the paper quotes). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Survival_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
The process, histories (newest outcome first), `Reach`, `harmWithin` and `harmNext` are those of `Veil.Ledger`:
`harmWithin P harm n h` is the chance, from history `h`, of a harm within the next `n` rounds, the first harm ending the
count. `Veil.survival_floor` proves the floor of Proposition 10.8(a) from a recursion on the survival chances (premise
`S (t + 1) ≤ (1 − q)·S t`) and leaves the step from histories to that recursion to the paper's proof. This module states
that step on the tree: if after every reachable history free of harm the next round harms with chance at least `q`, the
survival chance loses at least the share `q` each round, and the chance of a harm within `n` rounds is at least
`1 − (1 − q)^n`; with a floor that varies by round, at least `1 − Π(1 − q t)`. Three controls mark what the proof may
not use. The mean, over all histories, of the product of the rounds' survival factors is not the survival chance. A
floor at the start only does not give the bound. And an upper bound on every round's chance of harm (a certificate) is
not a floor: a process can meet it and never harm.
The last part is about one round: chances of harm that are equal party by party fix the chance of at least one harm only
between the largest of them and their sum, with both ends attained (harms that coincide, harms that never do).
-/
import Veil.Ledger

open scoped BigOperators

namespace Veil.Survival

open Veil

/-- No harm along the history `h` (newest outcome first): `harm h' x` is false at every step of it. -/
def HarmFree {α : Type} (harm : List α → α → Bool) : List α → Prop
  | [] => True
  | x :: h => HarmFree harm h ∧ harm h x = false

/-! ## The floor on the tree (Proposition 10.8(a)) -/

/-- (helper) A round's chance of harm is at most one. -/
theorem harmNext_le_one {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (h : List α) :
    harmNext P harm h ≤ 1 := by
  unfold harmNext
  calc ∑ x, P.law h x * (if harm h x then (1 : ℝ) else 0) ≤ ∑ x, P.law h x * 1 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (P.nonneg h x)
    _ = 1 := by simp [P.total]

/-- (helper) The chance of no harm within `n + 1` rounds, by the first round: the sum over the outcomes without a
harm of their chance times the chance of no harm within `n` rounds after them. -/
theorem surv_succ {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (n : ℕ) (h : List α) :
    1 - harmWithin P harm (n + 1) h =
      ∑ x, P.law h x * (if harm h x then 0 else 1 - harmWithin P harm n (x :: h)) := by
  have e2 : ∑ x, P.law h x * (if harm h x then 0 else 1 - harmWithin P harm n (x :: h)) =
      ∑ x, P.law h x - ∑ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [e2, P.total h]
  rfl

/-- (helper) Monotonicity on the outcomes that count: those of positive chance without a harm. -/
theorem mono {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (h : List α) (f g : α → ℝ)
    (hfg : ∀ x, 0 < P.law h x → harm h x = false → f x ≤ g x) :
    ∑ x, P.law h x * (if harm h x then 0 else f x) ≤ ∑ x, P.law h x * (if harm h x then 0 else g x) := by
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : harm h x = true
  · simp [hx]
  · have hx' : harm h x = false := by simpa using hx
    simp only [hx', Bool.false_eq_true, ite_false]
    rcases (P.nonneg h x).lt_or_eq with hp | hp
    · exact mul_le_mul_of_nonneg_left (hfg x hp hx') hp.le
    · rw [← hp]; simp

/-- (helper) If every continuation that counts survives with chance at most `B`, the history survives with chance at
most `(1 − harmNext)·B`. No sign is asked of `B`. -/
theorem weighted {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (h : List α) (f : α → ℝ)
    (B : ℝ) (hf : ∀ x, 0 < P.law h x → harm h x = false → f x ≤ B) :
    ∑ x, P.law h x * (if harm h x then 0 else f x) ≤ (1 - harmNext P harm h) * B := by
  have e : (1 - harmNext P harm h) * B = ∑ x, P.law h x * (if harm h x then 0 else B) := by
    have e2 : ∑ x, P.law h x * (if harm h x then 0 else B) =
        (∑ x, P.law h x - ∑ x, P.law h x * (if harm h x then 1 else 0)) * B := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [e2, P.total h]
    rfl
  rw [e]
  exact mono P harm h f (fun _ => B) hf

/-- **Proposition 10.8(a), the step from histories to the survival recursion.** If, at every reachable history free of
harm, the next round harms with chance at least `q`, then from every such history the chance of no harm within `n + 1`
rounds is at most `1 − q` times the chance of no harm within `n` rounds. With `S t = 1 − harmWithin P harm t []` this is
the premise `S (t + 1) ≤ (1 − q)·S t` of `Veil.survival_floor`. -/
theorem survival_step {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (q : ℝ)
    (hfloor : ∀ h, Reach P h → HarmFree harm h → q ≤ harmNext P harm h) :
    ∀ n h, Reach P h → HarmFree harm h →
      1 - harmWithin P harm (n + 1) h ≤ (1 - q) * (1 - harmWithin P harm n h) := by
  intro n
  induction n with
  | zero =>
    intro h hr hf
    have hw := weighted P harm h (fun x => 1 - harmWithin P harm 0 (x :: h)) 1 (fun x _ _ => by
      simp [harmWithin])
    rw [← surv_succ] at hw
    have h0 : harmWithin P harm 0 h = 0 := rfl
    rw [h0]
    linarith [hfloor h hr hf]
  | succ n ih =>
    intro h hr hf
    rw [surv_succ P harm (n + 1) h, surv_succ P harm n h, Finset.mul_sum]
    refine le_trans (mono P harm h _ (fun x => (1 - q) * (1 - harmWithin P harm n (x :: h)))
      fun x hp hx => ih (x :: h) ⟨hr, hp⟩ ⟨hf, hx⟩) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring

/-- **Proposition 10.8(a) on the tree.** If, at every reachable history free of harm, the next round harms with chance
at least `q`, then from every such history the chance of a harm within `n` rounds is at least `1 − (1 − q)^n`. No
independence is assumed: the law of each round may depend on the whole history. -/
theorem harm_floor {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (q : ℝ)
    (hfloor : ∀ h, Reach P h → HarmFree harm h → q ≤ harmNext P harm h) :
    ∀ n h, Reach P h → HarmFree harm h → 1 - (1 - q) ^ n ≤ harmWithin P harm n h := by
  intro n
  induction n with
  | zero =>
    intro h _ _
    simp [harmWithin]
  | succ n ih =>
    intro h hr hf
    have hs := survival_step P harm q hfloor n h hr hf
    have hq1 : q ≤ 1 := le_trans (hfloor h hr hf) (harmNext_le_one P harm h)
    have hi := ih h hr hf
    have hm : (1 - q) * (1 - harmWithin P harm n h) ≤ (1 - q) * (1 - q) ^ n :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ]
    linarith

/-- **A floor that varies by round (Proposition 10.14).** If, at every reachable history free of harm with `t` rounds
behind it, the next round harms with chance at least `q t ≤ 1`, then from every such history `h` the chance of a harm
within `n` rounds is at least `1 − Π_{t<n} (1 − q (|h| + t))`. -/
theorem harm_floor_varying {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (q : ℕ → ℝ)
    (hq1 : ∀ t, q t ≤ 1)
    (hfloor : ∀ h, Reach P h → HarmFree harm h → q h.length ≤ harmNext P harm h) :
    ∀ n h, Reach P h → HarmFree harm h →
      1 - ∏ t ∈ Finset.range n, (1 - q (h.length + t)) ≤ harmWithin P harm n h := by
  intro n
  induction n with
  | zero =>
    intro h _ _
    simp [harmWithin]
  | succ n ih =>
    intro h hr hf
    have hprod0 : 0 ≤ ∏ t ∈ Finset.range n, (1 - q (h.length + 1 + t)) :=
      Finset.prod_nonneg fun t _ => by linarith [hq1 (h.length + 1 + t)]
    have hsplit : ∏ t ∈ Finset.range (n + 1), (1 - q (h.length + t)) =
        (1 - q h.length) * ∏ t ∈ Finset.range n, (1 - q (h.length + 1 + t)) := by
      rw [Finset.prod_range_succ', add_zero, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [show h.length + (t + 1) = h.length + 1 + t by omega]
    have hw : 1 - harmWithin P harm (n + 1) h ≤
        (1 - harmNext P harm h) * ∏ t ∈ Finset.range n, (1 - q (h.length + 1 + t)) := by
      rw [surv_succ]
      exact weighted P harm h (fun x => 1 - harmWithin P harm n (x :: h)) _ (fun x hp hx => by
        have hi := ih (x :: h) ⟨hr, hp⟩ ⟨hf, hx⟩
        simp only [List.length_cons] at hi
        linarith)
    have hm := mul_le_mul_of_nonneg_right
      (by linarith [hfloor h hr hf] : 1 - harmNext P harm h ≤ 1 - q h.length) hprod0
    rw [hsplit]
    linarith

/-- **Proposition 10.8(a), every lifetime budget below one is exceeded.** Under the floor's premise with `q > 0`, for
every `L < 1` the chance of a harm within some number of rounds exceeds `L`. -/
theorem harm_exceeds_budget_on_tree {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) (q L : ℝ)
    (hq0 : 0 < q) (hL : L < 1)
    (hfloor : ∀ h, Reach P h → HarmFree harm h → q ≤ harmNext P harm h) :
    ∃ n : ℕ, L < harmWithin P harm n [] := by
  have hq1 : q ≤ 1 := le_trans (hfloor [] trivial trivial) (harmNext_le_one P harm [])
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hq1) (by linarith : 1 - q < 1)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hL))).exists
  exact ⟨n, by linarith [harm_floor P harm q hfloor n [] trivial trivial]⟩

/-! ## What the proof may not use -/

/-- The mean, over all continuations of `h` under the process's own law (harmed histories included), of the product
of the next `n` rounds' survival factors `1 − harmNext`. -/
noncomputable def prodMean {α : Type} [Fintype α] (P : Process α) (harm : List α → α → Bool) : ℕ → List α → ℝ
  | 0, _ => 1
  | n + 1, h => (1 - harmNext P harm h) * ∑ x, P.law h x * prodMean P harm n (x :: h)

/-- (helper) The witness of `product_mean_not_survival`: two outcomes, each of chance `1/2` until the outcome `true`
(the harm) has occurred, and `false` for certain after it. -/
noncomputable def stop : Process Bool where
  law h x := if true ∈ h then (if x = true then 0 else 1) else 1 / 2
  nonneg h x := by split_ifs <;> norm_num
  total h := by
    rw [Fintype.sum_bool]
    by_cases hc : true ∈ h <;> simp [hc]
    norm_num

/-- (helper) With the outcome `true` as the harm, a history is free of harm exactly when `true` is not in it. -/
theorem free_iff (h : List Bool) : HarmFree (fun (_ : List Bool) (x : Bool) => x) h ↔ true ∉ h := by
  induction h with
  | nil => simp [HarmFree]
  | cons x t ih => cases x <;> simp [HarmFree, ih]

/-- (helper) The witness's hazard: `1/2` before a harm, `0` after one. -/
theorem stop_next (h : List Bool) :
    harmNext stop (fun _ x => x) h = if true ∈ h then 0 else 1 / 2 := by
  unfold harmNext
  rw [Fintype.sum_bool]
  by_cases hc : true ∈ h <;> simp [stop, hc]

/-- **Negative control: the product formula needs the right measure.** There is a process on two outcomes in which every
reachable history free of harm has hazard `1/2`, the hazard after a harm is `0`, the chance of no harm within two rounds
is `1/4`, and the mean over all histories of the product of the two survival factors is `3/8`. So "the chance of no harm
is the expectation, over histories, of the product of the `1 − h`" is false for the law of all histories; it holds for
the law conditioned, round by round, on no harm. -/
theorem product_mean_not_survival :
    ∃ (P : Process Bool) (harm : List Bool → Bool → Bool),
      (∀ h, Reach P h → HarmFree harm h → harmNext P harm h = 1 / 2) ∧
      (∀ h, Reach P h → ¬ HarmFree harm h → harmNext P harm h = 0) ∧
      1 - harmWithin P harm 2 [] = 1 / 4 ∧ prodMean P harm 2 [] = 3 / 8 := by
  refine ⟨stop, fun _ x => x, fun h _ hf => ?_, fun h _ hf => ?_, ?_, ?_⟩
  · rw [stop_next, ite_eq_right ((free_iff h).mp hf)]
  · rw [stop_next, ite_eq_left (by
      by_contra hc
      exact hf ((free_iff h).mpr hc))]
  · norm_num [harmWithin, Fintype.sum_bool, stop]
  · norm_num [prodMean, harmNext, Fintype.sum_bool, stop]

/-- (helper) A fair coin at every history. -/
noncomputable def blind_coin : Process Bool where
  law _ _ := 1 / 2
  nonneg _ _ := by norm_num
  total _ := by
    rw [Fintype.sum_bool]
    norm_num

/-- (helper) If harm can occur only at the empty history, no harm follows a nonempty one. -/
theorem tail_zero : ∀ (n : ℕ) (y : Bool) (t : List Bool),
    harmWithin blind_coin (fun h x => h.isEmpty && x) n (y :: t) = 0 := by
  intro n
  induction n with
  | zero => intro y t; rfl
  | succ n ih => intro y t; simp [harmWithin, ih]

/-- **Negative control: the floor is asked after every history free of harm.** There is a process whose first round
harms with chance `1/2` and which never harms afterwards: the floor `1/2` holds at the start, and the chance of a harm
within `n` rounds stays at most `1/2`, below `1 − (1 − 1/2)^2`. -/
theorem floor_needs_every_history :
    ∃ (P : Process Bool) (harm : List Bool → Bool → Bool),
      harmNext P harm [] = 1 / 2 ∧ ∀ n : ℕ, harmWithin P harm n [] ≤ 1 / 2 := by
  refine ⟨blind_coin, fun h x => h.isEmpty && x, by norm_num [harmNext, Fintype.sum_bool, blind_coin], fun n => ?_⟩
  cases n with
  | zero => norm_num [harmWithin]
  | succ n =>
    simp only [harmWithin, Fintype.sum_bool, tail_zero]
    norm_num [blind_coin]

/-- (helper) If no outcome is a harm, the chance of a harm is zero. -/
theorem blind_never {α : Type} [Fintype α] (P : Process α) :
    ∀ (n : ℕ) (h : List α), harmWithin P (fun _ _ => false) n h = 0 := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih => intro h; simp [harmWithin, ih]

/-- **Negative control: a certificate is not a floor.** For every `a ≥ 0` there is a process in which every round's
chance of harm is at most `a` at every history, as an upper certificate asks, and no harm ever occurs. An upper bound on
the hazard gives no time by which harm is likely. -/
theorem certificate_is_not_a_floor (a : ℝ) (ha : 0 ≤ a) :
    ∃ (P : Process Bool) (harm : List Bool → Bool → Bool),
      (∀ h, harmNext P harm h ≤ a) ∧ ∀ n : ℕ, harmWithin P harm n [] = 0 := by
  refine ⟨blind_coin, fun _ _ => false, fun h => ?_, fun n => blind_never blind_coin n []⟩
  simpa [harmNext] using ha

/-! ## One round: harms that coincide and harms that add -/

/-- **A round's chance of at least one harm is at least each party's.** On a finite space of outcomes with weights
`w ≥ 0`, the chance that at least one of the events `A j` occurs is at least the chance of each `A i`. -/
theorem union_ge_each {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {m : ℕ} (A : Fin m → Ω → Bool)
    (i : Fin m) :
    ∑ ω, (if A i ω = true then w ω else 0) ≤ ∑ ω, (if ∃ j, A j ω = true then w ω else 0) := by
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hi : A i ω = true
  · rw [ite_eq_left hi, ite_eq_left ⟨i, hi⟩]
  · rw [ite_eq_right hi]
    split_ifs
    · exact hw ω
    · exact le_rfl

/-- **And at most their sum (the union bound behind (H)).** -/
theorem union_le_sum {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {m : ℕ} (A : Fin m → Ω → Bool) :
    ∑ ω, (if ∃ j, A j ω = true then w ω else 0) ≤ ∑ j, ∑ ω, (if A j ω = true then w ω else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ∃ j, A j ω = true
  · obtain ⟨j, hj⟩ := h
    rw [ite_eq_left ⟨j, hj⟩]
    calc w ω = (fun k => if A k ω = true then w ω else 0) j := by simp [hj]
      _ ≤ ∑ k, (fun k => if A k ω = true then w ω else 0) k :=
          Finset.single_le_sum (fun k _ => by
            show (0 : ℝ) ≤ if A k ω = true then w ω else 0
            split_ifs
            · exact hw ω
            · exact le_rfl) (Finset.mem_univ j)
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact hw ω
      · exact le_rfl

/-- **Harms that coincide do not add.** If every party's harm is the same event as party `i`'s, the chance of at
least one harm is the chance of that event, however many parties there are. -/
theorem union_coincide {Ω : Type} [Fintype Ω] (w : Ω → ℝ) {m : ℕ} (A : Fin m → Ω → Bool) (i : Fin m)
    (hA : ∀ j ω, A j ω = A i ω) :
    ∑ ω, (if ∃ j, A j ω = true then w ω else 0) = ∑ ω, (if A i ω = true then w ω else 0) := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hiff : (∃ j, A j ω = true) ↔ A i ω = true :=
    ⟨fun ⟨j, hj⟩ => by rw [← hA j ω]; exact hj, fun h => ⟨i, h⟩⟩
  simp only [hiff]

/-- **Harms that never coincide add.** If no outcome has two parties' harms at once, the chance of at least one harm
is the sum of the parties' chances: the case in which `γ·s·m·D` is attained. -/
theorem union_disjoint {Ω : Type} [Fintype Ω] (w : Ω → ℝ) {m : ℕ} (A : Fin m → Ω → Bool)
    (hd : ∀ j j' ω, j ≠ j' → ¬ (A j ω = true ∧ A j' ω = true)) :
    ∑ ω, (if ∃ j, A j ω = true then w ω else 0) = ∑ j, ∑ ω, (if A j ω = true then w ω else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ∃ j, A j ω = true
  · obtain ⟨j, hj⟩ := h
    rw [ite_eq_left ⟨j, hj⟩, Finset.sum_eq_single j]
    · rw [ite_eq_left hj]
    · intro k _ hk
      rw [ite_eq_right]
      intro hkt
      exact hd k j ω hk ⟨hkt, hj⟩
    · intro hn
      exact absurd (Finset.mem_univ j) hn
  · rw [ite_eq_right h]
    symm
    exact Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => h ⟨k, hk⟩

/-! ## The worked example -/

/-- **The round's chance under three couplings (Section 10).** With `γ = 1/1000`, `s = 1/100` and six units of
adversarial exposure (`m = 6`, `D = 1`), each unit harms with chance `γ·s = 10⁻⁵` a round. The round's chance of at
least one harm is `γ·s·m·D = 3/50000` if the harms never coincide, `s·(1 − (1 − γ)^6)`, about `5.985 × 10⁻⁵`, if the
units harm independently in a blind round, and `10⁻⁵` if they coincide. The allowance `9/1000` is spent by a charge of
`3/50000` a round in `150` rounds. -/
theorem worked_couplings :
    (1 / 1000 : ℝ) * (1 / 100) * 6 * 1 = 3 / 50000 ∧
      |(1 / 100 : ℝ) * (1 - (1 - 1 / 1000) ^ 6) - 5985 / 10 ^ 8| ≤ 1 / 10 ^ 9 ∧
      (1 / 100 : ℝ) * (1 - (1 - 1 / 1000) ^ 6) < 3 / 50000 ∧
      (1 / 100000 : ℝ) < (1 / 100) * (1 - (1 - 1 / 1000) ^ 6) ∧
      (9 / 1000 : ℝ) / (3 / 50000) = 150 := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, by norm_num⟩
  rw [abs_le]
  constructor <;> norm_num

/-- **The crossing times at a constant hazard.** At a hazard of exactly `q = 3/50000` a round, the chance
`1 − (1 − q)^t` of a harm within `t` rounds first reaches `1/100` at `t = 168` and `1/10` at `t = 1756`. At
`q = s·(1 − (1 − γ)^6)` it first reaches `1/100` at `t = 168` and `1/10` at `t = 1761`. At `q = 10⁻⁵` it first reaches
`1/100` at `t = 1006`. -/
theorem worked_crossings :
    ((1 - 3 / 50000 : ℝ) ^ 168 ≤ 99 / 100 ∧ (99 / 100 : ℝ) < (1 - 3 / 50000) ^ 167) ∧
      ((1 - 3 / 50000 : ℝ) ^ 1756 ≤ 9 / 10 ∧ (9 / 10 : ℝ) < (1 - 3 / 50000) ^ 1755) ∧
      ((1 - 1 / 100 * (1 - (1 - 1 / 1000) ^ 6) : ℝ) ^ 168 ≤ 99 / 100 ∧
        (99 / 100 : ℝ) < (1 - 1 / 100 * (1 - (1 - 1 / 1000) ^ 6)) ^ 167) ∧
      ((1 - 1 / 100 * (1 - (1 - 1 / 1000) ^ 6) : ℝ) ^ 1761 ≤ 9 / 10 ∧
        (9 / 10 : ℝ) < (1 - 1 / 100 * (1 - (1 - 1 / 1000) ^ 6)) ^ 1760) ∧
      ((1 - 1 / 100000 : ℝ) ^ 1006 ≤ 99 / 100 ∧ (99 / 100 : ℝ) < (1 - 1 / 100000) ^ 1005) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals (set_option exponentiation.threshold 20000 in norm_num)

/-- **The crossing time of one half.** At a hazard of exactly `3/50000` a round, the chance of a harm within `t` rounds
first reaches `1/2` at `t = 11553`. -/
theorem worked_crossing_half :
    (1 - 3 / 50000 : ℝ) ^ 11553 ≤ 1 / 2 ∧ (1 / 2 : ℝ) < (1 - 3 / 50000) ^ 11552 := by
  constructor
  all_goals (set_option exponentiation.threshold 20000 in norm_num)

end Veil.Survival
