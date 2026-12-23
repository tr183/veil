/-
veil: release 55, how long a gate can last: the failures a harm needs, when its chance is bounded, and when it is
certain (Proposition 11.24). PROOFS, 22 December 2026.
The statements are those of statements/JoinedLaw_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.JoinedLaw: how long a gate can last

Proposition 11.24 of version 5, its lemma, and what the text says of drills. Rounds are numbered from `0`; round `t`
leads from the level `X t` to `X (t + 1)`, and `ℱ t` is what is known before it. `wSum q k`, the paper's `W_k`, is written
`w(k)` in the docstrings.

1. The lemma in the proof of 11.24. `harm_needs_episode`: the harm needs `N` failures in one episode, for any clear time
   `G`. `ClearTime` covers no recovery and the boundary with `G = ⊤` (`Needs.clear_top`); a finite `G` exists strictly
   inside (`clear_exists`), and on the boundary for `N − 1` failures (`boundary_clear`) and never for `N`
   (`boundary_no_clear_time`). `run_brings_harm`: `N` failed rounds in a row bring the harm.
   Proposition 11.24(a): `passive_never`, `needs_iff`: with `b ≤ ϱ x` the level never crosses, whatever rounds the gate
   is down, and otherwise `N` exists.
2. Proposition 11.24(c). `gate_bound`, `kinds_bound`: the chance of harm ever is at most `∑ p t * R t ^ (N − 1)`, and the
   same summed over kinds of episode, from conditional chances on a filtration. `kinds_apart_fail`: a kind must belong
   to a whole episode.
3. Proposition 11.24(b). `harm_certain`: with chances that never rise and an infinite sum, harm is certain.
   `steady_gate_harm_certain`: when nothing improves, for every headroom.
4. Why "never rise" is needed. `never_rise_needed`: an infinite sum and no harm. `zero_sum_certain_harm`: a sum of
   zero and certain harm. `gate_exact`: a gate exists for every pair of schedules. `even_rounds_can_harm`: with a
   clear time longer than one round, failures in even rounds only are not harmless.
5. The exact law for any dependence, which the paper does not print. `no_harm_exact`, `harm_certain_iff`: the exact
   chance of no harm, for rounds with outcomes in any measurable spaces.
6. Drills (the text after 11.24). `no_bound_from_record`, `drills_certify_no_bound`: drills certify no bound on how long
   real failures last, without a premise.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.JoinedLaw

/-! ### 1. The stock, the failures it needs, and the clear time -/

/-- `1 + q + ⋯ + q ^ (k − 1)`, the paper's `W_k`: what `k` failed rounds in a row leave behind, in units of one
failure's extra. -/
def wSum (q : ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, q ^ i

/-- **The stock.** `X t` is the level after `t` rounds, and `D` is the set of rounds in which the gate is down. It
starts at or below `x₀`, is never negative, recovers in each round by some share `s` between `ϱ` and `1`, and takes in
at most `ϱ x₀` in a round with the gate up and at most `b` in a round with the gate down. Round `t` leads from `X t` to
`X (t + 1)`. -/
structure Stock (ϱ x₀ b : ℝ) (D : Set ℕ) (X : ℕ → ℝ) : Prop where
  start : X 0 ≤ x₀
  nonneg : ∀ t, 0 ≤ X t
  step : ∀ t, ∃ s y, ϱ ≤ s ∧ s ≤ 1 ∧ X (t + 1) = (1 - s) * X t + y ∧ (t ∈ D → y ≤ b) ∧ (t ∉ D → y ≤ ϱ * x₀)

/-- **The stock at its worst.** It starts at `x₀` or above, recovers by no more than `ϱ` a round, and takes in at least
`b` in a failed round and at least `ϱ x₀` in any other. The case in the text, with equality throughout, is one. -/
structure Worst (ϱ x₀ b : ℝ) (D : Set ℕ) (X : ℕ → ℝ) : Prop where
  start : x₀ ≤ X 0
  down : ∀ t ∈ D, (1 - ϱ) * X t + b ≤ X (t + 1)
  up : ∀ t ∉ D, (1 - ϱ) * X t + ϱ * x₀ ≤ X (t + 1)

/-- **`N`, the failures that the harm needs**: the least `k` with `β w(k) > M`, where `β = b − ϱ x₀` is the extra that
enters while the gate is down and `M = x − x₀` is the headroom below the threshold `x`. -/
def Needs (ϱ x₀ b x : ℝ) (N : ℕ) : Prop := IsLeast {k | x - x₀ < (b - ϱ * x₀) * wSum (1 - ϱ) k} N

/-- Round `j` comes after round `s`, by at most `G` rounds. `G = ⊤` sets no limit. -/
def Near (G : ℕ∞) (s j : ℕ) : Prop := s < j ∧ ((j - s : ℕ) : ℕ∞) ≤ G

/-- **`G` is a clear time for `n` failures.** Either `G = ⊤` and `β w(n − 1) ≤ M`, or recovery is positive and
`G = K − n + 1` for some window `K ≥ n` with `β (w(n − 1) + (1 − ϱ) ^ K / ϱ) ≤ M`. The text takes the least such `K`. -/
def ClearTime (ϱ x₀ b x : ℝ) (n : ℕ) (G : ℕ∞) : Prop :=
  (G = ⊤ ∧ (b - ϱ * x₀) * wSum (1 - ϱ) (n - 1) ≤ x - x₀) ∨
  (0 < ϱ ∧ ∃ K : ℕ, n ≤ K ∧ G = ((K - n + 1 : ℕ) : ℕ∞) ∧
    (b - ϱ * x₀) * (wSum (1 - ϱ) (n - 1) + (1 - ϱ) ^ K / ϱ) ≤ x - x₀)

/-- After the failure in round `s` there are at least `n` more, each at most `G` rounds after the one before it. -/
def More (D : Set ℕ) (G : ℕ∞) : ℕ → ℕ → Prop
  | 0, _ => True
  | n + 1, s => ∃ j, Near G s j ∧ j ∈ D ∧ More D G n j

/-- An episode begins in round `t`: the gate is down in round `t`, and no failure came within `G` rounds before it. -/
def Begins (D : Set ℕ) (G : ℕ∞) (t : ℕ) : Prop := t ∈ D ∧ ∀ s ∈ D, ¬ Near G s t

/-- Some episode has at least `N` failures. -/
def Episode (D : Set ℕ) (G : ℕ∞) (N : ℕ) : Prop := ∃ t, Begins D G t ∧ More D G (N - 1) t

/-- (helper) One more term of the sum. -/
theorem w_succ (q : ℝ) (k : ℕ) : wSum q (k + 1) = wSum q k + q ^ k := by
  simp [wSum, Finset.sum_range_succ]

/-- (helper) The empty sum. -/
theorem w_zero (q : ℝ) : wSum q 0 = 0 := by simp [wSum]

/-- (helper) With no recovery, `wSum` counts the failures. -/
theorem w_one (k : ℕ) : wSum 1 k = k := by simp [wSum]

/-- (helper) The recursion from the first round. -/
theorem w_succ' (q : ℝ) (k : ℕ) : wSum q (k + 1) = q * wSum q k + 1 := by
  simp [wSum, Finset.sum_range_succ', pow_succ', Finset.mul_sum]

/-- (helper) The sum grows with the number of terms. -/
theorem w_mono {q : ℝ} (hq : 0 ≤ q) : Monotone (wSum q) := by
  exact monotone_nat_of_le_succ fun k => by rw [w_succ]; linarith [pow_nonneg hq k]

/-- (helper) `ϱ w(k) = 1 − (1 − ϱ) ^ k`. -/
theorem rho_mul_w (ϱ : ℝ) (k : ℕ) : ϱ * wSum (1 - ϱ) k = 1 - (1 - ϱ) ^ k := by
  induction k with
  | zero => simp [wSum]
  | succ k ih => rw [w_succ, mul_add, ih]; ring

/-- (helper) Different powers sum to at most the first ones. -/
theorem sum_pow_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (A : Finset ℕ) : ∑ a ∈ A, q ^ a ≤ wSum q A.card := by
  induction A using Finset.induction_on_max with
  | empty => simp [wSum]
  | insert a A ha ih =>
    have hna : a ∉ A := fun h => lt_irrefl _ (ha a h)
    have hc : A.card ≤ a := by
      have : A ⊆ range a := fun x hx => mem_range.2 (ha x hx)
      simpa using card_le_card this
    rw [sum_insert hna, card_insert_of_notMem hna, w_succ]
    linarith [pow_le_pow_of_le_one h0 h1 hc]

/-- (helper) The ages, counted back from round `t`, of the failures in the rounds before `t`. -/
noncomputable def ages (D : Set ℕ) (t : ℕ) : Finset ℕ :=
  open Classical in (range t).filter fun k => t - 1 - k ∈ D

/-- (helper) The ages of the failures before round `t`. -/
theorem mem_ages {D : Set ℕ} {t k : ℕ} : k ∈ ages D t ↔ k < t ∧ t - 1 - k ∈ D := by
  classical
  simp [ages]

/-- (helper) **The trace of past failures.** The level after `t` rounds is at most `x₀` plus the extra of each past
failure, reduced by recovery since. -/
theorem le_trace {ϱ x₀ b : ℝ} {D : Set ℕ} {X : ℕ → ℝ} (hX : Stock ϱ x₀ b D X) (t : ℕ) :
    X t ≤ x₀ + (b - ϱ * x₀) * ∑ k ∈ ages D t, (1 - ϱ) ^ k := by
  classical
  have h1 : ϱ ≤ 1 := by obtain ⟨s, y, h, h', -⟩ := hX.step 0; exact h.trans h'
  induction t with
  | zero => simpa [ages] using hX.start
  | succ t ih =>
    obtain ⟨s, y, hs, -, hXt, hd, hu⟩ := hX.step t
    have h2 : ∑ k ∈ ages D (t + 1), (1 - ϱ) ^ k
        = (1 - ϱ) * (∑ k ∈ ages D t, (1 - ϱ) ^ k) + if t ∈ D then 1 else 0 := by
      simp only [ages, sum_filter]
      rw [sum_range_succ', mul_sum]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        have : t + 1 - 1 - (k + 1) = t - 1 - k := by omega
        rw [this, pow_succ']
        split_ifs <;> simp
    have h3 : X (t + 1) ≤ (1 - ϱ) * X t + y := by
      rw [hXt]; nlinarith [hX.nonneg t]
    have h4 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 h1)
    rw [h2]
    by_cases ht : t ∈ D
    · simp only [ht, ite_true]
      nlinarith [hd ht]
    · simp only [ht, ite_false]
      nlinarith [hu ht]

/-- (helper) A longer clear time keeps what is near. -/
theorem near_mono {G G' : ℕ∞} (h : G ≤ G') {s j : ℕ} (hs : Near G s j) : Near G' s j := by
  exact ⟨hs.1, hs.2.trans h⟩

/-- (helper) A longer clear time keeps an episode together. -/
theorem more_mono {D : Set ℕ} {G G' : ℕ∞} (h : G ≤ G') : ∀ {n s : ℕ}, More D G n s → More D G' n s := by
  intro n
  induction n with
  | zero => intro s _; trivial
  | succ n ih =>
    rintro s ⟨j, hj, hD, hm⟩
    exact ⟨j, near_mono h hj, hD, ih hm⟩

/-- (helper) At least `n + 1` more is at least `n` more. -/
theorem more_pred {D : Set ℕ} {G : ℕ∞} : ∀ {n s : ℕ}, More D G (n + 1) s → More D G n s := by
  intro n
  induction n with
  | zero => intro s _; trivial
  | succ n ih =>
    rintro s ⟨j, hj, hD, hm⟩
    exact ⟨j, hj, hD, ih hm⟩

/-- (helper) Every failure belongs to an episode, and that episode has at least as many failures as follow it. -/
theorem begins_of_more {D : Set ℕ} {G : ℕ∞} {n : ℕ} (s : ℕ) (hs : s ∈ D) (hm : More D G n s) :
    ∃ t, Begins D G t ∧ More D G n t := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases h : ∀ u ∈ D, ¬ Near G u s
    · exact ⟨s, ⟨hs, h⟩, hm⟩
    · push Not at h
      obtain ⟨u, hu, hus⟩ := h
      exact ih u hus.1 hu (more_pred ⟨s, hus, hs, hm⟩)

/-- (helper) `n + 1` failures in a window of `g + n` rounds: each comes at most `g` rounds after the one before. -/
theorem more_of_window {D : Set ℕ} (g : ℕ) : ∀ (n a : ℕ) (S : Finset ℕ), (∀ s ∈ S, s ∈ D) → S.card = n + 1 →
    (∀ s ∈ S, a ≤ s ∧ s + 1 ≤ a + g + n) → ∃ s ∈ S, (∀ j ∈ S, s ≤ j) ∧ More D (g : ℕ∞) n s := by
  intro n
  induction n with
  | zero =>
    intro a S _ hc _
    have hne : S.Nonempty := card_pos.1 (by omega)
    exact ⟨S.min' hne, S.min'_mem hne, fun j hj => S.min'_le j hj, trivial⟩
  | succ n ih =>
    intro a S hS hc hw
    have hne : S.Nonempty := card_pos.1 (by omega)
    have hs := S.min'_mem hne
    have hmin : ∀ j ∈ S, S.min' hne ≤ j := fun j hj => S.min'_le j hj
    generalize S.min' hne = s at hs hmin
    have h1 : (S.erase s).card = n + 1 := by rw [card_erase_of_mem hs, hc]; rfl
    have hlt : ∀ j ∈ S.erase s, s < j := fun j hj =>
      lt_of_le_of_ne (hmin j (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm
    obtain ⟨j, hj, hjmin, hjm⟩ := ih (s + 1) (S.erase s) (fun u hu => hS u (mem_of_mem_erase hu)) h1
      (fun u hu => ⟨hlt u hu, by have := hw u (mem_of_mem_erase hu); have := hw s hs; omega⟩)
    have hsub : S.erase s ⊆ Finset.Ico j (a + g + (n + 1)) := fun u hu =>
      Finset.mem_Ico.2 ⟨hjmin u hu, (hw u (mem_of_mem_erase hu)).2⟩
    have hcard := card_le_card hsub
    rw [h1, Nat.card_Ico] at hcard
    have hsa := (hw s hs).1
    refine ⟨s, hs, hmin, j, ⟨hlt j hj, ?_⟩, hS j (mem_of_mem_erase hj), hjm⟩
    exact_mod_cast (show j - s ≤ g by omega)

/-- **The harm needs at least `N` failures in one episode (the lemma in the proof of Proposition 11.24(c)).** Whenever
the level is above the threshold, some episode has at least `N` failures, where `G` is any clear time for `N`. This
covers `ϱ = 0` (with `G = ⊤`) and the boundary `β w(N − 1) = M` (with `G = ⊤`, or with one failure fewer and `G`
finite). -/
theorem harm_needs_episode {ϱ x₀ b x : ℝ} (h0 : 0 ≤ ϱ) (hβ : 0 ≤ b - ϱ * x₀) {N : ℕ} (hN : 1 ≤ N) {G : ℕ∞}
    (hG : ClearTime ϱ x₀ b x N G) {D : Set ℕ} {X : ℕ → ℝ} (hX : Stock ϱ x₀ b D X) {t : ℕ} (ht : x < X t) :
    Episode D G N := by
  classical
  have h1 : ϱ ≤ 1 := by obtain ⟨s, y, h, h', -⟩ := hX.step 0; exact h.trans h'
  have hq0 : (0 : ℝ) ≤ 1 - ϱ := sub_nonneg.2 h1
  have htr := le_trace hX t
  -- it is enough to find `N` failures in a window
  have key : ∀ (g a : ℕ) (S : Finset ℕ), (g : ℕ∞) ≤ G → N ≤ S.card →
      (∀ s ∈ S, s ∈ D ∧ a ≤ s ∧ s + 1 ≤ a + g + (N - 1)) → Episode D G N := by
    intro g a S hg hc hS
    obtain ⟨S', hS', hc'⟩ := exists_subset_card_eq hc
    obtain ⟨s, hs, -, hm⟩ := more_of_window (D := D) g (N - 1) a S' (fun s hs => (hS s (hS' hs)).1) (by omega)
      (fun s hs => (hS s (hS' hs)).2)
    exact begins_of_more s (hS s (hS' hs)).1 (more_mono hg hm)
  have hinj : ∀ A : Finset ℕ, A ⊆ ages D t → (A.image fun k => t - 1 - k).card = A.card := fun A hA =>
    card_image_of_injOn fun k hk l hl h => by
      have h2 := (mem_ages.1 (hA hk)).1
      have h3 := (mem_ages.1 (hA hl)).1
      omega
  rcases hG with ⟨rfl, hG⟩ | ⟨hϱ, K, hNK, rfl, hG⟩
  · have h2 : N ≤ (ages D t).card := by
      by_contra hc
      have h4 := sum_pow_le hq0 (by linarith) (ages D t)
      have h5 := w_mono hq0 (show (ages D t).card ≤ N - 1 by omega)
      nlinarith [mul_le_mul_of_nonneg_left (h4.trans h5) hβ]
    refine key t 0 ((ages D t).image fun k => t - 1 - k) le_top (by rwa [hinj _ Subset.rfl]) ?_
    intro s hs
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hs
    have := mem_ages.1 hk
    exact ⟨this.2, by omega, by omega⟩
  · set A := (ages D t).filter (· < K) with hA
    have h2 : N ≤ A.card := by
      by_contra hc
      have h4 := sum_pow_le hq0 (by linarith) A
      have h5 := w_mono hq0 (show A.card ≤ N - 1 by omega)
      have h6 : ∑ k ∈ (ages D t).filter (fun k => ¬ k < K), (1 - ϱ) ^ k ≤ (1 - ϱ) ^ K / ϱ := by
        have h7 : (ages D t).filter (fun k => ¬ k < K) ⊆ Finset.Ico K t := fun k hk => by
          rw [mem_filter, mem_ages] at hk
          exact Finset.mem_Ico.2 ⟨by omega, hk.1.1⟩
        refine (sum_le_sum_of_subset_of_nonneg h7 fun _ _ _ => pow_nonneg hq0 _).trans ?_
        have := geom_sum_Ico_le_of_lt_one (m := K) (n := t) hq0 (by linarith)
        rwa [sub_sub_cancel] at this
      have h8 := sum_filter_add_sum_filter_not (ages D t) (· < K) fun k => (1 - ϱ) ^ k
      rw [← h8] at htr
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add (h4.trans h5) h6) hβ]
    refine key (K - N + 1) (t - K) (A.image fun k => t - 1 - k) le_rfl
      (by rwa [hinj _ (filter_subset _ _)]) ?_
    intro s hs
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hs
    rw [hA, mem_filter, mem_ages] at hk
    exact ⟨hk.1.2, by omega, by omega⟩

/-- (helper) The level after `k` failed rounds in a row. -/
theorem run_level {ϱ x₀ b : ℝ} (h1 : ϱ ≤ 1) {X : ℕ → ℝ} {s : ℕ} (k : ℕ)
    (hrun : ∀ i < k, (1 - ϱ) * X (s + i) + b ≤ X (s + i + 1)) :
    x₀ + (b - ϱ * x₀) * wSum (1 - ϱ) k + (1 - ϱ) ^ k * (X s - x₀) ≤ X (s + k) := by
  induction k with
  | zero => simp [wSum]
  | succ k ih =>
    have h2 := mul_le_mul_of_nonneg_left (ih fun i hi => hrun i (by omega)) (sub_nonneg.2 h1)
    have h3 := hrun k (by omega)
    rw [w_succ', pow_succ', ← add_assoc s]
    linarith

/-- **`N` failed rounds in a row bring the harm (the lemma in the proof of Proposition 11.24(b)).** From a level at or
above `x₀`, let `N` rounds in a row each bring at least `b` and recover by at most `ϱ`. Then the level passes the
threshold at the end of the last of them. -/
theorem run_brings_harm {ϱ x₀ b x : ℝ} (h1 : ϱ ≤ 1) {N : ℕ} (hN : Needs ϱ x₀ b x N)
    {X : ℕ → ℝ} {s : ℕ} (hs : x₀ ≤ X s) (hrun : ∀ i < N, (1 - ϱ) * X (s + i) + b ≤ X (s + i + 1)) :
    x < X (s + N) := by
  have h2 := run_level (x₀ := x₀) h1 N hrun
  have h3 : x - x₀ < (b - ϱ * x₀) * wSum (1 - ϱ) N := hN.1
  have h4 := mul_nonneg (pow_nonneg (sub_nonneg.2 h1) N) (sub_nonneg.2 hs)
  linarith

/-- (helper) At its worst the stock never falls below `x₀`. -/
theorem Worst.above {ϱ x₀ b : ℝ} (h1 : ϱ ≤ 1) (hβ : 0 ≤ b - ϱ * x₀) {D : Set ℕ} {X : ℕ → ℝ}
    (hX : Worst ϱ x₀ b D X) (t : ℕ) : x₀ ≤ X t := by
  induction t with
  | zero => exact hX.start
  | succ t ih =>
    have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 h1)
    by_cases ht : t ∈ D
    · linarith [hX.down t ht]
    · linarith [hX.up t ht]

/-- **The passive case: `b ≤ ϱ x` (Proposition 11.24(a)).** The level never passes the threshold, whatever the set `D`
of rounds in which the gate is down, every round included. -/
theorem passive_never {ϱ x₀ b x : ℝ} (h0 : 0 ≤ ϱ) (hx : x₀ ≤ x) (hb : b ≤ ϱ * x) {D : Set ℕ} {X : ℕ → ℝ}
    (hX : Stock ϱ x₀ b D X) (t : ℕ) : X t ≤ x := by
  induction t with
  | zero => exact hX.start.trans hx
  | succ t ih =>
    obtain ⟨s, y, hs, hs1, hXt, hd, hu⟩ := hX.step t
    have h2 : y ≤ ϱ * x := by
      by_cases ht : t ∈ D
      · exact (hd ht).trans hb
      · exact (hu ht).trans (mul_le_mul_of_nonneg_left hx h0)
    have h3 : (1 - s) * X t ≤ (1 - s) * x := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hs1)
    have h4 : 0 ≤ x := (hX.nonneg t).trans ih
    nlinarith

/-- **`N` exists exactly when the harm is not passive.** -/
theorem needs_iff {ϱ x₀ b x : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) (hβ : 0 < b - ϱ * x₀) :
    (∃ N, Needs ϱ x₀ b x N) ↔ ϱ * x < b := by
  constructor
  · rintro ⟨N, hN, -⟩
    by_contra hb
    push Not at hb
    have h2 : 0 < ϱ * (x - x₀) := by linarith
    have hx : 0 < x - x₀ := by
      rcases h0.eq_or_lt with h | h
      · simp [← h] at h2
      · exact (mul_pos_iff_of_pos_left h).1 h2
    have h3 := rho_mul_w ϱ N
    have h4 : 0 ≤ (1 - ϱ) ^ N := pow_nonneg (sub_nonneg.2 h1) N
    have h5 : 0 ≤ wSum (1 - ϱ) N := sum_nonneg fun i _ => pow_nonneg (sub_nonneg.2 h1) i
    have h6 : x - x₀ < (b - ϱ * x₀) * wSum (1 - ϱ) N := hN
    have h7 : (b - ϱ * x₀) * wSum (1 - ϱ) N ≤ ϱ * (x - x₀) * wSum (1 - ϱ) N :=
      mul_le_mul_of_nonneg_right (by linarith) h5
    nlinarith
  · intro hb
    have hne : ∃ k, x - x₀ < (b - ϱ * x₀) * wSum (1 - ϱ) k := by
      rcases h0.eq_or_lt with h | h
      · obtain ⟨k, hk⟩ := exists_nat_gt ((x - x₀) / (b - ϱ * x₀))
        refine ⟨k, ?_⟩
        rw [div_lt_iff₀ hβ] at hk
        simpa [wSum, ← h, mul_comm] using hk
      · have h2 : 0 < 1 - ϱ * (x - x₀) / (b - ϱ * x₀) := by
          rw [sub_pos, div_lt_one hβ]; linarith
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h2 (show 1 - ϱ < 1 by linarith)
        refine ⟨k, ?_⟩
        have h3 := rho_mul_w ϱ k
        have h4 : ϱ * (x - x₀) < (b - ϱ * x₀) * (1 - (1 - ϱ) ^ k) := by
          have h5 := mul_lt_mul_of_pos_left hk hβ
          rw [mul_sub, mul_div_cancel₀ _ hβ.ne'] at h5
          linarith
        rw [← h3] at h4
        by_contra hc
        push Not at hc
        nlinarith [mul_le_mul_of_nonneg_left hc h.le]
    exact ⟨sInf {k | x - x₀ < (b - ϱ * x₀) * wSum (1 - ϱ) k}, Nat.sInf_mem hne, fun k hk => Nat.sInf_le hk⟩

/-- (helper) `N` is at least one when there is headroom. -/
theorem Needs.pos {ϱ x₀ b x : ℝ} (hx : x₀ ≤ x) {N : ℕ} (hN : Needs ϱ x₀ b x N) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · have : x - x₀ < (b - ϱ * x₀) * wSum (1 - ϱ) N := hN.1
    rw [h, w_zero, mul_zero] at this
    linarith
  · exact h

/-- With `N` as defined, `G = ⊤` is always a clear time: the harm needs `N` failures in all. -/
theorem Needs.clear_top {ϱ x₀ b x : ℝ} (hx : x₀ ≤ x) {N : ℕ} (hN : Needs ϱ x₀ b x N) :
    ClearTime ϱ x₀ b x N ⊤ := by
  refine Or.inl ⟨rfl, ?_⟩
  by_contra hc
  have h1 := hN.2 (show N - 1 ∈ _ from not_le.1 hc)
  have h2 := hN.pos hx
  omega

/-- **A finite clear time exists** when recovery is positive and `β w(n − 1) < M`, strictly. -/
theorem clear_exists {ϱ x₀ b x : ℝ} (h0 : 0 < ϱ) (h1 : ϱ ≤ 1) (hβ : 0 < b - ϱ * x₀) {n : ℕ}
    (hn : (b - ϱ * x₀) * wSum (1 - ϱ) (n - 1) < x - x₀) : ∃ G : ℕ, ClearTime ϱ x₀ b x n G := by
  have h2 : 0 < ϱ * ((x - x₀) / (b - ϱ * x₀) - wSum (1 - ϱ) (n - 1)) := by
    refine mul_pos h0 (sub_pos.2 ?_)
    rwa [lt_div_iff₀ hβ, mul_comm]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h2 (show 1 - ϱ < 1 by linarith)
  refine ⟨max n k - n + 1, Or.inr ⟨h0, max n k, le_max_left _ _, rfl, ?_⟩⟩
  have h3 : (1 - ϱ) ^ max n k < ϱ * ((x - x₀) / (b - ϱ * x₀) - wSum (1 - ϱ) (n - 1)) :=
    (pow_le_pow_of_le_one (sub_nonneg.2 h1) (by linarith) (le_max_right _ _)).trans_lt hk
  have h4 : wSum (1 - ϱ) (n - 1) + (1 - ϱ) ^ max n k / ϱ ≤ (x - x₀) / (b - ϱ * x₀) := by
    have : (1 - ϱ) ^ max n k / ϱ ≤ (x - x₀) / (b - ϱ * x₀) - wSum (1 - ϱ) (n - 1) := by
      rw [div_le_iff₀ h0, mul_comm]; exact h3.le
    linarith
  calc _ ≤ (b - ϱ * x₀) * ((x - x₀) / (b - ϱ * x₀)) := mul_le_mul_of_nonneg_left h4 hβ.le
    _ = x - x₀ := mul_div_cancel₀ _ hβ.ne'

/-- The level when every bound is met with equality: it starts at `x₀`, recovers by exactly `ϱ` a round, and takes in
`b` in a failed round and `ϱ x₀` in any other. -/
noncomputable def lev (ϱ x₀ b : ℝ) (D : Set ℕ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => (1 - ϱ) * lev ϱ x₀ b D t + open Classical in if t ∈ D then b else ϱ * x₀

/-- (helper) The level after a failed round. -/
theorem lev_down {ϱ x₀ b : ℝ} {D : Set ℕ} {t : ℕ} (ht : t ∈ D) :
    lev ϱ x₀ b D (t + 1) = (1 - ϱ) * lev ϱ x₀ b D t + b := by simp [lev, ht]

/-- (helper) The level after a round in which the gate works. -/
theorem lev_up {ϱ x₀ b : ℝ} {D : Set ℕ} {t : ℕ} (ht : t ∉ D) :
    lev ϱ x₀ b D (t + 1) = (1 - ϱ) * lev ϱ x₀ b D t + ϱ * x₀ := by simp [lev, ht]

/-- The level with equality throughout is the stock at its worst. -/
theorem lev_worst (ϱ x₀ b : ℝ) (D : Set ℕ) : Worst ϱ x₀ b D (lev ϱ x₀ b D) := by
  exact ⟨le_rfl, fun _ ht => (lev_down ht).ge, fun _ ht => (lev_up ht).ge⟩

/-- And it obeys the limits of the stock. -/
theorem lev_stock {ϱ x₀ b : ℝ} (h1 : ϱ ≤ 1) (hx0 : 0 ≤ x₀) (hβ : 0 ≤ b - ϱ * x₀) (D : Set ℕ) :
    Stock ϱ x₀ b D (lev ϱ x₀ b D) := by
  refine ⟨le_rfl, fun t => hx0.trans ((lev_worst ϱ x₀ b D).above h1 hβ t), fun t => ?_⟩
  by_cases ht : t ∈ D
  · exact ⟨ϱ, b, le_rfl, h1, lev_down ht, fun _ => le_rfl, fun h => absurd ht h⟩
  · exact ⟨ϱ, ϱ * x₀, le_rfl, h1, lev_up ht, fun h => absurd h ht, fun _ => le_rfl⟩

/-- (helper) `n` more failures after round `s` need rounds up to `s + n`. -/
theorem more_reach {D : Set ℕ} {G : ℕ∞} {L : ℕ} (hD : ∀ d ∈ D, d ≤ L) : ∀ {n s : ℕ}, s ≤ L → More D G n s → s + n ≤ L := by
  intro n
  induction n with
  | zero => intro s h _; exact h
  | succ n ih =>
    rintro s _ ⟨j, hj, hjD, hm⟩
    have h1 := ih (hD j hjD) hm
    have h2 := hj.1
    omega

/-- **On the boundary `β w(N − 1) = M` no finite `G` is a clear time for `N` failures.** One failure, any number `g` of
quiet rounds, and then `N − 1` failures in a row bring the harm, with no episode of `N` failures in the sense of `g`. -/
theorem boundary_no_clear_time {ϱ x₀ b x : ℝ} (h1 : ϱ < 1) (hx0 : 0 ≤ x₀) (hβ : 0 < b - ϱ * x₀)
    {N : ℕ} (hN : 2 ≤ N) (hbd : (b - ϱ * x₀) * wSum (1 - ϱ) (N - 1) = x - x₀) (g : ℕ) :
    ∃ D : Set ℕ, Stock ϱ x₀ b D (lev ϱ x₀ b D) ∧ (∃ t, x < lev ϱ x₀ b D t) ∧ ¬ Episode D g N := by
  set D : Set ℕ := {t | t = 0 ∨ g + 1 ≤ t ∧ t < g + N} with hD
  have hq : 0 < 1 - ϱ := sub_pos.2 h1
  refine ⟨D, lev_stock h1.le hx0 hβ.le D, ⟨g + 1 + (N - 1), ?_⟩, ?_⟩
  · have h2 : ∀ m, x₀ + (1 - ϱ) ^ m * (b - ϱ * x₀) ≤ lev ϱ x₀ b D (m + 1) := by
      intro m
      induction m with
      | zero =>
        rw [lev_down (show 0 ∈ D from Or.inl rfl)]
        simp only [lev, pow_zero]
        linarith
      | succ m ih =>
        have h3 := mul_le_mul_of_nonneg_left ih hq.le
        rw [pow_succ']
        by_cases ht : m + 1 ∈ D
        · rw [lev_down ht]; linarith
        · rw [lev_up ht]; linarith
    have h3 := run_level (x₀ := x₀) (X := lev ϱ x₀ b D) (s := g + 1) h1.le (N - 1) fun i hi =>
      (lev_down (show g + 1 + i ∈ D from Or.inr ⟨by omega, by omega⟩)).ge
    have h4 : 0 < (1 - ϱ) ^ (N - 1) * (lev ϱ x₀ b D (g + 1) - x₀) := by
      refine mul_pos (pow_pos hq _) ?_
      have := mul_pos (pow_pos hq g) hβ
      linarith [h2 g]
    linarith
  · rintro ⟨t, ⟨ht, -⟩, hm⟩
    rcases ht with rfl | ⟨h2, h3⟩
    · obtain ⟨n, hn⟩ : ∃ n, N - 1 = n + 1 := ⟨N - 2, by omega⟩
      rw [hn] at hm
      obtain ⟨j, ⟨hj, hjg⟩, hjD, -⟩ := hm
      have hjg' : j - 0 ≤ g := by exact_mod_cast hjg
      rcases hjD with h | ⟨h, -⟩ <;> omega
    · have h4 := more_reach (D := D) (L := g + N - 1) (fun d hd => by rcases hd with h | ⟨-, h⟩ <;> omega)
        (by omega) hm
      omega

/-- **What to use on the boundary**: one failure fewer, with a finite clear time. -/
theorem boundary_clear {ϱ x₀ b x : ℝ} (h0 : 0 < ϱ) (h1 : ϱ < 1) (hβ : 0 < b - ϱ * x₀) {N : ℕ} (hN : 2 ≤ N)
    (hbd : (b - ϱ * x₀) * wSum (1 - ϱ) (N - 1) = x - x₀) : ∃ G : ℕ, ClearTime ϱ x₀ b x (N - 1) G := by
  refine clear_exists h0 h1.le hβ ?_
  rw [← hbd]
  refine mul_lt_mul_of_pos_left ?_ hβ
  have h2 : N - 1 = N - 1 - 1 + 1 := by omega
  rw [h2, w_succ, Nat.add_sub_cancel]
  linarith [pow_pos (sub_pos.2 h1) (N - 1 - 1)]

/-- A stock for the examples: recovery two thirds, start `3`, `8` a failed round, threshold `10`. The harm needs two
failures, and one round is a clear time, so the failures must come in a row. -/
theorem example_stock : Needs (2 / 3) 3 8 10 2 ∧ ClearTime (2 / 3) 3 8 10 2 (1 : ℕ) := by
  refine ⟨⟨by norm_num [wSum, sum_range_succ], fun k hk => ?_⟩, Or.inr ⟨by norm_num, 2, le_rfl, rfl, by norm_num [wSum]⟩⟩
  by_contra hc
  have h2 : k = 0 ∨ k = 1 := by omega
  rcases h2 with rfl | rfl <;> norm_num [wSum] at hk

/-- **Failures need not be in a row.** With recovery of a tenth, start `1/2`, `1/2` a failed round, and threshold `1`,
two failures bring the harm when they are two rounds apart, whatever happens between them. -/
theorem spaced_failures_harm {D : Set ℕ} {X : ℕ → ℝ} (hX : Worst (1 / 10) (1 / 2) (1 / 2) D X) {s : ℕ}
    (h1 : s ∈ D) (h3 : s + 2 ∈ D) : 1 < X (s + 3) := by
  have h4 := hX.above (by norm_num) (by norm_num) s
  have h5 := hX.down s h1
  have h7 := hX.down (s + 2) h3
  have h6 : (1 - 1 / 10) * X (s + 1) + 1 / 10 * (1 / 2) ≤ X (s + 2) := by
    by_cases h2 : s + 1 ∈ D
    · have := hX.down (s + 1) h2
      norm_num at this ⊢
      linarith
    · exact hX.up (s + 1) h2
  norm_num at h5 h6 h7
  linarith

/-! ### 2. Proposition 11.24(c): when the risk is bounded -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- The rounds in which the gate is down, along the path `ω`. -/
def downs (F : ℕ → Set Ω) (ω : Ω) : Set ℕ := {t | ω ∈ F t}

/-- Another failure comes after round `s`, within `G` rounds. -/
def Again (F : ℕ → Set Ω) (G : ℕ∞) (s : ℕ) : Set Ω := {ω | ∃ j, Near G s j ∧ ω ∈ F j}

/-- An episode begins in round `t`. -/
def BeginsAt (F : ℕ → Set Ω) (G : ℕ∞) (t : ℕ) : Set Ω := {ω | Begins (downs F ω) G t}

/-- (helper) **From a conditional chance to sets.** If the chance of `B` given `m` is at most `c` on `C`, then
`μ (A ∩ B) ≤ c μ A` for every `A ⊆ C` that `m` decides. -/
theorem cond_le_set {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {B C : Set Ω} (hB : MeasurableSet B)
    {c : ℝ} (h : ∀ᵐ ω ∂μ, ω ∈ C → (μ⟦B | m⟧) ω ≤ c) {A : Set Ω} (hA : MeasurableSet[m] A) (hAC : A ⊆ C) :
    μ (A ∩ B) ≤ ENNReal.ofReal c * μ A := by
  have hi : Integrable (B.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hB
  have h1 : ∫ ω in A, (μ⟦B | m⟧) ω ∂μ = μ.real (A ∩ B) := by
    rw [setIntegral_condExp hm hi hA, setIntegral_indicator hB]
    simp
  have h2 : ∫ ω in A, (μ⟦B | m⟧) ω ∂μ ≤ ∫ _ in A, c ∂μ := by
    refine setIntegral_mono_on_ae integrable_condExp.integrableOn (integrable_const c).integrableOn (hm _ hA) ?_
    filter_upwards [h] with ω hω hωA using hω (hAC hωA)
  rw [h1, setIntegral_const, smul_eq_mul] at h2
  rw [← ofReal_measureReal (μ := μ) (s := A ∩ B), ← ofReal_measureReal (μ := μ) (s := A)]
  rcases le_or_gt 0 c with hc | hc
  · rw [← ENNReal.ofReal_mul hc, mul_comm c]
    exact ENNReal.ofReal_le_ofReal h2
  · have h3 : μ.real (A ∩ B) ≤ 0 := h2.trans (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hc.le)
    rw [ENNReal.ofReal_of_nonpos h3]
    exact zero_le

/-- (helper) The same for a lower bound, in real numbers. -/
theorem cond_ge_set {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {B C : Set Ω} (hB : MeasurableSet B)
    {c : ℝ} (h : ∀ᵐ ω ∂μ, ω ∈ C → c ≤ (μ⟦B | m⟧) ω) {A : Set Ω} (hA : MeasurableSet[m] A) (hAC : A ⊆ C) :
    c * μ.real A ≤ μ.real (A ∩ B) := by
  have hi : Integrable (B.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hB
  have h1 : ∫ ω in A, (μ⟦B | m⟧) ω ∂μ = μ.real (A ∩ B) := by
    rw [setIntegral_condExp hm hi hA, setIntegral_indicator hB]
    simp
  have h2 : ∫ _ in A, c ∂μ ≤ ∫ ω in A, (μ⟦B | m⟧) ω ∂μ := by
    refine setIntegral_mono_on_ae (integrable_const c).integrableOn integrable_condExp.integrableOn (hm _ hA) ?_
    filter_upwards [h] with ω hω hωA using hω (hAC hωA)
  rw [h1, setIntegral_const, smul_eq_mul, mul_comm] at h2
  exact h2

/-- (helper) Counting on from the first of the later failures. -/
theorem more_first {D : Set ℕ} {G : ℕ∞} {n s : ℕ} (h : More D G (n + 1) s) :
    ∃ j, Near G s j ∧ j ∈ D ∧ (∀ k, s < k → k < j → k ∉ D) ∧ More D G n j := by
  classical
  obtain ⟨j, hj, hjD, hm⟩ := h
  have hex : ∃ k, Near G s k ∧ k ∈ D := ⟨j, hj, hjD⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have h3 : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, hjD⟩
  refine ⟨Nat.find hex, h1, h2, fun k hk hk' hkD => ?_, ?_⟩
  · refine Nat.find_min hex hk' ⟨⟨hk, le_trans ?_ h1.2⟩, hkD⟩
    exact_mod_cast (show k - s ≤ Nat.find hex - s by omega)
  · rcases h3.eq_or_lt with h4 | h4
    · rw [h4]; exact hm
    · refine more_pred ⟨j, ⟨h4, le_trans ?_ hj.2⟩, hjD, hm⟩
      have := h1.1
      exact_mod_cast (show j - Nat.find hex ≤ j - s by omega)

/-- (helper) What is known after round `t` decides whether an episode begins in round `t`. -/
theorem measurableSet_beginsAt (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω) (hF : ∀ t, MeasurableSet[ℱ (t + 1)] (F t))
    (G : ℕ∞) (t : ℕ) : MeasurableSet[ℱ (t + 1)] (BeginsAt F G t) := by
  have h : BeginsAt F G t = F t ∩ ⋂ s, ⋂ (_ : Near G s t), (F s)ᶜ := by
    ext ω
    simp only [BeginsAt, Begins, downs, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    exact and_congr_right fun _ => ⟨fun h s hs hω => h s hω hs, fun h s hω hs => h s hs hω⟩
  rw [h]
  refine MeasurableSet.inter (hF t) (MeasurableSet.iInter fun s => MeasurableSet.iInter fun hs => ?_)
  exact (ℱ.mono (by have := hs.1; omega) _ (hF s)).compl

/-- (helper) **The tower step.** In a class `C` of failures that an episode does not leave, let the chance of another
failure be at most `R` after every failure from round `t₀` on, given any past. Then `n` more come with chance at most
`R ^ n`, given any past. -/
theorem more_bound (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω) (hF : ∀ t, MeasurableSet[ℱ (t + 1)] (F t)) (G : ℕ∞)
    (C : ℕ → Set Ω)
    (hstay : ∀ ω s j, ω ∈ C s → Near G s j → ω ∈ F j → (∀ k, s < k → k < j → ω ∉ F k) → ω ∈ C j)
    (t₀ : ℕ) (R : ℝ≥0∞)
    (hR : ∀ s, t₀ ≤ s → ∀ A, MeasurableSet[ℱ (s + 1)] A → A ⊆ C s → μ (A ∩ Again F G s) ≤ R * μ A) :
    ∀ n s, t₀ ≤ s → ∀ A, MeasurableSet[ℱ (s + 1)] A → A ⊆ C s →
      μ (A ∩ {ω | More (downs F ω) G n s}) ≤ R ^ n * μ A := by
  classical
  intro n
  induction n with
  | zero =>
    intro s _ A _ _
    simpa using measure_mono Set.inter_subset_left
  | succ n ih =>
    intro s hs A hA hAC
    set B : ℕ → Set Ω := fun j => A ∩ {ω | Near G s j ∧ ω ∈ F j ∧ ∀ k, s < k → k < j → ω ∉ F k} with hB
    have hBm : ∀ j, MeasurableSet[ℱ (j + 1)] (B j) := by
      intro j
      by_cases hj : Near G s j
      · have h1 : B j = A ∩ (F j ∩ ⋂ k, ⋂ (_ : s < k), ⋂ (_ : k < j), (F k)ᶜ) := by
          ext ω; simp [hB, hj]
        rw [h1]
        refine MeasurableSet.inter (ℱ.mono (by have := hj.1; omega) _ hA) (MeasurableSet.inter (hF j) ?_)
        exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun hk =>
          (ℱ.mono (by omega) _ (hF k)).compl
      · have h1 : B j = ∅ := by
          ext ω; simp [hB, hj]
        rw [h1]; exact @MeasurableSet.empty _ (ℱ (j + 1))
    have hdis : Pairwise (Function.onFun Disjoint B) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨-, hi, hiF, hi'⟩ ⟨-, hj, hjF, hj'⟩
      rcases lt_or_gt_of_ne hij with h | h
      · exact hj' i hi.1 h hiF
      · exact hi' j hj.1 h hjF
    have hsub : A ∩ {ω | More (downs F ω) G (n + 1) s} ⊆ ⋃ j, B j ∩ {ω | More (downs F ω) G n j} := by
      rintro ω ⟨hωA, hω⟩
      obtain ⟨j, h1, h2, h3, h4⟩ := more_first hω
      exact Set.mem_iUnion.2 ⟨j, ⟨hωA, h1, h2, h3⟩, h4⟩
    calc μ (A ∩ {ω | More (downs F ω) G (n + 1) s})
        ≤ ∑' j, μ (B j ∩ {ω | More (downs F ω) G n j}) := (measure_mono hsub).trans (measure_iUnion_le _)
      _ ≤ ∑' j, R ^ n * μ (B j) := by
        refine tsum_le_tsum fun j => ?_
        by_cases hj : Near G s j
        · exact ih j (hs.trans hj.1.le) (B j) (hBm j) fun ω hω => hstay ω s j (hAC hω.1) hω.2.1 hω.2.2.1 hω.2.2.2
        · have h1 : B j = ∅ := by
            ext ω; simp [hB, hj]
          simp [h1]
      _ = R ^ n * μ (⋃ j, B j) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hdis fun j => ℱ.le _ _ (hBm j)]
      _ ≤ R ^ n * μ (A ∩ Again F G s) := by
        gcongr
        exact Set.iUnion_subset fun j ω hω => ⟨hω.1, j, hω.2.1, hω.2.2.1⟩
      _ ≤ R ^ n * (R * μ A) := by
        gcongr
        exact hR s hs A hA hAC
      _ = R ^ (n + 1) * μ A := by ring

/-- **Proposition 11.24(c), with kinds of episode.** The rounds are `0, 1, 2, …`; `ℱ t` is what is known before round
`t`, and the gate is down in round `t` on `F t`. Each failure has a kind, known once it has happened, and all failures
of one episode have the same kind (`hstay`: the next failure within `G` rounds keeps the kind). Suppose that, given
every past, an episode of kind `i` begins in round `t` with chance at most `p i t`, and that, given every past that
ends in a failure of kind `i` in a round `s ≥ t`, another failure comes within `G` rounds with chance at most `R i t`.
Then the chance that the level ever passes the threshold is at most `∑ i, ∑ t, p i t * R i t ^ (N − 1)`. -/
theorem kinds_bound [IsProbabilityMeasure μ] {ι : Type*} [Countable ι] (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω)
    (hF : ∀ t, MeasurableSet[ℱ (t + 1)] (F t)) (kind : ℕ → Ω → ι)
    (hkind : ∀ t i, MeasurableSet[ℱ (t + 1)] {ω | ω ∈ F t ∧ kind t ω = i}) (G : ℕ∞)
    (hstay : ∀ ω s j, ω ∈ F s → Near G s j → ω ∈ F j → (∀ k, s < k → k < j → ω ∉ F k) → kind j ω = kind s ω)
    (p R : ι → ℕ → ℝ)
    (hp : ∀ i t, ∀ᵐ ω ∂μ, (μ⟦{ω | ω ∈ BeginsAt F G t ∧ kind t ω = i} | ℱ t⟧) ω ≤ p i t)
    (hR : ∀ i t s, t ≤ s → ∀ᵐ ω ∂μ, ω ∈ F s ∧ kind s ω = i → (μ⟦Again F G s | ℱ (s + 1)⟧) ω ≤ R i t)
    {ϱ x₀ b x : ℝ} (h0 : 0 ≤ ϱ) (hβ : 0 ≤ b - ϱ * x₀) {N : ℕ} (hN : 1 ≤ N) (hG : ClearTime ϱ x₀ b x N G)
    (X : ℕ → Ω → ℝ) (hX : ∀ᵐ ω ∂μ, Stock ϱ x₀ b (downs F ω) fun t => X t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ∑' i, ∑' t, ENNReal.ofReal (p i t * R i t ^ (N - 1)) := by
  have hFm : ∀ t, MeasurableSet (F t) := fun t => ℱ.le _ _ (hF t)
  have hAg : ∀ s, MeasurableSet (Again F G s) := by
    intro s
    have h : Again F G s = ⋃ j, ⋃ (_ : Near G s j), F j := by ext ω; simp [Again]
    rw [h]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hFm j
  set B : ι → ℕ → Set Ω := fun i t => {ω | ω ∈ BeginsAt F G t ∧ kind t ω = i} with hB
  have hBm : ∀ i t, MeasurableSet[ℱ (t + 1)] (B i t) := by
    intro i t
    have h : B i t = BeginsAt F G t ∩ {ω | ω ∈ F t ∧ kind t ω = i} := by
      ext ω
      simp only [hB, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [h]
    exact (measurableSet_beginsAt ℱ F hF G t).inter (hkind t i)
  have hsub : {ω | ∃ t, x < X t ω} ≤ᵐ[μ] ⋃ i, ⋃ t, B i t ∩ {ω | More (downs F ω) G (N - 1) t} := by
    filter_upwards [hX] with ω hω
    rintro ⟨t, ht⟩
    obtain ⟨τ, h1, h2⟩ := harm_needs_episode h0 hβ hN hG hω ht
    exact Set.mem_iUnion.2 ⟨kind τ ω, Set.mem_iUnion.2 ⟨τ, ⟨h1, rfl⟩, h2⟩⟩
  refine (measure_mono_ae hsub).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun i => ?_))
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun t => ?_)
  have h1 := more_bound (μ := μ) ℱ F hF G (fun s => {ω | ω ∈ F s ∧ kind s ω = i})
    (fun ω s j h h' h'' h3 => ⟨h'', (hstay ω s j h.1 h' h'' h3).trans h.2⟩) t (ENNReal.ofReal (R i t))
    (fun s hs A hA hAC => cond_le_set (ℱ.le _) (hAg s) (hR i t s hs) hA hAC) (N - 1) t le_rfl (B i t) (hBm i t)
    (fun ω hω => ⟨hω.1.1, hω.2⟩)
  have h2 : μ (B i t) ≤ ENNReal.ofReal (p i t) := by
    have := cond_le_set (μ := μ) (C := Set.univ) (ℱ.le t) (ℱ.le _ _ (hBm i t))
      ((hp i t).mono fun ω hω _ => hω) MeasurableSet.univ subset_rfl
    simpa using this
  refine h1.trans ((mul_le_mul_right h2 _).trans ?_)
  rcases le_or_gt 0 (p i t) with hp0 | hp0
  · rcases le_or_gt 0 (R i t) with hR0 | hR0
    · rw [mul_comm, ENNReal.ofReal_mul hp0, ENNReal.ofReal_pow hR0]
    · rcases Nat.eq_zero_or_pos (N - 1) with h | h
      · simp [h]
      · simp [ENNReal.ofReal_of_nonpos hR0.le, h.ne']
  · simp [ENNReal.ofReal_of_nonpos hp0.le]

/-- **Proposition 11.24(c): how long a gate lasts.** The rounds are `0, 1, 2, …`; `ℱ t` is what is known before round
`t`, and the gate is down in round `t` on `F t`. Suppose that, given every past, an episode begins in round `t` with
chance at most `p t`, and that, given every past that ends in a failure in a round `s ≥ t`, another failure comes
within `G` rounds with chance at most `R t`. Then the chance that the level ever passes the threshold is at most `∑ t,
p t * R t ^ (N − 1)`. The sum may be infinite, and then nothing is claimed. -/
theorem gate_bound [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω)
    (hF : ∀ t, MeasurableSet[ℱ (t + 1)] (F t)) (G : ℕ∞) (p R : ℕ → ℝ)
    (hp : ∀ t, ∀ᵐ ω ∂μ, (μ⟦BeginsAt F G t | ℱ t⟧) ω ≤ p t)
    (hR : ∀ t s, t ≤ s → ∀ᵐ ω ∂μ, ω ∈ F s → (μ⟦Again F G s | ℱ (s + 1)⟧) ω ≤ R t)
    {ϱ x₀ b x : ℝ} (h0 : 0 ≤ ϱ) (hβ : 0 ≤ b - ϱ * x₀) {N : ℕ} (hN : 1 ≤ N) (hG : ClearTime ϱ x₀ b x N G)
    (X : ℕ → Ω → ℝ) (hX : ∀ᵐ ω ∂μ, Stock ϱ x₀ b (downs F ω) fun t => X t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ∑' t, ENNReal.ofReal (p t * R t ^ (N - 1)) := by
  have h := kinds_bound (μ := μ) (ι := Unit) ℱ F hF (fun _ _ => ()) (fun t _ => by simpa using hF t) G
    (fun _ _ _ _ _ _ _ => rfl) (fun _ => p) (fun _ => R) (fun _ t => by simpa using hp t)
    (fun _ t s hs => by simpa using hR t s hs) h0 hβ hN hG X hX
  simpa using h

/-! ### 3. Proposition 11.24(b): when the harm is certain -/

/-- **A gate that fails at least this often.** Given every past, it goes down in round `t + 1` with chance at least
`p (t + 1)` when it was up in round `t`, and at least `r (t + 1)` when it was down. Nothing is asked of round `0`. -/
structure FailsAtLeast (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω) (p r : ℕ → ℝ) : Prop where
  known : ∀ t, MeasurableSet[ℱ (t + 1)] (F t)
  up : ∀ t, ∀ᵐ ω ∂μ, ω ∉ F t → p (t + 1) ≤ (μ⟦F (t + 1) | ℱ (t + 1)⟧) ω
  down : ∀ t, ∀ᵐ ω ∂μ, ω ∈ F t → r (t + 1) ≤ (μ⟦F (t + 1) | ℱ (t + 1)⟧) ω

/-- `N` failed rounds in a row are complete within the first `m` rounds. -/
def RunBy (F : ℕ → Set Ω) (N m : ℕ) : Set Ω := {ω | ∃ s, s + N ≤ m ∧ ∀ i < N, ω ∈ F (s + i)}

omit mΩ in
/-- (helper) A run that has come by one round has come by every later one. -/
theorem runBy_mono (F : ℕ → Set Ω) (N : ℕ) : Monotone (RunBy F N) := by
  exact fun _ _ h _ ⟨s, hs, hr⟩ => ⟨s, hs.trans h, hr⟩

/-- (helper) The first `m` rounds decide whether a run was complete within them. -/
theorem measurableSet_runBy (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω) (hF : ∀ t, MeasurableSet[ℱ (t + 1)] (F t))
    (N m : ℕ) : MeasurableSet[ℱ m] (RunBy F N m) := by
  have h : RunBy F N m = ⋃ s, ⋃ (_ : s + N ≤ m), ⋂ i, ⋂ (_ : i < N), F (s + i) := by
    ext ω; simp [RunBy]
  rw [h]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun hs => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun hi => ℱ.mono (by omega) _ (hF (s + i))

/-- (helper) After a failed round, `k` more follow at once with chance at least `ρ ^ k`. -/
theorem run_from_down [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℕ → ℝ}
    (hF : FailsAtLeast μ ℱ F p r) {ρ : ℝ} (hρ : 0 ≤ ρ) : ∀ k s, (∀ i < k, ρ ≤ r (s + 1 + i)) →
    ∀ A, MeasurableSet[ℱ (s + 1)] A → A ⊆ F s →
      ρ ^ k * μ.real A ≤ μ.real (A ∩ {ω | ∀ i < k, ω ∈ F (s + 1 + i)}) := by
  intro k
  induction k with
  | zero => intro s _ A _ _; simp
  | succ k ih =>
    intro s hr A hA hAF
    have h1 := cond_ge_set (ℱ.le (s + 1)) (ℱ.le _ _ (hF.known (s + 1))) (hF.down s) hA hAF
    have h2 : A ∩ F (s + 1) ∩ {ω | ∀ i < k, ω ∈ F (s + 1 + 1 + i)}
        = A ∩ {ω | ∀ i < k + 1, ω ∈ F (s + 1 + i)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.forall_lt_succ_left, add_zero, and_assoc]
      refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun i _ => ?_
      rw [show s + 1 + 1 + i = s + 1 + (i + 1) by ring]
    have h3 := ih (s + 1) (fun i hi => by
      have := hr (i + 1) (by omega)
      rwa [show s + 1 + (i + 1) = s + 1 + 1 + i by ring] at this) (A ∩ F (s + 1))
      ((ℱ.mono (Nat.le_succ _) _ hA).inter (hF.known (s + 1))) Set.inter_subset_right
    rw [h2] at h3
    have h4 : ρ * μ.real A ≤ μ.real (A ∩ F (s + 1)) :=
      (mul_le_mul_of_nonneg_right (by simpa using hr 0 (by omega)) measureReal_nonneg).trans h1
    calc ρ ^ (k + 1) * μ.real A = ρ ^ k * (ρ * μ.real A) := by ring
      _ ≤ ρ ^ k * μ.real (A ∩ F (s + 1)) := mul_le_mul_of_nonneg_left h4 (pow_nonneg hρ k)
      _ ≤ _ := h3

/-- (helper) After a round with the gate up, `N` failed rounds follow at once with chance at least `π ρ ^ (N − 1)`. -/
theorem run_from_up [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℕ → ℝ}
    (hF : FailsAtLeast μ ℱ F p r) {π ρ : ℝ} (hρ : 0 ≤ ρ) {N : ℕ} (hN : 1 ≤ N) (s : ℕ)
    (hp : π ≤ p (s + 1)) (hr : ∀ i < N - 1, ρ ≤ r (s + 1 + 1 + i)) {A : Set Ω} (hA : MeasurableSet[ℱ (s + 1)] A)
    (hAF : A ⊆ (F s)ᶜ) :
    π * ρ ^ (N - 1) * μ.real A ≤ μ.real (A ∩ {ω | ∀ i < N, ω ∈ F (s + 1 + i)}) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hr ⊢
  have h1 := cond_ge_set (ℱ.le (s + 1)) (ℱ.le _ _ (hF.known (s + 1))) (hF.up s) hA hAF
  have h2 : A ∩ F (s + 1) ∩ {ω | ∀ i < n, ω ∈ F (s + 1 + 1 + i)}
      = A ∩ {ω | ∀ i < n + 1, ω ∈ F (s + 1 + i)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.forall_lt_succ_left, add_zero, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun i _ => ?_
    rw [show s + 1 + 1 + i = s + 1 + (i + 1) by ring]
  have h3 := run_from_down hF hρ n (s + 1) hr (A ∩ F (s + 1))
    ((ℱ.mono (Nat.le_succ _) _ hA).inter (hF.known (s + 1))) Set.inter_subset_right
  rw [h2] at h3
  have h4 : π * μ.real A ≤ μ.real (A ∩ F (s + 1)) :=
    (mul_le_mul_of_nonneg_right hp measureReal_nonneg).trans h1
  calc π * ρ ^ n * μ.real A = ρ ^ n * (π * μ.real A) := by ring
    _ ≤ ρ ^ n * μ.real (A ∩ F (s + 1)) := mul_le_mul_of_nonneg_left h4 (pow_nonneg hρ n)
    _ ≤ _ := h3

omit mΩ in
/-- (helper) Set algebra. -/
theorem inter_sdiff_swap (A R B : Set Ω) : (A ∩ R) \ B = (A \ B) ∩ R := by
  ext ω
  simp only [Set.mem_sdiff, Set.mem_inter_iff]
  tauto

/-- (helper) Either the outage lasts, or it ends and a new one of full length may follow. With chances that never rise
and `k` more failures needed, a run is complete by round `T` with chance at least `p T * r T ^ (N − 1)`. -/
theorem run_from_down_or_up [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℕ → ℝ}
    (hF : FailsAtLeast μ ℱ F p r) (hpa : Antitone p) (hra : Antitone r) (hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ t, r t ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (T : ℕ) : ∀ k s, k < N → s + k + N ≤ T →
    ∀ A, MeasurableSet[ℱ (s + 1)] A → (∀ ω ∈ A, ∃ a, a + (N - k) = s + 1 ∧ ∀ i < N - k, ω ∈ F (a + i)) →
      p T * r T ^ (N - 1) * μ.real A ≤ μ.real (A ∩ RunBy F N (T + 1)) := by
  intro k
  induction k with
  | zero =>
    intro s hk hT A _ hAr
    have h1 : A ∩ RunBy F N (T + 1) = A := by
      refine Set.inter_eq_left.2 fun ω hω => ?_
      obtain ⟨a, ha, ha'⟩ := hAr ω hω
      exact ⟨a, by omega, by simpa using ha'⟩
    rw [h1]
    refine mul_le_of_le_one_left measureReal_nonneg ?_
    exact (mul_le_of_le_one_right (hp T).1 (pow_le_one₀ (hr T).1 (hr T).2)).trans (hp T).2
  | succ k ih =>
    intro s hk hT A hA hAr
    have hFm : MeasurableSet (F (s + 1)) := ℱ.le _ _ (hF.known (s + 1))
    have hA' : MeasurableSet[ℱ (s + 1 + 1)] A := ℱ.mono (Nat.le_succ _) _ hA
    have h1 := ih (s + 1) (by omega) (by omega) (A ∩ F (s + 1)) (hA'.inter (hF.known (s + 1))) (by
      rintro ω ⟨hω, hωF⟩
      obtain ⟨a, ha, ha'⟩ := hAr ω hω
      refine ⟨a, by omega, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (N - (k + 1)) with h | h
      · exact ha' i h
      · rwa [show a + i = s + 1 by omega])
    have h2 := run_from_up hF (hr T).1 (show 1 ≤ N by omega) (s + 1) (hpa (show s + 1 + 1 ≤ T by omega))
      (fun i hi => hra (show s + 1 + 1 + 1 + i ≤ T by omega)) (A := A \ F (s + 1))
      (hA'.diff (hF.known (s + 1))) (fun ω hω => hω.2)
    have h3 : μ.real ((A \ F (s + 1)) ∩ {ω | ∀ i < N, ω ∈ F (s + 1 + 1 + i)})
        ≤ μ.real ((A \ F (s + 1)) ∩ RunBy F N (T + 1)) :=
      measureReal_mono (Set.inter_subset_inter_right _ fun ω hω => ⟨s + 1 + 1, by omega, hω⟩)
    have h4 := measureReal_inter_add_sdiff (μ := μ) (s := A) hFm
    have h5 := measureReal_inter_add_sdiff (μ := μ) (s := A ∩ RunBy F N (T + 1)) hFm
    rw [Set.inter_right_comm, inter_sdiff_swap] at h5
    rw [← h4, mul_add, ← h5]
    exact add_le_add h1 (h2.trans h3)

/-- (helper) **Given any past, the harm comes within `2 N` rounds with chance at least `p T * r T ^ (N − 1)`**, where
`T` is the end of the block. -/
theorem run_soon [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℕ → ℝ}
    (hF : FailsAtLeast μ ℱ F p r) (hpa : Antitone p) (hra : Antitone r) (hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ t, r t ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (s : ℕ) {A : Set Ω}
    (hA : MeasurableSet[ℱ (s + 1)] A) : p (s + 2 * N) * r (s + 2 * N) ^ (N - 1) * μ.real A
      ≤ μ.real (A ∩ RunBy F N (s + 2 * N + 1)) := by
  have hFm : MeasurableSet (F s) := ℱ.le _ _ (hF.known s)
  have h1 := run_from_down_or_up (N := N) hF hpa hra hp hr (s + 2 * N) (N - 1) s (by omega) (by omega) (A ∩ F s)
    (hA.inter (hF.known s)) (fun ω hω => ⟨s, by omega, fun i hi => by
      rw [show s + i = s by omega]; exact hω.2⟩)
  have h2 := run_from_up hF (hr (s + 2 * N)).1 hN s (hpa (show s + 1 ≤ s + 2 * N by omega))
    (fun i hi => hra (show s + 1 + 1 + i ≤ s + 2 * N by omega)) (A := A \ F s) (hA.diff (hF.known s))
    (fun ω hω => hω.2)
  have h3 : μ.real ((A \ F s) ∩ {ω | ∀ i < N, ω ∈ F (s + 1 + i)})
      ≤ μ.real ((A \ F s) ∩ RunBy F N (s + 2 * N + 1)) :=
    measureReal_mono (Set.inter_subset_inter_right _ fun ω hω => ⟨s + 1, by omega, hω⟩)
  have h4 := measureReal_inter_add_sdiff (μ := μ) (s := A) hFm
  have h5 := measureReal_inter_add_sdiff (μ := μ) (s := A ∩ RunBy F N (s + 2 * N + 1)) hFm
  rw [Set.inter_right_comm, inter_sdiff_swap] at h5
  rw [← h4, mul_add, ← h5]
  exact add_le_add h1 (h2.trans h3)

/-- (helper) A chance that shrinks by a factor `1 − c j` at each step, with `∑ c j` infinite, goes to zero. -/
theorem shrinks_to_zero (a c : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hc : ∀ j, 0 ≤ c j)
    (h : ∀ j, a (j + 1) ≤ a j - c j * a j) (hs : ¬ Summable c) : Tendsto a atTop (𝓝 0) := by
  have h1 : ∀ j, a j ≤ a 0 * Real.exp (-∑ i ∈ range j, c i) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h2 : 1 - c j ≤ Real.exp (-c j) := by linarith [Real.add_one_le_exp (-c j)]
      calc a (j + 1) ≤ (1 - c j) * a j := by linarith [h j]
        _ ≤ Real.exp (-c j) * a j := mul_le_mul_of_nonneg_right h2 (ha j)
        _ ≤ Real.exp (-c j) * (a 0 * Real.exp (-∑ i ∈ range j, c i)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = a 0 * Real.exp (-∑ i ∈ range (j + 1), c i) := by
          rw [sum_range_succ, neg_add, Real.exp_add]; ring
  have h2 := (not_summable_iff_tendsto_nat_atTop_of_nonneg hc).1 hs
  have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (a 0)
  rw [mul_zero] at h3
  exact squeeze_zero ha h1 h3

/-- (helper) A sequence that never rises and has an infinite sum still has one when only every `d`-th term counts. -/
theorem not_summable_blocks (c : ℕ → ℝ) (hc : ∀ t, 0 ≤ c t) (ha : Antitone c) (d : ℕ) (hd : 1 ≤ d)
    (hs : ¬ Summable c) : ¬ Summable fun j => c (d * (j + 1)) := by
  intro hs'
  refine hs (summable_of_sum_range_le (c := d * c 0 + d * ∑' j, c (d * (j + 1))) hc fun n => ?_)
  have h1 : ∀ J, ∑ i ∈ range (d * (J + 1)), c i ≤ d * c 0 + d * ∑ j ∈ range J, c (d * (j + 1)) := by
    intro J
    induction J with
    | zero =>
      have : ∑ i ∈ range d, c i ≤ ∑ _i ∈ range d, c 0 := sum_le_sum fun i _ => ha (Nat.zero_le i)
      simpa using this
    | succ J ih =>
      rw [show d * (J + 1 + 1) = d * (J + 1) + d by ring, sum_range_add, sum_range_succ, mul_add (d : ℝ)]
      have : ∑ i ∈ range d, c (d * (J + 1) + i) ≤ ∑ _i ∈ range d, c (d * (J + 1)) :=
        sum_le_sum fun i _ => ha (Nat.le_add_right _ i)
      simp only [sum_const, card_range, nsmul_eq_mul] at this
      linarith
  have h2 : ∑ i ∈ range n, c i ≤ ∑ i ∈ range (d * (n + 1)), c i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by nlinarith)) fun i _ _ => hc i
  have h3 : ∑ j ∈ range n, c (d * (j + 1)) ≤ ∑' j, c (d * (j + 1)) := hs'.sum_le_tsum _ fun j _ => hc _
  have h4 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [h1 n, mul_le_mul_of_nonneg_left h3 h4]

/-- **A long enough outage comes.** The chances never rise and `∑ p t * r t ^ (N − 1)` is infinite. Then `N` failed
rounds in a row come, almost surely. -/
theorem run_certain [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℕ → ℝ}
    (hF : FailsAtLeast μ ℱ F p r) (hpa : Antitone p) (hra : Antitone r) (hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ t, r t ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (hs : ¬ Summable fun t => p t * r t ^ (N - 1)) :
    ∀ᵐ ω ∂μ, ∃ s, ∀ i < N, ω ∈ F (s + i) := by
  set c : ℕ → ℝ := fun t => p t * r t ^ (N - 1) with hc
  have hc0 : ∀ t, 0 ≤ c t := fun t => mul_nonneg (hp t).1 (pow_nonneg (hr t).1 _)
  have hca : Antitone c := fun s t h => mul_le_mul (hpa h) (pow_le_pow_left₀ (hr t).1 (hra h) _)
    (pow_nonneg (hr t).1 _) (hp s).1
  set U : ℕ → Set Ω := fun j => (RunBy F N (2 * N * j + 1))ᶜ with hU
  have hUm : ∀ j, MeasurableSet[ℱ (2 * N * j + 1)] (U j) := fun j =>
    (measurableSet_runBy ℱ F hF.known N _).compl
  have h1 : ∀ j, μ.real (U (j + 1)) ≤ μ.real (U j) - c (2 * N * (j + 1)) * μ.real (U j) := by
    intro j
    have h2 := run_soon hF hpa hra hp hr hN (2 * N * j) (hUm j)
    rw [show 2 * N * j + 2 * N = 2 * N * (j + 1) by ring] at h2
    have h3 : MeasurableSet (RunBy F N (2 * N * (j + 1) + 1)) := ℱ.le _ _ (measurableSet_runBy ℱ F hF.known N _)
    have h4 := measureReal_inter_add_sdiff (μ := μ) (s := U j) h3
    have h5 : μ.real (U (j + 1)) ≤ μ.real (U j \ RunBy F N (2 * N * (j + 1) + 1)) :=
      measureReal_mono fun ω hω => ⟨fun h => hω (runBy_mono F N (by nlinarith) h), hω⟩
    linarith
  have h2 := shrinks_to_zero (fun j => μ.real (U j)) (fun j => c (2 * N * (j + 1))) (fun j => measureReal_nonneg)
    (fun j => hc0 _) h1 (not_summable_blocks c hc0 hca (2 * N) (by omega) hs)
  have h3 : μ.real {ω | ¬ ∃ s, ∀ i < N, ω ∈ F (s + i)} ≤ 0 := by
    refine ge_of_tendsto' h2 fun j => measureReal_mono fun ω hω => ?_
    rintro ⟨s, -, h⟩
    exact hω ⟨s, h⟩
  rw [ae_iff]
  exact (measureReal_eq_zero_iff).1 (le_antisymm h3 measureReal_nonneg)

/-- **Proposition 11.24(b): certain harm.** The chances `p` and `r` never rise. Given every past, the gate goes down
with chance at least `p t` after a round in which it was up, and at least `r t` after a round in which it was down. The
stock is at its worst: each failed round brings at least `b`, each other round at least `ϱ x₀`, recovery is at most
`ϱ`, and the start is at least `x₀`. If `∑ p t * r t ^ (N − 1)` is infinite, the level passes the threshold, almost
surely. -/
theorem harm_certain [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℕ → ℝ}
    (hF : FailsAtLeast μ ℱ F p r) (hpa : Antitone p) (hra : Antitone r) (hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ t, r t ∈ Set.Icc (0 : ℝ) 1) {ϱ x₀ b x : ℝ} (h1 : ϱ ≤ 1) (hβ : 0 ≤ b - ϱ * x₀) (hx : x₀ ≤ x) {N : ℕ}
    (hN : Needs ϱ x₀ b x N) (hs : ¬ Summable fun t => p t * r t ^ (N - 1))
    (X : ℕ → Ω → ℝ) (hX : ∀ᵐ ω ∂μ, Worst ϱ x₀ b (downs F ω) fun t => X t ω) : ∀ᵐ ω ∂μ, ∃ t, x < X t ω := by
  filter_upwards [run_certain hF hpa hra hp hr (hN.pos hx) hs, hX] with ω ⟨s, hω⟩ hXω
  exact ⟨s + N, run_brings_harm (X := fun t => X t ω) h1 hN (hXω.above h1 hβ s) fun i hi => hXω.down (s + i) (hω i hi)⟩

/-- **When nothing improves, harm that is not passive is certain.** With fixed positive chances, a gate behind which
the stock is at its worst fails in the end, for every headroom. -/
theorem steady_gate_harm_certain [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℝ}
    (hF : FailsAtLeast μ ℱ F (fun _ => p) fun _ => r) (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    {ϱ x₀ b x : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) (hβ : 0 < b - ϱ * x₀) (hx : x₀ ≤ x) (hb : ϱ * x < b)
    (X : ℕ → Ω → ℝ) (hX : ∀ᵐ ω ∂μ, Worst ϱ x₀ b (downs F ω) fun t => X t ω) : ∀ᵐ ω ∂μ, ∃ t, x < X t ω := by
  obtain ⟨N, hN⟩ := (needs_iff h0 h1 hβ).2 hb
  refine harm_certain hF antitone_const antitone_const (fun _ => ⟨hp.le, hp1⟩) (fun _ => ⟨hr.le, hr1⟩) h1 hβ.le hx
    hN ?_ X hX
  rw [summable_const_iff]
  positivity

/-! ### 4. Examples: what each hypothesis is for -/

/-- **A gate whose true chances are `p` and `r`.** Given every past, it goes down in round `t` with chance exactly `p t`
after a round in which it was up (and in round `0`), and exactly `r t` after a round in which it was down. -/
structure FailsExactly (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω) (p r : ℕ → ℝ) : Prop where
  known : ∀ t, MeasurableSet[ℱ (t + 1)] (F t)
  first : ∀ᵐ ω ∂μ, (μ⟦F 0 | ℱ 0⟧) ω = p 0
  up : ∀ t, ∀ᵐ ω ∂μ, ω ∉ F t → (μ⟦F (t + 1) | ℱ (t + 1)⟧) ω = p (t + 1)
  down : ∀ t, ∀ᵐ ω ∂μ, ω ∈ F t → (μ⟦F (t + 1) | ℱ (t + 1)⟧) ω = r (t + 1)

/-- (helper) Exact chances are in particular lower bounds. -/
theorem FailsExactly.atLeast {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℕ → ℝ} (h : FailsExactly μ ℱ F p r) :
    FailsAtLeast μ ℱ F p r := by
  exact ⟨h.known, fun t => (h.up t).mono fun _ h' hω => (h' hω).ge, fun t => (h.down t).mono fun _ h' hω => (h' hω).ge⟩

/-- (helper) Two events that agree on `S`, which `m` decides, have the same conditional chance on `S`. -/
theorem cond_congr_on {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {S B E : Set Ω}
    (hS : MeasurableSet[m] S) (hB : MeasurableSet B) (hE : MeasurableSet E) (h : S ∩ B = S ∩ E) :
    ∀ᵐ ω ∂μ, ω ∈ S → (μ⟦B | m⟧) ω = (μ⟦E | m⟧) ω := by
  have h1 : ∀ T : Set Ω, MeasurableSet T → μ⟦S ∩ T | m⟧ =ᵐ[μ] S.indicator (μ⟦T | m⟧) := by
    intro T hT
    have := condExp_indicator (m := m) (μ := μ) ((integrable_const (1 : ℝ)).indicator hT) hS
    rwa [Set.indicator_indicator] at this
  have h2 := h1 B hB
  rw [h] at h2
  filter_upwards [h2, h1 E hE] with ω h3 h4 hω
  rw [h3] at h4
  simpa [hω] using h4

/-- (helper) One uniform draw from the unit interval for each round. -/
noncomputable def draws : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)

/-- (helper) The uniform law on the unit interval is a probability law. -/
instance unit_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-- (helper) The law of the draws is a probability law. -/
instance draws_prob : IsProbabilityMeasure draws := by unfold draws; infer_instance

/-- (helper) What the draws of the rounds before `t` decide. -/
def before : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq t := ⨆ i ∈ Set.Iio t, MeasurableSpace.comap (fun ω : ℕ → ℝ => ω i) inferInstance
  mono' _ _ h := biSup_mono fun _ hi => lt_of_lt_of_le hi h
  le' _ := iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

/-- (helper) The gate that is down in round `t` when that round's draw is at most `p t`, or at most `r t` after a
failed round. -/
def gate (p r : ℕ → ℝ) : ℕ → Set (ℕ → ℝ)
  | 0 => {ω | ω 0 ≤ p 0}
  | t + 1 => (gate p r t ∩ {ω | ω (t + 1) ≤ r (t + 1)}) ∪ ((gate p r t)ᶜ ∩ {ω | ω (t + 1) ≤ p (t + 1)})

/-- (helper) A round's draw is not known before the round. -/
theorem draw_cond (t : ℕ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂draws, (draws⟦{ω : ℕ → ℝ | ω t ≤ c} | before t⟧) ω = c := by
  have h1 : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) draws :=
    iIndepFun_infinitePi (P := fun _ : ℕ => volume.restrict (Set.Icc (0 : ℝ) 1)) (X := fun _ => id)
      fun _ => measurable_id
  have h2 := indep_iSup_of_disjoint (fun i : ℕ => (measurable_pi_apply (X := fun _ : ℕ => ℝ) i).comap_le) h1
    (S := {t}) (T := Set.Iio t) (by simp)
  rw [_root_.iSup_singleton] at h2
  have h3 : MeasurableSet[MeasurableSpace.comap (fun ω : ℕ → ℝ => ω t) inferInstance] {ω : ℕ → ℝ | ω t ≤ c} :=
    ⟨Set.Iic c, measurableSet_Iic, rfl⟩
  have h4 := condExp_indep_eq (μ := draws) (measurable_pi_apply (X := fun _ : ℕ => ℝ) t).comap_le (before.le t)
    (f := {ω : ℕ → ℝ | ω t ≤ c}.indicator fun _ => (1 : ℝ)) (stronglyMeasurable_const.indicator h3) h2
  have h5 : ∫ ω, {ω : ℕ → ℝ | ω t ≤ c}.indicator (fun _ => (1 : ℝ)) ω ∂draws = c := by
    have h6 : MeasurableSet {ω : ℕ → ℝ | ω t ≤ c} := measurableSet_le (measurable_pi_apply t) measurable_const
    rw [integral_indicator h6, setIntegral_const, smul_eq_mul, mul_one]
    have h7 : draws.map (fun ω => ω t) = volume.restrict (Set.Icc (0 : ℝ) 1) :=
      Measure.infinitePi_map_eval (fun _ : ℕ => volume.restrict (Set.Icc (0 : ℝ) 1)) t
    have h8 : draws {ω : ℕ → ℝ | ω t ≤ c} = ENNReal.ofReal c := by
      change draws ((fun ω => ω t) ⁻¹' Set.Iic c) = _
      rw [← Measure.map_apply (measurable_pi_apply t) measurableSet_Iic, h7,
        Measure.restrict_apply measurableSet_Iic]
      have h9 : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 c := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hc.2⟩⟩
      rw [h9, Real.volume_Icc, sub_zero]
    rw [measureReal_def, h8, ENNReal.toReal_ofReal hc.1]
  filter_upwards [h4] with ω hω
  rw [hω, h5]

/-- **Every pair of schedules has a gate.** For all chances `p` and `r` in `[0, 1]` there is a gate whose true chances,
given every past, are `p` and `r`. -/
theorem gate_exact (p r : ℕ → ℝ) (hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ t, r t ∈ Set.Icc (0 : ℝ) 1) :
    FailsExactly draws before (gate p r) p r := by
  have hdraw : ∀ (t : ℕ) (c : ℝ), MeasurableSet[before (t + 1)] {ω : ℕ → ℝ | ω t ≤ c} := fun t c =>
    (le_biSup (fun i => MeasurableSpace.comap (fun ω : ℕ → ℝ => ω i) inferInstance)
      (show t ∈ Set.Iio (t + 1) from Nat.lt_succ_self t)) _ ⟨Set.Iic c, measurableSet_Iic, rfl⟩
  have hk : ∀ t, MeasurableSet[before (t + 1)] (gate p r t) := by
    intro t
    induction t with
    | zero => exact hdraw 0 _
    | succ t ih =>
      have h1 := before.mono (Nat.le_succ (t + 1)) _ ih
      exact (h1.inter (hdraw _ _)).union (h1.compl.inter (hdraw _ _))
  refine ⟨hk, draw_cond 0 (hp 0), fun t => ?_, fun t => ?_⟩
  · filter_upwards [draw_cond (t + 1) (hp (t + 1)), cond_congr_on (μ := draws) (hk t).compl
      (before.le _ _ (hk (t + 1))) (before.le _ _ (hdraw (t + 1) (p (t + 1)))) (by
        ext ω; simp only [gate, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]; tauto)] with ω h1 h2 hω
    rw [h2 hω, h1]
  · filter_upwards [draw_cond (t + 1) (hr (t + 1)), cond_congr_on (μ := draws) (hk t)
      (before.le _ _ (hk (t + 1))) (before.le _ _ (hdraw (t + 1) (r (t + 1)))) (by
        ext ω; simp only [gate, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]; tauto)] with ω h1 h2 hω
    rw [h2 hω, h1]

/-- **"Never rise" is needed, first example: an infinite sum, and no harm.** Take any stock whose harm needs `N ≥ 2`
failures and has a finite clear time `G`. Let the chances be `1/2` in every round divisible by `G + 1`, after a round
of either kind, and `0` in every other round. Then `∑ p t * r t ^ (N − 1)` is infinite, and the level never passes the
threshold. For `G = 1` these are the even rounds. (With a longer clear time the even rounds do not serve: see
`even_rounds_can_harm`.) -/
theorem never_rise_needed {ϱ x₀ b x : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) (hx0 : 0 ≤ x₀) (hβ : 0 ≤ b - ϱ * x₀) {N : ℕ}
    (hN : 2 ≤ N) {G : ℕ} (hG : ClearTime ϱ x₀ b x N G) (p : ℕ → ℝ)
    (hpdef : p = fun t => if G + 1 ∣ t then 1 / 2 else 0) :
    (¬ Summable fun t => p t * p t ^ (N - 1)) ∧ FailsExactly draws before (gate p p) p p ∧
      ∀ᵐ ω ∂draws, ∀ t, lev ϱ x₀ b (downs (gate p p) ω) t ≤ x := by
  have hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    rw [hpdef]
    by_cases h : G + 1 ∣ t
    · simp only [h, ite_true]; constructor <;> norm_num
    · simp [h]
  have hF := gate_exact p p hp hp
  refine ⟨fun hs => ?_, hF, ?_⟩
  · have h2 : Tendsto (fun k : ℕ => (G + 1) * k) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (Nat.succ_pos G)) tendsto_id
    have h3 := hs.tendsto_atTop_zero.comp h2
    have h4 : ((fun t => p t * p t ^ (N - 1)) ∘ fun k : ℕ => (G + 1) * k)
        = fun _ => (1 / 2 : ℝ) * (1 / 2) ^ (N - 1) := by
      funext k
      simp [hpdef]
    rw [h4] at h3
    have h5 := tendsto_nhds_unique h3 tendsto_const_nhds
    have h6 : (0 : ℝ) < 1 / 2 * (1 / 2) ^ (N - 1) := by positivity
    linarith
  · have h2 : ∀ t, ∀ᵐ ω ∂draws, ω ∈ gate p p t → G + 1 ∣ t := by
      intro t
      rcases t with _ | t
      · exact Eventually.of_forall fun _ _ => dvd_zero _
      · by_cases h : G + 1 ∣ t + 1
        · exact Eventually.of_forall fun _ _ => h
        · have hpt : p (t + 1) = 0 := by rw [hpdef]; simp only [h, ite_false]
          have h3 := cond_le_set (μ := draws) (C := Set.univ) (c := 0) (before.le (t + 1))
            (before.le _ _ (hF.known (t + 1))) (by
              filter_upwards [hF.up t, hF.down t] with ω h4 h5 _
              by_cases hω : ω ∈ gate p p t
              · rw [h5 hω, hpt]
              · rw [h4 hω, hpt]) MeasurableSet.univ subset_rfl
          simp only [Set.univ_inter, ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at h3
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with ω hω hω' using absurd hω' hω
    filter_upwards [ae_all_iff.2 h2] with ω hω t
    by_contra hc
    obtain ⟨τ, ⟨hτ, -⟩, hm⟩ := harm_needs_episode h0 hβ (by omega) hG (lev_stock h1 hx0 hβ _) (not_le.1 hc)
    obtain ⟨n, hn⟩ : ∃ n, N - 1 = n + 1 := ⟨N - 2, by omega⟩
    rw [hn] at hm
    obtain ⟨j, ⟨hj, hjG⟩, hjD, -⟩ := hm
    have hjG' : j - τ ≤ G := by exact_mod_cast hjG
    have h3 := Nat.le_of_dvd (by omega) (Nat.dvd_sub (hω j hjD) (hω τ hτ))
    omega

/-- **The even rounds serve only when one round is a clear time.** With recovery of a tenth, start `1/2`, `1/2` a failed
round, and threshold `1`, the harm needs two failures. Let the gate fail with chance `1/2` in every even round and never
in an odd one. After three rounds the level is above the threshold with chance at least `1/4`. -/
theorem even_rounds_can_harm (p : ℕ → ℝ) (hpdef : p = fun t => if 1 + 1 ∣ t then 1 / 2 else 0) :
    Needs (1 / 10) (1 / 2) (1 / 2) 1 2 ∧ FailsExactly draws before (gate p p) p p ∧
      1 / 4 ≤ draws.real {ω | 1 < lev (1 / 10) (1 / 2) (1 / 2) (downs (gate p p) ω) 3} := by
  have hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    rw [hpdef]
    by_cases h : 1 + 1 ∣ t
    · simp only [h, ite_true]; constructor <;> norm_num
    · simp [h]
  have hF := gate_exact p p hp hp
  have hp0 : p 0 = 1 / 2 := by simp [hpdef]
  have hp2 : p (1 + 1) = 1 / 2 := by simp [hpdef]
  refine ⟨⟨by norm_num [wSum, sum_range_succ], fun k hk => ?_⟩, hF, ?_⟩
  · by_contra hc
    have h2 : k = 0 ∨ k = 1 := by omega
    rcases h2 with rfl | rfl <;> norm_num [wSum] at hk
  have h1 := cond_ge_set (μ := draws) (C := Set.univ) (c := 1 / 2) (before.le 0) (before.le _ _ (hF.known 0))
    (hF.first.mono fun ω h _ => by rw [h, hp0]) MeasurableSet.univ subset_rfl
  have h2 := cond_ge_set (μ := draws) (C := gate p p 0) (c := 1 / 2) (before.le (1 + 1))
    (before.le _ _ (hF.known (1 + 1))) (by
      filter_upwards [hF.up 1, hF.down 1] with ω h3 h4 _
      by_cases h5 : ω ∈ gate p p 1
      · rw [h4 h5, hp2]
      · rw [h3 h5, hp2]) (before.mono (by norm_num) _ (hF.known 0)) subset_rfl
  have h3 : draws.real (gate p p 0 ∩ gate p p (1 + 1))
      ≤ draws.real {ω | 1 < lev (1 / 10) (1 / 2) (1 / 2) (downs (gate p p) ω) 3} :=
    measureReal_mono fun ω hω => spaced_failures_harm (s := 0) (lev_worst _ _ _ _) hω.1 hω.2
  rw [Set.univ_inter, probReal_univ] at h1
  linarith

/-- **"Never rise" is needed, second example: a sum of zero, and certain harm.** Take any harm that needs `N ≥ 2`
failures, and the stock at its worst. Let a failure begin only in rounds divisible by `N`, with chance `1/2`, and let
it go on in every other round, with chance `1/2`. Every term `p t * r t ^ (N − 1)` is zero, and the level passes the
threshold, almost surely. For `N = 2` these are the even and the odd rounds. -/
theorem zero_sum_certain_harm {ϱ x₀ b x : ℝ} (h1 : ϱ ≤ 1) (hβ : 0 ≤ b - ϱ * x₀) {N : ℕ} (hN2 : 2 ≤ N)
    (hN : Needs ϱ x₀ b x N) (p r : ℕ → ℝ) (hpdef : p = fun t => if N ∣ t then 1 / 2 else 0)
    (hrdef : r = fun t => if N ∣ t then 0 else 1 / 2) :
    (∀ t, p t * r t ^ (N - 1) = 0) ∧ FailsExactly draws before (gate p r) p r ∧
      ∀ᵐ ω ∂draws, ∃ t, x < lev ϱ x₀ b (downs (gate p r) ω) t := by
  have hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    rw [hpdef]
    by_cases h : N ∣ t
    · simp only [h, ite_true]; constructor <;> norm_num
    · simp [h]
  have hr : ∀ t, r t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    rw [hrdef]
    by_cases h : N ∣ t
    · simp [h]
    · simp only [h, ite_false]; constructor <;> norm_num
  have hF := gate_exact p r hp hr
  refine ⟨fun t => ?_, hF, ?_⟩
  · by_cases h : N ∣ t
    · simp [hrdef, h, show N - 1 ≠ 0 by omega]
    · simp [hpdef, h]
  set F := gate p r with hFdef
  -- a failure in a round not divisible by `N` follows a failure
  have h2 : ∀ t, ∀ᵐ ω ∂draws, ¬ N ∣ t + 1 → ω ∈ F (t + 1) → ω ∈ F t := by
    intro t
    by_cases h : N ∣ t + 1
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · have hpt : p (t + 1) = 0 := by rw [hpdef]; simp only [h, ite_false]
      have h3 := cond_le_set (μ := draws) (C := (F t)ᶜ) (c := 0) (before.le (t + 1))
        (before.le _ _ (hF.known (t + 1))) ((hF.up t).mono fun ω h4 hω => by rw [h4 hω, hpt])
        (hF.known t).compl subset_rfl
      simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at h3
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with ω hω _ hω'
      by_contra hc
      exact hω ⟨hc, hω'⟩
  -- so a block that ends in a failure is a complete run
  have h3 : ∀ᵐ ω ∂draws, ∀ j, ω ∈ F (N * j + (N - 1)) → ∀ i < N, ω ∈ F (N * j + i) := by
    filter_upwards [ae_all_iff.2 h2] with ω hω j hj
    have h4 : ∀ d < N, ω ∈ F (N * j + (N - 1 - d)) := by
      intro d
      induction d with
      | zero => intro _; simpa using hj
      | succ d ih =>
        intro hd
        have h5 := ih (by omega)
        rw [show N * j + (N - 1 - d) = N * j + (N - 1 - (d + 1)) + 1 by omega] at h5
        refine hω _ (fun hdvd => ?_) h5
        rw [show N * j + (N - 1 - (d + 1)) + 1 = N * j + (N - 1 - d) by omega,
          Nat.dvd_add_right (dvd_mul_right N j)] at hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
    intro i hi
    have := h4 (N - 1 - i) (by omega)
    rwa [show N - 1 - (N - 1 - i) = i by omega] at this
  set c : ℝ := 1 / 2 * (1 / 2) ^ (N - 1) with hc
  have hc0 : 0 < c := by positivity
  set U : ℕ → Set (ℕ → ℝ) := fun j => (RunBy F N (N * j + (N - 1) + 1))ᶜ with hU
  have hUm : ∀ j, MeasurableSet[before (N * j + (N - 1) + 1)] (U j) := fun j =>
    (measurableSet_runBy before F hF.known N _).compl
  have h4 : ∀ j, draws.real (U (j + 1)) ≤ draws.real (U j) - c * draws.real (U j) := by
    intro j
    set s := N * j + (N - 1) with hs
    have hs1 : s + 1 = N * (j + 1) := by rw [hs, mul_add]; omega
    have h5 : draws.real (U j ∩ F s) = 0 := by
      refine (measureReal_eq_zero_iff).2 (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [h3] with ω hω
      rintro ⟨h6, h7⟩
      exact h6 ⟨N * j, by omega, hω j h7⟩
    have h6 := measureReal_inter_add_sdiff (μ := draws) (s := U j) (before.le _ _ (hF.known s))
    have h7 := run_from_up hF.atLeast (π := 1 / 2) (ρ := 1 / 2) (by norm_num) (show 1 ≤ N by omega) s
      (by rw [hs1, hpdef]; simp) (fun i hi => by
        have h8 : ¬ N ∣ s + 1 + 1 + i := by
          rw [hs1, add_assoc, Nat.dvd_add_right (dvd_mul_right N (j + 1))]
          intro h9
          have := Nat.le_of_dvd (by omega) h9
          omega
        rw [hrdef]; simp only [h8, ite_false]; exact le_rfl)
      (A := U j \ F s) ((hUm j).diff (hF.known s)) (fun ω hω => hω.2)
    have hRm : MeasurableSet {ω : ℕ → ℝ | ∀ i < N, ω ∈ F (s + 1 + i)} := by
      have : {ω : ℕ → ℝ | ∀ i < N, ω ∈ F (s + 1 + i)} = ⋂ i, ⋂ (_ : i < N), F (s + 1 + i) := by
        ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => before.le _ _ (hF.known _)
    have h8 := measureReal_inter_add_sdiff (μ := draws) (s := U j \ F s) hRm
    have h9 : draws.real (U (j + 1))
        ≤ draws.real ((U j \ F s) \ {ω : ℕ → ℝ | ∀ i < N, ω ∈ F (s + 1 + i)}) + draws.real (U j ∩ F s) := by
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro ω hω
      have h10 : ω ∈ U j := fun h => hω (runBy_mono F N (by rw [mul_add]; omega) h)
      by_cases h11 : ω ∈ F s
      · exact Or.inr ⟨h10, h11⟩
      · refine Or.inl ⟨⟨h10, h11⟩, fun h => hω ⟨s + 1, ?_, h⟩⟩
        rw [hs, mul_add]; omega
    rw [h5, add_zero] at h9
    rw [h5, zero_add] at h6
    rw [h6, ← hc] at h7
    rw [h6] at h8
    linarith
  have h5 := shrinks_to_zero (fun j => draws.real (U j)) (fun _ => c) (fun j => measureReal_nonneg)
    (fun _ => hc0.le) h4 (by rw [summable_const_iff]; exact hc0.ne')
  have h6 : draws.real {ω | ¬ ∃ s, ∀ i < N, ω ∈ F (s + i)} ≤ 0 := by
    refine ge_of_tendsto' h5 fun j => measureReal_mono fun ω hω => ?_
    rintro ⟨s, -, h⟩
    exact hω ⟨s, h⟩
  have h7 : ∀ᵐ ω ∂draws, ∃ s, ∀ i < N, ω ∈ F (s + i) := by
    rw [ae_iff]
    exact (measureReal_eq_zero_iff).1 (le_antisymm h6 measureReal_nonneg)
  filter_upwards [h7] with ω ⟨s, hω⟩
  have hW := lev_worst ϱ x₀ b (downs F ω)
  exact ⟨s + N, run_brings_harm h1 hN (hW.above h1 hβ s) fun i hi => hW.down (s + i) (hω i hi)⟩

/-- **With kinds, the kind belongs to the whole episode.** Count the failures of each kind apart, and the bound is
false. Two failures in a row, of two different kinds, bring the harm of `example_stock`, which needs two. Yet no
failure of either kind is ever followed by another of its own kind, so the sum over the kinds is zero. -/
theorem kinds_apart_fail : ∃ (F : Bool → ℕ → Set Unit) (p R : Bool → ℕ → ℝ) (X : ℕ → ℝ),
    (∀ i t, ∀ᵐ ω ∂(Measure.dirac ()), ((Measure.dirac ())⟦BeginsAt (F i) (1 : ℕ) t | ⊤⟧) ω ≤ p i t) ∧
    (∀ i t s, t ≤ s → ∀ᵐ ω ∂(Measure.dirac ()), ω ∈ F i s →
      ((Measure.dirac ())⟦Again (F i) (1 : ℕ) s | ⊤⟧) ω ≤ R i t) ∧
    ClearTime (2 / 3) 3 8 10 2 (1 : ℕ) ∧ (∀ ω, Stock (2 / 3) 3 8 (downs (fun t => ⋃ i, F i t) ω) X) ∧
    ∑' i, ∑' t, ENNReal.ofReal (p i t * R i t ^ (2 - 1)) = 0 ∧ ∃ t, 10 < X t := by
  have hce : ∀ B : Set Unit, (Measure.dirac ())⟦B | ⊤⟧ = B.indicator fun _ => (1 : ℝ) := fun B =>
    condExp_of_stronglyMeasurable (m := ⊤) (μ := Measure.dirac ()) le_top
      (stronglyMeasurable_const.indicator (MeasurableSpace.measurableSet_top (s := B)))
      ((integrable_const (1 : ℝ)).indicator (MeasurableSpace.measurableSet_top (s := B)))
  refine ⟨fun i t => {_ω | t = if i then 1 else 0}, fun _ _ => 1, fun _ _ => 0, lev (2 / 3) 3 8 {0, 1}, ?_, ?_,
    example_stock.2, fun ω => ?_, by simp, 2, ?_⟩
  · intro i t
    refine Eventually.of_forall fun ω => ?_
    rw [hce]
    exact Set.indicator_le_self' (fun _ _ => zero_le_one) ω
  · intro i t s _
    refine Eventually.of_forall fun ω hω => ?_
    rw [hce, Set.indicator_of_notMem]
    rintro ⟨j, hj, hjF⟩
    simp only [Set.mem_ofPred_eq] at hω hjF
    have := hj.1
    omega
  · have h : downs (fun t => ⋃ i : Bool, {_ω : Unit | t = if i then 1 else 0}) ω = {0, 1} := by
      ext t
      simp only [downs, Set.mem_iUnion, Set.mem_ofPred_eq, Bool.exists_bool, Bool.false_eq_true, ite_false,
        ite_true, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [h]
    exact lev_stock (by norm_num) (by norm_num) (by norm_num) _
  · rw [lev_down (by simp), lev_down (by simp)]
    norm_num [lev]

/-! ### 5. The exact law, for any dependence -/

section ExactLaw

variable {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]

/-- What was drawn in the rounds up to `n`. `E n` is the space of what round `n` can bring: any measurable space. -/
abbrev Past (E : ℕ → Type*) (n : ℕ) : Type _ := (i : Finset.Iic n) → E i

/-- The path up to round `n`. -/
abbrev past (n : ℕ) (ω : (n : ℕ) → E n) : Past E n := Preorder.frestrictLe n ω

/-- `h`: the chance, given the past `z` up to round `n`, that the harm comes in the next round. `κ n z` is the law of
the next round given `z`, and `H n` is the set of pairs of a past and a next outcome that are the harm. -/
noncomputable def harmChance (κ : (n : ℕ) → Kernel (Past E n) (E (n + 1))) (H : (n : ℕ) → Set (Past E n × E (n + 1)))
    (n : ℕ) (z : Past E n) : ℝ≥0∞ := κ n z {y | (z, y) ∈ H n}

variable (κ : (n : ℕ) → Kernel (Past E n) (E (n + 1))) [∀ n, IsMarkovKernel (κ n)]
  (H : (n : ℕ) → Set (Past E n × E (n + 1)))

/-- **The law `Q`, round by round**: each round is drawn as before, but conditioned on no harm in that round. -/
noncomputable def safeLaw (hH : ∀ n, MeasurableSet (H n)) (_h1 : ∀ n z, harmChance κ H n z < 1) (n : ℕ) :
    Kernel (Past E n) (E (n + 1)) where
  toFun z := ProbabilityTheory.cond (κ n z) {y | (z, y) ∉ H n}
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h : ∀ z, ProbabilityTheory.cond (κ n z) {y | (z, y) ∉ H n} s
        = (κ n z (Prod.mk z ⁻¹' (H n)ᶜ))⁻¹ * κ n z (Prod.mk z ⁻¹' ((H n)ᶜ ∩ Prod.snd ⁻¹' s)) := fun z =>
      ProbabilityTheory.cond_apply (measurable_prodMk_left (hH n).compl) _ _
    simp_rw [h]
    exact (Kernel.measurable_kernel_prodMk_left (hH n).compl).inv.mul
      (Kernel.measurable_kernel_prodMk_left ((hH n).compl.inter (measurable_snd hs)))

/-- (helper) The chance of no harm in the next round is `1 − h`. -/
theorem one_sub_harmChance (hH : ∀ n, MeasurableSet (H n)) (n : ℕ) (z : Past E n) :
    κ n z {y | (z, y) ∉ H n} = 1 - harmChance κ H n z := by
  have h1 : MeasurableSet {y | (z, y) ∈ H n} := measurable_prodMk_left (hH n)
  exact prob_compl_eq_one_sub h1

/-- (helper) `safeLaw` is a probability law at every state. -/
instance safeLaw_markov (hH : ∀ n, MeasurableSet (H n)) (h1 : ∀ n z, harmChance κ H n z < 1) (n : ℕ) :
    IsMarkovKernel (safeLaw κ H hH h1 n) := by
  refine ⟨fun z => cond_isProbabilityMeasure ?_⟩
  rw [one_sub_harmChance κ H hH]
  exact (tsub_pos_of_lt (h1 n z)).ne'

/-- (helper) Drawing one more round. -/
theorem lintegral_next (x₀ : Past E 0) (n : ℕ) (g : Past E n × E (n + 1) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, g (past n ω, ω (n + 1)) ∂(Kernel.traj κ 0 x₀)
      = ∫⁻ ω, ∫⁻ y, g (past n ω, y) ∂(κ n (past n ω)) ∂(Kernel.traj κ 0 x₀) := by
  have hm : Measurable fun ω : (n : ℕ) → E n => (past n ω, ω (n + 1)) :=
    (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply _)
  have h1 := lintegral_map (μ := Kernel.traj κ 0 x₀) hg hm
  rw [← Kernel.partialTraj_compProd_eq_map_traj (Nat.zero_le n), Measure.lintegral_compProd hg,
    ← Kernel.traj_map_frestrictLe_apply, lintegral_map hg.lintegral_kernel_prod_right'
      (Preorder.measurable_frestrictLe n)] at h1
  exact h1.symm

/-- (helper) A past and a next outcome make a longer past. -/
def glue (n : ℕ) (a : Past E n × E (n + 1)) : Past E (n + 1) := fun i =>
  if h : (i : ℕ) ≤ n then a.1 ⟨i, Finset.mem_Iic.2 h⟩
  else (le_antisymm (Nat.succ_le_of_lt (not_le.1 h)) (Finset.mem_Iic.1 i.2) : n + 1 = (i : ℕ)) ▸ a.2

omit [∀ n, MeasurableSpace (E n)] in
/-- (helper) The past and the next outcome make the next past. -/
theorem glue_past (n : ℕ) (ω : (n : ℕ) → E n) : glue n (past n ω, ω (n + 1)) = past (n + 1) ω := by
  funext ⟨i, hi⟩
  by_cases h : i ≤ n
  · simp [glue, h]
  · obtain rfl : i = n + 1 := le_antisymm (Finset.mem_Iic.1 hi) (Nat.succ_le_of_lt (not_le.1 h))
    simp [glue]

/-- (helper) Joining the next outcome to the past is measurable. -/
theorem measurable_glue (n : ℕ) : Measurable (glue (E := E) n) := by
  refine measurable_pi_iff.2 ?_
  rintro ⟨i, hi⟩
  by_cases h : i ≤ n
  · simp only [glue, h, dite_true]
    exact (measurable_pi_apply _).comp measurable_fst
  · obtain rfl : i = n + 1 := le_antisymm (Finset.mem_Iic.1 hi) (Nat.succ_le_of_lt (not_le.1 h))
    simp only [glue, h, dite_false]
    exact measurable_snd

/-- (helper) No harm in the rounds up to `T`, as a set of pasts. -/
def quiet (T : ℕ) : Set (Past E T) :=
  {z | ∀ n, ∀ h : n < T, (Preorder.frestrictLe₂ h.le z, z ⟨n + 1, Finset.mem_Iic.2 h⟩) ∉ H n}

omit [∀ n, IsMarkovKernel (κ n)] in
/-- (helper) No harm by round `T` is an event. -/
theorem measurableSet_quiet (hH : ∀ n, MeasurableSet (H n)) (T : ℕ) : MeasurableSet (quiet H T) := by
  have h : quiet H T = ⋂ n, ⋂ h : n < T,
      (fun z : Past E T => (Preorder.frestrictLe₂ h.le z, z ⟨n + 1, Finset.mem_Iic.2 h⟩)) ⁻¹' (H n)ᶜ := by
    ext z; simp [quiet]
  rw [h]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun h =>
    ((Preorder.measurable_frestrictLe₂ h.le).prodMk (measurable_pi_apply _)) (hH n).compl

/-- (helper) The product of the `1 − h` up to round `T`, as a function of the past. -/
noncomputable def survival (T : ℕ) (z : Past E T) : ℝ≥0∞ :=
  ∏ n ∈ range T, if h : n ≤ T then 1 - harmChance κ H n (Preorder.frestrictLe₂ h z) else 1

omit [∀ n, IsMarkovKernel (κ n)] in
/-- (helper) The chance of no harm along a history, as a product over its rounds. -/
theorem survival_past (T : ℕ) (ω : (n : ℕ) → E n) :
    survival κ H T (past T ω) = ∏ n ∈ range T, (1 - harmChance κ H n (past n ω)) := by
  refine prod_congr rfl fun n hn => ?_
  rw [dite_eq_left (mem_range.1 hn).le]
  rfl

/-- (helper) The chance of harm in a round is a measurable function of the past. -/
theorem measurable_harmChance (hH : ∀ n, MeasurableSet (H n)) (n : ℕ) : Measurable (harmChance κ H n) := by
  exact Kernel.measurable_kernel_prodMk_left (hH n)

/-- (helper) The product of the chances of no harm is a measurable function of the past. -/
theorem measurable_survival (hH : ∀ n, MeasurableSet (H n)) (T : ℕ) : Measurable (survival κ H T) := by
  refine Finset.measurable_prod _ fun n _ => ?_
  by_cases h : n ≤ T
  · simp only [h, dite_true]
    exact measurable_const.sub ((measurable_harmChance κ H hH n).comp (Preorder.measurable_frestrictLe₂ h))
  · simp only [h, dite_false]
    exact measurable_const

/-- (helper) One round under the conditioned law, times the chance of no harm, is that round on the harmless
outcomes. -/
theorem safeLaw_lintegral (hH : ∀ n, MeasurableSet (H n)) (h1 : ∀ n z, harmChance κ H n z < 1) (n : ℕ)
    (z : Past E n) (g : E (n + 1) → ℝ≥0∞) :
    (1 - harmChance κ H n z) * ∫⁻ y, g y ∂(safeLaw κ H hH h1 n z) = ∫⁻ y in {y | (z, y) ∉ H n}, g y ∂(κ n z) := by
  have h2 : safeLaw κ H hH h1 n z = (κ n z {y | (z, y) ∉ H n})⁻¹ • (κ n z).restrict {y | (z, y) ∉ H n} := rfl
  rw [h2, lintegral_smul_measure, one_sub_harmChance κ H hH, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel,
    one_mul]
  · exact (tsub_pos_of_lt (h1 n z)).ne'
  · exact (tsub_le_self.trans_lt ENNReal.one_lt_top).ne

/-- (helper) **The change of law up to round `T`.** -/
theorem change_of_law (hH : ∀ n, MeasurableSet (H n)) (h1 : ∀ n z, harmChance κ H n z < 1) (x₀ : Past E 0) :
    ∀ (T : ℕ) (f : Past E T → ℝ≥0∞), Measurable f →
      ∫⁻ ω, (quiet H T).indicator f (past T ω) ∂(Kernel.traj κ 0 x₀)
        = ∫⁻ ω, survival κ H T (past T ω) * f (past T ω) ∂(Kernel.traj (safeLaw κ H hH h1) 0 x₀) := by
  intro T
  induction T with
  | zero =>
    intro f hf
    have h2 : quiet H 0 = Set.univ := Set.eq_univ_of_forall fun z n h => absurd h (Nat.not_lt_zero n)
    have h3 : ∀ z, survival κ H 0 z = 1 := fun z => by simp [survival]
    simp_rw [h2, h3, Set.indicator_univ, one_mul]
    rw [← lintegral_map hf (Preorder.measurable_frestrictLe 0),
      ← lintegral_map hf (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe_apply,
      Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.partialTraj_self]
  | succ T ih =>
    intro f hf
    have hfg : Measurable fun a : Past E T × E (T + 1) => f (glue T a) := hf.comp (measurable_glue T)
    set g : Past E T → ℝ≥0∞ := fun z => ∫⁻ y, (H T)ᶜ.indicator (fun a => f (glue T a)) (z, y) ∂(κ T z) with hg
    have hgm : Measurable g := (hfg.indicator (hH T).compl).lintegral_kernel_prod_right'
    have hq : ∀ ω : (n : ℕ) → E n, past (T + 1) ω ∈ quiet H (T + 1) ↔
        past T ω ∈ quiet H T ∧ (past T ω, ω (T + 1)) ∉ H T := by
      intro ω
      constructor
      · intro h
        exact ⟨fun n hn => h n (Nat.lt_succ_of_lt hn), h T (Nat.lt_succ_self T)⟩
      · rintro ⟨h, h'⟩ n hn
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h2 | rfl
        · exact h n h2
        · exact h'
    calc ∫⁻ ω, (quiet H (T + 1)).indicator f (past (T + 1) ω) ∂(Kernel.traj κ 0 x₀)
        = ∫⁻ ω, (fun a : Past E T × E (T + 1) => (quiet H T).indicator (fun _ => 1) a.1 *
            (H T)ᶜ.indicator (fun a => f (glue T a)) a) (past T ω, ω (T + 1)) ∂(Kernel.traj κ 0 x₀) := by
          refine lintegral_congr fun ω => ?_
          classical
          simp only [Set.indicator_apply, hq ω, glue_past, Set.mem_compl_iff]
          by_cases h2 : past T ω ∈ quiet H T <;> by_cases h3 : (past T ω, ω (T + 1)) ∈ H T <;> simp [h2, h3]
      _ = ∫⁻ ω, (quiet H T).indicator g (past T ω) ∂(Kernel.traj κ 0 x₀) := by
          refine (lintegral_next κ x₀ T (fun a => (quiet H T).indicator (fun _ => 1) a.1 *
            (H T)ᶜ.indicator (fun a => f (glue T a)) a) (((measurable_const.indicator
              (measurableSet_quiet H hH T)).comp measurable_fst).mul (hfg.indicator (hH T).compl))).trans ?_
          refine lintegral_congr fun ω => ?_
          have h2 : Measurable fun y => (H T)ᶜ.indicator (fun a => f (glue T a)) (past T ω, y) :=
            (hfg.indicator (hH T).compl).comp measurable_prodMk_left
          simp only
          rw [lintegral_const_mul _ h2]
          by_cases h3 : past T ω ∈ quiet H T <;> simp [h3, hg]
      _ = ∫⁻ ω, survival κ H T (past T ω) * g (past T ω) ∂(Kernel.traj (safeLaw κ H hH h1) 0 x₀) := ih g hgm
      _ = ∫⁻ ω, (fun a : Past E T × E (T + 1) => survival κ H T a.1 * (1 - harmChance κ H T a.1) * f (glue T a))
            (past T ω, ω (T + 1)) ∂(Kernel.traj (safeLaw κ H hH h1) 0 x₀) := by
          refine Eq.trans ?_ (lintegral_next (safeLaw κ H hH h1) x₀ T
            (fun a => survival κ H T a.1 * (1 - harmChance κ H T a.1) * f (glue T a))
            ((((measurable_survival κ H hH T).comp measurable_fst).mul
              (measurable_const.sub ((measurable_harmChance κ H hH T).comp measurable_fst))).mul hfg)).symm
          refine lintegral_congr fun ω => ?_
          have h2 : Measurable fun y => f (glue T (past T ω, y)) := hfg.comp measurable_prodMk_left
          simp only
          rw [lintegral_const_mul _ h2, mul_assoc, safeLaw_lintegral κ H hH h1 T (past T ω)]
          congr 1
          simp only [hg]
          have h3 : MeasurableSet {y | (past T ω, y) ∉ H T} := measurable_prodMk_left (hH T).compl
          rw [← lintegral_indicator h3]
          rfl
      _ = ∫⁻ ω, survival κ H (T + 1) (past (T + 1) ω) * f (past (T + 1) ω)
            ∂(Kernel.traj (safeLaw κ H hH h1) 0 x₀) := by
          refine lintegral_congr fun ω => ?_
          simp only [survival_past, prod_range_succ, glue_past]

/-- **The exact chance of no harm, for any dependence.** Each round is drawn from a law that depends on the whole past
in any way (`κ`), the harm may depend on the whole past too (`H`), and given any past it comes in the next round with
chance `h < 1`. Let `Q` be the law under which each round is drawn as before, but conditioned on no harm in that round.
Then the chance that the harm never comes is the mean, under `Q`, of the infinite product of the `1 − h`. The products
fall, so their limit is their least bound. If only the first harm counts, let `H n` hold no past that has met it
already. -/
theorem no_harm_exact (hH : ∀ n, MeasurableSet (H n)) (h1 : ∀ n z, harmChance κ H n z < 1) (x₀ : Past E 0) :
    Kernel.traj κ 0 x₀ {ω | ∀ n, (past n ω, ω (n + 1)) ∉ H n}
      = ∫⁻ ω, ⨅ T, ∏ n ∈ range T, (1 - harmChance κ H n (past n ω)) ∂(Kernel.traj (safeLaw κ H hH h1) 0 x₀) := by
  have h2 : {ω : (n : ℕ) → E n | ∀ n, (past n ω, ω (n + 1)) ∉ H n} = ⋂ T, past T ⁻¹' quiet H T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h T n _ => h n, fun h n => h (n + 1) n (Nat.lt_succ_self n)⟩
  have h3 : ∀ T, MeasurableSet (past (E := E) T ⁻¹' quiet H T) := fun T =>
    Preorder.measurable_frestrictLe T (measurableSet_quiet H hH T)
  have h4 : Antitone fun T => past (E := E) T ⁻¹' quiet H T := fun S T hST ω hω n hn => hω n (hn.trans_le hST)
  have h5 : ∀ T, Kernel.traj κ 0 x₀ (past T ⁻¹' quiet H T)
      = ∫⁻ ω, ∏ n ∈ range T, (1 - harmChance κ H n (past n ω)) ∂(Kernel.traj (safeLaw κ H hH h1) 0 x₀) := by
    intro T
    have h6 := change_of_law κ H hH h1 x₀ T (fun _ => 1) measurable_const
    simp only [mul_one, survival_past] at h6
    rw [← h6, ← lintegral_indicator_one (h3 T)]
    rfl
  rw [h2, h4.measure_iInter (fun T => (h3 T).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩, lintegral_iInf]
  · exact iInf_congr h5
  · intro T
    refine Finset.measurable_prod _ fun n _ => measurable_const.sub ?_
    exact (measurable_harmChance κ H hH n).comp (Preorder.measurable_frestrictLe n)
  · intro S T hST ω
    exact prod_le_prod_of_subset_of_le_one (range_mono hST) fun _ _ _ => tsub_le_self
  · simp

/-- (helper) A product of numbers `1 − h` with every `h < 1` falls to zero exactly when the `h` have an infinite
sum. -/
theorem prod_zero_iff (h : ℕ → ℝ≥0∞) (h1 : ∀ n, h n < 1) :
    ⨅ T, ∏ n ∈ range T, (1 - h n) = 0 ↔ ∑' n, h n = ⊤ := by
  set a : ℕ → ℝ := fun n => (h n).toReal with ha
  have hne : ∀ n, h n ≠ ⊤ := fun n => ((h1 n).trans ENNReal.one_lt_top).ne
  have ha0 : ∀ n, 0 ≤ a n := fun n => ENNReal.toReal_nonneg
  have ha1 : ∀ n, a n < 1 := fun n => by
    have := (ENNReal.toReal_lt_toReal (hne n) ENNReal.one_ne_top).2 (h1 n)
    simpa using this
  have hh : ∀ n, h n = ENNReal.ofReal (a n) := fun n => (ENNReal.ofReal_toReal (hne n)).symm
  have hP : ∀ T, ∏ n ∈ range T, (1 - h n) = ENNReal.ofReal (∏ n ∈ range T, (1 - a n)) := by
    intro T
    rw [ENNReal.ofReal_prod_of_nonneg fun n _ => (sub_pos.2 (ha1 n)).le]
    refine prod_congr rfl fun n _ => ?_
    rw [hh n, ENNReal.ofReal_sub _ (ha0 n), ENNReal.ofReal_one]
  have hP0 : ∀ T, 0 < ∏ n ∈ range T, (1 - a n) := fun T => prod_pos fun n _ => sub_pos.2 (ha1 n)
  simp_rw [hP]
  constructor
  · intro h0
    by_contra hs
    have hsum : Summable a := ENNReal.summable_toReal hs
    obtain ⟨m, hm⟩ := ((tendsto_sum_nat_add a).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    have h2 : ∀ k, (∏ n ∈ range m, (1 - a n)) * (1 - ∑ i ∈ range k, a (i + m)) ≤ ∏ n ∈ range (m + k), (1 - a n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc, prod_range_succ, sum_range_succ, add_comm m k]
        rw [add_comm m k] at ih
        have h3 := mul_le_mul_of_nonneg_right ih (sub_pos.2 (ha1 (k + m))).le
        have h4 : 0 ≤ (∏ n ∈ range m, (1 - a n)) * ((∑ i ∈ range k, a (i + m)) * a (k + m)) :=
          mul_nonneg (hP0 m).le (mul_nonneg (sum_nonneg fun i _ => ha0 _) (ha0 _))
        nlinarith
    have h3 : ∀ k, ∑ i ∈ range k, a (i + m) ≤ 1 / 2 := fun k =>
      (((summable_nat_add_iff m).2 hsum).sum_le_tsum _ fun i _ => ha0 _).trans hm.le
    have h4 : ∀ T, ENNReal.ofReal ((∏ n ∈ range m, (1 - a n)) * (1 / 2))
        ≤ ENNReal.ofReal (∏ n ∈ range T, (1 - a n)) := by
      intro T
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : ∏ n ∈ range (m + T), (1 - a n) ≤ ∏ n ∈ range T, (1 - a n) :=
        antitone_nat_of_succ_le (f := fun T => ∏ n ∈ range T, (1 - a n)) (fun T => by
          rw [prod_range_succ]
          exact mul_le_of_le_one_right (hP0 T).le (sub_le_self _ (ha0 T))) (Nat.le_add_left T m)
      exact (mul_le_mul_of_nonneg_left (by linarith [h3 T]) (hP0 m).le).trans ((h2 T).trans h5)
    have h5 := le_iInf h4
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h5
    linarith [hP0 m]
  · intro hs
    have hns : ¬ Summable a := by
      intro hsum
      apply hsum.tsum_ofReal_ne_top
      rw [← hs]
      exact tsum_congr fun n => (hh n).symm
    have h2 := shrinks_to_zero (fun T => ∏ n ∈ range T, (1 - a n)) a (fun T => (hP0 T).le) ha0
      (fun T => by rw [prod_range_succ]; exact le_of_eq (by ring)) hns
    have h3 : Tendsto (fun T => ENNReal.ofReal (∏ n ∈ range T, (1 - a n))) atTop (𝓝 0) := by
      have h4 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
      rw [ENNReal.ofReal_zero] at h4
      exact h4
    exact le_antisymm (ge_of_tendsto' h3 fun T => iInf_le _ T) zero_le

/-- **When harm is certain, for any dependence.** With the laws of `no_harm_exact`, the harm comes for
certain exactly when, under `Q`, the chances `h` have an infinite sum along almost every path. -/
theorem harm_certain_iff (hH : ∀ n, MeasurableSet (H n)) (h1 : ∀ n z, harmChance κ H n z < 1) (x₀ : Past E 0) :
    (∀ᵐ ω ∂(Kernel.traj κ 0 x₀), ∃ n, (past n ω, ω (n + 1)) ∈ H n) ↔
      ∀ᵐ ω ∂(Kernel.traj (safeLaw κ H hH h1) 0 x₀), ∑' n, harmChance κ H n (past n ω) = ⊤ := by
  have h2 : {ω : (n : ℕ) → E n | ¬ ∃ n, (past n ω, ω (n + 1)) ∈ H n} = {ω | ∀ n, (past n ω, ω (n + 1)) ∉ H n} := by
    ext ω; simp
  have h3 : Measurable fun ω : (n : ℕ) → E n => ⨅ T, ∏ n ∈ range T, (1 - harmChance κ H n (past n ω)) := by
    refine Measurable.iInf fun T => Finset.measurable_prod _ fun n _ => measurable_const.sub ?_
    exact (measurable_harmChance κ H hH n).comp (Preorder.measurable_frestrictLe n)
  rw [ae_iff, h2, no_harm_exact κ H hH h1 x₀, lintegral_eq_zero_iff h3]
  exact eventually_congr (Eventually.of_forall fun ω => prod_zero_iff _ fun n => h1 n _)

end ExactLaw

/-! ### 6. What drills cannot show -/

/-- **No bound from a record that two worlds share.** `P w` is the law, in the world `w`, of the whole record: drills,
and rounds up to the first real failure. `last w` is the chance there that a real failure lasts. Suppose that for each
world the class has another with the same law of the record in which real failures always last. Then a bound `L`,
computed from the record and wrong with chance at most `δ` in every world of the class, is below `1` with chance at
most `δ` in every one of them. -/
theorem no_bound_from_record {W 𝓡 : Type*} [MeasurableSpace 𝓡] (P : W → Measure 𝓡) (last : W → ℝ)
    (hw : ∀ w, ∃ w', P w' = P w ∧ last w' = 1) (L : 𝓡 → ℝ) (δ : ℝ≥0∞) (hL : ∀ w, P w {y | L y < last w} ≤ δ) (w : W) :
    P w {y | L y < 1} ≤ δ := by
  obtain ⟨w', h1, h2⟩ := hw w
  have := hL w'
  rwa [h1, h2] at this

/-- The round of the first failure, or `⊤` if there is none. It tells everything about the gate up to then. -/
noncomputable def firstFail (F : ℕ → Set Ω) (ω : Ω) : ℕ∞ := ⨅ (t : ℕ) (_ : ω ∈ F t), (t : ℕ∞)

/-- (helper) The first failure is the first draw of at most `p`, however long failures last. -/
theorem firstFail_gate (p r : ℕ → ℝ) (ω : ℕ → ℝ) :
    firstFail (gate p r) ω = ⨅ (t : ℕ) (_ : ω t ≤ p t), (t : ℕ∞) := by
  refine le_antisymm (le_iInf₂ fun t ht => ?_) (le_iInf₂ fun t ht => ?_)
  · by_cases h : ∃ s < t, ω ∈ gate p r s
    · obtain ⟨s, hs, hω⟩ := h
      exact (iInf₂_le s hω).trans (by exact_mod_cast hs.le)
    · push Not at h
      refine iInf₂_le t ?_
      rcases t with _ | t
      · exact ht
      · exact Or.inr ⟨h t (Nat.lt_succ_self t), ht⟩
  · have key : ∀ t, ω ∈ gate p r t → ∃ s ≤ t, ω s ≤ p s := by
      intro t
      induction t with
      | zero => intro h; exact ⟨0, le_rfl, h⟩
      | succ t ih =>
        rintro (⟨h, -⟩ | ⟨-, h⟩)
        · obtain ⟨s, hs, hs'⟩ := ih h
          exact ⟨s, by omega, hs'⟩
        · exact ⟨t + 1, le_rfl, h⟩
    obtain ⟨s, hs, hs'⟩ := key t ht
    exact (iInf₂_le s hs').trans (by exact_mod_cast hs)

/-- **Drills certify no bound on real failures without a premise (the text after Proposition 11.24).** In the world `ℓ`
the real gate is `gate p ℓ`: it fails with the chances `p t`, and each real failure goes on for another round with
chance `ℓ`, given every past (`gate_exact`). The record holds the results of any drills, with any law `ρ`, and the
round of the first real failure, `⊤` if there is none; its law is the same in every world. `S` is the set of worlds
that are not excluded beforehand. If `S` holds the world in which real failures always last, then a bound `L` on `ℓ`,
computed from the record and wrong with chance at most `δ` in the worlds of `S`, is below `1` with chance at most `δ`
in every world, however many drills there were and however many passed. -/
theorem drills_certify_no_bound {𝓓 : Type*} [MeasurableSpace 𝓓] (ρ : Measure 𝓓) (p : ℕ → ℝ) (S : Set ℝ)
    (hS : (1 : ℝ) ∈ S) (L : 𝓓 × ℕ∞ → ℝ) (δ : ℝ≥0∞)
    (hL : ∀ ℓ ∈ S, (ρ.prod draws) {a | L (a.1, firstFail (gate p fun _ => ℓ) a.2) < ℓ} ≤ δ) (ℓ : ℝ) :
    (ρ.prod draws) {a | L (a.1, firstFail (gate p fun _ => ℓ) a.2) < 1} ≤ δ := by
  have h := hL 1 hS
  simp only [firstFail_gate] at h ⊢
  exact h

end Veil.JoinedLaw
