/-
veil: W19, the record that can be afforded once more and the welfare frontier (Section 10: Proposition 10.17 parts 2
and 5, Proposition 10.21(b); Appendix B, round 5). PROOFS, 5 December 2026.
The definitions and statements are those of statements/Guarantee3_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a
replay.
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

/-- (helper) A cylinder: the records of `H` draws that begin with the first `a` draws of `g` have chance
`∏_{i < a} P(g i)`. -/
theorem cyl_sum {H a : ℕ} (ha : a ≤ H) (g : ℕ → Bool) (x : ℝ) :
    ∑ r : Fin H → Bool, (if ∀ i < a, ext r i = g i then recProb x r else 0) =
      ∏ i ∈ Finset.range a, (if g i then x else 1 - x) := by
  classical
  set w : Fin H → Bool → ℝ := fun i b =>
    if (i : ℕ) < a ∧ b ≠ g i then 0 else (if b then x else 1 - x) with hw
  have hterm : ∀ r : Fin H → Bool,
      (if ∀ i < a, ext r i = g i then recProb x r else 0) = ∏ i, w i (r i) := by
    intro r
    by_cases hc : ∀ i < a, ext r i = g i
    · rw [if_pos hc, recProb]
      refine Finset.prod_congr rfl fun i _ => ?_
      have : ¬ ((i : ℕ) < a ∧ r i ≠ g i) := by
        rintro ⟨hi, hne⟩
        apply hne
        have := hc i hi
        simpa [ext, i.isLt] using this
      simp only [hw, if_neg this]
    · rw [if_neg hc]
      push Not at hc
      obtain ⟨i, hi, hne⟩ := hc
      have hiH : i < H := lt_of_lt_of_le hi ha
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨i, hiH⟩) ?_
      have : r ⟨i, hiH⟩ ≠ g i := by simpa [ext, hiH] using hne
      simp only [hw, if_pos (And.intro hi this)]
  rw [Finset.sum_congr rfl fun r _ => hterm r]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  have hsum : ∀ i : Fin H, ∑ b, w i b = if (i : ℕ) < a then (if g i then x else 1 - x) else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : (i : ℕ) < a
    · cases hg : g i <;> simp [hw, hi, hg]
    · simp [hw, hi]
  rw [Finset.prod_congr rfl fun i _ => hsum i]
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < a then (if g i then x else 1 - x) else 1) H]
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- (helper) The chance of the clean cylinder of `N` draws. -/
theorem cyl_clean {H N : ℕ} (hN : N ≤ H) (x : ℝ) :
    ∑ r : Fin H → Bool, (if ∀ i < N, ext r i = false then recProb x r else 0) = (1 - x) ^ N := by
  rw [cyl_sum hN (fun _ => false) x]
  simp

/-- (helper) The chance of the cylinder of a record's first `m` draws: `x^k (1 − x)^(m − k)`, `k` its events. -/
theorem cyl_record {H m : ℕ} (hm : m ≤ H) (h : ℕ → Bool) (x : ℝ) :
    ∑ r : Fin H → Bool, (if ∀ i < m, ext r i = h i then recProb x r else 0) =
      x ^ evCount h m * (1 - x) ^ (m - evCount h m) := by
  rw [cyl_sum hm h x, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := Finset.range m) (fun i => h i = true)
  simp only [Finset.card_range] at this
  simp only [evCount]
  omega

/-- **The sequence of part 2 reads the record through its first `n` draws.** -/
theorem partSeq_adapted (δ : ℝ) : Adapted (partSeq δ) := by
  intro n r r' hr
  simp only [partSeq]
  have : (∀ i < n, r i = false) ↔ (∀ i < n, r' i = false) :=
    ⟨fun h i hi => (hr i hi) ▸ h i hi, fun h i hi => (hr i hi).symm ▸ h i hi⟩
  simp only [this]

/-- **Proposition 10.17(2), the sequence is valid for every `n` at once.** For `0 < δ < 1`, the bounds `1 − δ^(1/n)`
while the record is clean and `1` from its first event on lie below any rate `x ∈ (0, 1)` at some `n ≤ H`, for any
horizon `H`, with chance at most `δ`. -/
theorem partSeq_valid (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) : AnytimeValid δ (partSeq δ) := by
  classical
  intro H x hx0 hx1
  set S := (Finset.range (H + 1)).filter (fun n : ℕ => 0 < n ∧ 1 - δ ^ ((n : ℝ)⁻¹) < x) with hS
  by_cases hne : S.Nonempty
  · set n0 := S.min' hne
    have hn0S : n0 ∈ S := S.min'_mem hne
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hn0S
    have hiff : ∀ r : Fin H → Bool,
        (∃ n ≤ H, partSeq δ n (ext r) < x) ↔ (∀ i < n0, ext r i = false) := by
      intro r
      constructor
      · rintro ⟨n, hnH, hlt⟩
        simp only [partSeq] at hlt
        split_ifs at hlt with hc
        · have hnS : n ∈ S := by
            simp only [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hc.1, hlt⟩
          have := S.min'_le n hnS
          intro i hi
          exact hc.2 i (by omega)
        · linarith
      · intro hc
        refine ⟨n0, by omega, ?_⟩
        simp only [partSeq, if_pos (And.intro hn0S.2.1 hc)]
        exact hn0S.2.2
    rw [Finset.sum_congr rfl fun r _ => by rw [if_congr (hiff r) rfl rfl], cyl_clean (by omega) x]
    have hy : 0 ≤ δ ^ ((n0 : ℝ)⁻¹) := Real.rpow_nonneg hδ0.le _
    have hlt : 1 - x < δ ^ ((n0 : ℝ)⁻¹) := by linarith [hn0S.2.2]
    have := pow_lt_pow_left₀ hlt (by linarith) (Nat.pos_iff_ne_zero.mp hn0S.2.1)
    rw [Real.rpow_inv_natCast_pow hδ0.le (Nat.pos_iff_ne_zero.mp hn0S.2.1)] at this
    exact this.le
  · have hz : ∀ r : Fin H → Bool, ¬ ∃ n ≤ H, partSeq δ n (ext r) < x := by
      rintro r ⟨n, hnH, hlt⟩
      simp only [partSeq] at hlt
      split_ifs at hlt with hc
      · exact hne ⟨n, by simp only [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hc.1, hlt⟩⟩
      · linarith
    rw [Finset.sum_congr rfl fun r _ => if_neg (hz r)]
    simp only [Finset.sum_const_zero]
    exact hδ0.le

/-- **Proposition 10.17(2), the sequence reaches the counts of part 1 on a clean record.** For `n ≥ 1`, `0 < δ < 1`
and `x ≤ 1`, the clean record's bound `1 − δ^(1/n)` lies below `x` exactly when `(1 − x)^n < δ`. -/
theorem partSeq_clean_below_iff (δ x : ℝ) (hδ0 : 0 < δ) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    partSeq δ n (fun _ => false) < x ↔ (1 - x) ^ n < δ := by
  simp only [partSeq, hn, true_and, implies_true, if_true]
  have hy : 0 ≤ δ ^ ((n : ℝ)⁻¹) := Real.rpow_nonneg hδ0.le _
  have e := Real.rpow_inv_natCast_pow hδ0.le (Nat.pos_iff_ne_zero.mp hn)
  constructor
  · intro h
    have := pow_lt_pow_left₀ (show 1 - x < δ ^ ((n : ℝ)⁻¹) by linarith) (by linarith)
      (Nat.pos_iff_ne_zero.mp hn)
    rwa [e] at this
  · intro h
    rw [← e] at h
    have := (pow_lt_pow_iff_left₀ (by linarith) hy (Nat.pos_iff_ne_zero.mp hn)).mp h
    linarith

/-- (helper) The running minimum is at most each of its terms. -/
theorem runMin_le (U : ℕ → (ℕ → Bool) → ℝ) {j n : ℕ} (hj : j ≤ n) (r : ℕ → Bool) : runMin U n r ≤ U j r :=
  Finset.inf'_le _ (Finset.mem_range.mpr (by omega))

/-- **The running minimum lies below `x` at some `n ≤ H` exactly when the sequence does.** -/
theorem runMin_crosses_iff (U : ℕ → (ℕ → Bool) → ℝ) (H : ℕ) (x : ℝ) (r : ℕ → Bool) :
    (∃ n ≤ H, runMin U n r < x) ↔ ∃ n ≤ H, U n r < x := by
  constructor
  · rintro ⟨n, hn, hlt⟩
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := n)) (fun j => U j r)
    have hj' := Finset.mem_range.mp hj
    refine ⟨j, by omega, ?_⟩
    simp only [runMin] at hlt
    rw [he] at hlt
    exact hlt
  · rintro ⟨n, hn, hlt⟩
    exact ⟨n, hn, lt_of_le_of_lt (runMin_le U le_rfl r) hlt⟩

/-- **The running minimum of an adapted sequence is adapted.** -/
theorem runMin_adapted (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) : Adapted (runMin U) := by
  intro n r r' hr
  simp only [runMin]
  refine Finset.inf'_congr _ rfl fun j hj => hU j r r' fun i hi => hr i ?_
  have := Finset.mem_range.mp hj
  omega

/-- **Proposition 10.17(2), the running minimum is valid for every `n` at once when the sequence is.** -/
theorem runMin_valid (U : ℕ → (ℕ → Bool) → ℝ) (δ : ℝ) (hV : AnytimeValid δ U) : AnytimeValid δ (runMin U) := by
  intro H x hx0 hx1
  have e : ∀ r : Fin H → Bool, (∃ n ≤ H, runMin U n (ext r) < x) ↔ ∃ n ≤ H, U n (ext r) < x :=
    fun r => runMin_crosses_iff U H x (ext r)
  simp only [e]
  exact hV H x hx0 hx1

/-- **Proposition 10.17(2), on a clean record the running minimum is the sequence**, when the sequence's clean values
do not rise with `n`. -/
theorem runMin_clean (U : ℕ → (ℕ → Bool) → ℝ) (hanti : Antitone fun n => U n (fun _ => false)) (n : ℕ) :
    runMin U n (fun _ => false) = U n (fun _ => false) := by
  refine le_antisymm (runMin_le U le_rfl _) ?_
  refine Finset.le_inf' _ _ fun j hj => ?_
  exact hanti (by have := Finset.mem_range.mp hj; omega)

/-- **The clean values `1 − δ^(1/n)` of part 2 fall with `n`** (`1` at `n = 0`), for `0 < δ ≤ 1`. -/
theorem partSeq_clean_antitone (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Antitone fun n => partSeq δ n (fun _ => false) := by
  apply antitone_nat_of_succ_le
  intro n
  simp only [partSeq, implies_true, and_true]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [if_neg (lt_irrefl 0), if_pos (Nat.succ_pos 0)]
    norm_num
    linarith
  · rw [if_pos hpos, if_pos (Nat.succ_pos n)]
    have hle : (((n + 1 : ℕ) : ℝ))⁻¹ ≤ ((n : ℝ))⁻¹ := by
      apply inv_anti₀ (by exact_mod_cast hpos)
      push_cast; linarith
    have := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hle
    linarith

/-- **Proposition 10.17(2), the running minimum keeps after an event what the clean record had reached.** After one
clean draw and an event at the second, the running minimum of the sequence of part 2 is `1 − δ < 1` at every
`n ≥ 1`, where the sequence itself returns to `1`. -/
theorem runMin_keeps (δ : ℝ) (hδ0 : 0 < δ) (r : ℕ → Bool) (h0 : r 0 = false) (h1 : r 1 = true) {n : ℕ}
    (hn : 1 ≤ n) : runMin (partSeq δ) n r = 1 - δ ∧ 1 - δ < 1 ∧ (2 ≤ n → partSeq δ n r = 1) := by
  have hU1 : partSeq δ 1 r = 1 - δ := by
    simp only [partSeq, Nat.lt_one_iff, forall_eq, h0, and_self, zero_lt_one, if_true, Nat.cast_one, inv_one,
      Real.rpow_one]
  have hge : ∀ j, 1 - δ ≤ partSeq δ j r := by
    intro j
    simp only [partSeq]
    split_ifs with hc
    · have hj : j ≤ 1 := by
        by_contra hj
        have := hc.2 1 (by omega)
        rw [h1] at this
        exact Bool.noConfusion this
      have : j = 1 := by omega
      subst this
      simp
    · linarith
  refine ⟨le_antisymm ?_ ?_, by linarith, fun h2 => ?_⟩
  · exact hU1 ▸ runMin_le (partSeq δ) hn r
  · exact Finset.le_inf' _ _ fun j _ => hge j
  · simp only [partSeq]
    rw [if_neg]
    rintro ⟨-, hc⟩
    have := hc 1 (by omega)
    rw [h1] at this
    exact Bool.noConfusion this

/-- **Proposition 10.17(2), the price of recovery.** Let `U` be adapted and valid for every `n` at once at level `δ`,
and `0 < x < 1`. If the clean record's bound lies below `x` at `N`, and the bound lies below `x` after `m` draws on a
record `h` whose first event comes before draw `N + 1` (at an index `i < N`, `i < m`), then, with `k ≥ 1` the events
among `h`'s first `m` draws, `(1 − x)^N ≤ δ − x^k (1 − x)^(m − k)`. -/
theorem recovery_price (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (δ x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hV : AnytimeValid δ U) (N m : ℕ) (h : ℕ → Bool) (hclean : U N (fun _ => false) < x) (hrec : U m h < x)
    (hfirst : ∃ i < N, i < m ∧ h i = true) :
    1 ≤ evCount h m ∧ (1 - x) ^ N ≤ δ - x ^ evCount h m * (1 - x) ^ (m - evCount h m) := by
  classical
  obtain ⟨i0, hi0N, hi0m, hi0⟩ := hfirst
  refine ⟨Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0m, hi0⟩⟩, ?_⟩
  set H := max N m
  have hNH : N ≤ H := le_max_left _ _
  have hmH : m ≤ H := le_max_right _ _
  have hpt : ∀ r : Fin H → Bool,
      (if ∀ i < N, ext r i = false then recProb x r else 0) +
        (if ∀ i < m, ext r i = h i then recProb x r else 0) ≤
      (if ∃ n ≤ H, U n (ext r) < x then recProb x r else 0) := by
    intro r
    have hp : 0 ≤ recProb x r :=
      Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
    by_cases hA : ∀ i < N, ext r i = false
    · have hB : ¬ ∀ i < m, ext r i = h i := by
        intro hB
        have := hB i0 hi0m
        rw [hA i0 hi0N, hi0] at this
        exact Bool.noConfusion this
      have hc : ∃ n ≤ H, U n (ext r) < x := ⟨N, hNH, by rw [hU N (ext r) (fun _ => false) hA]; exact hclean⟩
      rw [if_pos hA, if_neg hB, if_pos hc, add_zero]
    · by_cases hB : ∀ i < m, ext r i = h i
      · have hc : ∃ n ≤ H, U n (ext r) < x := ⟨m, hmH, by rw [hU m (ext r) h hB]; exact hrec⟩
        rw [if_neg hA, if_pos hB, if_pos hc, zero_add]
      · rw [if_neg hA, if_neg hB, add_zero]
        split_ifs <;> linarith
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r
  rw [Finset.sum_add_distrib, cyl_clean hNH x, cyl_record hmH h x] at hsum
  have := hV H x hx0 hx1
  linarith

/-- (helper) The worked recovery inequality from integers: with `y = 999/1000`,
`y^N ≤ 1/1000 − (1/1000) y^m'` when `999^N·1000^(m'+1) + 999^m'·1000^N ≤ 1000^(N+m')`. -/
theorem rec_le_of_nat (N m' : ℕ) (h : 999 ^ N * 1000 ^ (m' + 1) + 999 ^ m' * 1000 ^ N ≤ 1000 ^ (N + m')) :
    (1 - (1 : ℝ) / 1000) ^ N ≤ 1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ m' := by
  have hc : ((999 : ℝ) ^ N * 1000 ^ (m' + 1) + 999 ^ m' * 1000 ^ N) ≤ 1000 ^ (N + m') := by exact_mod_cast h
  have e : (1 : ℝ) - 1 / 1000 = 999 / 1000 := by norm_num
  rw [e, div_pow, div_pow]
  have ha : (0 : ℝ) < 1000 ^ N := by positivity
  have hb : (0 : ℝ) < 1000 ^ m' := by positivity
  rw [pow_succ (1000 : ℝ) m', pow_add (1000 : ℝ) N m'] at hc
  rw [div_le_iff₀ ha]
  have : (1 / 1000 - 1 / 1000 * (999 ^ m' / 1000 ^ m') : ℝ) * 1000 ^ N =
      (1000 ^ N * 1000 ^ m' - 999 ^ m' * 1000 ^ N) / (1000 * 1000 ^ m') := by
    field_simp
  rw [this, le_div_iff₀ (by positivity)]
  nlinarith

/-- (helper) The strict reverse, from integers. -/
theorem rec_gt_of_nat (N m' : ℕ) (h : 1000 ^ (N + m') < 999 ^ N * 1000 ^ (m' + 1) + 999 ^ m' * 1000 ^ N) :
    1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ m' < (1 - (1 : ℝ) / 1000) ^ N := by
  have hc : (1000 : ℝ) ^ (N + m') < 999 ^ N * 1000 ^ (m' + 1) + 999 ^ m' * 1000 ^ N := by exact_mod_cast h
  have e : (1 : ℝ) - 1 / 1000 = 999 / 1000 := by norm_num
  rw [e, div_pow, div_pow]
  have ha : (0 : ℝ) < 1000 ^ N := by positivity
  have hb : (0 : ℝ) < 1000 ^ m' := by positivity
  rw [pow_succ (1000 : ℝ) m', pow_add (1000 : ℝ) N m'] at hc
  rw [lt_div_iff₀ ha]
  have : (1 / 1000 - 1 / 1000 * (999 ^ m' / 1000 ^ m') : ℝ) * 1000 ^ N =
      (1000 ^ N * 1000 ^ m' - 999 ^ m' * 1000 ^ N) / (1000 * 1000 ^ m') := by
    field_simp
  rw [this, div_lt_iff₀ (by positivity)]
  nlinarith

set_option maxRecDepth 200000 in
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
  simp only [Nat.reduceSub]
  exact ⟨⟨rec_le_of_nat 9265 99 (by decide +kernel), rec_gt_of_nat 9264 99 (by decide +kernel)⟩,
    ⟨rec_le_of_nat 7838 499 (by decide +kernel), rec_gt_of_nat 7837 499 (by decide +kernel)⟩,
    ⟨rec_le_of_nat 7364 999 (by decide +kernel), rec_gt_of_nat 7363 999 (by decide +kernel)⟩,
    ⟨rec_le_of_nat 7050 1999 (by decide +kernel), rec_gt_of_nat 7049 1999 (by decide +kernel)⟩,
    ⟨rec_le_of_nat 6912 4999 (by decide +kernel), rec_gt_of_nat 6911 4999 (by decide +kernel)⟩⟩

set_option maxRecDepth 200000 in
/-- **Proposition 10.17(2) at the worked values: what recovery costs.** At `x = δ = 1/1000`, a sequence valid for every
`n` at once that lies below `x` on the clean record at `N` and, after an event at the first draw, by draw `100` (resp.
`2,000`) has `N ≥ 9,265` (resp. `N ≥ 7,050`); the clean record of part 1 needs only `6,905`. -/
theorem recovery_counts (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (hV : AnytimeValid (1 / 1000) U) (N : ℕ)
    (hclean : U N (fun _ => false) < 1 / 1000) (h : ℕ → Bool) (h0 : h 0 = true) (hrest : ∀ i, 0 < i → h i = false) :
    (U 100 h < 1 / 1000 → 9265 ≤ N) ∧ (U 2000 h < 1 / 1000 → 7050 ≤ N) := by
  have hk : ∀ m, 0 < m → evCount h m = 1 := by
    intro m hm
    simp only [evCount]
    rw [Finset.card_eq_one]
    refine ⟨0, Finset.ext fun i => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hi⟩
      by_contra hne
      rw [hrest i (Nat.pos_of_ne_zero hne)] at hi
      exact Bool.noConfusion hi
    · rintro rfl; exact ⟨hm, h0⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with hz | hz
    · exfalso
      subst hz
      have := hV 0 (1 / 1000) (by norm_num) (by norm_num)
      have hc : ∀ r : Fin 0 → Bool, ∃ n ≤ 0, U n (ext r) < 1 / 1000 := fun r =>
        ⟨0, le_rfl, by rw [hU 0 (ext r) (fun _ => false) (fun i hi => absurd hi (Nat.not_lt_zero _))]; exact hclean⟩
      simp only [hc, if_true, recProb, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const,
        Finset.card_univ, Fintype.card_unique, one_smul] at this
      norm_num at this
    · exact hz
  obtain ⟨⟨-, a1⟩, -, -, ⟨-, a4⟩, -⟩ := worked_recovery
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · have := (recovery_price U hU (1 / 1000) (1 / 1000) (by norm_num) (by norm_num) hV N 100 h hclean hr
      ⟨0, hN, by norm_num, h0⟩).2
    rw [hk 100 (by norm_num)] at this
    rw [pow_one] at this
    by_contra hlt
    push Not at hlt
    have h0' : (0 : ℝ) ≤ 1 - 1 / 1000 := by norm_num
    have h1' : (1 : ℝ) - 1 / 1000 ≤ 1 := by norm_num
    have hle : N ≤ 9264 := by omega
    have hmono : (1 - (1 : ℝ) / 1000) ^ 9264 ≤ (1 - 1 / 1000) ^ N := pow_le_pow_of_le_one h0' h1' hle
    exact (this.trans_lt (a1.trans_le hmono)).false
  · have := (recovery_price U hU (1 / 1000) (1 / 1000) (by norm_num) (by norm_num) hV N 2000 h hclean hr
      ⟨0, hN, by norm_num, h0⟩).2
    rw [hk 2000 (by norm_num)] at this
    rw [pow_one] at this
    by_contra hlt
    push Not at hlt
    have h0' : (0 : ℝ) ≤ 1 - 1 / 1000 := by norm_num
    have h1' : (1 : ℝ) - 1 / 1000 ≤ 1 := by norm_num
    have hle : N ≤ 7049 := by omega
    have hmono : (1 - (1 : ℝ) / 1000) ^ 7049 ≤ (1 - 1 / 1000) ^ N := pow_le_pow_of_le_one h0' h1' hle
    exact (this.trans_lt (a4.trans_le hmono)).false

/-- **The uniform mixture after an event at the first draw.** `∫₀¹ q (1 − q)^(m−1) dq = 1/(m(m + 1))` for `m ≥ 1`; so
after an event at the first draw and `m − 1` clean draws the mixture of the likelihood ratios at the rate `x` is
`1/(m(m + 1) x (1 − x)^(m−1))`. -/
theorem mixture_event_first (m : ℕ) (hm : 1 ≤ m) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (∫ q in (0 : ℝ)..1, q * (1 - q) ^ (m - 1)) = 1 / (m * (m + 1)) ∧
    (∫ q in (0 : ℝ)..1, (q / x) * ((1 - q) / (1 - x)) ^ (m - 1)) = 1 / (m * (m + 1) * x * (1 - x) ^ (m - 1)) := by
  have h1 : (∫ q in (0 : ℝ)..1, q * (1 - q) ^ (m - 1)) = 1 / (m * (m + 1)) := by
    have e : (fun q : ℝ => q * (1 - q) ^ (m - 1)) = fun q => (fun u : ℝ => (1 - u) * u ^ (m - 1)) (1 - q) := by
      funext q; beta_reduce; rw [sub_sub_cancel]
    rw [e, intervalIntegral.integral_comp_sub_left (fun u : ℝ => (1 - u) * u ^ (m - 1)) 1, sub_self, sub_zero]
    have e2 : (fun u : ℝ => (1 - u) * u ^ (m - 1)) = fun u => u ^ (m - 1) - u ^ m := by
      funext u
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [e2, intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable _ _)
      ((continuous_pow _).intervalIntegrable _ _), integral_pow, integral_pow]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    field_simp
    ring
  refine ⟨h1, ?_⟩
  have hx' : 0 < 1 - x := by linarith
  have e : (fun q : ℝ => (q / x) * ((1 - q) / (1 - x)) ^ (m - 1)) =
      fun q => (q * (1 - q) ^ (m - 1)) / (x * (1 - x) ^ (m - 1)) := by
    funext q; rw [div_pow]; field_simp
  rw [e, intervalIntegral.integral_div, h1]
  field_simp

set_option maxRecDepth 200000 in
/-- **The uniform mixture's recovery count (`examples/recovery_price.py`, part D).** At `x = u₀ = δ = 1/1000`, the
mixture after an event at the first draw exceeds `1/δ` at `u₀` first at draw `19,776`:
`m(m + 1)(999/1000)^(m−1) < 1` at `m = 19,776` and not at `19,775`; and the pair (`16,618` clean, `19,776` after the
event) meets the price of recovery: `(1 − x)^16618 + x(1 − x)^19775 ≤ δ`. -/
theorem worked_mixture_recovery :
    (19776 * 19777 : ℝ) * (999 / 1000) ^ 19775 < 1 ∧ 1 ≤ (19775 * 19776 : ℝ) * (999 / 1000) ^ 19774 ∧
    (1 - (1 : ℝ) / 1000) ^ 16618 ≤ 1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ 19775 := by
  refine ⟨?_, ?_, rec_le_of_nat 16618 19775 (by decide +kernel)⟩
  · rw [div_pow, mul_div_assoc', div_lt_one (by positivity)]
    exact_mod_cast (by decide +kernel : 19776 * 19777 * 999 ^ 19775 < 1000 ^ 19775)
  · rw [div_pow, mul_div_assoc', one_le_div (by positivity)]
    exact_mod_cast (by decide +kernel : 1000 ^ 19774 ≤ 19775 * 19776 * 999 ^ 19774)

/-- **The uniform mixture's value** after an event at the first draw and `m − 1` clean draws, at the rate `x`:
`1/(m(m + 1) x (1 − x)^(m−1))` (`mixture_event_first`). The mixture's bound rejects the rate `x` when this value
exceeds `1/δ`. -/
def mixEv (m : ℕ) (x : ℝ) : ℝ := 1 / (m * (m + 1) * x * (1 - x) ^ (m - 1))

/-- (helper) `x (1 − x)^n` does not rise on `[1/(n + 1), 1]`. -/
theorem xpow_antitoneOn (n : ℕ) :
    AntitoneOn (fun x : ℝ => x * (1 - x) ^ n) (Set.Icc (1 / ((n : ℝ) + 1)) 1) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * (1 - x) ^ n)
      ((1 - x) ^ n - x * ((n : ℝ) * (1 - x) ^ (n - 1))) x := by
    intro x
    have := (hasDerivAt_id x).mul (((hasDerivAt_id x).const_sub 1).pow n)
    convert this using 1
    · ext y; simp
    · simp; ring
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact (Continuous.continuousOn (by fun_prop))
  · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [(hd x).deriv]
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have hxn : 1 ≤ ((n : ℝ) + 1) * x := by
      rw [div_lt_iff₀ hn1] at hx1; linarith
    rcases n with _ | k
    · simp at hxn; simp; linarith
    · simp only [Nat.add_sub_cancel, pow_succ]
      have hp : 0 ≤ (1 - x) ^ k := pow_nonneg (by linarith) _
      push_cast at hxn ⊢
      have : (1 - x) ^ k * (1 - x) - x * (((k : ℝ) + 1) * (1 - x) ^ k) =
          (1 - x) ^ k * (1 - ((k : ℝ) + 1 + 1) * x) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hp (by linarith)

/-- (helper) The ratio step of `(j + 1)(j + 2) r^j`: it rises from `j` to `j + 1` when `j + 1 ≤ (j + 3) r`. -/
theorem mixSeq_up (r : ℝ) (hr : 0 ≤ r) (j : ℕ) (h : (j : ℝ) + 1 ≤ ((j : ℝ) + 3) * r) :
    ((j : ℝ) + 1) * ((j : ℝ) + 2) * r ^ j ≤ ((j : ℝ) + 1 + 1) * ((j : ℝ) + 1 + 2) * r ^ (j + 1) := by
  have hp : 0 ≤ r ^ j := pow_nonneg hr _
  have e : ((j : ℝ) + 1 + 1) * ((j : ℝ) + 1 + 2) * r ^ (j + 1) - ((j : ℝ) + 1) * ((j : ℝ) + 2) * r ^ j =
      ((j : ℝ) + 2) * r ^ j * (((j : ℝ) + 3) * r - ((j : ℝ) + 1)) := by ring
  have : 0 ≤ ((j : ℝ) + 2) * r ^ j * (((j : ℝ) + 3) * r - ((j : ℝ) + 1)) :=
    mul_nonneg (mul_nonneg (by positivity) hp) (by linarith)
  linarith

/-- (helper) The ratio step falling: when `(j + 3) r ≤ j + 1`. -/
theorem mixSeq_down (r : ℝ) (hr : 0 ≤ r) (j : ℕ) (h : ((j : ℝ) + 3) * r ≤ (j : ℝ) + 1) :
    ((j : ℝ) + 1 + 1) * ((j : ℝ) + 1 + 2) * r ^ (j + 1) ≤ ((j : ℝ) + 1) * ((j : ℝ) + 2) * r ^ j := by
  have hp : 0 ≤ r ^ j := pow_nonneg hr _
  have e : ((j : ℝ) + 1) * ((j : ℝ) + 2) * r ^ j - ((j : ℝ) + 1 + 1) * ((j : ℝ) + 1 + 2) * r ^ (j + 1) =
      ((j : ℝ) + 2) * r ^ j * (((j : ℝ) + 1) - ((j : ℝ) + 3) * r) := by ring
  have : 0 ≤ ((j : ℝ) + 2) * r ^ j * (((j : ℝ) + 1) - ((j : ℝ) + 3) * r) :=
    mul_nonneg (mul_nonneg (by positivity) hp) (by linarith)
  linarith

/-- (helper) `(j + 1)(j + 2) r^j ≥ 1` for every `j ≤ 19774`, given `r = 999/1000` and the value at `19774`. -/
theorem mixSeq_ge_one (r : ℝ) (hr : r = 999 / 1000) (w : 1 ≤ 19775 * 19776 * r ^ 19774) (j : ℕ)
    (hj : j ≤ 19774) : 1 ≤ ((j : ℝ) + 1) * ((j : ℝ) + 2) * r ^ j := by
  have hr0 : 0 ≤ r := by rw [hr]; norm_num
  set f : ℕ → ℝ := fun j => ((j : ℝ) + 1) * ((j : ℝ) + 2) * r ^ j with hf
  have sup : ∀ k, k ≤ 1996 → f k ≤ f (k + 1) := by
    intro k hk
    have hkr : (k : ℝ) ≤ 1996 := by exact_mod_cast hk
    simp only [hf]; push_cast
    exact mixSeq_up r hr0 k (by rw [hr]; linarith)
  have sdown : ∀ k, 1998 ≤ k → f (k + 1) ≤ f k := by
    intro k hk
    have hkr : (1998 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [hf]; push_cast
    exact mixSeq_down r hr0 k (by rw [hr]; linarith)
  have f0 : f 0 = 2 := by simp only [hf]; norm_num
  have fend : 1 ≤ f 19774 := by
    simp only [hf]; push_cast
    have e : ((19774 : ℝ) + 1) * (19774 + 2) = 19775 * 19776 := by norm_num
    rw [e]; exact w
  have up : ∀ k, k ≤ 1997 → 2 ≤ f k := by
    intro k
    induction k with
    | zero => intro _; rw [f0]
    | succ k ih => intro hk; linarith [ih (by omega), sup k (by omega)]
  have down : ∀ d j, j + d = 19774 → 1998 ≤ j → f 19774 ≤ f j := by
    intro d
    induction d with
    | zero => intro j hj _; rw [show j = 19774 by omega]
    | succ d ih => intro j hj hj'; linarith [ih (j + 1) (by omega) (by omega), sdown j hj']
  have hfj : 1 ≤ f j := by
    by_cases hjl : j ≤ 1997
    · linarith [up j hjl]
    · linarith [down (19774 - j) j (by omega) (by omega)]
  simpa only [hf] using hfj

/-- (helper) After an event at the first draw and `n` clean draws, the mixture's value exceeds `1,000` at every rate
`x ∈ [1/1000, 1)` once it does at `1/1000`, when `1/(n + 1) ≤ 1/1000`; `r` stands for `1 − 1/1000`. -/
theorem mixture_rises (n : ℕ) (r : ℝ) (hr : (1 : ℝ) - 1 / 1000 = r) (hn : 1 / ((n : ℝ) + 1) ≤ 1 / 1000)
    (w1 : ((n : ℝ) + 1) * ((n : ℝ) + 2) * r ^ n < 1) (x : ℝ) (hx0 : 1 / 1000 ≤ x) (hx1 : x < 1) :
    1000 < mixEv (n + 1) x := by
  have hx0' : 0 < x := by linarith
  have hx1' : (0 : ℝ) < 1 - x := by linarith
  have hg : 0 < x * (1 - x) ^ n := mul_pos hx0' (pow_pos hx1' n)
  have hmono := xpow_antitoneOn n (a := 1 / 1000) (b := x) ⟨hn, by norm_num⟩ ⟨le_trans hn hx0, hx1.le⟩ hx0
  simp only [hr] at hmono
  simp only [mixEv, Nat.add_sub_cancel]
  push_cast
  generalize (1 - x) ^ n = y at hmono hg ⊢
  generalize r ^ n = z at hmono w1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hD : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) * x * y := by
    have e : ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) * x * y = (((n : ℝ) + 1) * ((n : ℝ) + 2)) * (x * y) := by ring
    rw [e]; exact mul_pos (by positivity) hg
  rw [lt_div_iff₀ hD]
  have e : (1000 : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) * x * y) =
      (((n : ℝ) + 1) * ((n : ℝ) + 2)) * (1000 * (x * y)) := by ring
  rw [e]
  have hc : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
  have h3 : 1000 * (x * y) ≤ z := by linarith
  calc (((n : ℝ) + 1) * ((n : ℝ) + 2)) * (1000 * (x * y)) ≤ (((n : ℝ) + 1) * ((n : ℝ) + 2)) * z :=
        mul_le_mul_of_nonneg_left h3 hc.le
    _ < 1 := by linarith

/-- (helper) Before draw `19,776` the mixture does not reject `1/1000`; `r` stands for `999/1000`. -/
theorem mixture_not_before (r : ℝ) (hr : r = 999 / 1000) (w2 : 1 ≤ 19775 * 19776 * r ^ 19774) (m : ℕ)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 19775) : mixEv m (1 / 1000) ≤ 1000 := by
  have hr' : (1 : ℝ) - 1 / 1000 = r := by rw [hr]; norm_num
  have key := mixSeq_ge_one r hr w2 (m - 1) (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at key
  simp only [mixEv, Nat.add_sub_cancel, hr']
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have e : (1000 : ℝ) * (((j : ℝ) + 1) * ((j : ℝ) + 1 + 1) * (1 / 1000) * r ^ j) =
      ((j : ℝ) + 1) * ((j : ℝ) + 2) * r ^ j := by ring
  rw [e]
  exact key

set_option maxRecDepth 200000 in
/-- **Proposition 10.17(2), the uniform mixture recovers by draw `19,776` and not before.** At `u₀ = δ = 1/1000`,
after an event at the first draw and `19,775` clean draws, the mixture's value exceeds `1/δ = 1,000` at every rate
`x ∈ [u₀, 1)` (it rises with the rate there, `x(1 − x)^19775` falling on `[1/19776, 1]`), so its bound lies below
`u₀`; after an event at the first draw and `m − 1` clean draws with `1 ≤ m ≤ 19,775`, its value at `u₀` is at most
`1,000`, so `u₀` is not rejected and the bound is not below `u₀`. -/
theorem mixture_recovers :
    (∀ x : ℝ, 1 / 1000 ≤ x → x < 1 → 1000 < mixEv 19776 x) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 19775 → mixEv m (1 / 1000) ≤ 1000) := by
  obtain ⟨w1, w2, -⟩ := worked_mixture_recovery
  refine ⟨fun x hx0 hx1 => ?_, fun m hm1 hm2 => mixture_not_before _ rfl w2 m hm1 hm2⟩
  have e : (((19775 : ℕ) : ℝ) + 1) * (((19775 : ℕ) : ℝ) + 2) = 19776 * 19777 := by norm_num
  have w1' : (((19775 : ℕ) : ℝ) + 1) * (((19775 : ℕ) : ℝ) + 2) * (1 - 1 / 1000 : ℝ) ^ 19775 < 1 := by
    rw [e, show (1 - 1 / 1000 : ℝ) = 999 / 1000 by norm_num]; exact w1
  exact mixture_rises 19775 _ rfl (by norm_num) w1' x hx0 hx1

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

/-- (helper) Counting seats by their index. -/
theorem card_fin_Ico {N a b : ℕ} (hb : b ≤ N) :
    (Finset.univ.filter fun s : Fin N => a ≤ (s : ℕ) ∧ (s : ℕ) < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun s _ => (s : ℕ)) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simpa using hs
  · intro s _ t _ h; exact Fin.ext h
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    exact ⟨⟨i, by omega⟩, by simp [hi.1, hi.2], rfl⟩

/-- (helper) Counting seats by a predicate that picks an interval of indices. -/
theorem card_fin_iff {N : ℕ} (a b : ℕ) (P : Fin N → Prop) [DecidablePred P]
    (hP : ∀ s : Fin N, P s ↔ a ≤ (s : ℕ) ∧ (s : ℕ) < b) (hb : b ≤ N) : (Finset.univ.filter P).card = b - a := by
  have : Finset.univ.filter P = Finset.univ.filter (fun s : Fin N => a ≤ (s : ℕ) ∧ (s : ℕ) < b) :=
    Finset.filter_congr (fun s _ => hP s)
  rw [this, card_fin_Ico hb]

/-- (helper) Installations with the same verdicts give every record the same law. -/
theorem recordLaw_congr {N n : ℕ} (I J : Installation N) (h : ∀ s, verdict I s = verdict J s)
    (rec : Fin n → Fin N × Bool) : recordLaw I rec = recordLaw J rec := by
  simp only [recordLaw, h]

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
  classical
  set pass : Fin N → Bool := fun s => decide ((s : ℕ) < H + A)
  let I₁ : Installation N := ⟨Finset.univ.filter fun s => H ≤ (s : ℕ) ∧ (s : ℕ) < H + Q, pass, pass⟩
  let I₂ : Installation N := ⟨Finset.univ.filter fun s => H + A ≤ (s : ℕ) ∧ (s : ℕ) < H + A + Q, pass, pass⟩
  have hv : ∀ s, verdict I₁ s = verdict I₂ s := fun s => by simp [verdict, I₁, I₂, pass]
  have c1 : I₁.adv.card = Q := by
    simp only [I₁]; rw [card_fin_Ico (by omega)]; omega
  have c2 : I₂.adv.card = Q := by
    simp only [I₂]; rw [card_fin_Ico (by omega)]; omega
  have hs1 : honestShare I₁ = (H : ℝ) / N := by
    simp only [honestShare, I₁, pass, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    congr 2
    rw [card_fin_iff 0 H _ (fun s => by constructor <;> intro h <;> omega) (by omega)]
    omega
  have ha1 : advShare I₁ = (A : ℝ) / N := by
    simp only [advShare, I₁, pass, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    congr 2
    rw [card_fin_iff H (H + A) _ (fun s => by constructor <;> intro h <;> omega) (by omega)]
    omega
  have hs2 : honestShare I₂ = ((H + A : ℕ) : ℝ) / N := by
    simp only [honestShare, I₂, pass, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    congr 2
    rw [card_fin_iff 0 (H + A) _ (fun s => by constructor <;> intro h <;> omega) (by omega)]
    omega
  have ha2 : advShare I₂ = 0 := by
    simp only [advShare, I₂, pass, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    rw [div_eq_zero_iff]; left
    norm_cast
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _; omega
  refine ⟨I₁, I₂, c1.le, c2.le, hs1, ha1, hs2, ha2, hv, fun n rec => recordLaw_congr I₁ I₂ hv rec, ?_⟩
  intro n plan hplan
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e : certifyChance I₁ plan = certifyChance I₂ plan := by
    simp only [certifyChance, recordLaw_congr I₁ I₂ hv]
  rw [e]
  refine hplan I₂ ?_ (hs2 ▸ hx)
  rw [c2, div_mul_cancel₀ _ hNr.ne']

/-- **Proposition 10.17(5), a promise at an honest value needs `h + q̄ < x`.** With `N > 0` seats, honest value
`h = H/N`, share `q̄ = Q/N`, `H + 2Q ≤ N` and `h + q̄ > x`, there is an installation in which the honest seats contribute
`h`, the adversary holds `Q` seats and passes every plant they grade, and every plan valid for a bound at or below `x`
on `π⁰₁` at level `δ` certifies (renews) with chance at most `δ`. -/
theorem promise_needs_margin (N H Q : ℕ) (hN : 0 < N) (hfit : H + 2 * Q ≤ N) (x δ : ℝ)
    (hx : x < ((H + Q : ℕ) : ℝ) / N) :
    ∃ I : Installation N, I.adv.card ≤ Q ∧ honestShare I = (H : ℝ) / N ∧ advShare I = (Q : ℝ) / N ∧
      ∀ n (plan : (Fin n → Fin N × Bool) → ℝ), ValidPlan ((Q : ℝ) / N) x δ plan → certifyChance I plan ≤ δ := by
  obtain ⟨I₁, -, c1, -, hs1, ha1, -, -, -, -, hval⟩ := honest_not_identified N H Q Q hN le_rfl (by omega) x δ hx
  exact ⟨I₁, c1, hs1, ha1, hval⟩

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
    recordLaw I rec = wRecordLaw (fun _ => 1 / (N : ℝ)) I rec := by rfl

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
  let I₁ : Installation 5 := ⟨{1, 2}, passFive, passFive⟩
  let I₂ : Installation 5 := ⟨{2, 3}, passFive, passFive⟩
  have hv : ∀ s, verdict I₁ s = verdict I₂ s := by decide
  have hlaw : ∀ n (rec : Fin n → Fin 5 × Bool), wRecordLaw (wFive h a qbar) I₁ rec = wRecordLaw (wFive h a qbar) I₂ rec :=
    fun n rec => by simp only [wRecordLaw, hv]
  have f1 : Finset.univ.filter (fun s : Fin 5 => s ∉ I₁.adv ∧ I₁.honestPass s = true) = {0} := by decide
  have f2 : Finset.univ.filter (fun s : Fin 5 => s ∈ I₁.adv ∧ I₁.conduct s = true) = {1} := by decide
  have f3 : Finset.univ.filter (fun s : Fin 5 => s ∉ I₂.adv ∧ I₂.honestPass s = true) = {0, 1} := by decide
  have f4 : Finset.univ.filter (fun s : Fin 5 => s ∈ I₂.adv ∧ I₂.conduct s = true) = ∅ := by decide
  have a1 : wAdvWeight (wFive h a qbar) I₁ = qbar := by
    simp only [wAdvWeight, I₁, wFive]
    rw [Finset.sum_pair (by decide)]
    simp
  have a2 : wAdvWeight (wFive h a qbar) I₂ = qbar := by
    simp only [wAdvWeight, I₂, wFive]
    rw [Finset.sum_pair (by decide)]
    simp
  have hs2 : wHonestShare (wFive h a qbar) I₂ = h + a := by
    simp only [wHonestShare, f3]
    rw [Finset.sum_pair (by decide)]
    simp [wFive]
  refine ⟨wFive h a qbar, ?_, ?_, I₁, I₂, a1.le, a2.le, ?_, ?_, hs2, ?_, hv, hlaw, ?_⟩
  · intro s
    fin_cases s <;> simp [wFive] <;> linarith
  · simp [wFive, Fin.sum_univ_five]; ring
  · simp only [wHonestShare, f1, Finset.sum_singleton]; simp [wFive]
  · simp only [wAdvShare, f2, Finset.sum_singleton]; simp [wFive]
  · simp only [wAdvShare, f4, Finset.sum_empty]
  · intro n plan hplan
    have e : wCertifyChance (wFive h a qbar) I₁ plan = wCertifyChance (wFive h a qbar) I₂ plan := by
      simp only [wCertifyChance, hlaw]
    rw [e]
    exact hplan I₂ a2.le (hs2 ▸ hx)

/-- **Proposition 10.17(5), a promise at an honest value needs `h + q̄ < x`, for real values.** With seats drawn with
chances, `h ≥ 0`, `q̄ ≥ 0`, `h + 2q̄ ≤ 1` and `h + q̄ > x`, there are draw chances and an installation in which the
honest seats contribute `h`, the adversary holds a share `q̄` of the draws and passes every plant its seats grade, and
every plan valid for a bound at or below `x` on `π⁰₁` certifies (renews) with chance at most `δ`. -/
theorem promise_needs_margin_real (h qbar x δ : ℝ) (hh : 0 ≤ h) (hq : 0 ≤ qbar) (hfit : h + 2 * qbar ≤ 1)
    (hx : x < h + qbar) :
    ∃ w : Fin 5 → ℝ, (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 ∧ ∃ I : Installation 5,
      wAdvWeight w I ≤ qbar ∧ wHonestShare w I = h ∧ wAdvShare w I = qbar ∧
      ∀ n (plan : (Fin n → Fin 5 × Bool) → ℝ), ValidPlanW w qbar x δ plan → wCertifyChance w I plan ≤ δ := by
  obtain ⟨w, hw0, hw1, I₁, -, c1, -, hs1, ha1, -, -, -, -, hval⟩ :=
    honest_not_identified_real h qbar qbar x δ hh hq le_rfl (by linarith) hx
  exact ⟨w, hw0, hw1, I₁, c1, hs1, ha1, hval⟩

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
  have cA : instA.adv.card = 6 := by decide
  have cB : instB.adv.card = 6 := by decide
  have hv : ∀ s, verdict instA s = verdict instB s := by decide
  have hA : (Finset.univ.filter fun s : Fin 100 => s ∉ instA.adv ∧ instA.honestPass s = true).card = 5 := by decide
  have aA : (Finset.univ.filter fun s : Fin 100 => s ∈ instA.adv ∧ instA.conduct s = true).card = 5 := by decide
  have hB : (Finset.univ.filter fun s : Fin 100 => s ∉ instB.adv ∧ instB.honestPass s = true).card = 10 := by decide
  have aB : (Finset.univ.filter fun s : Fin 100 => s ∈ instB.adv ∧ instB.conduct s = true).card = 0 := by decide
  have sB : honestShare instB = 1 / 10 := by rw [honestShare, hB]; norm_num
  refine ⟨cA, cB, hv, by rw [honestShare, hA]; norm_num, by rw [advShare, aA]; norm_num, sB,
    by rw [advShare, aB]; norm_num, by norm_num, ?_⟩
  intro n plan hplan
  have e : certifyChance instA plan = certifyChance instB plan := by
    simp only [certifyChance, recordLaw_congr instA instB hv]
  rw [e]
  exact hplan instB (by rw [cB]; norm_num) (by rw [sB]; norm_num)

/-! The binomial chance `binCdf` and its machinery are `Veil.Final`'s (release 28), exported here. -/
export Veil.Final (binCdf binBelow binTerm_succ binBelow_succ binBelow_mono binAcc binAcc_step binAcc_eq
  binCdf_eq_binAcc binCdf_lt_of_nat binCdf_ge_of_nat)

/-- (helper) `binCdf` is `binBelow` one further. -/
theorem binCdf_eq (n k : ℕ) (v : ℝ) : binCdf n k v = binBelow n (k + 1) v := by
  unfold binCdf; rfl

/-- (helper) The binomial chance with no trials. -/
theorem binBelow_zero (m : ℕ) (v : ℝ) (hm : 0 < m) : binBelow 0 m v = 1 := by
  unfold binBelow
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp [Nat.choose_eq_zero_of_lt]

/-- (helper) Terms are nonnegative on `[0, 1]`. -/
theorem binBelow_nonneg (n m : ℕ) (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) : 0 ≤ binBelow n m v := by
  unfold binBelow
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv.1 _)) (pow_nonneg (by linarith [hv.2]) _)

/-- **The renewal chance of a plan grading `k` more plants and renewing on at most `c` passes**, when, given the past
`hist` (the verdicts so far), the next plant is passed with chance `p hist`. -/
def renewChance (p : List Bool → ℝ) : ℕ → ℕ → List Bool → ℝ
  | 0, _, _ => 1
  | k + 1, 0, hist => (1 - p hist) * renewChance p k 0 (hist ++ [false])
  | k + 1, c + 1, hist =>
      p hist * renewChance p k c (hist ++ [true]) + (1 - p hist) * renewChance p k (c + 1) (hist ++ [false])

/-- (helper) The binomial recursion behind `renewChance` with a constant chance. -/
theorem binCdf_succ (k c : ℕ) (v : ℝ) :
    binCdf (k + 1) 0 v = (1 - v) * binCdf k 0 v ∧
    binCdf (k + 1) (c + 1) v = v * binCdf k c v + (1 - v) * binCdf k (c + 1) v := by
  simp only [binCdf_eq]
  refine ⟨?_, ?_⟩
  · rw [binBelow_succ]; simp [binBelow]
  · rw [binBelow_succ]; ring

/-- **Proposition 10.17(5b), renewal against every conduct.** Let a plan grade `n` plants once and renew on at most
`c` passes. If, given the past, a plant is passed with chance `hon + adv`, at most `h` through an honest seat
(`0 ≤ hon ≤ h`) and at most `q̄` through one of the adversary's (`0 ≤ adv ≤ q̄`), with `h + q̄ ≤ 1`, the plan renews
with chance at least `P(Bin(n, h + q̄) ≤ c)`, whatever the adversary's seats do; with equality when the chance is
`h + q̄` at every step. -/
theorem renew_ge_binom (hon adv : List Bool → ℝ) (h qbar : ℝ) (hh : ∀ s, 0 ≤ hon s ∧ hon s ≤ h)
    (hq : ∀ s, 0 ≤ adv s ∧ adv s ≤ qbar) (hhq : h + qbar ≤ 1) (n c : ℕ) :
    binCdf n c (h + qbar) ≤ renewChance (fun s => hon s + adv s) n c [] ∧
    renewChance (fun _ => h + qbar) n c [] = binCdf n c (h + qbar) := by
  set v := h + qbar
  have hv0 : 0 ≤ v := by
    have := hh []; have := hq []; simp only [v]; linarith
  have hv : 0 ≤ v ∧ v ≤ 1 := ⟨hv0, hhq⟩
  have hb0 : ∀ k c, 0 ≤ binCdf k c v := fun k c => by rw [binCdf_eq]; exact binBelow_nonneg _ _ _ hv
  have hbm : ∀ k c, binCdf k c v ≤ binCdf k (c + 1) v := fun k c => by
    rw [binCdf_eq, binCdf_eq]; exact binBelow_mono _ _ _ hv
  have key : ∀ k c hist, binCdf k c v ≤ renewChance (fun s => hon s + adv s) k c hist := by
    intro k
    induction k with
    | zero =>
      intro c hist
      rw [binCdf_eq, binBelow_zero _ _ (Nat.succ_pos _)]
      simp [renewChance]
    | succ k ih =>
      intro c hist
      have hp0 : 0 ≤ hon hist + adv hist := by linarith [hh hist, hq hist]
      have hp1 : hon hist + adv hist ≤ v := by simp only [v]; linarith [(hh hist).2, (hq hist).2]
      rcases c with _ | c
      · rw [(binCdf_succ k 0 v).1]
        simp only [renewChance]
        have := ih 0 (hist ++ [false])
        have := hb0 k 0
        nlinarith
      · rw [(binCdf_succ k c v).2]
        simp only [renewChance]
        have hA := ih c (hist ++ [true])
        have hB := ih (c + 1) (hist ++ [false])
        have hm := hbm k c
        have := hb0 k c
        nlinarith [mul_le_mul_of_nonneg_left hA hp0,
          mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ 1 - (hon hist + adv hist))]
  have keq : ∀ k c hist, renewChance (fun _ => v) k c hist = binCdf k c v := by
    intro k
    induction k with
    | zero =>
      intro c hist
      rw [binCdf_eq, binBelow_zero _ _ (Nat.succ_pos _)]
      simp [renewChance]
    | succ k ih =>
      intro c hist
      rcases c with _ | c
      · rw [(binCdf_succ k 0 v).1]; simp only [renewChance, ih]
      · rw [(binCdf_succ k c v).2]; simp only [renewChance, ih]
  exact ⟨key n c [], keq n c []⟩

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
  have e1 : (1 / 20 : ℝ) + 6 / 100 = 11 / 100 := by norm_num
  have l1 : 2752 / 10 ^ 12 ≤ binCdf 1080 63 (11 / 100) :=
    binCdf_ge_of_nat 1080 63 11 89 2752 (10 ^ 12) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  have u1 : binCdf 1080 63 (11 / 100) < 2753 / 10 ^ 12 :=
    binCdf_lt_of_nat 1080 63 11 89 2753 (10 ^ 12) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  have l2 : 9000065 / 10 ^ 7 ≤ binCdf 12384 1029 (2 / 25) :=
    binCdf_ge_of_nat 12384 1029 2 23 9000065 (10 ^ 7) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  refine ⟨?_, l1, u1, ?_, by norm_num, by norm_num⟩
  · have := (renew_ge_binom (fun _ => 0) (fun _ => 0) (1 / 20) (6 / 100) (fun _ => by norm_num)
      (fun _ => by norm_num) (by norm_num) 1080 63).2
    rw [this, e1]
  · intro hon adv hh hq
    have := (renew_ge_binom hon adv (1 / 50) (6 / 100) hh hq (by norm_num) 12384 1029).1
    rw [show (1 / 50 : ℝ) + 6 / 100 = 2 / 25 by norm_num] at this
    linarith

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
/-- (helper) The box is compact. -/
theorem planBox_compact (D : ι → ℝ) : IsCompact (planBox D) := by
  have : planBox D = Set.Icc 0 D := by
    ext e
    simp only [planBox, Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
    exact ⟨fun h => ⟨fun p => (h p).1, fun p => (h p).2⟩, fun h p => ⟨h.1 p, h.2 p⟩⟩
  rw [this]
  exact isCompact_Icc

omit [Fintype ι] in
/-- (helper) The box is convex. -/
theorem planBox_convex (D : ι → ℝ) : Convex ℝ (planBox D) := by
  intro e he f hf a b ha hb hab p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨he0, he1⟩ := he p
  obtain ⟨hf0, hf1⟩ := hf p
  constructor
  · positivity
  · nlinarith

/-- (helper) A hazard convex and finite on `ℝⁿ` is continuous. -/
theorem hazard_continuous (H : (ι → ℝ) → ℝ) (hH : ConvexOn ℝ Set.univ H) : Continuous H :=
  hH.locallyLipschitz.continuous

omit [Fintype ι] in
/-- (helper) Least of `H` over a compact set where it is attained, as an infimum. -/
theorem sInf_eq_of_isMinOn (H : (ι → ℝ) → ℝ) (K : Set (ι → ℝ)) (e : ι → ℝ) (he : e ∈ K) (hmin : IsMinOn H K e) :
    sInf (H '' K) = H e := by
  refine le_antisymm (csInf_le ⟨H e, ?_⟩ ⟨e, he, rfl⟩) (le_csInf ⟨H e, e, he, rfl⟩ ?_)
  · rintro _ ⟨f, hf, rfl⟩; exact hmin hf
  · rintro _ ⟨f, hf, rfl⟩; exact hmin hf

omit [Fintype ι] in
/-- **Proposition 10.21(b), the most welfare on the box is attained.** `W` upper semicontinuous on the box `0 ≤ e ≤ D`,
`D ≥ 0`: some plan `ē` has `W e ≤ W ē = w̄` for every plan `e` of the box. -/
theorem welfare_max_exists (W : (ι → ℝ) → ℝ) (D : ι → ℝ) (hD : ∀ p, 0 ≤ D p)
    (hW : UpperSemicontinuousOn W (planBox D)) : ∃ ebar ∈ planBox D, ∀ e ∈ planBox D, W e ≤ W ebar := by
  obtain ⟨e, he, hmax⟩ := hW.exists_isMaxOn ⟨0, fun p => ⟨le_rfl, hD p⟩⟩ (planBox_compact D)
  exact ⟨e, he, fun f hf => hmax hf⟩

/-- **Proposition 10.21(b), the least hazard under the welfare constraint exists.** With `H` convex and finite on
`ℝⁿ` and `W` upper semicontinuous on the box, for every `w` at most the welfare of some plan of the box (`w ≤ w̄`),
some plan `e` of the box with `W e ≥ w` has the least hazard among them, and `H*_W(w) = H(e)`. -/
theorem welfare_least_exists (H W : (ι → ℝ) → ℝ) (D : ι → ℝ) (hH : ConvexOn ℝ Set.univ H)
    (hW : UpperSemicontinuousOn W (planBox D)) (w : ℝ) (hw : ∃ e ∈ planBox D, w ≤ W e) :
    ∃ e ∈ planBox D, w ≤ W e ∧ (∀ f ∈ planBox D, w ≤ W f → H e ≤ H f) ∧ welfareLeast H W D w = H e := by
  have hK : IsCompact {e | e ∈ planBox D ∧ w ≤ W e} := hW.isCompact_inter_preimage_Ici (planBox_compact D) w
  obtain ⟨e0, he0, hw0⟩ := hw
  obtain ⟨e, he, hmin⟩ := hK.exists_isMinOn ⟨e0, he0, hw0⟩ (hazard_continuous H hH).continuousOn
  refine ⟨e, he.1, he.2, fun f hf hwf => hmin ⟨hf, hwf⟩, ?_⟩
  exact sInf_eq_of_isMinOn H _ e he hmin

/-- **Proposition 10.21(b), `H*_W` is nondecreasing.** For `w₁ ≤ w₂ ≤ w̄`, `H*_W(w₁) ≤ H*_W(w₂)`. -/
theorem welfareLeast_mono (H W : (ι → ℝ) → ℝ) (D : ι → ℝ) (hH : ConvexOn ℝ Set.univ H)
    (hW : UpperSemicontinuousOn W (planBox D)) (w₁ w₂ : ℝ) (h12 : w₁ ≤ w₂) (hw : ∃ e ∈ planBox D, w₂ ≤ W e) :
    welfareLeast H W D w₁ ≤ welfareLeast H W D w₂ := by
  obtain ⟨e₁, -, -, hmin₁, he₁⟩ := welfare_least_exists H W D hH hW w₁
    (let ⟨e, he, hwe⟩ := hw; ⟨e, he, le_trans h12 hwe⟩)
  obtain ⟨e₂, he₂, hw₂, -, he₂'⟩ := welfare_least_exists H W D hH hW w₂ hw
  rw [he₁, he₂']
  exact hmin₁ e₂ he₂ (le_trans h12 hw₂)

/-- **Proposition 10.21(b), `H*_W` is convex where `W` is concave**, on the levels `w ≤ w̄` that some plan meets. -/
theorem welfareLeast_convex (H W : (ι → ℝ) → ℝ) (D : ι → ℝ) (hH : ConvexOn ℝ Set.univ H)
    (hW : UpperSemicontinuousOn W (planBox D)) (hWc : ConcaveOn ℝ (planBox D) W) :
    ConvexOn ℝ {w | ∃ e ∈ planBox D, w ≤ W e} (welfareLeast H W D) := by
  refine ⟨?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    obtain ⟨e₁, he₁, h₁⟩ := hw₁
    obtain ⟨e₂, he₂, h₂⟩ := hw₂
    refine ⟨a • e₁ + b • e₂, planBox_convex D he₁ he₂ ha hb hab, ?_⟩
    have := hWc.2 he₁ he₂ ha hb hab
    simp only [smul_eq_mul] at this ⊢
    nlinarith
  · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    obtain ⟨e₁, he₁, hw₁', -, hv₁⟩ := welfare_least_exists H W D hH hW w₁ hw₁
    obtain ⟨e₂, he₂, hw₂', -, hv₂⟩ := welfare_least_exists H W D hH hW w₂ hw₂
    have hmix := planBox_convex D he₁ he₂ ha hb hab
    have hWm := hWc.2 he₁ he₂ ha hb hab
    have hlev : a • w₁ + b • w₂ ≤ W (a • e₁ + b • e₂) := by
      simp only [smul_eq_mul] at hWm ⊢; nlinarith
    obtain ⟨e, -, -, hmin, hv⟩ := welfare_least_exists H W D hH hW (a • w₁ + b • w₂) ⟨_, hmix, hlev⟩
    rw [hv, hv₁, hv₂]
    exact le_trans (hmin _ hmix hlev) (hH.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

/-- **Proposition 10.21(b), the frontier.** With `H` convex and finite on `ℝⁿ`, `W` upper semicontinuous on the box
and `D ≥ 0`: a least plan `e*` of most welfare `w* = W e*` among the least plans exists; `H*_W(w) = H*` for `w ≤ w*`,
and `H*_W(w) > H*` for `w* < w ≤ w̄` (levels some plan meets). -/
theorem welfare_frontier_usc (H W : (ι → ℝ) → ℝ) (D : ι → ℝ) (hD : ∀ p, 0 ≤ D p) (hH : ConvexOn ℝ Set.univ H)
    (hW : UpperSemicontinuousOn W (planBox D)) :
    ∃ estar ∈ planBox D, IsMinOn H (planBox D) estar ∧
      (∀ e ∈ planBox D, IsMinOn H (planBox D) e → W e ≤ W estar) ∧
      (∀ w, w ≤ W estar → welfareLeast H W D w = leastHazardBox H D) ∧
      (∀ w, W estar < w → (∃ e ∈ planBox D, w ≤ W e) → leastHazardBox H D < welfareLeast H W D w) := by
  have hcpt := planBox_compact D
  obtain ⟨e0, he0, hmin0⟩ := hcpt.exists_isMinOn ⟨0, fun p => ⟨le_rfl, hD p⟩⟩ (hazard_continuous H hH).continuousOn
  set L := {e | e ∈ planBox D ∧ H e ≤ H e0}
  have hL : IsCompact L :=
    hcpt.inter_right (isClosed_le (hazard_continuous H hH) continuous_const : IsClosed {e | H e ≤ H e0})
  have hWL : UpperSemicontinuousOn W L := hW.mono fun e he => he.1
  obtain ⟨es, hes, hmax⟩ := hWL.exists_isMaxOn (show L.Nonempty from ⟨e0, he0, le_rfl⟩) hL
  have hesmin : IsMinOn H (planBox D) es := fun f hf => le_trans hes.2 (hmin0 hf)
  have hHstar : leastHazardBox H D = H e0 := sInf_eq_of_isMinOn H _ e0 he0 hmin0
  refine ⟨es, hes.1, hesmin, fun e he hmin => hmax (show e ∈ L from ⟨he, hmin he0⟩), ?_, ?_⟩
  · intro w hw
    obtain ⟨e, he, -, hle, hv⟩ := welfare_least_exists H W D hH hW w ⟨es, hes.1, hw⟩
    rw [hv, hHstar]
    exact le_antisymm (le_trans (hle es hes.1 hw) hes.2) (hmin0 he)
  · intro w hw hfeas
    obtain ⟨e, he, hwe, -, hv⟩ := welfare_least_exists H W D hH hW w hfeas
    rw [hv, hHstar]
    by_contra hc
    push Not at hc
    have hmine : H e ≤ H e0 := hc
    have h2 : W e ≤ W es := hmax (show e ∈ L from ⟨he, hmine⟩)
    linarith

end Welfare

/-- **Proposition 10.21(b), concavity alone does not give a least plan.** On `[0, 1]` with `H(e) = e`, `W(0) = 0` and
`W(e) = 1` for `e > 0`: `W` is concave on `[0, 1]`, the plans with `W ≥ 1` are `(0, 1]`, and `H` has no least value
on them. -/
theorem welfare_concave_not_enough :
    let W : ℝ → ℝ := fun e => if e = 0 then 0 else 1
    ConcaveOn ℝ (Set.Icc 0 1) W ∧ {e ∈ Set.Icc (0 : ℝ) 1 | 1 ≤ W e} = Set.Ioc 0 1 ∧
      ¬ ∃ e ∈ Set.Icc (0 : ℝ) 1, 1 ≤ W e ∧ ∀ f ∈ Set.Icc (0 : ℝ) 1, 1 ≤ W f → e ≤ f := by
  intro W
  refine ⟨⟨convex_Icc 0 1, ?_⟩, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [W, smul_eq_mul]
    by_cases hm : a * x + b * y = 0
    · have hax : a * x = 0 := by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
      have hby : b * y = 0 := by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
      rw [if_pos hm]
      have h1 : a * (if x = 0 then (0 : ℝ) else 1) = 0 := by
        rcases mul_eq_zero.mp hax with h | h
        · rw [h, zero_mul]
        · rw [if_pos h, mul_zero]
      have h2 : b * (if y = 0 then (0 : ℝ) else 1) = 0 := by
        rcases mul_eq_zero.mp hby with h | h
        · rw [h, zero_mul]
        · rw [if_pos h, mul_zero]
      linarith
    · rw [if_neg hm]
      have h1 : a * (if x = 0 then (0 : ℝ) else 1) ≤ a := by split_ifs <;> nlinarith
      have h2 : b * (if y = 0 then (0 : ℝ) else 1) ≤ b := by split_ifs <;> nlinarith
      linarith
  · ext e
    simp only [Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Ioc, W]
    constructor
    · rintro ⟨⟨h0, h1⟩, hw⟩
      split_ifs at hw with he
      · norm_num at hw
      · exact ⟨lt_of_le_of_ne h0 (Ne.symm he), h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0.le, h1⟩, by rw [if_neg h0.ne']⟩
  · rintro ⟨e, ⟨he0, he1⟩, hw, hmin⟩
    have hpos : 0 < e := by
      rcases he0.lt_or_eq with h | h
      · exact h
      · simp only [W, ← h, if_true] at hw; norm_num at hw
    have := hmin (e / 2) ⟨by linarith, by linarith⟩ (by simp only [W]; rw [if_neg (by linarith)])
    linarith

end

end Veil.Guarantee3
