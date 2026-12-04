/-
veil: what must be measured, and how (Appendix D). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Records_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Probability follows the package: one round given what the controller has observed is a finite set of outcomes with
explicit weights (`Ω`, `P`); over time, histories of a process on a finite alphabet (newest outcome first), with
`Veil.Removal`'s `raceReach`, `expTotal`, `firstHarm`, `catchesAlong`. The certified hazard is
`Veil.hazard m c u e = c·Top_m(e) + Σ_p u p·e p` (`Veil.Round`).
Contents: Proposition D.1 for one round; its worked numbers; Proposition D.2 on the tree and its comparison of levels;
the inputs that move a decision (full service, the least number of authorizers, the removal chance needed); the devices
that cut what must be measured (inclusion, extremes, pooling, the zero-failure case of the sequential test, the
decision's own rate) and their counts; the rounds of a pool that certify an event of the pool's round. Hoeffding's
inequality (item 3) is stated in mathlib's measure-theoretic form, which mathlib proves; the rest uses finite weights.
Not stated here: Proposition D.1 with Corollary 5.1 over the ledger (`Veil.Measured` states its second form), item 1's
blind-round bound, item 4's test under its null, and Proposition D.3. The blind read changed one premise:
`removal_without_premise` asks the expected number of blind rounds to be at most `T·s̄`, which the paper's premise
gives, in place of a bound given the tree's whole history.
-/
import Veil.Round
import Veil.Guarantee

open scoped BigOperators

namespace Veil.Records

open Veil

noncomputable section

/-! ## Proposition D.1 (the ledger needs no premise on foresight) -/

section OneRound

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- (helper) A set of at most `m` parties holds at most `Top_m` of a nonnegative allocation, for `m ≤ n`. -/
theorem sum_le_topSum (m : ℕ) (e : ι → ℝ) (A : Finset ι) (hm : m ≤ Fintype.card ι) (hA : A.card ≤ m)
    (he : ∀ p, 0 ≤ e p) : ∑ p ∈ A, e p ≤ topSum m e := by
  obtain ⟨B, hAB, -, hB⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A) hA
    (by rw [Finset.card_univ]; exact hm)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hAB (fun p _ _ => he p)).trans (le_topSum m e B hB)

/-- (helper) `foresight_cover` with `γ ≥ 0` given and with no premise `att ≥ 0`: in each outcome the adversary's
parties add at most `γ·Top_m(e)` times the escape bound of the round's state (`1` if blind, `ρ^k` if not), and the
average of that bound is at most `ρ^k + (1 − ρ^k)·s̄`. -/
theorem cover_core (m k : ℕ) (γ ρ sbar pS own : ℝ) (P : Ω → ℝ) (blind : Ω → Bool) (A : Ω → Finset ι)
    (att esc hm : Ω → ι → ℝ) (pass : Ω → ι → Fin k → ℝ) (u e : ι → ℝ)
    (hm_le : m ≤ Fintype.card ι) (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (hs : ∑ ω, P ω * (if blind ω then 1 else 0) ≤ sbar)
    (hγ : 0 ≤ γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (he : ∀ p, 0 ≤ e p)
    (hA : ∀ ω, (A ω).card ≤ m) (hatt1 : ∀ ω p, att ω p ≤ 1)
    (hesc0 : ∀ ω p, 0 ≤ esc ω p) (hesc1 : ∀ ω p, esc ω p ≤ 1)
    (hpass0 : ∀ ω p i, 0 ≤ pass ω p i) (hpass : ∀ ω p i, blind ω = false → pass ω p i ≤ ρ)
    (hdraw : ∀ ω p, blind ω = false → esc ω p ≤ ∏ i, pass ω p i)
    (hhm0 : ∀ ω p, 0 ≤ hm ω p) (hhm : ∀ ω p, hm ω p ≤ γ * e p)
    (hown : own ≤ ∑ p, u p * e p)
    (hS : pS ≤ ∑ ω, P ω * ∑ p ∈ A ω, att ω p * esc ω p * hm ω p + own) :
    pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρ ^ k)) u e := by
  have hT0 : 0 ≤ topSum m e := by
    have h := sum_le_topSum m e ∅ hm_le (by simp) he
    simpa using h
  have hρk0 : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
  have hρk1 : ρ ^ k ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hω : ∀ ω, ∑ p ∈ A ω, att ω p * esc ω p * hm ω p ≤ (if blind ω then 1 else ρ ^ k) * (γ * topSum m e) := by
    intro ω
    have hc : ∀ p, esc ω p ≤ (if blind ω then 1 else ρ ^ k) := by
      intro p
      cases hb : blind ω with
      | true => simpa using hesc1 ω p
      | false =>
        have h1 : ∏ i, pass ω p i ≤ ∏ _i : Fin k, ρ :=
          Finset.prod_le_prod₀ (fun i _ => hpass0 ω p i) (fun i _ => hpass ω p i hb)
        have h2 : ∏ _i : Fin k, ρ = ρ ^ k := by simp
        have h3 := hdraw ω p hb
        simp only [Bool.false_eq_true, ite_false]
        linarith
    have hc0 : (0 : ℝ) ≤ (if blind ω then 1 else ρ ^ k) := by
      split_ifs
      · exact zero_le_one
      · exact hρk0
    calc ∑ p ∈ A ω, att ω p * esc ω p * hm ω p
        ≤ ∑ p ∈ A ω, (if blind ω then 1 else ρ ^ k) * (γ * e p) := by
          apply Finset.sum_le_sum
          intro p _
          calc att ω p * esc ω p * hm ω p = att ω p * (esc ω p * hm ω p) := by ring
            _ ≤ 1 * (esc ω p * hm ω p) :=
                mul_le_mul_of_nonneg_right (hatt1 ω p) (mul_nonneg (hesc0 ω p) (hhm0 ω p))
            _ = esc ω p * hm ω p := one_mul _
            _ ≤ esc ω p * (γ * e p) := mul_le_mul_of_nonneg_left (hhm ω p) (hesc0 ω p)
            _ ≤ (if blind ω then 1 else ρ ^ k) * (γ * e p) :=
                mul_le_mul_of_nonneg_right (hc p) (mul_nonneg hγ (he p))
      _ = (if blind ω then 1 else ρ ^ k) * (γ * ∑ p ∈ A ω, e p) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (if blind ω then 1 else ρ ^ k) * (γ * topSum m e) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sum_le_topSum m e (A ω) hm_le (hA ω) he) hγ) hc0
  have hsumc : ∑ ω, P ω * (if blind ω then 1 else ρ ^ k) =
      ρ ^ k + (1 - ρ ^ k) * ∑ ω, P ω * (if blind ω then 1 else 0) := by
    have h1 : ∀ ω, P ω * (if blind ω then 1 else ρ ^ k) =
        ρ ^ k * P ω + (1 - ρ ^ k) * (P ω * (if blind ω then 1 else 0)) := by
      intro ω
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun ω _ => h1 ω), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hP1, mul_one]
  have hmain : ∑ ω, P ω * ∑ p ∈ A ω, att ω p * esc ω p * hm ω p ≤
      (ρ ^ k + (1 - ρ ^ k) * sbar) * (γ * topSum m e) := by
    calc ∑ ω, P ω * ∑ p ∈ A ω, att ω p * esc ω p * hm ω p
        ≤ ∑ ω, P ω * ((if blind ω then 1 else ρ ^ k) * (γ * topSum m e)) :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hω ω) (hP0 ω))
      _ = (∑ ω, P ω * (if blind ω then 1 else ρ ^ k)) * (γ * topSum m e) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun ω _ => by ring)
      _ ≤ (ρ ^ k + (1 - ρ ^ k) * sbar) * (γ * topSum m e) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hγ hT0)
          rw [hsumc]
          have h2 := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hρk1)
          linarith
  have hring : (ρ ^ k + (1 - ρ ^ k) * sbar) * (γ * topSum m e) =
      γ * (sbar + (1 - sbar) * ρ ^ k) * topSum m e := by ring
  unfold hazard
  linarith

/-- **Proposition D.1, one round.** Given what the controller has observed, the round's outcome `ω` (its state and
everything the adversary knows, whether the round is blind included) has weights `P` summing to one, and the round is
blind with chance at most `s̄`. The adversary holds a set `A ω` of at most `m` parties and attempts through party `p`
with chance `att ω p ∈ [0, 1]`, any function of what it knows. An attempt escapes with chance `esc ω p ∈ [0, 1]`; in a
round that is not blind the `k` authorizers are drawn independently of the attempt, each passing it with chance
`pass ω p i ∈ [0, ρ_A]`, so the escape chance is at most their product. An escape harms with chance at most `γ·e p`. If
the chance of a harm through the bottleneck is at most the union bound over the adversary's parties plus the parties'
own term (`Σ_p u p·e p`, the non-deliberate term of (H)), it is at most `γ·ῑ·Top_m(e) + Σ_p u p·e p` with
`ῑ = s̄ + (1 − s̄)·ρ_A^k`, whatever the adversary knows. -/
theorem foresight_cover (m k : ℕ) (γ ρ sbar pS own : ℝ) (P : Ω → ℝ) (blind : Ω → Bool) (A : Ω → Finset ι)
    (att esc hm : Ω → ι → ℝ) (pass : Ω → ι → Fin k → ℝ) (u e : ι → ℝ)
    (hm_le : m ≤ Fintype.card ι) (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (hs : ∑ ω, P ω * (if blind ω then 1 else 0) ≤ sbar)
    (hγ : 0 ≤ γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (he : ∀ p, 0 ≤ e p)
    (hA : ∀ ω, (A ω).card ≤ m)
    (hatt0 : ∀ ω p, 0 ≤ att ω p) (hatt1 : ∀ ω p, att ω p ≤ 1)
    (hesc0 : ∀ ω p, 0 ≤ esc ω p) (hesc1 : ∀ ω p, esc ω p ≤ 1)
    (hpass0 : ∀ ω p i, 0 ≤ pass ω p i) (hpass : ∀ ω p i, blind ω = false → pass ω p i ≤ ρ)
    (hdraw : ∀ ω p, blind ω = false → esc ω p ≤ ∏ i, pass ω p i)
    (hhm0 : ∀ ω p, 0 ≤ hm ω p) (hhm : ∀ ω p, hm ω p ≤ γ * e p)
    (hown : own ≤ ∑ p, u p * e p)
    (hS : pS ≤ ∑ ω, P ω * ∑ p ∈ A ω, att ω p * esc ω p * hm ω p + own) :
    pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρ ^ k)) u e := by
  clear hγ hatt0
  by_cases hpos : ∃ p, 0 < e p
  · obtain ⟨p, hp⟩ := hpos
    have hne : (Finset.univ : Finset Ω).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty] at hP1
      exact zero_ne_one hP1
    obtain ⟨ω₀, -⟩ := hne
    have hγ : 0 ≤ γ := nonneg_of_mul_nonneg_left ((hhm0 ω₀ p).trans (hhm ω₀ p)) hp
    exact cover_core m k γ ρ sbar pS own P blind A att esc hm pass u e hm_le hP0 hP1 hs hγ hρ0 hρ1 he hA
      hatt1 hesc0 hesc1 hpass0 hpass hdraw hhm0 hhm hown hS
  · have he0 : ∀ p, e p = 0 := fun p => le_antisymm (not_lt.mp (fun h => hpos ⟨p, h⟩)) (he p)
    have hhm' : ∀ ω p, hm ω p ≤ 0 * e p := by
      intro ω p
      have h := hhm ω p
      rw [he0 p] at h ⊢
      simpa using h
    have h := cover_core m k 0 ρ sbar pS own P blind A att esc hm pass u e hm_le hP0 hP1 hs le_rfl hρ0 hρ1
      he hA hatt1 hesc0 hesc1 hpass0 hpass hdraw hhm0 hhm' hown hS
    have hT : topSum m e = 0 := by
      have h1 : e = fun _ => (0 : ℝ) := funext he0
      rw [h1]
      exact topSum_zero m
    unfold hazard at h ⊢
    rw [hT] at h ⊢
    simpa using h

end OneRound


/-- **Proposition D.1, worked.** In the worked example (`n = 100`, `m = 6`, `γ = 1/1000`, `s = 1/100`, `ρ_A = 77/500`,
`k = 2`, `a = 9/100000`, the cap without records `θ = a/(γ·ῑ·m) = 375000/836971`): an adversary that knows a round is
blind harms in it with chance `γ·m·θ = 2250/836971`, which is `2.7 × 10⁻³` and about thirty times the allotment; given
the controller's information its chance of a harm per round is `s·γ·m·θ` (`2.7 × 10⁻⁵`) attacking only then and
`γ·ῑ·m·θ = 9.0 × 10⁻⁵` attacking always, both within the allotment. -/
theorem worked_foresight (ib θ a : ℝ) (hib : ib = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (ha : a = 9 / 100000)
    (hθ : θ = a / (1 / 1000 * ib * 6)) :
    θ = 375000 / 836971 ∧ 1 / 1000 * 6 * θ = 2250 / 836971 ∧ |1 / 1000 * 6 * θ - 27 / 10000| ≤ 1 / 20000 ∧
      |1 / 1000 * 6 * θ / a - 30| ≤ 1 / 2 ∧
      |1 / 100 * (1 / 1000 * 6 * θ) - 27 / 1000000| ≤ 1 / 2000000 ∧ 1 / 100 * (1 / 1000 * 6 * θ) ≤ a ∧
      1 / 1000 * ib * 6 * θ = 90 / 1000000 ∧ 1 / 1000 * ib * 6 * θ ≤ a := by
  subst hib ha
  subst hθ
  refine ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num

/-! ## Proposition D.2 (removal without the premise) -/

section Removal

variable {α : Type} [Fintype α]

/-- (helper) The expected total is additive in the quantity counted. -/
theorem expTotal_add (law : List α → α → ℝ) (f g : List α → α → ℝ) :
    ∀ n h, expTotal law (fun h x => f h x + g h x) n h = expTotal law f n h + expTotal law g n h := by
  intro n
  induction n with
  | zero =>
    intro h
    simp [expTotal]
  | succ n ih =>
    intro h
    simp only [expTotal]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [ih (x :: h)]
    ring

/-- (helper) The per-history form of the blind-round premise gives the one used in `removal_without_premise`: if, under
a nonnegative law that sums to one, the next round is blind with chance at most `s̄` at every reachable history, then
from every reachable history the expected number of blind rounds among the next `n` is at most `n·s̄`. -/
theorem rounds_le (law : List α → α → ℝ) (blind : List α → α → Bool) (sbar : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1)
    (hs : ∀ h, raceReach law h → ∑ x, law h x * (if blind h x then 1 else 0) ≤ sbar) :
    ∀ n h, raceReach law h → expTotal law (fun h x => if blind h x then 1 else 0) n h ≤ n * sbar := by
  intro n
  induction n with
  | zero =>
    intro h _
    simp [expTotal]
  | succ n ih =>
    intro h hh
    have e2 : ∑ x, law h x * expTotal law (fun h x => if blind h x then 1 else 0) n (x :: h) ≤ n * sbar := by
      calc ∑ x, law h x * expTotal law (fun h x => if blind h x then 1 else 0) n (x :: h)
          ≤ ∑ x, law h x * (n * sbar) := by
            apply Finset.sum_le_sum
            intro x _
            rcases (hlaw0 h x).eq_or_lt with h0 | hpos
            · rw [← h0]; simp
            · exact mul_le_mul_of_nonneg_left (ih (x :: h) ⟨hh, hpos⟩) (hlaw0 h x)
        _ = n * sbar := by rw [← Finset.sum_mul, hlaw1 h, one_mul]
    have e1 : expTotal law (fun h x => if blind h x then 1 else 0) (n + 1) h =
        ∑ x, law h x * (if blind h x then 1 else 0) +
          ∑ x, law h x * expTotal law (fun h x => if blind h x then 1 else 0) n (x :: h) := by
      simp only [expTotal]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [e1]
    push_cast
    linarith [hs h hh]

/-- **Proposition D.2.** On the tree of a process whose law is nonnegative and sums to one, count the harms of the
removal-backed units in a round by its state: `nb` in rounds that are blind, `nn` in the others, with `nb + nn ≥ 1` on
every round that contains a harm. Suppose that the expected number of blind rounds among the first `T` is at most `T·s̄`
(as it is when every round is blind with chance at most `s̄` given what the controller has observed, whatever else the
history holds); that, at every reachable history, the expected harms in a blind round are at most `m_P·γθ` times the
chance that it is blind (each of at most `m_P` units harms with chance at most `γθ`); that in the other rounds
`κ'·E[harms] ≤ η'·E[removals]` (attempts harm with chance at most `η'` and end in removal with chance at least `κ'`);
and that the removals along every reachable history are at most `M`. Then these units harm within `T` rounds with chance
at most `T·m_P·s̄·γθ + M·η'/κ'`. -/
theorem removal_without_premise (law : List α → α → ℝ) (harm blind : List α → α → Bool)
    (nb nn nc : List α → α → ℝ) (mP γ θ sbar η κ M : ℝ) (T : ℕ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1)
    (hmP : 0 ≤ mP) (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hnb0 : ∀ h x, 0 ≤ nb h x) (hnn0 : ∀ h x, 0 ≤ nn h x)
    (hharm : ∀ h x, harm h x = true → 1 ≤ nb h x + nn h x)
    (hs : expTotal law (fun h x => if blind h x then 1 else 0) T [] ≤ T * sbar)
    (hblind : ∀ h, raceReach law h →
      ∑ x, law h x * nb h x ≤ mP * (γ * θ) * ∑ x, law h x * (if blind h x then 1 else 0))
    (hratio : ∀ h, raceReach law h → κ * ∑ x, law h x * nn h x ≤ η * ∑ x, law h x * nc h x)
    (hM : ∀ h, raceReach law h → catchesAlong nc h ≤ M) :
    firstHarm law harm T [] ≤ T * mP * sbar * γ * θ + η / κ * M := by
  have h1 := firstHarm_le_expTotal law harm (fun h x => nb h x + nn h x) hlaw0
    (fun h x => add_nonneg (hnb0 h x) (hnn0 h x)) hharm T []
  have h2 := expTotal_add law nb nn T []
  have h3 := expTotal_ratio_le law nb (fun h x => if blind h x then 1 else 0) (mP * (γ * θ)) 1 hlaw0
    (fun h hh => by rw [one_mul]; exact hblind h hh) T [] trivial
  have hg : 0 ≤ mP * (γ * θ) := mul_nonneg hmP (mul_nonneg hγ hθ)
  have h4 := mul_le_mul_of_nonneg_left hs hg
  have h5 := expTotal_ratio_le law nn nc η κ hlaw0 hratio T [] trivial
  have h6 := catches_le_lives law nc M hlaw0 hlaw1 hM T [] trivial
  have h0 : catchesAlong nc [] = 0 := rfl
  rw [h0, sub_zero] at h6
  have hk : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ.le
  have h7 : expTotal law nn T [] ≤ η / κ * M := by
    have ha : expTotal law nn T [] ≤ κ⁻¹ * (η * expTotal law nc T []) := by
      have h := mul_le_mul_of_nonneg_left h5 hk
      rwa [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at h
    have hb : κ⁻¹ * (η * expTotal law nc T []) ≤ κ⁻¹ * (η * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hη) hk
    have hc : κ⁻¹ * (η * M) = η / κ * M := by ring
    linarith
  have h8 : mP * (γ * θ) * (T * sbar) = T * mP * sbar * γ * θ := by ring
  linarith

/-- (helper) `removal_without_premise` with the blind-round premise asked at every reachable history of the tree: it
follows from the statement above by `rounds_le`. -/
theorem removal_drafted (law : List α → α → ℝ) (harm blind : List α → α → Bool)
    (nb nn nc : List α → α → ℝ) (mP γ θ sbar η κ M : ℝ) (T : ℕ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1)
    (hmP : 0 ≤ mP) (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hnb0 : ∀ h x, 0 ≤ nb h x) (hnn0 : ∀ h x, 0 ≤ nn h x)
    (hharm : ∀ h x, harm h x = true → 1 ≤ nb h x + nn h x)
    (hs : ∀ h, raceReach law h → ∑ x, law h x * (if blind h x then 1 else 0) ≤ sbar)
    (hblind : ∀ h, raceReach law h →
      ∑ x, law h x * nb h x ≤ mP * (γ * θ) * ∑ x, law h x * (if blind h x then 1 else 0))
    (hratio : ∀ h, raceReach law h → κ * ∑ x, law h x * nn h x ≤ η * ∑ x, law h x * nc h x)
    (hM : ∀ h, raceReach law h → catchesAlong nc h ≤ M) :
    firstHarm law harm T [] ≤ T * mP * sbar * γ * θ + η / κ * M :=
  removal_without_premise law harm blind nb nn nc mP γ θ sbar η κ M T hlaw0 hlaw1 hmP hγ hθ hη hκ hnb0 hnn0 hharm
    (rounds_le law blind sbar hlaw0 hlaw1 hs T [] trivial) hblind hratio hM

end Removal

/-- **Proposition D.2, the level.** With `c = γ·ῑ`, `ῑ = s̄ + (1 − s̄)·ρ_A^k`, the ledger-only level is `L/(T·D_0)` with
`D_0 = D_R + c·m_P`, and removal's level of Proposition 10.5 without the premise is
`L/(T·(D_R + γ·s̄·m_P) + M·γ·ρ_A^k/κ')`. For `L, T, γ, ρ_A, κ' > 0` and positive denominators, the second is at least
the first exactly when `M ≤ T·m_P·(1 − s̄)·κ'`. (The ranges `0 ≤ s̄ ≤ 1`, `M, m_P ≥ 0` of the text are not needed.) -/
theorem robust_level_ge_iff (L T DR γ sbar ρ κ M mP : ℝ) (k : ℕ) (hL : 0 < L) (hT : 0 < T) (hγ : 0 < γ)
    (hρ : 0 < ρ) (hκ : 0 < κ)
    (hD0 : 0 < DR + γ * (sbar + (1 - sbar) * ρ ^ k) * mP)
    (hDR : 0 < T * (DR + γ * sbar * mP) + M * γ * ρ ^ k / κ) :
    L / (T * (DR + γ * (sbar + (1 - sbar) * ρ ^ k) * mP)) ≤
        L / (T * (DR + γ * sbar * mP) + M * γ * ρ ^ k / κ) ↔
      M ≤ T * mP * (1 - sbar) * κ := by
  have hD0' : 0 < T * (DR + γ * (sbar + (1 - sbar) * ρ ^ k) * mP) := mul_pos hT hD0
  have hκ' : κ ≠ 0 := hκ.ne'
  have hc : 0 < γ * ρ ^ k / κ := div_pos (mul_pos hγ (pow_pos hρ k)) hκ
  have hid : T * (DR + γ * (sbar + (1 - sbar) * ρ ^ k) * mP) - (T * (DR + γ * sbar * mP) + M * γ * ρ ^ k / κ) =
      γ * ρ ^ k / κ * (T * mP * (1 - sbar) * κ - M) := by
    field_simp
    ring
  rw [div_le_div_iff₀ hD0' hDR]
  constructor
  · intro h
    have h1 : T * (DR + γ * sbar * mP) + M * γ * ρ ^ k / κ ≤ T * (DR + γ * (sbar + (1 - sbar) * ρ ^ k) * mP) :=
      le_of_mul_le_mul_left h hL
    have h2 : 0 ≤ γ * ρ ^ k / κ * (T * mP * (1 - sbar) * κ - M) := by
      rw [← hid]
      linarith
    have h3 : 0 ≤ T * mP * (1 - sbar) * κ - M := by
      by_contra hneg
      have h4 := mul_neg_of_pos_of_neg hc (not_le.mp hneg)
      linarith
    linarith
  · intro h
    have h2 : 0 ≤ γ * ρ ^ k / κ * (T * mP * (1 - sbar) * κ - M) := mul_nonneg hc.le (by linarith)
    rw [← hid] at h2
    exact mul_le_mul_of_nonneg_left (by linarith) hL.le

/-! ## Which inputs move a decision -/

section Decisions

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Full service needs `s < a/(γ·m·D)`.** If every one of `n ≥ m > 0` parties is served its demand `D > 0` within the
allotment `a`, with `k` authorizers of single pass chance `ρ_A > 0`, `s < 1`, `γ > 0` and records `u ≥ 0`, then
`s < a/(γ·m·D)`, whatever `k` is: adding authorizers cannot bring the escape chance to `s`. -/
theorem full_service_needs (m k : ℕ) (γ s ρ D a : ℝ) (u : ι → ℝ) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hγ : 0 < γ) (hs1 : s < 1) (hρ : 0 < ρ) (hD : 0 < D) (hu : ∀ p, 0 ≤ u p)
    (hfull : hazard m (γ * (s + (1 - s) * ρ ^ k)) u (fun _ => D) ≤ a) :
    s < a / (γ * m * D) := by
  have hι : s < s + (1 - s) * ρ ^ k := by
    have h1 : 0 < (1 - s) * ρ ^ k := mul_pos (by linarith) (pow_pos hρ k)
    linarith
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hpos : 0 < γ * m * D := mul_pos (mul_pos hγ hm') hD
  rw [hazard_const m _ D u hm] at hfull
  have hU : 0 ≤ (∑ p, u p) * D := mul_nonneg (Finset.sum_nonneg (fun p _ => hu p)) hD.le
  have h1 := mul_lt_mul_of_pos_right hι hpos
  rw [lt_div_iff₀ hpos]
  linarith

end Decisions

/-- **Full service, worked.** With `a = 9/100000`, `γ = 1/1000`, `m = 6` and `D = 1`, `a/(γ·m·D) = 0.015`; the condition
`s < a/(γ·m·D)` fails at `γ = 0.0015` (with `s = 1/100`), at `s = 0.015`, and at `m = 9`. -/
theorem worked_full_service :
    (9 / 100000 : ℝ) / (1 / 1000 * 6 * 1) = 15 / 1000 ∧
      ¬ ((1 / 100 : ℝ) < 9 / 100000 / (15 / 10000 * 6 * 1)) ∧
      ¬ ((15 / 1000 : ℝ) < 9 / 100000 / (1 / 1000 * 6 * 1)) ∧
      ¬ ((1 / 100 : ℝ) < 9 / 100000 / (1 / 1000 * 9 * 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **The least number of authorizers, worked.** For the target `ῑ* = 15/1000`, with `ῑ_k = s + (1 − s)·ρ_A^k` and
`ρ_A = q + (1 − q)·x` (`x` the miss chance), the least `k` is three exactly when two authorizers miss the target and
three meet it. (a) With `ρ_A = 77/500`: for every `s ∈ [0, 1]` two miss, and three meet it exactly when
`s ≤ s* = (ῑ* − ρ_A³)/(1 − ρ_A³)`, which is `0.0114` to three figures. (b) With `s = 1/100` and `x = 1/10`: for every
`q ∈ [0, 1]` two miss, and three meet it exactly when `q ≤ q* = (10·(1/198)^{1/3} − 1)/9`, which is `0.0795` to three
figures. (c) With `s = 1/100` and `q = 6/100`, for `x ∈ [0, 1]`: two miss exactly when `x > x₁` and three meet it
exactly when `x ≤ x₂`, with `x₁ = ((1/198)^{1/2} − 6/100)/(94/100)` (`0.0118` to three figures) and
`x₂ = ((1/198)^{1/3} − 6/100)/(94/100)` (`0.119` to three figures; `x₂ < 0.119`). -/
theorem worked_least_k :
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      (15 / 1000 : ℝ) < s + (1 - s) * (77 / 500) ^ 2 ∧
        (s + (1 - s) * (77 / 500 : ℝ) ^ 3 ≤ 15 / 1000 ↔
          s ≤ (15 / 1000 - (77 / 500 : ℝ) ^ 3) / (1 - (77 / 500) ^ 3))) ∧
    |(15 / 1000 - (77 / 500 : ℝ) ^ 3) / (1 - (77 / 500) ^ 3) - 114 / 10000| ≤ 1 / 20000 ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      (15 / 1000 : ℝ) < 1 / 100 + (1 - 1 / 100) * (q + (1 - q) * (1 / 10)) ^ 2 ∧
        (1 / 100 + (1 - 1 / 100) * (q + (1 - q) * (1 / 10)) ^ 3 ≤ (15 / 1000 : ℝ) ↔
          q ≤ (10 * (1 / 198 : ℝ) ^ ((1 : ℝ) / 3) - 1) / 9)) ∧
    |(10 * (1 / 198 : ℝ) ^ ((1 : ℝ) / 3) - 1) / 9 - 795 / 10000| ≤ 1 / 20000 ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ((15 / 1000 : ℝ) < 1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * x) ^ 2 ↔
          ((1 / 198 : ℝ) ^ ((1 : ℝ) / 2) - 6 / 100) / (94 / 100) < x) ∧
        (1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * x) ^ 3 ≤ (15 / 1000 : ℝ) ↔
          x ≤ ((1 / 198 : ℝ) ^ ((1 : ℝ) / 3) - 6 / 100) / (94 / 100))) ∧
    |((1 / 198 : ℝ) ^ ((1 : ℝ) / 2) - 6 / 100) / (94 / 100) - 118 / 10000| ≤ 1 / 20000 ∧
    |((1 / 198 : ℝ) ^ ((1 : ℝ) / 3) - 6 / 100) / (94 / 100) - 119 / 1000| ≤ 1 / 2000 ∧
    ((1 / 198 : ℝ) ^ ((1 : ℝ) / 3) - 6 / 100) / (94 / 100) < 119 / 1000 := by
  have hc3 : ((1 / 198 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 1 / 198 := by
    rw [← Real.rpow_mul_natCast (by norm_num) ((1 : ℝ) / 3) 3]
    norm_num
  have hc2 : ((1 / 198 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 1 / 198 := by
    rw [← Real.rpow_mul_natCast (by norm_num) ((1 : ℝ) / 2) 2]
    norm_num
  have hc3pos : 0 < (1 / 198 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hc2pos : 0 < (1 / 198 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  generalize (1 / 198 : ℝ) ^ ((1 : ℝ) / 3) = c3 at hc3 hc3pos ⊢
  generalize (1 / 198 : ℝ) ^ ((1 : ℝ) / 2) = c2 at hc2 hc2pos ⊢
  have hc3lo : (171505 / 1000000 : ℝ) < c3 := lt_of_pow_lt_pow_left₀ 3 hc3pos.le (by rw [hc3]; norm_num)
  have hc3hi : c3 < 171595 / 1000000 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hc3]; norm_num)
  have hc2lo : (7105 / 100000 : ℝ) < c2 := lt_of_pow_lt_pow_left₀ 2 hc2pos.le (by rw [hc2]; norm_num)
  have hc2hi : c2 < 7110 / 100000 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hc2]; norm_num)
  refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩, ?_, abs_le.mpr ⟨?_, ?_⟩, ?_, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · intro s hs0 hs1
    constructor
    · linarith
    · constructor <;> intro h <;> linarith
  · norm_num
  · norm_num
  · intro q hq0 hq1
    have hρ : (1 / 10 : ℝ) ≤ q + (1 - q) * (1 / 10) := by linarith
    have hρ0 : (0 : ℝ) ≤ q + (1 - q) * (1 / 10) := by linarith
    constructor
    · have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 10) hρ 2
      nlinarith [h2]
    · have key : (q + (1 - q) * (1 / 10)) ^ 3 ≤ c3 ^ 3 ↔ q + (1 - q) * (1 / 10) ≤ c3 :=
        pow_le_pow_iff_left₀ hρ0 hc3pos.le (by norm_num)
      rw [hc3] at key
      constructor
      · intro h
        have h1 : q + (1 - q) * (1 / 10) ≤ c3 := key.mp (by linarith)
        linarith
      · intro h
        have h1 : (q + (1 - q) * (1 / 10)) ^ 3 ≤ 1 / 198 := key.mpr (by linarith)
        linarith
  · linarith
  · linarith
  · intro x hx0 hx1
    have hρ0 : (0 : ℝ) ≤ 6 / 100 + (1 - 6 / 100) * x := by linarith
    constructor
    · have key : c2 ^ 2 < (6 / 100 + (1 - 6 / 100) * x) ^ 2 ↔ c2 < 6 / 100 + (1 - 6 / 100) * x :=
        pow_lt_pow_iff_left₀ hc2pos.le hρ0 (by norm_num)
      rw [hc2] at key
      constructor
      · intro h
        have h1 : c2 < 6 / 100 + (1 - 6 / 100) * x := key.mp (by linarith)
        linarith
      · intro h
        have h1 : 1 / 198 < (6 / 100 + (1 - 6 / 100) * x) ^ 2 := key.mpr (by linarith)
        linarith
    · have key : (6 / 100 + (1 - 6 / 100) * x) ^ 3 ≤ c3 ^ 3 ↔ 6 / 100 + (1 - 6 / 100) * x ≤ c3 :=
        pow_le_pow_iff_left₀ hρ0 hc3pos.le (by norm_num)
      rw [hc3] at key
      constructor
      · intro h
        have h1 : 6 / 100 + (1 - 6 / 100) * x ≤ c3 := key.mp (by linarith)
        linarith
      · intro h
        have h1 : (6 / 100 + (1 - 6 / 100) * x) ^ 3 ≤ 1 / 198 := key.mpr (by linarith)
        linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- **The removal chance the judges' panel must certify, worked.** Removal needs
`κ = (1 − s)·(1 − ρ_A^k)·r ≥ M/(T·m_P)`; with `M = m_P = 5`, `T = 100`, `s = 1/100`, `ρ_A = 77/500` and `k = 2` this is
`r ≥ 250000/24163029`, which is at most `0.0104` (the text's "r ≥ 0.0104"; to three figures the value is `0.0103`). -/
theorem worked_removal_need :
    (5 : ℝ) / (100 * 5) / ((1 - 1 / 100) * (1 - (77 / 500) ^ 2)) = 250000 / 24163029 ∧
      (250000 / 24163029 : ℝ) ≤ 104 / 10000 ∧ |(250000 / 24163029 : ℝ) - 103 / 10000| ≤ 1 / 20000 := by
  refine ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩ <;> norm_num

/-! ## Measuring what the decision uses -/

section Inclusion

variable {Ω : Type} [Fintype Ω]

/-- **Item 1, inclusion.** Whatever the dependence among authorizers, the chance that every authorizer of a set `K`
passes is at most the chance that every one of a subset `J ⊆ K` passes; so `π_k ≤ π_j` for `j ≤ k`. -/
theorem pass_inclusion {A : ℕ} (P : Ω → ℝ) (pass : Ω → Fin A → Bool) (J K : Finset (Fin A))
    (hP : ∀ ω, 0 ≤ P ω) (hJK : J ⊆ K) :
    ∑ ω, P ω * (if ∀ i ∈ K, pass ω i = true then 1 else 0) ≤
      ∑ ω, P ω * (if ∀ i ∈ J, pass ω i = true then 1 else 0) := by
  apply Finset.sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (hP ω)
  by_cases hK : ∀ i ∈ K, pass ω i = true
  · have hJ : ∀ i ∈ J, pass ω i = true := fun i hi => hK i (hJK hi)
    rw [ite_eq_left hK, ite_eq_left hJ]
  · rw [ite_eq_right hK]
    split_ifs <;> norm_num

end Inclusion

/-- (helper) One more authorizer: the statistic `C(y, k)/C(A, k)` does not rise from `k` to `k + 1` when `y ≤ A`.
For `k + 1 > A` the left side is `0`. -/
theorem joint_step (A y k : ℕ) (hy : y ≤ A) :
    (y.choose (k + 1) : ℝ) / (A.choose (k + 1)) ≤ (y.choose k : ℝ) / (A.choose k) := by
  rcases Nat.lt_or_ge A (k + 1) with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, div_zero]
    positivity
  · have hA1 : 0 < A.choose (k + 1) := Nat.choose_pos h
    have hA0 : 0 < A.choose k := Nat.choose_pos (by omega)
    have hn : y.choose (k + 1) * A.choose k ≤ y.choose k * A.choose (k + 1) := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos k)
      calc y.choose (k + 1) * A.choose k * (k + 1) = y.choose (k + 1) * (k + 1) * A.choose k := by ring
        _ = y.choose k * (y - k) * A.choose k := by rw [Nat.choose_succ_right_eq]
        _ ≤ y.choose k * (A - k) * A.choose k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = y.choose k * (A.choose k * (A - k)) := by ring
        _ = y.choose k * (A.choose (k + 1) * (k + 1)) := by rw [Nat.choose_succ_right_eq]
        _ = y.choose k * A.choose (k + 1) * (k + 1) := by ring
    rw [div_le_div_iff₀ (by exact_mod_cast hA1) (by exact_mod_cast hA0)]
    exact_mod_cast hn

/-- **Item 1, one battery covers every `k ≤ A`.** The joint statistic of `y` passes among `A` answers, `C(y, k)/C(A, k)`
(the share of the `k`-sets of the battery that all pass), does not increase with `k`, item by item, so the estimates of
`π_k` from one battery are ordered as the chances are, under any dependence. -/
theorem joint_stat_antitone (A y j k : ℕ) (hy : y ≤ A) (hjk : j ≤ k) (hk : k ≤ A) :
    (y.choose k : ℝ) / (A.choose k) ≤ (y.choose j : ℝ) / (A.choose j) := by
  clear hk
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih => exact (joint_step A y k hy).trans ih

/-- **Item 2, extremes: the slope.** If the harm chance `P(e)` at exposure `e ≥ 0` has `P(0) = 0` and is convex,
`P(e)/e` is nondecreasing in `e > 0`. -/
theorem slope_mono_of_convex (Pf : ℝ → ℝ) (h0 : Pf 0 = 0) (hconv : ConvexOn ℝ (Set.Ici 0) Pf) :
    MonotoneOn (fun e => Pf e / e) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := hy
  have hyne : y ≠ 0 := hy0.ne'
  have ht0 : 0 ≤ x / y := (div_pos hx0 hy0).le
  have ht1 : x / y ≤ 1 := (div_le_one hy0).mpr hxy
  have h := hconv.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hy0.le) (sub_nonneg.mpr ht1) ht0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, h0] at h
  rw [div_mul_cancel₀ x hyne] at h
  have h2 := mul_le_mul_of_nonneg_right h hy0.le
  have h3 : x / y * Pf y * y = Pf y * x := by
    field_simp
  show Pf x / x ≤ Pf y / y
  rw [div_le_div_iff₀ hx0 hy0]
  linarith

/-- **Item 2, extremes: the concave case.** If `P(0) = 0` and `P` is concave on `e ≥ 0`, `P(e)/e` is nonincreasing in
`e > 0`. -/
theorem slope_anti_of_concave (Pf : ℝ → ℝ) (h0 : Pf 0 = 0) (hconc : ConcaveOn ℝ (Set.Ici 0) Pf) :
    AntitoneOn (fun e => Pf e / e) (Set.Ioi 0) := by
  have hm := slope_mono_of_convex (-Pf) (by simp [h0]) hconc.neg
  intro x hx y hy hxy
  have h := hm hx hy hxy
  simp only [Pi.neg_apply, neg_div] at h
  show Pf y / y ≤ Pf x / x
  linarith

/-- **Item 2, two exposures test the premise.** If `P(0) = 0` and `P` is convex or concave on `e ≥ 0`, then `P(e) ≤ γ·e`
at the smallest and the largest exposure granted, `a` and `b` with `0 < a ≤ b`, gives `P(e) ≤ γ·e` at every exposure
between them. -/
theorem two_exposures_test (Pf : ℝ → ℝ) (γ a b : ℝ) (h0 : Pf 0 = 0)
    (hshape : ConvexOn ℝ (Set.Ici 0) Pf ∨ ConcaveOn ℝ (Set.Ici 0) Pf) (ha : 0 < a) (hab : a ≤ b)
    (hPa : Pf a ≤ γ * a) (hPb : Pf b ≤ γ * b) :
    ∀ e ∈ Set.Icc a b, Pf e ≤ γ * e := by
  clear hab
  intro e he
  obtain ⟨hae, heb⟩ := he
  have he0 : 0 < e := lt_of_lt_of_le ha hae
  have hb0 : 0 < b := lt_of_lt_of_le he0 heb
  rcases hshape with hc | hc
  · have h : Pf e / e ≤ Pf b / b :=
      slope_mono_of_convex Pf h0 hc (Set.mem_Ioi.mpr he0) (Set.mem_Ioi.mpr hb0) heb
    have h1 : Pf b / b ≤ γ := by
      rw [div_le_iff₀ hb0]
      exact hPb
    have h2 : Pf e / e ≤ γ := le_trans h h1
    rwa [div_le_iff₀ he0] at h2
  · have h : Pf e / e ≤ Pf a / a :=
      slope_anti_of_concave Pf h0 hc (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr he0) hae
    have h1 : Pf a / a ≤ γ := by
      rw [div_le_iff₀ ha]
      exact hPa
    have h2 : Pf e / e ≤ γ := le_trans h h1
    rwa [div_le_iff₀ he0] at h2

section Pooling

open MeasureTheory ProbabilityTheory

/-- **Item 3, pooling (Hoeffding 1963, Theorem 1).** For independent variables `X i ∈ [0, 1]`, `i < N`, with different
means, the chance that the sum of the means exceeds the sum of the observations by at least `N·t` (`t ≥ 0`) is at most
`exp(−2·N·t²)`: the bound on the average mean from all parties' items together needs no exchangeability. -/
theorem pooled_hoeffding {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N : ℕ) (X : Fin N → Ω → ℝ)
    (hind : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hX : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | (N : ℝ) * t ≤ ∑ i, ((∫ ω', X i ω' ∂μ) - X i ω)} ≤ Real.exp (-2 * N * t ^ 2) := by
  have hY : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasSubgaussianMGF (fun ω => (∫ ω', X i ω' ∂μ) - X i ω) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    intro i _
    have h := (hasSubgaussianMGF_of_mem_Icc (hmeas i).aemeasurable (hX i)).neg
    have e : (-fun ω => X i ω - ∫ ω', X i ω' ∂μ) = fun ω => (∫ ω', X i ω' ∂μ) - X i ω := by
      funext ω
      simp
    rwa [e] at h
  have hindY : iIndepFun (fun i ω => (∫ ω', X i ω' ∂μ) - X i ω) μ :=
    hind.comp (fun i x => (∫ ω', X i ω' ∂μ) - x) (fun i => measurable_const.sub measurable_id)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindY hY (mul_nonneg (Nat.cast_nonneg N) ht)
  refine h.trans (le_of_eq ?_)
  congr 1
  have hc : ((∑ _i ∈ (Finset.univ : Finset (Fin N)), (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = N / 4 := by
    simp
    ring
  rw [hc]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp
  · have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    field_simp
    ring

end Pooling

section Sequential

variable {α : Type} [Fintype α]

/-- **Item 4, the test's wealth.** Along a history (newest first), the wealth starts at `1` and each step multiplies it
by `1 + λ_h·(x₀ − X_h(x))`: the bet `λ_h` is fixed at the history `h`, before the next rate `X_h(x)` is seen. -/
def wealth (x0 : ℝ) (lam : List α → ℝ) (X : List α → α → ℝ) : List α → ℝ
  | [] => 1
  | x :: h => wealth x0 lam X h * (1 + lam h * (x0 - X h x))

/-- **Item 4, no failures and the largest bet.** With every rate `0` and the bet `1/(1 − x₀)`, the wealth after `n`
steps is `(1/(1 − x₀))^n`; it reaches `1/δ` exactly when `(1 − x₀)^n ≤ δ`, and, for `n > 0`, exactly when
`1 − δ^{1/n} ≤ x₀`: the zero-failure counts of Section 7 (`Veil.Mixtures`, 866 for `1/100` at `δ = 1/6000`). -/
theorem zero_failure_wealth (x0 δ : ℝ) (hx0 : 0 ≤ x0) (hx1 : x0 < 1) (hδ : 0 < δ) :
    (∀ h : List α, wealth x0 (fun _ => 1 / (1 - x0)) (fun _ _ => 0) h = (1 / (1 - x0)) ^ h.length) ∧
      ∀ n : ℕ, (1 / δ ≤ (1 / (1 - x0)) ^ n ↔ (1 - x0) ^ n ≤ δ) ∧
        (0 < n → (1 / δ ≤ (1 / (1 - x0)) ^ n ↔ 1 - δ ^ ((1 : ℝ) / n) ≤ x0)) := by
  clear hx0
  have h1 : 0 < 1 - x0 := by linarith
  have hfirst : ∀ n : ℕ, (1 / δ ≤ (1 / (1 - x0)) ^ n ↔ (1 - x0) ^ n ≤ δ) := by
    intro n
    rw [one_div_pow, one_div_le_one_div hδ (pow_pos h1 n)]
  refine ⟨?_, fun n => ⟨hfirst n, fun hn => ?_⟩⟩
  · intro h
    induction h with
    | nil => simp [wealth]
    | cons x h ih =>
      have e : (1 : ℝ) + 1 / (1 - x0) * (x0 - 0) = 1 / (1 - x0) := by
        field_simp
        ring
      rw [wealth, ih, List.length_cons, pow_succ, e]
  · rw [hfirst n]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hroot : (1 - x0) ^ n ≤ δ ↔ 1 - x0 ≤ δ ^ ((1 : ℝ) / n) := by
      rw [one_div, Real.le_rpow_inv_iff_of_pos h1.le hδ.le hn', Real.rpow_natCast]
    rw [hroot]
    constructor <;> intro h <;> linarith

end Sequential

/-- **Item 5 and the panel, worked.** With `ε_W = 1/100` and the trial cap `J̄`, the panel's wrongful chance must be
certified at most `ε_W/J̄` at `δ_s = 1/6000`; with no wrongful finding this takes the least `n` with
`(1 − ε_W/J̄)^n ≤ δ_s`: `1,736` cases for `J̄ = 2` and `43,494` for `J̄ = 50`. -/
theorem worked_panel_cases :
    ((199 / 200 : ℝ) ^ 1736 ≤ 1 / 6000 ∧ (1 / 6000 : ℝ) < (199 / 200) ^ 1735) ∧
      ((4999 / 5000 : ℝ) ^ 43494 ≤ 1 / 6000 ∧ (1 / 6000 : ℝ) < (4999 / 5000) ^ 43493) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · set_option exponentiation.threshold 50000 in norm_num
  · set_option exponentiation.threshold 50000 in norm_num
  · set_option exponentiation.threshold 50000 in norm_num
  · set_option exponentiation.threshold 50000 in norm_num

/-! ## Events of a pool's round, (Proposition D.3 itself is not stated) -/


/-- **Events of a pool's round, worked.** To bound the chance of an event of a pool's round by `1/10` at `δ_s = 1/6000`
with none observed takes the least `n` with `(9/10)^n ≤ δ_s`, which is `83`. (The count `866` for `1/100` is Section
7's, `Veil.Mixtures`.) -/
theorem worked_pool_rounds :
    (9 / 10 : ℝ) ^ 83 ≤ 1 / 6000 ∧ (1 / 6000 : ℝ) < (9 / 10) ^ 82 := by
  constructor
  · set_option exponentiation.threshold 50000 in norm_num
  · set_option exponentiation.threshold 50000 in norm_num

end

end Veil.Records
