/-
veil: the ledger and its cover over an unbounded horizon (Sections 2, 3 and 5; the guarantee displays of Sections 10
and 11; Appendix D; supplement Section S10). PROOFS, 5 December 2026.
The definitions and statements are those of statements/LedgerForever_Statements.lean, word for word.
Model: a process on a finite alphabet of round outcomes, as in `Veil.Ledger`; histories list outcomes newest first.
Every theorem of the package before this module bounds a chance within `T` rounds for each finite `T`. This module
states the bounds for `T = ∞` in two ways: on the tree, as the limit of the chances within `n` rounds (`harmEver`,
`failEver`), and on the space of infinite paths, for every probability measure whose finite-dimensional laws are those
of the process (`IsPathLaw`), where the limit is the measure of the event "a harm in some round" (`measure_harmEver`).
It also states what Section 5 leaves unproved or proves only in a special case: Corollary 5.2's first form from every
observed history and with failures charged round by round; Proposition S10.1 chained into Corollary 5.2's second
form; debits from qualified strata (Proposition 5.6(3)); Proposition 5.6; Proposition 5.3(4) for schedules that never
end; Proposition 5.4(1) at the level of the game, with a horizon that may be infinite, and 5.4(3); the allowance over a
set of laws; and the numbers of these passages.
-/
import Veil.Measured
import Veil.Effects
import Veil.GuaranteeStopped
import Veil.Continuation
import Veil.Spillover

open scoped BigOperators ENNReal NNReal Topology

open Filter MeasureTheory

namespace Veil.LedgerForever

open Veil

noncomputable section

/-! ## A. Theorem 5.1 for `T = ∞`, on the tree -/

section Tree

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

/-- (helper) A chance of harm within `n` rounds is at most that within `n + 1`. -/
theorem harmWithin_le_succ (P : Process α) (harm : List α → α → Bool) :
    ∀ n h, harmWithin P harm n h ≤ harmWithin P harm (n + 1) h := by
  intro n
  induction n with
  | zero => intro h; exact harmWithin_nonneg P harm 1 h
  | succ n ih =>
    intro h
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (by split_ifs; exacts [le_rfl, ih _]) (P.nonneg h x)

/-- (helper) The chance that the certificate fails within `n` rounds is the chance, within `n` rounds, of the "harm"
that is a round after which the certificate does not hold. -/
theorem failWithin_eq_harmWithin (P : Process α) (G : List α → Bool) :
    ∀ n h, failWithin P G n h = harmWithin P (fun h x => !G (x :: h)) n h := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    show ∑ x, P.law h x * (if G (x :: h) then failWithin P G n (x :: h) else 1) =
      ∑ x, P.law h x * (if (!G (x :: h)) then 1 else harmWithin P (fun h x => !G (x :: h)) n (x :: h))
    refine Finset.sum_congr rfl fun x _ => ?_
    cases hg : G (x :: h)
    · simp
    · simp [ih]

/-- (definition) The chance, from history `h`, of a harm in some round, ever: the supremum over `n` of the chance of a
harm within `n` rounds. The chances rise with `n` and stay at most one, so it is also their limit
(`tendsto_harmWithin`). -/
def harmEver (P : Process α) (harm : List α → α → Bool) (h : List α) : ℝ :=
  ⨆ n, harmWithin P harm n h

/-- (definition) The chance, from history `h`, that the certificate event `G` fails after some round, ever. -/
def failEver (P : Process α) (G : List α → Bool) (h : List α) : ℝ :=
  ⨆ n, failWithin P G n h

/-- (helper) The chances within `n` rounds are bounded above. -/
theorem harmWithin_bdd (P : Process α) (harm : List α → α → Bool) (h : List α) :
    BddAbove (Set.range fun n => harmWithin P harm n h) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact harmWithin_le_one P harm n h⟩

/-- (helper) The chances that the certificate fails within `n` rounds are bounded above. -/
theorem failWithin_bdd (P : Process α) (G : List α → Bool) (h : List α) :
    BddAbove (Set.range fun n => failWithin P G n h) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  show failWithin P G n h ≤ 1
  rw [failWithin_eq_harmWithin]
  exact harmWithin_le_one P _ n h

/-- (helper) The chance within `n` rounds is at most the chance ever. -/
theorem harmWithin_le_harmEver (P : Process α) (harm : List α → α → Bool) (n : ℕ) (h : List α) :
    harmWithin P harm n h ≤ harmEver P harm h :=
  le_ciSup (harmWithin_bdd P harm h) n

/-- (helper) The chance of a failure within `n` rounds is at most the chance of one ever. -/
theorem failWithin_le_failEver (P : Process α) (G : List α → Bool) (n : ℕ) (h : List α) :
    failWithin P G n h ≤ failEver P G h :=
  le_ciSup (failWithin_bdd P G h) n

/-- **The chance ever is the limit of the chances within `n` rounds.** From every history, the chance of a harm within
`n` rounds tends to `harmEver` as `n` grows, and the chance that the certificate fails within `n` rounds tends to
`failEver`. -/
theorem tendsto_harmWithin (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (h : List α) :
    Tendsto (fun n => harmWithin P harm n h) atTop (𝓝 (harmEver P harm h)) ∧
      Tendsto (fun n => failWithin P G n h) atTop (𝓝 (failEver P G h)) := by
  refine ⟨tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => harmWithin_le_succ P harm n h)
    (harmWithin_bdd P harm h), ?_⟩
  refine tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => ?_) (failWithin_bdd P G h)
  rw [failWithin_eq_harmWithin, failWithin_eq_harmWithin]
  exact harmWithin_le_succ P _ n h

/-- **Theorem 5.1 for `T = ∞` (the ledger, ever).** Under cover and spend, as in `Veil.ledger`, from every reachable
history `h` at which the certificates hold, the chance of a severe harm in some round, ever, is at most the chance that
the certificates fail after some round, ever, plus what remains of the allowance at `h`. -/
theorem ledger_ever (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h) :
    ∀ h, Reach P h → G h = true → harmEver P harm h ≤ failEver P G h + remaining L₀ a h := by
  intro h hr hG
  refine ciSup_le fun n => ?_
  have := ledger P harm G L₀ a hcover hspend n h hr hG
  linarith [failWithin_le_failEver P G n h]

/-- **Theorem 5.1's display for `T = ∞`.** Under cover and spend, with the certificates holding at the start,
`Pr(severe harm ever) ≤ Pr(G fails ever) + L₀`, and so `≤ δ + L₀` whenever `Pr(G fails ever) ≤ δ`. -/
theorem ledger_root_ever (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (L₀ δ : ℝ)
    (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h)
    (hG : G [] = true) (hδ : failEver P G [] ≤ δ) :
    harmEver P harm [] ≤ failEver P G [] + L₀ ∧ harmEver P harm [] ≤ δ + L₀ := by
  have h1 := ledger_ever P harm G L₀ a hcover hspend [] trivial hG
  simp only [remaining] at h1
  exact ⟨h1, by linarith⟩

/-- **Theorem 5.1 with failures charged round by round, for `T = ∞`.** Under the premises of `Veil.ledger_total`, if
the charges `δ_t` have a finite sum, the chance of a severe harm ever is at most `δ_0 + δ_1 + … + L₀`. -/
theorem ledger_total_ever (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
    (a : List α → ℝ) (ε : ℕ → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h)
    (hε0 : ∀ t, 0 ≤ ε t)
    (hε : ∀ h, Reach P h → G h = true → failNext P G h ≤ ε h.length)
    (hsum : Summable ε) (hG : G [] = true) :
    harmEver P harm [] ≤ (∑' t, ε t) + L₀ := by
  refine ciSup_le fun T => ?_
  have h1 := ledger_total P harm G L₀ a ε hcover hspend hε0 hε hG T
  have h2 : ∑ t ∈ Finset.range T, ε t ≤ ∑' t, ε t := hsum.sum_le_tsum _ fun t _ => hε0 t
  linarith

end Tree

/-! ## B. The same bounds on the space of infinite paths -/

section Paths

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- (definition) The history, newest outcome first, of the first `t` rounds of the infinite path `ω`. -/
def pathHist (ω : ℕ → α) : ℕ → List α
  | 0 => []
  | t + 1 => ω t :: pathHist ω t

/-- (definition) `μ` is a law of the paths of the process `P`: for every history `h`, the chance that a path begins
with `h` is the chance of `h` under `P` (the product of the laws along it, `Veil.Measured.mass`). Such a measure exists
for every process (Ionescu-Tulcea); this module does not need to construct it. -/
def IsPathLaw (P : Process α) (μ : Measure (ℕ → α)) : Prop :=
  ∀ h : List α, μ {ω | pathHist ω h.length = h} = ENNReal.ofReal (Measured.mass P h)

/-- (helper) The length of a path's history. -/
theorem pathHist_length (ω : ℕ → α) : ∀ t, (pathHist ω t).length = t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp [pathHist, ih]

/-- (helper) Every event that depends only on the first `m` rounds is measurable. -/
theorem measurableSet_hist (m : ℕ) (Q : List α → Prop) : MeasurableSet {ω : ℕ → α | Q (pathHist ω m)} := by
  have hcyl : ∀ (t : ℕ) (l : List α), MeasurableSet {ω : ℕ → α | pathHist ω t = l} := by
    intro t
    induction t with
    | zero =>
      intro l
      by_cases hl : l = []
      · subst hl; simp [pathHist]
      · have : {ω : ℕ → α | pathHist ω 0 = l} = ∅ := by
          ext ω; simp only [pathHist, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hl h.symm
        rw [this]; exact MeasurableSet.empty
    | succ t ih =>
      intro l
      cases l with
      | nil =>
        have : {ω : ℕ → α | pathHist ω (t + 1) = []} = ∅ := by
          ext ω; simp [pathHist]
        rw [this]; exact MeasurableSet.empty
      | cons x l =>
        have : {ω : ℕ → α | pathHist ω (t + 1) = x :: l} =
            (fun ω : ℕ → α => ω t) ⁻¹' {x} ∩ {ω | pathHist ω t = l} := by
          ext ω; simp [pathHist]
        rw [this]
        exact (measurable_pi_apply t (measurableSet_singleton x)).inter (ih l)
  have : {ω : ℕ → α | Q (pathHist ω m)} = ⋃ l ∈ {l : List α | Q l}, {ω | pathHist ω m = l} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun l _ => hcyl m l

/-- (helper) Whether the last round of a history brought a harm. -/
def harmAt (harm : List α → α → Bool) : List α → Bool
  | [] => false
  | x :: h => harm h x

/-- (helper) The events of `measure_cyl_harm` are measurable. -/
theorem measurableSet_harm_after (harm : List α → α → Bool) (k n : ℕ) (l : List α) :
    MeasurableSet {ω : ℕ → α | pathHist ω k = l ∧ ∃ i < n, harm (pathHist ω (k + i)) (ω (k + i)) = true} := by
  have : {ω : ℕ → α | pathHist ω k = l ∧ ∃ i < n, harm (pathHist ω (k + i)) (ω (k + i)) = true} =
      {ω | pathHist ω k = l} ∩ ⋃ i ∈ Finset.range n, {ω | harmAt harm (pathHist ω (k + i + 1)) = true} := by
    ext ω
    simp [harmAt, pathHist]
  rw [this]
  exact (measurableSet_hist k (fun h => h = l)).inter
    (Finset.measurableSet_biUnion _ fun i _ => measurableSet_hist (k + i + 1) (fun h => harmAt harm h = true))

/-- (helper) The event "a harm in one of the `n` rounds after the first `|h|`, the path beginning with `h`" has
chance `mass h · harmWithin n h`. -/
theorem measure_cyl_harm (P : Process α) (μ : Measure (ℕ → α)) (hμ : IsPathLaw P μ)
    (harm : List α → α → Bool) :
    ∀ n (h : List α), μ {ω | pathHist ω h.length = h ∧
        ∃ i < n, harm (pathHist ω (h.length + i)) (ω (h.length + i)) = true} =
      ENNReal.ofReal (Measured.mass P h * harmWithin P harm n h) := by
  intro n
  induction n with
  | zero =>
    intro h
    simp [harmWithin]
  | succ n ih =>
    intro h
    set T : α → Set (ℕ → α) := fun x =>
      if harm h x = true then {ω | pathHist ω (x :: h).length = x :: h} else
        {ω | pathHist ω (x :: h).length = x :: h ∧
          ∃ i < n, harm (pathHist ω ((x :: h).length + i)) (ω ((x :: h).length + i)) = true} with hT
    have hlen : ∀ (x : α) (j : ℕ), (x :: h).length + j = h.length + (j + 1) := by
      intro x j; simp only [List.length_cons]; omega
    have hsub : ∀ x ω, ω ∈ T x → pathHist ω (x :: h).length = x :: h := by
      intro x ω hω
      by_cases hx : harm h x = true
      · simp only [hT, hx, ite_true, Set.mem_ofPred_eq] at hω; exact hω
      · simp only [hT, hx, Bool.false_eq_true, ite_false, Set.mem_ofPred_eq] at hω; exact hω.1
    have hset : {ω : ℕ → α | pathHist ω h.length = h ∧
        ∃ i < n + 1, harm (pathHist ω (h.length + i)) (ω (h.length + i)) = true} = ⋃ x ∈ Finset.univ, T x := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · rintro ⟨hh, i, hi, hharm⟩
        refine ⟨ω h.length, ?_⟩
        have hcons : pathHist ω (ω h.length :: h).length = ω h.length :: h := by
          show pathHist ω (h.length + 1) = ω h.length :: h
          simp [pathHist, hh]
        by_cases hx : harm h (ω h.length) = true
        · simp only [hT, hx, ite_true, Set.mem_ofPred_eq]; exact hcons
        · simp only [hT, hx, Bool.false_eq_true, ite_false, Set.mem_ofPred_eq]
          refine ⟨hcons, ?_⟩
          cases i with
          | zero => simp only [add_zero, hh] at hharm; exact absurd hharm hx
          | succ j =>
            refine ⟨j, by omega, ?_⟩
            rw [hlen]; exact hharm
      · rintro ⟨x, hω⟩
        have hc := hsub x ω hω
        have hc' : pathHist ω (h.length + 1) = x :: h := hc
        simp only [pathHist, List.cons.injEq] at hc'
        refine ⟨hc'.2, ?_⟩
        by_cases hx : harm h x = true
        · exact ⟨0, by omega, by simp only [add_zero, hc'.1, hc'.2]; exact hx⟩
        · simp only [hT, hx, Bool.false_eq_true, ite_false, Set.mem_ofPred_eq] at hω
          obtain ⟨j, hj, hharm⟩ := hω.2
          exact ⟨j + 1, by omega, by rw [← hlen x j]; exact hharm⟩
    have hmeas : ∀ x ∈ (Finset.univ : Finset α), MeasurableSet (T x) := by
      intro x _
      by_cases hx : harm h x = true
      · simp only [hT, hx, ite_true]
        exact measurableSet_hist _ (fun l => l = x :: h)
      · simp only [hT, hx, Bool.false_eq_true, ite_false]
        exact measurableSet_harm_after harm _ n _
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset α)) T := by
      intro x _ y _ hxy
      refine Set.disjoint_left.mpr fun ω hx hy => hxy ?_
      have h1 : pathHist ω (h.length + 1) = x :: h := hsub x ω hx
      have h2 : pathHist ω (h.length + 1) = y :: h := hsub y ω hy
      rw [h1] at h2
      exact (List.cons.inj h2).1
    rw [hset, measure_biUnion_finset hdisj hmeas]
    have hterm : ∀ x, μ (T x) = ENNReal.ofReal (Measured.mass P (x :: h) *
        (if harm h x = true then 1 else harmWithin P harm n (x :: h))) := by
      intro x
      by_cases hx : harm h x = true
      · simp only [hT, hx, ite_true, mul_one]; exact hμ (x :: h)
      · simp only [hT, hx, Bool.false_eq_true, ite_false]; exact ih (x :: h)
    simp only [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ =>
      mul_nonneg (Measured.mass_nonneg P _) (by split_ifs; exacts [zero_le_one, harmWithin_nonneg P harm n _])]
    congr 1
    show _ = Measured.mass P h * ∑ x, P.law h x * (if harm h x = true then 1 else harmWithin P harm n (x :: h))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    show Measured.mass P h * P.law h x * _ = _
    ring

/-- (helper) A law of the paths is a probability measure. -/
theorem isProbabilityMeasure_of_isPathLaw (P : Process α) (μ : Measure (ℕ → α)) (hμ : IsPathLaw P μ) :
    IsProbabilityMeasure μ := by
  have h := hμ []
  have e : {ω : ℕ → α | pathHist ω ([] : List α).length = []} = Set.univ := by
    ext ω; simp [pathHist]
  rw [e] at h
  exact ⟨by rw [h]; simp [Measured.mass]⟩

/-- **The chance within `T` rounds is the measure of an event of the paths.** If `μ` is a law of the paths of `P`, the
chance of a harm within `T` rounds is the measure of the paths with a harm in one of rounds `0, …, T − 1`, and the
chance that the certificate fails within `T` rounds is the measure of the paths on which `G` fails after one of them. -/
theorem measure_harmBy (P : Process α) (μ : Measure (ℕ → α)) (hμ : IsPathLaw P μ) (harm : List α → α → Bool)
    (G : List α → Bool) (T : ℕ) :
    μ.real {ω | ∃ t < T, harm (pathHist ω t) (ω t) = true} = harmWithin P harm T [] ∧
      μ.real {ω | ∃ t < T, G (pathHist ω (t + 1)) = false} = failWithin P G T [] := by
  have key : ∀ hm : List α → α → Bool,
      μ.real {ω | ∃ t < T, hm (pathHist ω t) (ω t) = true} = harmWithin P hm T [] := by
    intro hm
    have h1 := measure_cyl_harm P μ hμ hm T []
    have e : {ω : ℕ → α | pathHist ω ([] : List α).length = [] ∧
        ∃ i < T, hm (pathHist ω (([] : List α).length + i)) (ω (([] : List α).length + i)) = true} =
        {ω | ∃ t < T, hm (pathHist ω t) (ω t) = true} := by
      ext ω; simp [pathHist]
    rw [e] at h1
    rw [measureReal_def, h1, Measured.mass, one_mul, ENNReal.toReal_ofReal (harmWithin_nonneg P hm T [])]
  refine ⟨key harm, ?_⟩
  rw [failWithin_eq_harmWithin, ← key]
  congr 1
  ext ω
  simp [pathHist]

/-- **The chance ever is the measure of the event "in some round", ever.** If `μ` is a law of the paths of `P`, the
measure of the paths with a harm in some round is `harmEver P harm []`, and the measure of the paths on which the
certificate fails after some round is `failEver P G []`. -/
theorem measure_harmEver (P : Process α) (μ : Measure (ℕ → α)) (hμ : IsPathLaw P μ) (harm : List α → α → Bool)
    (G : List α → Bool) :
    μ.real {ω | ∃ t, harm (pathHist ω t) (ω t) = true} = harmEver P harm [] ∧
      μ.real {ω | ∃ t, G (pathHist ω (t + 1)) = false} = failEver P G [] := by
  haveI := isProbabilityMeasure_of_isPathLaw P μ hμ
  have lim : ∀ (p : (ℕ → α) → ℕ → Prop) (v : ℕ → ℝ) (L : ℝ),
      (∀ T, μ.real {ω | ∃ t < T, p ω t} = v T) → Tendsto v atTop (𝓝 L) →
      μ.real {ω | ∃ t, p ω t} = L := by
    intro p v L hv hL
    have hmono : Monotone fun T => {ω | ∃ t < T, p ω t} := by
      intro T T' hTT' ω ⟨t, ht, hp⟩
      exact ⟨t, lt_of_lt_of_le ht hTT', hp⟩
    have hU : (⋃ T, {ω | ∃ t < T, p ω t}) = {ω | ∃ t, p ω t} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, t, _, hp⟩ => ⟨t, hp⟩, fun ⟨t, hp⟩ => ⟨t + 1, t, by omega, hp⟩⟩
    have h1 := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hU] at h1
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h1
    have h3 : Tendsto v atTop (𝓝 (μ.real {ω | ∃ t, p ω t})) := by
      refine h2.congr fun T => ?_
      rw [← hv T]
      rfl
    exact tendsto_nhds_unique h3 hL
  exact ⟨lim _ _ _ (fun T => (measure_harmBy P μ hμ harm G T).1) (tendsto_harmWithin P harm G []).1,
    lim _ _ _ (fun T => (measure_harmBy P μ hμ harm G T).2) (tendsto_harmWithin P harm G []).2⟩

/-- **Theorem 5.1 for `T = ∞`, on the paths.** Let `μ` be a law of the paths of the process. Under cover and spend,
with the certificates holding at the start, the chance of a severe harm in some round, ever, is at most the chance
that the certificates fail after some round, ever, plus `L₀`; and so at most `δ + L₀` when that chance is at most
`δ`. -/
theorem ledger_paths (P : Process α) (μ : Measure (ℕ → α)) (hμ : IsPathLaw P μ) (harm : List α → α → Bool)
    (G : List α → Bool) (L₀ δ : ℝ) (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h)
    (hG : G [] = true) (hδ : μ.real {ω | ∃ t, G (pathHist ω (t + 1)) = false} ≤ δ) :
    μ.real {ω | ∃ t, harm (pathHist ω t) (ω t) = true} ≤
        μ.real {ω | ∃ t, G (pathHist ω (t + 1)) = false} + L₀ ∧
      μ.real {ω | ∃ t, harm (pathHist ω t) (ω t) = true} ≤ δ + L₀ := by
  obtain ⟨e1, e2⟩ := measure_harmEver P μ hμ harm G
  rw [e2] at hδ
  rw [e1, e2]
  exact ledger_root_ever P harm G L₀ δ a hcover hspend hG hδ

end Paths

/-! ## C. Corollary 5.2 for `T = ∞`, and the guarantee display -/

section Observed

variable {α : Type} [Fintype α]

/-- **Corollary 5.2, second form, for `T = ∞`.** Under the premises of `Veil.Measured.ledger_joint_cover` (cover of
the joint event given what the bottleneck observes, spend along every reachable history), the chance of a severe harm
ever is at most the chance that the certificates fail ever plus `L₀`. -/
theorem ledger_joint_cover_ever {β : Type} [DecidableEq β] (P : Process α) (obs : α → β)
    (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List β → ℝ)
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) :
    harmEver P harm [] ≤ failEver P G [] + L₀ := by
  refine ciSup_le fun T => ?_
  have := Measured.ledger_joint_cover P obs harm G L₀ a hcover hspend hG T
  linarith [failWithin_le_failEver P G T []]

/-- **The guarantee (Section 10, "The guarantee"), with the allotments summed.** On the world's histories, with the
allotments `a ≥ 0` functions of what the bottleneck observes, cover of the joint event, spend along every path, and
`Pr(G fails ever) ≤ δ`, `δ + L₀ ≤ ε`: for every `T`, the chance of a severe harm by `T` is at most the chance that the
certificates fail by `T` plus `Σ_{t<T} E[a_t]` (the allotments, which may depend on the path, in expectation), and that
is at most `ε`; and so for the chance of a harm ever, which is at most `Pr(G fails ever) + Σ_t E[a_t]`, with
`Σ_t E[a_t] ≤ L₀`. -/
theorem guarantee_display {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (harm : List α → α → Bool)
    (G : List α → Bool) (L₀ δ ε : ℝ) (a : List β → ℝ) (ha0 : ∀ o, 0 ≤ a o)
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) (hδ : failEver P G [] ≤ δ) (hε : δ + L₀ ≤ ε) :
    (∀ T, harmWithin P harm T [] ≤
        failWithin P G T [] + ∑ t ∈ Finset.range T, Measured.extMean P t [] (fun h => a (h.map obs)) ∧
      failWithin P G T [] + ∑ t ∈ Finset.range T, Measured.extMean P t [] (fun h => a (h.map obs)) ≤ ε) ∧
    harmEver P harm [] ≤ failEver P G [] + ∑' t, Measured.extMean P t [] (fun h => a (h.map obs)) ∧
    ∑' t, Measured.extMean P t [] (fun h => a (h.map obs)) ≤ L₀ ∧ harmEver P harm [] ≤ ε := by
  set A : ℕ → ℝ := fun t => Measured.extMean P t [] (fun h => a (h.map obs)) with hA
  have hA0 : ∀ t, 0 ≤ A t := fun t => Measured.extMean_nonneg P t [] _ fun h => ha0 _
  have hAL : ∀ T, ∑ t ∈ Finset.range T, A t ≤ L₀ := by
    intro T
    have h1 := Measured.extMean_spend P L₀ (fun h' => a (h'.map obs)) hspend T [] trivial
    simp only [remaining] at h1
    rw [Finset.sum_range_succ] at h1
    linarith [hA0 T]
  have hsum : Summable A := summable_of_sum_range_le hA0 hAL
  have hharm : ∀ T, harmWithin P harm T [] ≤ failWithin P G T [] + ∑ t ∈ Finset.range T, A t := by
    intro T
    have h1 := Measured.harm_le_fail_add P harm G T [] hG
    have h2 := Finset.sum_le_sum (s := Finset.range T) fun t _ => Measured.joint_mean_le P obs harm G a hcover t
    linarith
  have hever : harmEver P harm [] ≤ failEver P G [] + ∑' t, A t := by
    refine ciSup_le fun T => ?_
    have := hharm T
    have := failWithin_le_failEver P G T []
    have := hsum.sum_le_tsum (Finset.range T) fun t _ => hA0 t
    linarith
  have htL : ∑' t, A t ≤ L₀ := Real.tsum_le_of_sum_range_le hA0 hAL
  refine ⟨fun T => ⟨hharm T, ?_⟩, hever, htL, by linarith⟩
  linarith [failWithin_le_failEver P G T [], hAL T]

/-- (helper) The mean over the next `t` rounds of the constant `1` is `1`. -/
theorem extMean_one (P : Process α) : ∀ (t : ℕ) (h : List α), Measured.extMean P t h (fun _ => 1) = 1 := by
  intro t
  induction t with
  | zero => intro h; rfl
  | succ t ih =>
    intro h
    rw [Measured.extMean_succ']
    simp only [ih, mul_one, P.total]

/-- **The guarantee with a schedule fixed in advance.** If the allotment depends only on the round, `a o = s |o|`, the
display holds as printed: `Pr(severe harm by T) ≤ Pr(G fails by T) + Σ_{t<T} s t ≤ ε`, and ever,
`Pr(severe harm ever) ≤ Pr(G fails ever) + Σ_t s t ≤ ε`. -/
theorem guarantee_display_schedule {β : Type} [DecidableEq β] (P : Process α) (obs : α → β)
    (harm : List α → α → Bool) (G : List α → Bool) (L₀ δ ε : ℝ) (s : ℕ → ℝ) (hs0 : ∀ t, 0 ≤ s t)
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ s o.length * Measured.obsMass P obs t o)
    (hspend : ∀ h, Reach P h → s (h.map obs).length ≤ remaining L₀ (fun h' => s (h'.map obs).length) h)
    (hG : G [] = true) (hδ : failEver P G [] ≤ δ) (hε : δ + L₀ ≤ ε) :
    (∀ T, harmWithin P harm T [] ≤ failWithin P G T [] + ∑ t ∈ Finset.range T, s t ∧
      failWithin P G T [] + ∑ t ∈ Finset.range T, s t ≤ ε) ∧
    harmEver P harm [] ≤ failEver P G [] + ∑' t, s t ∧ harmEver P harm [] ≤ ε := by
  have hE : ∀ t, Measured.extMean P t [] (fun h => s (h.map obs).length) = s t := by
    intro t
    rw [Measured.extMean_root]
    have : ∀ f : Fin t → α, Measured.mass P (List.ofFn f) * s ((List.ofFn f).map obs).length =
        s t * Measured.mass P (List.ofFn f) := by
      intro f; rw [List.length_map, List.length_ofFn, mul_comm]
    simp only [this, ← Finset.mul_sum]
    have h1 := Measured.extMean_root P t (fun _ => 1)
    rw [extMean_one] at h1
    simp only [mul_one] at h1
    rw [← h1, mul_one]
  obtain ⟨h1, h2, -, h4⟩ := guarantee_display P obs harm G L₀ δ ε (fun o => s o.length) (fun o => hs0 _)
    hcover hspend hG hδ hε
  simp only [hE] at h1 h2
  exact ⟨h1, h2, h4⟩

/-- **The guarantee with δ split (Section 11, "Two jobs for δ").** Under the premises of `guarantee_display`, if the
chance that the certificates fail ever is at most `δ_stat + δ_str`, then `Pr(severe harm ever) ≤ Σ_t E[a_t] + δ_stat
+ δ_str`. -/
theorem guarantee_split_ever {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (harm : List α → α → Bool)
    (G : List α → Bool) (L₀ δstat δstr : ℝ) (a : List β → ℝ) (ha0 : ∀ o, 0 ≤ a o)
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) (hδ : failEver P G [] ≤ δstat + δstr) :
    harmEver P harm [] ≤ (∑' t, Measured.extMean P t [] (fun h => a (h.map obs))) + δstat + δstr := by
  obtain ⟨-, h2, -, -⟩ := guarantee_display P obs harm G L₀ (δstat + δstr) (δstat + δstr + L₀) a ha0 hcover
    hspend hG hδ le_rfl
  linarith

/-- **Corollary 5.2, first form, from every observed history.** Under the premises of `Veil.Effects.ledger_observed`,
at every observed history `hy` of positive chance at which the certificates hold, the chance, given `hy`, of a severe
harm within the next `n` rounds is at most the chance, given `hy`, that the certificates fail within them plus what
remains of the allowance at `hy`. -/
theorem ledger_observed_from {β : Type} [Fintype β] (P : Process α) (obs : α → β)
    (harmY : List β → β → Bool) (GY : List β → Bool) (L₀ : ℝ) (a : List β → ℝ)
    (hcover : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true →
      Effects.fiberSum obs (fun hx => Effects.pathWeight P hx *
        harmNext P (fun h x => harmY (h.map obs) (obs x)) hx) hy ≤
        a hy * Effects.fiberSum obs (Effects.pathWeight P) hy)
    (hspend : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true → a hy ≤ remaining L₀ a hy)
    (n : ℕ) (hy : List β) (hpos : 0 < Effects.fiberSum obs (Effects.pathWeight P) hy) (hGy : GY hy = true) :
    Effects.fiberSum obs (fun hx => Effects.pathWeight P hx *
        harmWithin P (fun h x => harmY (h.map obs) (obs x)) n hx) hy /
        Effects.fiberSum obs (Effects.pathWeight P) hy ≤
      Effects.fiberSum obs (fun hx => Effects.pathWeight P hx *
        failWithin P (fun h => GY (h.map obs)) n hx) hy / Effects.fiberSum obs (Effects.pathWeight P) hy +
        remaining L₀ a hy := by
  have h := Effects.ledger_observed_fiber P obs harmY GY L₀ a hcover hspend n hy hGy
  rw [div_add' _ _ _ hpos.ne', div_le_div_iff_of_pos_right hpos]
  linarith

/-- **Corollary 5.2, first form, for `T = ∞`.** Under the premises of `Veil.Effects.ledger_observed`, the chance of a
severe harm ever is at most the chance that the certificates fail ever plus `L₀`. -/
theorem ledger_observed_ever {β : Type} [Fintype β] (P : Process α) (obs : α → β)
    (harmY : List β → β → Bool) (GY : List β → Bool) (L₀ : ℝ) (a : List β → ℝ)
    (hcover : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true →
      Effects.fiberSum obs (fun hx => Effects.pathWeight P hx *
        harmNext P (fun h x => harmY (h.map obs) (obs x)) hx) hy ≤
        a hy * Effects.fiberSum obs (Effects.pathWeight P) hy)
    (hspend : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true → a hy ≤ remaining L₀ a hy)
    (hG : GY [] = true) :
    harmEver P (fun h x => harmY (h.map obs) (obs x)) [] ≤ failEver P (fun h => GY (h.map obs)) [] + L₀ := by
  refine ciSup_le fun T => ?_
  have := Effects.ledger_observed P obs harmY GY L₀ a hcover hspend hG T
  linarith [failWithin_le_failEver P (fun h => GY (h.map obs)) T []]

/-- (helper) A chance of failure is at most one. -/
theorem failWithin_le_one (P : Process α) (G : List α → Bool) (n : ℕ) (h : List α) : failWithin P G n h ≤ 1 := by
  rw [failWithin_eq_harmWithin]; exact harmWithin_le_one P _ n h

/-- (helper) Failures charged round by round, summed over the world's histories behind each observed history. -/
theorem fiber_fail_le_sum {β : Type} [Fintype β] (P : Process α) (obs : α → β) (GY : List β → Bool)
    (δ : ℕ → ℝ) (hδ0 : ∀ t, 0 ≤ δ t)
    (hδ : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true →
      Effects.fiberSum obs (fun hx => Effects.pathWeight P hx * failNext P (fun h => GY (h.map obs)) hx) hy ≤
        δ hy.length * Effects.fiberSum obs (Effects.pathWeight P) hy) :
    ∀ (n : ℕ) (hy : List β), GY hy = true →
      Effects.fiberSum obs (fun hx => Effects.pathWeight P hx * failWithin P (fun h => GY (h.map obs)) n hx) hy ≤
        (∑ t ∈ Finset.range n, δ (hy.length + t)) * Effects.fiberSum obs (Effects.pathWeight P) hy := by
  intro n
  induction n with
  | zero =>
    intro hy _
    have : Effects.fiberSum obs (fun hx => Effects.pathWeight P hx *
        failWithin P (fun h => GY (h.map obs)) 0 hx) hy = 0 :=
      (Effects.fiberSum_congr obs hy _ (fun _ => 0) fun hx _ => by simp [failWithin]).trans
        (Effects.fiberSum_zero obs hy)
    rw [this]; simp
  | succ n ih =>
    intro hy hGy
    have hW0 := Effects.fiberSum_nonneg obs hy (Effects.pathWeight P) (fun hx _ => Effects.pathWeight_nonneg P hx)
    set S' := ∑ t ∈ Finset.range n, δ (hy.length + 1 + t) with hS'
    have hS'0 : 0 ≤ S' := Finset.sum_nonneg fun t _ => hδ0 _
    have hsplit : ∑ t ∈ Finset.range (n + 1), δ (hy.length + t) = S' + δ hy.length := by
      rw [Finset.sum_range_succ', add_zero, hS']
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1; omega
    rcases hW0.eq_or_lt with h0 | hpos
    · have hle : Effects.fiberSum obs (fun hx => Effects.pathWeight P hx *
          failWithin P (fun h => GY (h.map obs)) (n + 1) hx) hy ≤
          Effects.fiberSum obs (Effects.pathWeight P) hy :=
        Effects.fiberSum_mono obs hy _ _ fun hx _ =>
          mul_le_of_le_one_right (Effects.pathWeight_nonneg P hx) (failWithin_le_one P _ (n + 1) hx)
      rw [← h0] at hle ⊢
      simpa using hle
    · have eF : Effects.fiberSum obs
          (fun hx => Effects.pathWeight P hx * failWithin P (fun h => GY (h.map obs)) (n + 1) hx) hy =
          ∑ y, (if GY (y :: hy) = true then
            Effects.fiberSum obs (fun hx => Effects.pathWeight P hx *
              failWithin P (fun h => GY (h.map obs)) n hx) (y :: hy) else
            Effects.fiberSum obs (Effects.pathWeight P) (y :: hy)) := by
        refine (Effects.fiberSum_step P obs (fun hx x => if GY ((x :: hx).map obs) = true then
          failWithin P (fun h => GY (h.map obs)) n (x :: hx) else 1) hy).trans ?_
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hg : GY (y :: hy) = true
        · rw [if_pos hg]
          refine Effects.fiberSum_cons_congr obs y hy _ _ fun hx x hhx hxy => ?_
          beta_reduce
          rw [List.map_cons, hhx, hxy, if_pos hg]
        · rw [if_neg hg]
          refine Effects.fiberSum_cons_congr obs y hy _ _ fun hx x hhx hxy => ?_
          beta_reduce
          rw [List.map_cons, hhx, hxy, if_neg hg, mul_one]
      have eN : Effects.fiberSum obs
          (fun hx => Effects.pathWeight P hx * failNext P (fun h => GY (h.map obs)) hx) hy =
          ∑ y, (if GY (y :: hy) = true then 0 else Effects.fiberSum obs (Effects.pathWeight P) (y :: hy)) := by
        refine (Effects.fiberSum_step P obs (fun hx x => if GY ((x :: hx).map obs) = true then 0 else 1) hy).trans ?_
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hg : GY (y :: hy) = true
        · rw [if_pos hg]
          refine (Effects.fiberSum_cons_congr obs y hy _ (fun _ => 0) fun hx x hhx hxy => ?_).trans
            (Effects.fiberSum_zero obs (y :: hy))
          beta_reduce
          rw [List.map_cons, hhx, hxy, if_pos hg, mul_zero]
        · rw [if_neg hg]
          refine Effects.fiberSum_cons_congr obs y hy _ _ fun hx x hhx hxy => ?_
          beta_reduce
          rw [List.map_cons, hhx, hxy, if_neg hg, mul_one]
      have eW := Effects.fiberWeight_split P obs hy
      have key : ∀ y : β, (if GY (y :: hy) = true then
            Effects.fiberSum obs (fun hx => Effects.pathWeight P hx *
              failWithin P (fun h => GY (h.map obs)) n hx) (y :: hy) else
            Effects.fiberSum obs (Effects.pathWeight P) (y :: hy)) ≤
          S' * Effects.fiberSum obs (Effects.pathWeight P) (y :: hy) +
            (if GY (y :: hy) = true then 0 else Effects.fiberSum obs (Effects.pathWeight P) (y :: hy)) := by
        intro y
        have hWy := Effects.fiberSum_nonneg obs (y :: hy) (Effects.pathWeight P)
          (fun hx _ => Effects.pathWeight_nonneg P hx)
        by_cases hg : GY (y :: hy) = true
        · rw [if_pos hg, if_pos hg, add_zero]
          have := ih (y :: hy) hg
          simpa [List.length_cons, hS'] using this
        · rw [if_neg hg, if_neg hg]
          nlinarith [mul_nonneg hS'0 hWy]
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset β)) fun y _ => key y
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← eF, ← eN, ← eW] at hsum
      have := hδ hy hpos hGy
      rw [hsplit]
      nlinarith

/-- **Corollary 5.2, first form, with failures charged round by round.** Under the premises of
`Veil.Effects.ledger_observed`, if moreover, at every observed history of positive chance at which the certificates
hold, the chance given it that the certificates fail in the next round is at most `δ_t` (`t` its length, `δ_t ≥ 0`),
then `Pr(severe harm by T) ≤ δ_0 + … + δ_{T−1} + L₀` for every `T`, and, if the `δ_t` have a finite sum,
`Pr(severe harm ever) ≤ Σ_t δ_t + L₀`. -/
theorem ledger_observed_total {β : Type} [Fintype β] (P : Process α) (obs : α → β)
    (harmY : List β → β → Bool) (GY : List β → Bool) (L₀ : ℝ) (a : List β → ℝ) (δ : ℕ → ℝ)
    (hcover : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true →
      Effects.fiberSum obs (fun hx => Effects.pathWeight P hx *
        harmNext P (fun h x => harmY (h.map obs) (obs x)) hx) hy ≤
        a hy * Effects.fiberSum obs (Effects.pathWeight P) hy)
    (hspend : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true → a hy ≤ remaining L₀ a hy)
    (hδ0 : ∀ t, 0 ≤ δ t)
    (hδ : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true →
      Effects.fiberSum obs (fun hx => Effects.pathWeight P hx * failNext P (fun h => GY (h.map obs)) hx) hy ≤
        δ hy.length * Effects.fiberSum obs (Effects.pathWeight P) hy)
    (hG : GY [] = true) :
    (∀ T, harmWithin P (fun h x => harmY (h.map obs) (obs x)) T [] ≤ (∑ t ∈ Finset.range T, δ t) + L₀) ∧
      (Summable δ → harmEver P (fun h x => harmY (h.map obs) (obs x)) [] ≤ (∑' t, δ t) + L₀) := by
  have hT : ∀ T, harmWithin P (fun h x => harmY (h.map obs) (obs x)) T [] ≤ (∑ t ∈ Finset.range T, δ t) + L₀ := by
    intro T
    have h1 := Effects.ledger_observed P obs harmY GY L₀ a hcover hspend hG T
    have h2 := fiber_fail_le_sum P obs GY δ hδ0 hδ T [] hG
    have e1 : ∀ f : List α → ℝ, Effects.fiberSum obs f [] = f [] := fun _ => rfl
    rw [e1, e1, show Effects.pathWeight P [] = 1 from rfl, one_mul, mul_one] at h2
    simp only [List.length_nil, zero_add] at h2
    linarith
  refine ⟨hT, fun hs => ciSup_le fun T => ?_⟩
  have := hs.sum_le_tsum (Finset.range T) fun t _ => hδ0 t
  linarith [hT T]

end Observed

/-! ## D. The guarantee with removal for `T = ∞` -/

section Removal

variable {α : Type} [Fintype α]

/-- **The guarantee with removal, ever (Section 10; Proposition 10.5).** Under the premises of
`Veil.Guarantee.guarantee_with_removal`, with the lives bound asked along every reachable history and the lives added
over all time, `Σ_t λ_t`, finite: the chance of a severe harm ever is at most the chance that the certificates fail
ever, plus `(M₀ + Σ_t λ_t)·ρ`, plus `L₀`. -/
theorem guarantee_with_removal_ever (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool)
    (L₀ : ℝ) (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h)
    (hG : G [] = true)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x)
    (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ) (hρ : ∀ t, η t / κ t ≤ ρ)
    (hratio : ∀ h, Reach P h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
    (hlam : ∀ t, 0 ≤ lam t) (hsum : Summable lam)
    (hlives : ∀ h, Reach P h → catchesAlong nc h ≤ M₀ + ∑ t ∈ Finset.range h.length, lam t) :
    harmEver P (fun h x => harm₁ h x || harm₂ h x) [] ≤ failEver P G [] + (M₀ + ∑' t, lam t) * ρ + L₀ := by
  refine ciSup_le fun T => ?_
  have h1 := Guarantee.guarantee_with_removal P harm₁ harm₂ G L₀ a nh nc η κ lam ρ M₀ T hcover hspend hG hnh0
    hnh1 hnc0 hκ hρ0 hρ hratio hlam (fun h hr _ => hlives h hr)
  have h2 : ∑ t ∈ Finset.range T, lam t ≤ ∑' t, lam t := hsum.sum_le_tsum _ fun t _ => hlam t
  have h3 := mul_le_mul_of_nonneg_right (add_le_add_left h2 M₀) hρ0
  linarith [failWithin_le_failEver P G T []]

/-- **The guarantee with removal, stopped at the certificate's first failure, ever.** Under the premises of
`Veil.GuaranteeStopped.guarantee_with_removal_stopped`, with the lives bound asked through every round that follows a
history at which the certificate has held, and `Σ_t λ_t` finite: `Pr(severe harm ever) ≤ Pr(G fails ever) +
(M₀ + Σ_t λ_t)·ρ + L₀`. -/
theorem guarantee_with_removal_stopped_ever (P : Process α) (harm₁ harm₂ : List α → α → Bool)
    (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ)
    (hcover : ∀ h, Reach P h → GuaranteeStopped.certHeld G h → harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → GuaranteeStopped.certHeld G h → a h ≤ remaining L₀ a h)
    (hG : G [] = true)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x)
    (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ) (hρ : ∀ t, η t / κ t ≤ ρ)
    (hratio : ∀ h, Reach P h → GuaranteeStopped.certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
    (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀) (hsum : Summable lam)
    (hlives : ∀ h x, Reach P (x :: h) → GuaranteeStopped.certHeld G h →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range (h.length + 1), lam t) :
    harmEver P (fun h x => harm₁ h x || harm₂ h x) [] ≤ failEver P G [] + (M₀ + ∑' t, lam t) * ρ + L₀ := by
  refine ciSup_le fun T => ?_
  have h1 := GuaranteeStopped.guarantee_with_removal_stopped P harm₁ harm₂ G L₀ a nh nc η κ lam ρ M₀ T hcover
    hspend hG hnh0 hnh1 hnc0 hκ hρ0 hρ hratio hlam hM₀ (fun h x hr hc _ => hlives h x hr hc)
  have h2 : ∑ t ∈ Finset.range T, lam t ≤ ∑' t, lam t := hsum.sum_le_tsum _ fun t _ => hlam t
  have h3 := mul_le_mul_of_nonneg_right (add_le_add_left h2 M₀) hρ0
  linarith [failWithin_le_failEver P G T []]

/-- **The guarantee in the form `η/(η + κ)`, ever (Proposition 7.20, part 3).** Under the premises of
`Veil.GuaranteeStopped.guarantee_one_identity_per_deposit`, with the deposits the adversary can lose over all time
indexed by a finite type `ι` (its lives over all time, `M₀ + Σ_t M⁺_t`, finite): the chance ever of a harm by an
identity whose deposit is not yet forfeited, or of a harm of the other kind, is at most `Pr(G fails ever) + |ι|·ρ +
L₀`. -/
theorem guarantee_one_identity_per_deposit_ever {ι : Type} [Fintype ι] (P : Process α)
    (harm caught : ι → List α → α → Bool) (harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
    (a : List α → ℝ) (η κ : ℕ → ℝ) (ρ : ℝ)
    (hcover : ∀ h, Reach P h → GuaranteeStopped.certHeld G h → harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → GuaranteeStopped.certHeld G h → a h ≤ remaining L₀ a h)
    (hG : G [] = true)
    (hη : ∀ t, 0 ≤ η t) (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ)
    (hratio : ∀ c h, Reach P h → GuaranteeStopped.certHeld G h → GuaranteeStopped.forfeited (caught c) h = false →
      κ h.length * raceHarmNext P.law (harm c) h ≤ η h.length * raceCatchNext P.law (harm c) (caught c) h) :
    harmEver P
        (fun h x => decide (∃ c, GuaranteeStopped.forfeited (caught c) h = false ∧ harm c h x = true) || harm₂ h x)
        [] ≤ failEver P G [] + (Fintype.card ι : ℝ) * ρ + L₀ := by
  refine ciSup_le fun T => ?_
  have := GuaranteeStopped.guarantee_one_identity_per_deposit P harm caught harm₂ G L₀ a η κ ρ T hcover hspend hG
    hη hκ hρ hratio
  linarith [failWithin_le_failEver P G T []]

end Removal

/-! ## E. Proposition S10.1 chained into Corollary 5.2's second form -/

section Chain

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- (helper) A history of positive chance is reachable. -/
theorem reach_of_mass_pos (P : Process α) : ∀ h, 0 < Measured.mass P h → Reach P h := by
  intro h
  induction h with
  | nil => intro _; trivial
  | cons x h ih =>
    intro hpos
    have hm := Measured.mass_nonneg P h
    have hl := P.nonneg h x
    have hpos' : 0 < Measured.mass P h * P.law h x := hpos
    refine ⟨ih (lt_of_le_of_ne hm fun h0 => ?_), lt_of_le_of_ne hl fun h0 => ?_⟩
    · rw [← h0, zero_mul] at hpos'; exact lt_irrefl _ hpos'
    · rw [← h0, mul_zero] at hpos'; exact lt_irrefl _ hpos'

/-- (helper) If an observed history has chance `0`, every world history behind it has chance `0`. -/
theorem fiber_mass_zero {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (t : ℕ) (o : List β)
    (h0 : Measured.obsMass P obs t o = 0) (f : Fin t → α) (hf : (List.ofFn f).map obs = o) :
    Measured.mass P (List.ofFn f) = 0 := by
  have hnn : ∀ g ∈ (Finset.univ : Finset (Fin t → α)),
      0 ≤ (if (List.ofFn g).map obs = o then Measured.mass P (List.ofFn g) else 0) :=
    fun g _ => by split_ifs; exacts [Measured.mass_nonneg P _, le_rfl]
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 f (Finset.mem_univ f)
  simpa [hf] using this

/-- (helper) Sums against the conditional law of the world history given the observed history `o`. -/
theorem sum_cond {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (t : ℕ) (o : List β)
    (X : (Fin t → α) → ℝ) :
    ∑ f : Fin t → α, (if (List.ofFn f).map obs = o then Measured.mass P (List.ofFn f) else 0) /
        Measured.obsMass P obs t o * X f =
      (∑ f : Fin t → α, if (List.ofFn f).map obs = o then Measured.mass P (List.ofFn f) * X f else 0) /
        Measured.obsMass P obs t o := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> ring

/-- **Proposition S10.1 chained into Corollary 5.2 (second form).** The world is a process on a finite alphabet; the
bottleneck sees `obs` of each outcome, and chooses the exposures `e o` and holds records `u o` as functions of what
it has seen. At each world history `h` (which includes everything the adversary knows), the next round is blind or
not (`blind h`), the adversary holds the parties `A h`, attempts through party `p` with chance `att h p ∈ [0, 1]`, its
attempt escapes with chance `esc h p ∈ [0, 1]` (at most `ρ_k` where the certificates hold and the round is not
blind), and an escape harms with chance `hm h p ≤ γ·e p`; the parties' own term is `own h`. Suppose that where the
certificates hold the adversary holds at most `m` parties and the chance of a harm through the bottleneck is at most
the union bound over its parties plus the own term; that, given each observed history, the round is blind while the
certificates hold with chance at most `s̄`, and the own term while they hold averages to at most `Σ_p u p·e p`. Then,
given each observed history, the chance that the certificates hold and the next round brings a harm is at most the
certified hazard `γ·ῑ·Top_m(e) + Σ_p u p·e p` with `ῑ = s̄ + (1 − s̄)ρ_k` (the cover premise of Corollary 5.2's second
form, derived, not assumed); and if the allotments cover that hazard and are spent along every path from `L₀`,
`Pr(severe harm by T) ≤ Pr(G fails by T) + L₀` for every `T`, and `Pr(severe harm ever) ≤ Pr(G fails ever) + L₀`,
whatever the adversary foresees. -/
theorem foresight_chain {β : Type} [DecidableEq β] (P : Process α) (obs : α → β)
    (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List β → ℝ) (m : ℕ) (γ ρk sbar : ℝ)
    (u e : List β → ι → ℝ) (blind : List α → Bool) (A : List α → Finset ι) (att esc hm : List α → ι → ℝ)
    (own : List α → ℝ)
    (hm_le : m ≤ Fintype.card ι) (hγ : 0 ≤ γ) (hρ0 : 0 ≤ ρk) (hρ1 : ρk ≤ 1) (he : ∀ o p, 0 ≤ e o p)
    (hs : ∀ (t : ℕ) (o : List β), ∑ f : Fin t → α, (if (List.ofFn f).map obs = o then
        Measured.mass P (List.ofFn f) * (if blind (List.ofFn f) && G (List.ofFn f) then 1 else 0) else 0) ≤
        sbar * Measured.obsMass P obs t o)
    (hA : ∀ h, G h = true → (A h).card ≤ m)
    (hatt0 : ∀ h p, 0 ≤ att h p) (hatt1 : ∀ h p, att h p ≤ 1)
    (hesc0 : ∀ h p, 0 ≤ esc h p) (hesc1 : ∀ h p, esc h p ≤ 1)
    (hdraw : ∀ h p, G h = true → blind h = false → esc h p ≤ ρk)
    (hhm0 : ∀ h p, 0 ≤ hm h p) (hhm : ∀ h p, G h = true → hm h p ≤ γ * e (h.map obs) p)
    (hharm : ∀ h, Reach P h → G h = true →
      harmNext P harm h ≤ ∑ p ∈ A h, att h p * esc h p * hm h p + own h)
    (hown : ∀ (t : ℕ) (o : List β), ∑ f : Fin t → α, (if (List.ofFn f).map obs = o then
        Measured.mass P (List.ofFn f) * (if G (List.ofFn f) then own (List.ofFn f) else 0) else 0) ≤
        (∑ p, u o p * e o p) * Measured.obsMass P obs t o)
    (hcap : ∀ o, hazard m (γ * (sbar + (1 - sbar) * ρk)) (u o) (e o) ≤ a o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) :
    (∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤
      hazard m (γ * (sbar + (1 - sbar) * ρk)) (u o) (e o) * Measured.obsMass P obs t o) ∧
    (∀ T, harmWithin P harm T [] ≤ failWithin P G T [] + L₀) ∧
    harmEver P harm [] ≤ failEver P G [] + L₀ := by
  have hjoint : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤
      hazard m (γ * (sbar + (1 - sbar) * ρk)) (u o) (e o) * Measured.obsMass P obs t o := by
    intro t o
    rcases (Measured.obsMass_nonneg P obs t o).eq_or_lt with h0 | hW
    · rw [← h0, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun f _ => ?_)
      by_cases hf : (List.ofFn f).map obs = o
      · rw [if_pos hf, fiber_mass_zero P obs t o h0.symm f hf, zero_mul]
      · rw [if_neg hf]
    · set W := Measured.obsMass P obs t o with hWdef
      set P' : (Fin t → α) → ℝ := fun f =>
        (if (List.ofFn f).map obs = o then Measured.mass P (List.ofFn f) else 0) / W with hP'
      set A' : (Fin t → α) → Finset ι := fun f =>
        if (List.ofFn f).map obs = o then A (List.ofFn f) else ∅ with hA'
      set hm' : (Fin t → α) → ι → ℝ := fun f p =>
        if (List.ofFn f).map obs = o then hm (List.ofFn f) p else 0 with hhm'
      set own' : ℝ := (∑ f : Fin t → α, if (List.ofFn f).map obs = o then
        Measured.mass P (List.ofFn f) * (if G (List.ofFn f) then own (List.ofFn f) else 0) else 0) / W with hown'
      have hP0 : ∀ f, 0 ≤ P' f := fun f =>
        div_nonneg (by split_ifs; exacts [Measured.mass_nonneg P _, le_rfl]) hW.le
      have hP1 : ∑ f, P' f = 1 := by
        rw [hP', ← Finset.sum_div]
        exact div_self hW.ne'
      have hs' : ∑ f, P' f * (if blind (List.ofFn f) && G (List.ofFn f) then 1 else 0) ≤ sbar := by
        rw [hP', sum_cond P obs t o (fun f => if blind (List.ofFn f) && G (List.ofFn f) then 1 else 0),
          div_le_iff₀ hW]
        exact hs t o
      have hA'' : ∀ f, G (List.ofFn f) = true → (A' f).card ≤ m := by
        intro f hf
        simp only [hA']
        split_ifs
        · exact hA _ hf
        · simp
      have hhm0' : ∀ f p, 0 ≤ hm' f p := fun f p => by
        simp only [hhm']; split_ifs; exacts [hhm0 _ _, le_rfl]
      have hhm'' : ∀ f p, G (List.ofFn f) = true → hm' f p ≤ γ * e o p := by
        intro f p hf
        simp only [hhm']
        split_ifs with hfo
        · have := hhm (List.ofFn f) p hf; rwa [hfo] at this
        · exact mul_nonneg hγ (he o p)
      have hown'' : own' ≤ ∑ p, u o p * e o p := by
        rw [hown', div_le_iff₀ hW]; exact hown t o
      have hS : Measured.jointHarm P obs harm G t o / W ≤
          ∑ f, P' f * (if G (List.ofFn f) then
            ∑ p ∈ A' f, att (List.ofFn f) p * esc (List.ofFn f) p * hm' f p else 0) + own' := by
        rw [hP', sum_cond P obs t o, hown', ← add_div, div_le_div_iff_of_pos_right hW, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun f _ => ?_
        split_ifs with hfo hg hg
        · rcases (Measured.mass_nonneg P (List.ofFn f)).eq_or_lt with hm0 | hmpos
          · rw [← hm0]; simp
          · have hr := reach_of_mass_pos P _ hmpos
            have := hharm (List.ofFn f) hr hg
            simp only [hA', hhm', hfo, ite_true]
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left this hmpos.le
        · simp
        · simp
      have hc := Measured.foresight_cover_joint m γ ρk sbar (Measured.jointHarm P obs harm G t o / W) own' P'
        (fun f => blind (List.ofFn f)) (fun f => G (List.ofFn f)) A' (fun f => att (List.ofFn f))
        (fun f => esc (List.ofFn f)) hm' (u o) (e o) hm_le hP0 hP1 hs' hγ hρ0 hρ1 (he o) hA''
        (fun f p => hatt0 _ p) (fun f p => hatt1 _ p) (fun f p => hesc0 _ p) (fun f p => hesc1 _ p)
        (fun f p hf hb => hdraw _ p hf hb) hhm0' hhm'' hown'' hS
      rwa [div_le_iff₀ hW] at hc
  refine ⟨hjoint, fun T => Measured.foresight_ledger_joint P obs harm G L₀ a m γ ρk sbar u e hjoint hcap hspend hG T,
    ?_⟩
  refine ledger_joint_cover_ever P obs harm G L₀ a (fun t o => (hjoint t o).trans ?_) hspend hG
  exact mul_le_mul_of_nonneg_right (hcap o) (Measured.obsMass_nonneg P obs t o)

end Chain

/-! ## F. Debits from qualified strata (Section 5; Proposition 5.6(3); Appendix D, round 3) -/

section Strata

/-- **Debits from qualified strata, one round.** Given what the bottleneck has observed, let the round's outcomes `ω`
have weights `P ω`, let `Z ω` be the stratum (finitely many), and `j ω` the chance that the certificates hold and the
round brings a severe harm. Suppose that in each stratum `z` the evidence supports `u z` (stated without division: the
joint chance in the stratum is at most `u z` times the stratum's chance), and that the law of the stratum lies in a set
`W` of laws fixed by the same evidence. Then any debit `a` with `a ≥ Σ_z w_z u_z` for every `w ∈ W` (that is,
`a ≥ sup_{w ∈ W} Σ_z w_z u_z`) covers the round: `Σ_ω P ω · j ω ≤ a`. -/
theorem strata_debit_round {Ω ζ : Type} [Fintype Ω] [Fintype ζ] [DecidableEq ζ] (P : Ω → ℝ) (Z : Ω → ζ)
    (j : Ω → ℝ) (u : ζ → ℝ) (W : Set (ζ → ℝ)) (a : ℝ)
    (hz : ∀ z, ∑ ω, (if Z ω = z then P ω * j ω else 0) ≤ u z * ∑ ω, (if Z ω = z then P ω else 0))
    (hW : (fun z => ∑ ω, if Z ω = z then P ω else 0) ∈ W)
    (ha : ∀ w ∈ W, ∑ z, w z * u z ≤ a) :
    ∑ ω, P ω * j ω ≤ a := by
  have split : ∀ g : Ω → ℝ, ∑ ω, g ω = ∑ z, ∑ ω, (if Z ω = z then g ω else 0) := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_ite_eq]; simp
  rw [split (fun ω => P ω * j ω)]
  refine (Finset.sum_le_sum fun z _ => hz z).trans ?_
  refine le_trans (le_of_eq ?_) (ha _ hW)
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

variable {α : Type} [Fintype α]

/-- **Debits from qualified strata (Section 5), on the world's histories.** Let the stratum of round `t` be `Z h`, a
function of the world's history `h` before the round (finitely many values), which the bottleneck need not see. Suppose
that, given each observed history `o` and stratum `z`, the chance that the certificates hold and the next round brings
a severe harm is at most `u o z` (which may depend on the action the bottleneck selects at `o`; `u o z = 1` for a stratum
the evidence does not support; stated without division), that whenever `o` has positive chance the law of the stratum
given `o` lies in the set `W o`, and that the debit `a o` is at least `Σ_z w_z·u o z` for every `w ∈ W o`. Then the
debits meet the cover premise of Corollary 5.2's second form; with spend along every path, they compose through it:
`Pr(severe harm by T) ≤ Pr(G fails by T) + L₀` for every `T`, and ever. -/
theorem strata_ledger {ζ β : Type} [Fintype ζ] [DecidableEq ζ] [DecidableEq β] (P : Process α) (obs : α → β)
    (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (Z : List α → ζ) (u : List β → ζ → ℝ)
    (W : List β → Set (ζ → ℝ)) (a : List β → ℝ)
    (hz : ∀ (t : ℕ) (o : List β) (z : ζ),
      ∑ f : Fin t → α, (if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then Measured.mass P (List.ofFn f) *
        (if G (List.ofFn f) then harmNext P harm (List.ofFn f) else 0) else 0) ≤
      u o z * ∑ f : Fin t → α, (if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then
        Measured.mass P (List.ofFn f) else 0))
    (hW : ∀ (t : ℕ) (o : List β), 0 < Measured.obsMass P obs t o →
      (fun z => (∑ f : Fin t → α, if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then
        Measured.mass P (List.ofFn f) else 0) / Measured.obsMass P obs t o) ∈ W o)
    (ha : ∀ o, ∀ w ∈ W o, ∑ z, w z * u o z ≤ a o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) :
    (∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o) ∧
    (∀ T, harmWithin P harm T [] ≤ failWithin P G T [] + L₀) ∧
    harmEver P harm [] ≤ failEver P G [] + L₀ := by
  have hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o := by
    intro t o
    rcases (Measured.obsMass_nonneg P obs t o).eq_or_lt with h0 | hWpos
    · rw [← h0, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun f _ => ?_)
      by_cases hf : (List.ofFn f).map obs = o
      · rw [if_pos hf, fiber_mass_zero P obs t o h0.symm f hf, zero_mul]
      · rw [if_neg hf]
    · set Wt := Measured.obsMass P obs t o
      set P' : (Fin t → α) → ℝ := fun f =>
        (if (List.ofFn f).map obs = o then Measured.mass P (List.ofFn f) else 0) / Wt with hP'
      have hcond : ∀ (z : ζ) (X : (Fin t → α) → ℝ),
          ∑ f, (if Z (List.ofFn f) = z then P' f * X f else 0) =
            (∑ f : Fin t → α, if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then
              Measured.mass P (List.ofFn f) * X f else 0) / Wt := by
        intro z X
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun f _ => ?_
        show (if Z (List.ofFn f) = z then
            (if (List.ofFn f).map obs = o then Measured.mass P (List.ofFn f) else 0) / Wt * X f else 0) =
          (if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then Measured.mass P (List.ofFn f) * X f else 0) / Wt
        by_cases h1 : (List.ofFn f).map obs = o
        · by_cases h2 : Z (List.ofFn f) = z
          · rw [if_pos h2, if_pos h1, if_pos ⟨h1, h2⟩]; ring
          · rw [if_neg h2, if_neg (show ¬((List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z) from fun h => h2 h.2),
              zero_div]
        · rw [if_neg (show ¬((List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z) from fun h => h1 h.1), zero_div,
            if_neg h1, zero_div, zero_mul, ite_self]
      have h := strata_debit_round P' (fun f => Z (List.ofFn f))
        (fun f => if G (List.ofFn f) then harmNext P harm (List.ofFn f) else 0) (u o) (W o) (a o)
        (fun z => by
          have e1 := hcond z (fun f => if G (List.ofFn f) then harmNext P harm (List.ofFn f) else 0)
          have e2 := hcond z (fun _ => 1)
          rw [e1, show (∑ f, if Z (List.ofFn f) = z then P' f else 0) =
            ∑ f, if Z (List.ofFn f) = z then P' f * 1 else 0 by simp only [mul_one], e2, ← mul_div_assoc,
            div_le_div_iff_of_pos_right hWpos]
          simpa only [mul_one] using hz t o z)
        (by
          convert hW t o hWpos using 1
          funext z
          have e2 := hcond z (fun _ => 1)
          simp only [mul_one] at e2
          exact e2)
        (ha o)
      rw [hP', sum_cond P obs t o, div_le_iff₀ hWpos] at h
      exact h
  refine ⟨hcover, fun T => Measured.ledger_joint_cover P obs harm G L₀ a hcover hspend hG T,
    ledger_joint_cover_ever P obs harm G L₀ a hcover hspend hG⟩

/-- (helper) A world history seen as `o` has the length of `o`. -/
theorem length_of_obs {β : Type} (obs : α → β) (t : ℕ) (o : List β) (f : Fin t → α)
    (hf : (List.ofFn f).map obs = o) : t = o.length := by
  rw [← hf]; simp

/-- (helper) An observed history of positive chance has as many rounds as it lists. -/
theorem length_of_obsMass_pos {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (t : ℕ) (o : List β)
    (h : 0 < Measured.obsMass P obs t o) : t = o.length := by
  by_contra hne
  have : Measured.obsMass P obs t o = 0 :=
    Finset.sum_eq_zero fun f _ => if_neg fun hf => hne (length_of_obs obs t o f hf)
  linarith

/-- **Debits from qualified strata, as Section 5 now states them (estimated set, strata of positive chance).** As
`strata_ledger`, with two changes. The stratum bound is asked only of strata of positive chance given `o`, as a
conditional chance: `Pr(S ∩ G | o, Z = z) ≤ u o z` where `Pr(Z = z | o) > 0`. The set `W o` may be estimated and miss
the law of the stratum: the event that it holds is part of the certificate event, that is, wherever the law of the
stratum given an observed history `o` of positive chance lies outside `W o`, the certificates fail at every world
history seen as `o` (its failure is then charged in the failure term, `δ_stat`). With debits `a o ≥ 0`, at least
`Σ_z w_z·u o z` for every `w ∈ W o`, the debits meet the cover premise of Corollary 5.2's second form, and with spend
along every path they compose through it: `Pr(severe harm by T) ≤ Pr(G fails by T) + L₀` for every `T`, and ever. -/
theorem strata_ledger_estimated {ζ β : Type} [Fintype ζ] [DecidableEq ζ] [DecidableEq β] (P : Process α)
    (obs : α → β) (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (Z : List α → ζ) (u : List β → ζ → ℝ)
    (W : List β → Set (ζ → ℝ)) (a : List β → ℝ)
    (hz : ∀ (t : ℕ) (o : List β) (z : ζ),
      0 < ∑ f : Fin t → α, (if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then
        Measured.mass P (List.ofFn f) else 0) →
      (∑ f : Fin t → α, (if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then Measured.mass P (List.ofFn f) *
        (if G (List.ofFn f) then harmNext P harm (List.ofFn f) else 0) else 0)) /
      (∑ f : Fin t → α, (if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then
        Measured.mass P (List.ofFn f) else 0)) ≤ u o z)
    (hWG : ∀ (t : ℕ) (o : List β), 0 < Measured.obsMass P obs t o →
      (fun z => (∑ f : Fin t → α, if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then
        Measured.mass P (List.ofFn f) else 0) / Measured.obsMass P obs t o) ∉ W o →
      ∀ f : Fin t → α, (List.ofFn f).map obs = o → G (List.ofFn f) = false)
    (ha0 : ∀ o, 0 ≤ a o)
    (ha : ∀ o, ∀ w ∈ W o, ∑ z, w z * u o z ≤ a o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) :
    (∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o) ∧
    (∀ T, harmWithin P harm T [] ≤ failWithin P G T [] + L₀) ∧
    harmEver P harm [] ≤ failEver P G [] + L₀ := by
  classical
  let good : List β → Prop := fun o => Measured.obsMass P obs o.length o = 0 ∨
    (fun z => (∑ f : Fin o.length → α, if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then
        Measured.mass P (List.ofFn f) else 0) / Measured.obsMass P obs o.length o) ∈ W o
  have hzm : ∀ (t : ℕ) (o : List β) (z : ζ),
      ∑ f : Fin t → α, (if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then Measured.mass P (List.ofFn f) *
        (if G (List.ofFn f) then harmNext P harm (List.ofFn f) else 0) else 0) ≤
      u o z * ∑ f : Fin t → α, (if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then
        Measured.mass P (List.ofFn f) else 0) := by
    intro t o z
    have hnn : ∀ f : Fin t → α, 0 ≤ (if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then
        Measured.mass P (List.ofFn f) else 0) := fun f => by
      split_ifs
      · exact Measured.mass_nonneg P _
      · exact le_rfl
    rcases (Finset.sum_nonneg fun f (_ : f ∈ Finset.univ) => hnn f).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      have hz0 := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => hnn f).1 h0.symm
      refine le_of_eq (Finset.sum_eq_zero fun f hf => ?_)
      have := hz0 f hf
      by_cases hc : (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z
      · rw [if_pos hc] at this; rw [if_pos hc, this, zero_mul]
      · rw [if_neg hc]
    · have := hz t o z hpos
      rwa [div_le_iff₀ hpos] at this
  refine strata_ledger P obs harm G L₀ Z (fun o z => if good o then u o z else 0)
    (fun o => if good o then W o else Set.univ) a (fun t o z => ?_) (fun t o hpos => ?_) (fun o w hw => ?_)
    hspend hG
  · by_cases hg : good o
    · simp only [if_pos hg]; exact hzm t o z
    · simp only [if_neg hg, zero_mul]
      have hpos : 0 < Measured.obsMass P obs o.length o := by
        rcases (Measured.obsMass_nonneg P obs o.length o).eq_or_lt with h | h
        · exact absurd (Or.inl h.symm) hg
        · exact h
      have hout := fun hm => hg (Or.inr hm)
      refine le_of_eq (Finset.sum_eq_zero fun f _ => ?_)
      by_cases hc : (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z
      · rw [if_pos hc]
        have ht := length_of_obs obs t o f hc.1
        subst ht
        rw [hWG _ o hpos hout f hc.1]
        simp
      · rw [if_neg hc]
  · by_cases hg : good o
    · simp only [if_pos hg]
      have ht := length_of_obsMass_pos P obs t o hpos
      subst ht
      rcases hg with h0 | hm
      · linarith
      · exact hm
    · simp only [if_neg hg]; exact Set.mem_univ _
  · by_cases hg : good o
    · simp only [if_pos hg] at hw ⊢; exact ha o w hw
    · simp only [if_neg hg, mul_zero, Finset.sum_const_zero]; exact ha0 o

/-- **An unsupported stratum is charged its whole weight.** If the evidence does not support the stratum `z₀`
(`u z₀ = 1`) and every bound is nonnegative, then for every law `w ≥ 0` of the strata the debit `Σ_z w_z u_z` is at
least the stratum's weight `w z₀`. -/
theorem unsupported_debit_ge {ζ : Type} [Fintype ζ] (u w : ζ → ℝ) (z₀ : ζ) (hu : u z₀ = 1)
    (hu0 : ∀ z, 0 ≤ u z) (hw0 : ∀ z, 0 ≤ w z) :
    w z₀ ≤ ∑ z, w z * u z := by
  have := Finset.single_le_sum (f := fun z => w z * u z) (fun z _ => mul_nonneg (hw0 z) (hu0 z))
    (Finset.mem_univ z₀)
  simpa [hu] using this

end Strata

/-! ## G. Proposition 5.6: the procedure actually selected -/

section Selected

variable {X O : Type} [Fintype X]

/-- **Proposition 5.6(2).** Cases `x` have weights `P x ≥ 0`; the bottleneck observes `o x` and assigns the case to
procedure `π (o x)` among `K`; `f k x` says whether procedure `k` fails on `x`. The assignment fails with chance at most
the sum of the procedures' failure rates on the whole population: `F ≤ Σ_k Pr(f_k = 1)`, for every assignment. -/
theorem assignment_le_sum (K : ℕ) (P : X → ℝ) (o : X → O) (π : O → Fin K) (f : Fin K → X → Bool)
    (hP : ∀ x, 0 ≤ P x) :
    ∑ x, P x * (if f (π (o x)) x then 1 else 0) ≤ ∑ k, ∑ x, P x * (if f k x then 1 else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hP x)
  exact Finset.single_le_sum (f := fun k => if f k x then (1 : ℝ) else 0)
    (fun k _ => by split_ifs <;> norm_num) (Finset.mem_univ (π (o x)))

/-- **Proposition 5.6(3).** If, for every observed value `v` of positive chance, the procedure selected at `v` fails
there with chance at most `u v` given `v` (stated without division), then `F ≤ Σ_v Pr(o = v)·u v`; and if `u v ≤ M`
for every observed value of positive chance, that is at most `M`. -/
theorem assignment_selected [Fintype O] [DecidableEq O] (K : ℕ) (P : X → ℝ) (o : X → O) (π : O → Fin K)
    (f : Fin K → X → Bool) (u : O → ℝ) (M : ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (hu : ∀ v, 0 < ∑ x, (if o x = v then P x else 0) →
      ∑ x, (if o x = v then P x * (if f (π v) x then 1 else 0) else 0) ≤ u v * ∑ x, (if o x = v then P x else 0))
    (hM : ∀ v, 0 < ∑ x, (if o x = v then P x else 0) → u v ≤ M) :
    ∑ x, P x * (if f (π (o x)) x then 1 else 0) ≤ ∑ v, (∑ x, (if o x = v then P x else 0)) * u v ∧
      ∑ v, (∑ x, (if o x = v then P x else 0)) * u v ≤ M := by
  have split : ∀ g : X → ℝ, ∑ x, g x = ∑ v, ∑ x, (if o x = v then g x else 0) := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]; simp
  have hnn : ∀ v, 0 ≤ ∑ x, (if o x = v then P x else 0) :=
    fun v => Finset.sum_nonneg fun x _ => by split_ifs; exacts [hP x, le_rfl]
  constructor
  · rw [split]
    refine Finset.sum_le_sum fun v _ => ?_
    have e : ∑ x, (if o x = v then P x * (if f (π (o x)) x then 1 else 0) else 0) =
        ∑ x, (if o x = v then P x * (if f (π v) x then 1 else 0) else 0) :=
      Finset.sum_congr rfl fun x _ => by
        by_cases h : o x = v
        · rw [if_pos h, if_pos h, h]
        · rw [if_neg h, if_neg h]
    rw [e]
    rcases (hnn v).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
      by_cases hx : o x = v
      · have hnn' : ∀ y ∈ (Finset.univ : Finset X), 0 ≤ (if o y = v then P y else 0) :=
          fun y _ => by split_ifs; exacts [hP y, le_rfl]
        have := (Finset.sum_eq_zero_iff_of_nonneg hnn').mp h0.symm x (Finset.mem_univ x)
        rw [if_pos hx] at this
        rw [if_pos hx, this, zero_mul]
      · rw [if_neg hx]
    · rw [mul_comm]; exact hu v hpos
  · calc ∑ v, (∑ x, (if o x = v then P x else 0)) * u v ≤ ∑ v, (∑ x, (if o x = v then P x else 0)) * M := by
          refine Finset.sum_le_sum fun v _ => ?_
          rcases (hnn v).eq_or_lt with h0 | hpos
          · rw [← h0]; simp
          · exact mul_le_mul_of_nonneg_left (hM v hpos) hpos.le
      _ = M := by rw [← Finset.sum_mul, ← split, hP1, one_mul]

/-- **Proposition 5.6(1).** Bounds `Pr(f_k = 1) ≤ r` for every procedure do not give `F ≤ r`: for every `K ≥ 1` and
every `r ≥ 0` with `K·r ≤ 1` there are cases with a law, an observation, an assignment and failures with
`Pr(f_k = 1) = r` for every `k` and `F = K·r`. -/
theorem component_bounds_insufficient (K : ℕ) (hK : 0 < K) (r : ℝ) (hr : 0 ≤ r) (hKr : (K : ℝ) * r ≤ 1) :
    ∃ (P : Fin (K + 1) → ℝ) (o : Fin (K + 1) → Fin (K + 1)) (π : Fin (K + 1) → Fin K)
      (f : Fin K → Fin (K + 1) → Bool),
      (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧ (∀ k, ∑ x, P x * (if f k x then 1 else 0) = r) ∧
        ∑ x, P x * (if f (π (o x)) x then 1 else 0) = K * r := by
  refine ⟨fun x => if (x : ℕ) < K then r else 1 - K * r, id,
    fun v => if h : (v : ℕ) < K then ⟨v, h⟩ else ⟨0, hK⟩, fun k x => decide ((x : ℕ) = k), ?_, ?_, ?_, ?_⟩
  · intro x; dsimp only; split_ifs; exacts [hr, by linarith]
  · dsimp only
    rw [Fin.sum_univ_castSucc]
    have e1 : ∀ i : Fin K, (if ((Fin.castSucc i : Fin (K + 1)) : ℕ) < K then r else 1 - (K : ℝ) * r) = r :=
      fun i => if_pos (by rw [Fin.coe_castSucc]; exact i.is_lt)
    have e2 : (if ((Fin.last K : Fin (K + 1)) : ℕ) < K then r else 1 - (K : ℝ) * r) = 1 - K * r :=
      if_neg (by rw [Fin.val_last]; exact lt_irrefl K)
    rw [Finset.sum_congr rfl fun i _ => e1 i, e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  · intro k
    dsimp only
    rw [Finset.sum_eq_single (Fin.castSucc k)]
    · rw [if_pos (by rw [Fin.coe_castSucc]; exact k.is_lt), if_pos (by simp)]; ring
    · intro b _ hb
      rw [show (if decide ((b : ℕ) = (k : ℕ)) = true then (1 : ℝ) else 0) = 0 from if_neg (by
        simp only [decide_eq_true_eq]
        intro h
        exact hb (Fin.ext (by rw [Fin.coe_castSucc]; exact h))), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · dsimp only
    rw [Fin.sum_univ_castSucc]
    have e1 : ∀ i : Fin K, (if ((Fin.castSucc i : Fin (K + 1)) : ℕ) < K then r else 1 - (K : ℝ) * r) *
        (if decide (((Fin.castSucc i : Fin (K + 1)) : ℕ) =
          (((if h : ((id (Fin.castSucc i) : Fin (K + 1)) : ℕ) < K then ⟨_, h⟩ else ⟨0, hK⟩ : Fin K)) : ℕ)) = true
          then 1 else 0) = r := by
      intro i
      have hi : ((id (Fin.castSucc i) : Fin (K + 1)) : ℕ) < K := by simp
      rw [dif_pos hi, if_pos (by rw [Fin.coe_castSucc]; exact i.is_lt), if_pos (by simp)]
      ring
    have e2 : (if ((Fin.last K : Fin (K + 1)) : ℕ) < K then r else 1 - (K : ℝ) * r) *
        (if decide (((Fin.last K : Fin (K + 1)) : ℕ) =
          (((if h : ((id (Fin.last K) : Fin (K + 1)) : ℕ) < K then ⟨_, h⟩ else ⟨0, hK⟩ : Fin K)) : ℕ)) = true
          then 1 else 0) = 0 := by
      have hl : ¬ ((id (Fin.last K) : Fin (K + 1)) : ℕ) < K := by simp
      rw [dif_neg hl, show (if decide (((Fin.last K : Fin (K + 1)) : ℕ) = ((⟨0, hK⟩ : Fin K) : ℕ)) = true
        then (1 : ℝ) else 0) = 0 from if_neg (by simp only [decide_eq_true_eq, Fin.val_last]; omega), mul_zero]
    rw [Finset.sum_congr rfl fun i _ => e1 i, e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_zero]

end Selected

/-! ## H. Proposition 5.3(4) for schedules that never end -/

section Schedules

open Veil.Viability

/-- (definition) The commitment game of `Veil.Viability.commitGame` with schedules that never end. The world state `r`
gives the hazard that decisions already issued will carry in each coming round, `r k` in the `k`-th; an action issues
new decisions with schedule `d` from the menu, finitely many choices (the schedule `0` issues nothing, the pause). The
round's certified hazard is what both carry in it, and the next world state is what both carry afterwards. -/
def seqGame (menu : (ℕ → ℝ≥0) → Finset (ℕ → ℝ≥0)) : LedgerGame (ℕ → ℝ≥0) (ℕ → ℝ≥0) where
  acts := menu
  next r d := {fun k => r (k + 1) + d (k + 1)}
  hazard r d := r 0 + d 0

/-- (helper) With the pause on every menu, the least allowance for `n` rounds is what is outstanding in them. -/
theorem seq_need (menu : (ℕ → ℝ≥0) → Finset (ℕ → ℝ≥0)) (hpause : ∀ r, (0 : ℕ → ℝ≥0) ∈ menu r) :
    ∀ n r, need (seqGame menu) n r = ∑ k ∈ Finset.range n, (r k : ℝ≥0∞) := by
  intro n
  induction n with
  | zero => intro r; simp [need]
  | succ n ih =>
    intro r
    have e : need (seqGame menu) (n + 1) r = (menu r).inf fun d =>
        ((r 0 + d 0 : ℝ≥0) : ℝ≥0∞) + ∑ k ∈ Finset.range n, ((r (k + 1) + d (k + 1) : ℝ≥0) : ℝ≥0∞) := by
      simp only [need, seqGame, Finset.singleton_nonempty, ite_true, Finset.sup_singleton]
      refine Finset.inf_congr rfl fun d _ => ?_
      congr 1
      exact ih (fun k => r (k + 1) + d (k + 1))
    rw [e, Finset.sum_range_succ']
    refine le_antisymm ?_ (Finset.le_inf fun d _ => ?_)
    · refine (Finset.inf_le (hpause r)).trans (le_of_eq ?_)
      simp only [Pi.zero_apply, add_zero]
      rw [add_comm]
    · rw [add_comm]
      refine add_le_add (ENNReal.coe_le_coe.mpr le_self_add) (Finset.sum_le_sum fun k _ => ?_)
      exact ENNReal.coe_le_coe.mpr le_self_add

/-- **Proposition 5.3(4), schedules that never end.** With the pause on every menu, the ledger state `(r, ℓ)` is
viable exactly when the outstanding hazards summed over every coming round, `Σ_k r_k` (which may be infinite), are
within what remains. -/
theorem seq_viable_iff (menu : (ℕ → ℝ≥0) → Finset (ℕ → ℝ≥0)) (hpause : ∀ r, (0 : ℕ → ℝ≥0) ∈ menu r)
    (r : ℕ → ℝ≥0) (ℓ : ℝ≥0) :
    Viable (seqGame menu) r ℓ ↔ ∑' k, (r k : ℝ≥0∞) ≤ ℓ := by
  rw [viable_iff_need, ENNReal.tsum_eq_iSup_nat]
  simp only [seq_need menu hpause]

/-- **Proposition 5.3(4), issuing, schedules that never end.** With the pause on every menu, issuing decisions that
will carry `d_0, d_1, …` passes the round's spend premise and leaves the state viable exactly when
`Σ_k r_k + Σ_k d_k ≤ ℓ`: an effect's whole reach, summed over every later round, is charged when it is admitted. -/
theorem seq_admit_viable_iff (menu : (ℕ → ℝ≥0) → Finset (ℕ → ℝ≥0)) (hpause : ∀ r, (0 : ℕ → ℝ≥0) ∈ menu r)
    (r d : ℕ → ℝ≥0) (ℓ : ℝ≥0) :
    ((seqGame menu).hazard r d ≤ ℓ ∧
      ∀ r' ∈ (seqGame menu).next r d, Viable (seqGame menu) r' (ℓ - (seqGame menu).hazard r d)) ↔
    ∑' k, (r k : ℝ≥0∞) + ∑' k, (d k : ℝ≥0∞) ≤ ℓ := by
  have hsplit : ∑' k, (r k : ℝ≥0∞) + ∑' k, (d k : ℝ≥0∞) =
      ((r 0 + d 0 : ℝ≥0) : ℝ≥0∞) + ∑' k, ((r (k + 1) + d (k + 1) : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.tsum_add, tsum_eq_zero_add' ENNReal.summable]
    simp only [ENNReal.coe_add]
  show ((r 0 + d 0 ≤ ℓ) ∧ ∀ r' ∈ ({fun k => r (k + 1) + d (k + 1)} : Finset (ℕ → ℝ≥0)),
    Viable (seqGame menu) r' (ℓ - (r 0 + d 0))) ↔ _
  simp only [Finset.mem_singleton, forall_eq]
  rw [seq_viable_iff menu hpause, hsplit, ENNReal.coe_sub]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ((r 0 + d 0 : ℝ≥0) : ℝ≥0∞) ≤ ℓ := ENNReal.coe_le_coe.mpr h1
    exact (ENNReal.le_sub_iff_add_le_left ENNReal.coe_ne_top h1').mp h2
  · intro h
    have h1' : ((r 0 + d 0 : ℝ≥0) : ℝ≥0∞) ≤ ℓ := le_trans le_self_add h
    exact ⟨ENNReal.coe_le_coe.mp h1', (ENNReal.le_sub_iff_add_le_left ENNReal.coe_ne_top h1').mpr h⟩

/-- **Proposition 5.3(4), the controller lost, schedules that never end.** When no new decision can issue (the menu is
the pause alone), `(r, ℓ)` is still viable exactly when `Σ_k r_k ≤ ℓ`. -/
theorem seq_pause_only_viable_iff (r : ℕ → ℝ≥0) (ℓ : ℝ≥0) :
    Viable (seqGame (fun _ => {0})) r ℓ ↔ ∑' k, (r k : ℝ≥0∞) ≤ ℓ := by
  exact seq_viable_iff _ (fun _ => Finset.mem_singleton_self 0) r ℓ

/-- **An effect with no term whose hazard has no finite sum is never admitted (Section 5, "Irreversibility is charged
at admission").** With the pause on every menu, if the schedule `d` is not summable, issuing it never keeps any ledger
state viable, whatever remains; an effect is admitted only if its hazard over every later round has a finite sum. -/
theorem seq_unsummable_refused (menu : (ℕ → ℝ≥0) → Finset (ℕ → ℝ≥0)) (hpause : ∀ r, (0 : ℕ → ℝ≥0) ∈ menu r)
    (r d : ℕ → ℝ≥0) (ℓ : ℝ≥0) (hd : ¬ Summable d) :
    ¬ ((seqGame menu).hazard r d ≤ ℓ ∧
      ∀ r' ∈ (seqGame menu).next r d, Viable (seqGame menu) r' (ℓ - (seqGame menu).hazard r d)) := by
  rw [seq_admit_viable_iff menu hpause]
  have : ∑' k, (d k : ℝ≥0∞) = ⊤ := by
    by_contra h
    exact hd (ENNReal.tsum_coe_ne_top_iff_summable.mp h)
  rw [this, add_top]
  exact fun h => ENNReal.coe_ne_top (top_le_iff.mp h)

end Schedules

/-! ## I. Proposition 5.4 at the level of the game, with a horizon that may be infinite -/

section Judged

open Veil.Viability Veil.Effects

variable {W A : Type}

/-- **Proposition 5.4(1), on the game.** `V_f = Veil.Effects.planAllowance G af` is the plan's worst case over all
rounds. Along an admitted path `ω` with actions `act`, let each round before `τ` (finite or not) pass against the plan
with margin `g t ≥ 0`: the round's hazard plus `g t` plus the largest `V_f` over the next states its action admits is at
most `V_f` at the round's state; and from `τ` on let the plan choose. Then for every `t ≤ τ`,
`Σ_{i<t} (μ_i + g_i) + V_f(ω_t) ≤ V_f(ω_0)`, and the hazard charged over all time is at most `V_f(ω_0)` less the
margins: `Σ_t μ_t + Σ_{t<τ} g_t ≤ V_f(ω_0)`. -/
theorem step_judged_game (G : LedgerGame W A) (af : W → A) (ω : ℕ → W) (act : ℕ → A) (g : ℕ → ℝ≥0) (τ : ℕ∞)
    (hnext : ∀ t, ω (t + 1) ∈ G.next (ω t) (act t))
    (hpass : ∀ t : ℕ, (t : ℕ∞) < τ → (G.hazard (ω t) (act t) : ℝ≥0∞) + g t +
        (G.next (ω t) (act t)).sup (planAllowance G af) ≤ planAllowance G af (ω t))
    (hplan : ∀ t : ℕ, τ ≤ (t : ℕ∞) → act t = af (ω t)) :
    (∀ t : ℕ, (t : ℕ∞) ≤ τ → (∑ i ∈ Finset.range t, ((G.hazard (ω i) (act i) : ℝ≥0∞) + g i)) +
        planAllowance G af (ω t) ≤ planAllowance G af (ω 0)) ∧
    (∑' t, (G.hazard (ω t) (act t) : ℝ≥0∞)) + ∑' t : ℕ, (if (t : ℕ∞) < τ then (g t : ℝ≥0∞) else 0) ≤
        planAllowance G af (ω 0) := by
  have part1 : ∀ t : ℕ, (t : ℕ∞) ≤ τ → (∑ i ∈ Finset.range t, ((G.hazard (ω i) (act i) : ℝ≥0∞) + g i)) +
      planAllowance G af (ω t) ≤ planAllowance G af (ω 0) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hlt : (t : ℕ∞) < τ := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self t) ht
      have hp := hpass t hlt
      have hle : planAllowance G af (ω (t + 1)) ≤ (G.next (ω t) (act t)).sup (planAllowance G af) :=
        Finset.le_sup (hnext t)
      calc (∑ i ∈ Finset.range (t + 1), ((G.hazard (ω i) (act i) : ℝ≥0∞) + g i)) + planAllowance G af (ω (t + 1))
          = (∑ i ∈ Finset.range t, ((G.hazard (ω i) (act i) : ℝ≥0∞) + g i)) +
              ((G.hazard (ω t) (act t) : ℝ≥0∞) + g t + planAllowance G af (ω (t + 1))) := by
            rw [Finset.sum_range_succ, add_assoc]
        _ ≤ (∑ i ∈ Finset.range t, ((G.hazard (ω i) (act i) : ℝ≥0∞) + g i)) + planAllowance G af (ω t) := by
            gcongr
            exact le_trans (add_le_add le_rfl hle) hp
        _ ≤ planAllowance G af (ω 0) := ih (le_of_lt hlt)
  refine ⟨part1, ?_⟩
  induction τ using ENat.recTopCoe with
  | top =>
    simp only [ENat.coe_lt_top, ite_true]
    rw [← ENNReal.tsum_add, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n => ?_
    exact le_trans le_self_add (part1 n le_top)
  | coe n =>
    have hg : ∑' t : ℕ, (if (t : ℕ∞) < (n : ℕ∞) then (g t : ℝ≥0∞) else 0) = ∑ t ∈ Finset.range n, (g t : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := Finset.range n) fun t ht =>
        if_neg (by rw [Finset.mem_range] at ht; exact_mod_cast ht)]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      rw [if_pos (by exact_mod_cast ht)]
    have htail : ∑' s, (G.hazard (ω (s + n)) (act (s + n)) : ℝ≥0∞) ≤ planAllowance G af (ω n) := by
      have hpath : PlanPath G af (ω n) (fun s => ω (s + n)) := by
        refine ⟨by simp, fun s => ?_⟩
        have h1 := hnext (s + n)
        rw [hplan (s + n) (by exact_mod_cast Nat.le_add_left n s)] at h1
        show ω (s + 1 + n) ∈ G.next (ω (s + n)) (af (ω (s + n)))
        rwa [show s + 1 + n = s + n + 1 by omega]
      have e : ∀ s, (G.hazard (ω (s + n)) (act (s + n)) : ℝ≥0∞) =
          (G.hazard ((fun s => ω (s + n)) s) (af ((fun s => ω (s + n)) s)) : ℝ≥0∞) := by
        intro s
        rw [hplan (s + n) (by exact_mod_cast Nat.le_add_left n s)]
      simp only [e]
      exact le_iSup₂_of_le (f := fun (p : ℕ → W) (_ : PlanPath G af (ω n) p) =>
        ∑' t, (G.hazard (p t) (af (p t)) : ℝ≥0∞)) (fun s => ω (s + n)) hpath le_rfl
    have h1 := part1 n le_rfl
    rw [hg, ← (ENNReal.summable.sum_add_tsum_nat_add' (k := n) :
      (∑ i ∈ Finset.range n, (G.hazard (ω i) (act i) : ℝ≥0∞)) +
        ∑' s, (G.hazard (ω (s + n)) (act (s + n)) : ℝ≥0∞) = _)]
    rw [Finset.sum_add_distrib] at h1
    calc (∑ i ∈ Finset.range n, (G.hazard (ω i) (act i) : ℝ≥0∞)) +
          ∑' s, (G.hazard (ω (s + n)) (act (s + n)) : ℝ≥0∞) + ∑ t ∈ Finset.range n, (g t : ℝ≥0∞)
        ≤ (∑ i ∈ Finset.range n, (G.hazard (ω i) (act i) : ℝ≥0∞)) + planAllowance G af (ω n) +
            ∑ t ∈ Finset.range n, (g t : ℝ≥0∞) := by gcongr
      _ = (∑ i ∈ Finset.range n, (G.hazard (ω i) (act i) : ℝ≥0∞)) + ∑ t ∈ Finset.range n, (g t : ℝ≥0∞) +
            planAllowance G af (ω n) := by ring
      _ ≤ planAllowance G af (ω 0) := h1

/-- **Proposition 5.4(1), what remains covers a return to the plan.** Under the premises of `step_judged_game`, with
the plan admitting a next state everywhere and `V_f(ω_0) ≤ L`: at every round `t ≤ τ` the hazard charged so far is
within `L`, and what remains of the allowance, `L − Σ_{i<t} μ_i`, keeps the ledger viable when the plan chooses from
`ω_t` on (`Veil.Effects.plan_viable_iff`). -/
theorem step_judged_viable (G : LedgerGame W A) (af : W → A) (hne : ∀ w, (G.next w (af w)).Nonempty) (L : ℝ≥0)
    (ω : ℕ → W) (act : ℕ → A) (g : ℕ → ℝ≥0) (τ : ℕ∞) (hL : planAllowance G af (ω 0) ≤ L)
    (hnext : ∀ t, ω (t + 1) ∈ G.next (ω t) (act t))
    (hpass : ∀ t : ℕ, (t : ℕ∞) < τ → (G.hazard (ω t) (act t) : ℝ≥0∞) + g t +
        (G.next (ω t) (act t)).sup (planAllowance G af) ≤ planAllowance G af (ω t))
    (hplan : ∀ t : ℕ, τ ≤ (t : ℕ∞) → act t = af (ω t)) :
    ∀ t : ℕ, (t : ℕ∞) ≤ τ → ∑ i ∈ Finset.range t, G.hazard (ω i) (act i) ≤ L ∧
      Viable (planGame G af) (ω t) (L - ∑ i ∈ Finset.range t, G.hazard (ω i) (act i)) := by
  intro t ht
  have h1 := (step_judged_game G af ω act g τ hnext hpass hplan).1 t ht
  have h2 : ((∑ i ∈ Finset.range t, G.hazard (ω i) (act i) : ℝ≥0) : ℝ≥0∞) + planAllowance G af (ω t) ≤ L := by
    refine le_trans ?_ (h1.trans hL)
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_add_distrib]
    gcongr
    exact le_self_add
  have hS : ((∑ i ∈ Finset.range t, G.hazard (ω i) (act i) : ℝ≥0) : ℝ≥0∞) ≤ L := le_trans le_self_add h2
  refine ⟨ENNReal.coe_le_coe.mp hS, ?_⟩
  rw [plan_viable_iff G af hne, ENNReal.coe_sub]
  exact (ENNReal.le_sub_iff_add_le_left ENNReal.coe_ne_top hS).mpr h2

/-- (definition) The game of Proposition 5.4(3)'s counterexample. States are numbers; at `0` the plan (`false`) stays
at `0` and the other action (`true`) moves to `1`; from `w` with `0 < w < H` either action moves to `w + 1`, and from
`H` back to `0`. A round taken at `H` has hazard `x`; every other round has hazard `0`. -/
def deferGame (H : ℕ) (x : ℝ≥0) : LedgerGame ℕ Bool where
  acts _ := {false, true}
  next w b := if w = 0 then (if b then {1} else {0}) else {if w < H then w + 1 else 0}
  hazard w _ := if w = H ∧ w ≠ 0 then x else 0

/-- **Proposition 5.4(3).** For every horizon `H ≥ 1` and hazard `x > 0` there is a game, a plan and an action that
passes both the round's own comparison (its hazard is at most the plan's in its round) and the comparison over `H`
rounds that values what is left after them at zero (along the path the action and then the plan admit, the hazard in
the first `H` rounds is at most the plan's), and yet fails part 1 of Proposition 5.4: its round's hazard plus the
plan's worst case after it exceeds the plan's worst case where it is taken, so it passes with no margin. -/
theorem judged_needs_reach (H : ℕ) (hH : 1 ≤ H) (x : ℝ≥0) (hx : 0 < x) :
    ∃ (G : LedgerGame ℕ Bool) (af : ℕ → Bool) (w₀ : ℕ) (a : Bool) (q : ℕ → ℕ) (act : ℕ → Bool),
      a ∈ G.acts w₀ ∧ q 0 = w₀ ∧ act 0 = a ∧
      (∀ t, act t ∈ G.acts (q t) ∧ q (t + 1) ∈ G.next (q t) (act t)) ∧ (∀ t, 1 ≤ t → act t = af (q t)) ∧
      PlanPath G af w₀ (fun _ => w₀) ∧
      G.hazard w₀ a ≤ G.hazard w₀ (af w₀) ∧
      ∑ t ∈ Finset.range H, G.hazard (q t) (act t) ≤ ∑ t ∈ Finset.range H, G.hazard w₀ (af w₀) ∧
      planAllowance G af w₀ < (G.hazard w₀ a : ℝ≥0∞) + (G.next w₀ a).sup (planAllowance G af) := by
  have hH0 : H ≠ 0 := by omega
  refine ⟨deferGame H x, fun _ => false, 0, true, fun t => if t ≤ H then t else 0, fun t => decide (t = 0),
    by simp [deferGame], by simp, by simp, fun t => ⟨by simp only [deferGame]; cases decide (t = 0) <;> simp, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- the path is admitted
    show (if t + 1 ≤ H then t + 1 else 0) ∈ (deferGame H x).next (if t ≤ H then t else 0) (decide (t = 0))
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [if_pos (by omega), if_pos (by omega)]
      simp [deferGame]
    · rw [show decide (t = 0) = false from decide_eq_false (by omega)]
      by_cases htH : t ≤ H
      · rw [if_pos htH]
        simp only [deferGame, show t ≠ 0 by omega, ite_false, Finset.mem_singleton]
        by_cases h1 : t < H
        · rw [if_pos h1, if_pos (show t + 1 ≤ H by omega)]
        · rw [if_neg h1, if_neg (show ¬ (t + 1 ≤ H) by omega)]
      · rw [if_neg htH, if_neg (show ¬ (t + 1 ≤ H) by omega)]
        simp [deferGame]
  · intro t ht
    exact decide_eq_false (by omega)
  · refine ⟨rfl, fun t => ?_⟩; simp [deferGame]
  · simp [deferGame]
  · refine le_of_eq (Finset.sum_congr rfl fun t ht => ?_)
    rw [Finset.mem_range] at ht
    simp only [deferGame, show t ≤ H by omega, ite_true]
    rw [if_neg (by omega), if_neg (by omega)]
  · -- V_f(0) = 0 and V_f(1) ≥ x
    have hV0 : planAllowance (deferGame H x) (fun _ => false) 0 = 0 := by
      refine le_antisymm (iSup₂_le fun p hp => ?_) zero_le
      have hp0 : ∀ t, p t = 0 := by
        intro t
        induction t with
        | zero => exact hp.1
        | succ t ih =>
          have := hp.2 t
          rw [ih] at this
          simpa [deferGame] using this
      simp [hp0, deferGame]
    have hV1 : (x : ℝ≥0∞) ≤ planAllowance (deferGame H x) (fun _ => false) 1 := by
      let p : ℕ → ℕ := fun t => if t + 1 ≤ H then t + 1 else 0
      have hp : PlanPath (deferGame H x) (fun _ => false) 1 p := by
        refine ⟨by simp only [p]; rw [if_pos (by omega)], fun t => ?_⟩
        show (if t + 1 + 1 ≤ H then t + 1 + 1 else 0) ∈
          (deferGame H x).next (if t + 1 ≤ H then t + 1 else 0) false
        by_cases h1 : t + 1 ≤ H
        · rw [if_pos h1]
          simp only [deferGame, show t + 1 ≠ 0 by omega, ite_false, Finset.mem_singleton]
          by_cases h2 : t + 1 < H
          · rw [if_pos (show t + 1 + 1 ≤ H by omega), if_pos h2]
          · rw [if_neg (show ¬ (t + 1 + 1 ≤ H) by omega), if_neg h2]
        · rw [if_neg h1, if_neg (show ¬ (t + 1 + 1 ≤ H) by omega)]
          simp [deferGame]
      refine le_trans ?_ (le_iSup₂_of_le (f := fun (p : ℕ → ℕ) (_ : PlanPath (deferGame H x) (fun _ => false) 1 p) =>
        ∑' t, ((deferGame H x).hazard (p t) false : ℝ≥0∞)) p hp le_rfl)
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (H - 1))
      simp only [p, show H - 1 + 1 = H by omega, le_refl, ite_true, deferGame, hH0, ne_eq, not_false_eq_true,
        and_self]
    rw [hV0]
    simp only [deferGame, ite_true, Finset.sup_singleton]
    exact lt_of_lt_of_le (by exact_mod_cast hx) (le_trans hV1 le_add_self)

end Judged

/-! ## J. An allowance that holds under every law in a set -/

section Robust

variable {α : Type} [Fintype α]

/-- **An allowance over a set of laws (Section 5, "Expected allowances").** Let `Q h` be a set of laws of the next
outcome at each history. If `c` meets the continuation-allowance condition with the worst expectation over `Q h` in
place of the expectation under one law (`c 0 ≥ 0`, and for every law `q ∈ Q h` and every `n`, the next round's chance
of a harm under `q` plus the allowance for `n` rounds carried to the next history over the outcomes that bring no harm
and keep `G` is within `c (n + 1) h`), then for every process whose law at each history lies in `Q`, from every
reachable history where `G` holds, the chance of a harm within `n` rounds is at most the chance that `G` fails within
them plus `c n h`. -/
theorem robust_allowance (Q : List α → Set (α → ℝ)) (harm : List α → α → Bool) (G : List α → Bool)
    (c : ℕ → List α → ℝ) (hc0 : ∀ h, G h = true → 0 ≤ c 0 h)
    (hc : ∀ h, G h = true → ∀ q ∈ Q h, ∀ n, (∑ x, q x * (if harm h x then 1 else 0)) +
      ∑ x, q x * (if harm h x then 0 else if G (x :: h) then c n (x :: h) else 0) ≤ c (n + 1) h)
    (P : Process α) (hP : ∀ h, P.law h ∈ Q h) :
    ∀ n h, Reach P h → G h = true → harmWithin P harm n h ≤ failWithin P G n h + c n h := by
  exact allowance_bound P harm G c fun h _ hG => ⟨hc0 h hG, fun n => hc h hG (P.law h) (hP h) n⟩

end Robust

/-! ## K. The numbers -/

section Numbers

/-- **The unsupported stratum, worked (Section 5, `examples/stratum_debit.py`).** With a supported risk of `20` per
million, a target of `100` per million and one unsupported stratum of weight `ρ` charged `1`, the debit
`(1 − ρ)·20·10⁻⁶ + ρ` is within the target exactly when `ρ ≤ 4/49999`, which is `80.0016…` per million. -/
theorem worked_stratum_debit :
    (∀ ρ : ℝ, (1 - ρ) * (20 / 10 ^ 6) + ρ * 1 ≤ 100 / 10 ^ 6 ↔ ρ ≤ 4 / 49999) ∧
      (800016 / 10 ^ 10 : ℝ) ≤ 4 / 49999 ∧ (4 / 49999 : ℝ) < 800017 / 10 ^ 10 := by
  refine ⟨fun ρ => ⟨fun h => by linarith, fun h => by linarith⟩, by norm_num, by norm_num⟩

/-- **The call through an unsupported template (Appendix D, round 3).** Its debit, `(1 − w)·k + w` with `k ≥ 0` the
supported per-call bound, is at least its weight `w`. At `w = 1` it exceeds what remains before round 3,
`L_3 = 873/100000`, and is the allotments `a = 9/100000` of `11,111` rounds (`1/a = 11,111.1…`); at `w = 1/1000` it is
at least those of `11.1` rounds; and one such call fits a round's allotment only while `w ≤ 9.0·10⁻⁵`. -/
theorem worked_unsupported_call :
    (873 / 100000 : ℝ) < 1 ∧ (11111 : ℝ) ≤ 1 / (9 / 100000) ∧ 1 / (9 / 100000 : ℝ) < 11112 ∧
      (111 / 10 : ℝ) ≤ (1 / 1000) / (9 / 100000) ∧ (1 / 1000) / (9 / 100000 : ℝ) < 112 / 10 ∧
      ∀ w k : ℝ, 0 ≤ k → w ≤ 1 → w ≤ (1 - w) * k + w * 1 ∧
        ((1 - w) * k + w * 1 ≤ 9 / 100000 → w ≤ 9 / 100000) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun w k hk hw => ?_⟩
  have : 0 ≤ (1 - w) * k := mul_nonneg (by linarith) hk
  exact ⟨by linarith, fun h => by linarith⟩

/-- (definition) The worked round's escape chance with `k` authorizers, `s + (1 − s)ρ_A^k`, `s = 1/100`,
`ρ_A = 77/500` (Section 7). -/
def iotaF (k : ℕ) : ℝ := 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ k

/-- (definition) The worked round's common cap at `k = 2` with records: `a/(γ·ῑ(2)·m + U)`, `a = 9·10⁻⁵`,
`γ = 1/1000`, `m = 6`, `U = 90·10⁻⁷ + 10·10⁻⁵` (`examples/spillover.py`). -/
def capF : ℝ := (9 / 100000) / (1 / 1000 * iotaF 2 * 6 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)))

/-- **Section 5's worked step against the plan (`examples/spillover.py`, part F).** A third authorizer on half the
worked round's exposure saves `G = γ·(m·θ*/2)·(ῑ(2) − ῑ(3))`, which is `1.73·10⁻⁵`; it adds `b = n·θ*/2` units of
review work, `14.5`; in Proposition 13.1's flood (slack `Ω − Y₁ = 4`, `Ω = 20`) that lengthens the wait bound by `b/Ω`,
`0.73` rounds, and drains in `b/4`, `3.6` rounds; with up to `66` units waiting a round and a leave chance of `10⁻⁴` per
unit and round, the work left waiting carries `γ·66·(b/4)·10⁻⁴`, `2.4·10⁻⁵`, at `f_out = 1`: more than the round
saves, so the step passes the round's comparison and fails part 1. -/
theorem worked_spillover_reach :
    (1725 / 10 ^ 8 : ℝ) ≤ 1 / 1000 * (6 * capF / 2) * (iotaF 2 - iotaF 3) ∧
      1 / 1000 * (6 * capF / 2) * (iotaF 2 - iotaF 3) < 1735 / 10 ^ 8 ∧
      (1445 / 100 : ℝ) ≤ 100 * capF / 2 ∧ 100 * capF / 2 < 1455 / 100 ∧
      (725 / 1000 : ℝ) ≤ 100 * capF / 2 / 20 ∧ 100 * capF / 2 / 20 < 735 / 1000 ∧
      (355 / 100 : ℝ) ≤ 100 * capF / 2 / 4 ∧ 100 * capF / 2 / 4 < 365 / 100 ∧
      (235 / 10 ^ 7 : ℝ) ≤ 1 / 1000 * (66 * (100 * capF / 2 / 4) * (1 / 10000)) ∧
      1 / 1000 * (66 * (100 * capF / 2 / 4) * (1 / 10000)) < 245 / 10 ^ 7 ∧
      1 / 1000 * (6 * capF / 2) * (iotaF 2 - iotaF 3) < 1 / 1000 * (66 * (100 * capF / 2 / 4) * (1 / 10000)) := by
  simp only [capF, iotaF]
  norm_num

variable {α : Type} [Fintype α]

/-- **Restarting the allowance, worked (Appendix D, round 4).** If every round is covered by a fresh allotment of
`a = 9/100000`, the next round harming with chance exactly `a` at every reachable history, the chance of a harm within
`1,000` rounds is `0.086` to three decimals and within `10,000` rounds `0.59` to two, while the ledger with allowance
`L₀ = 9/1000` admits `100` such rounds in all. -/
theorem worked_restart (P : Process α) (harm : List α → α → Bool)
    (ha : ∀ h, Reach P h → harmNext P harm h = 9 / 100000) :
    (855 / 10000 ≤ harmWithin P harm 1000 [] ∧ harmWithin P harm 1000 [] < 865 / 10000) ∧
      (585 / 1000 ≤ harmWithin P harm 10000 [] ∧ harmWithin P harm 10000 [] < 595 / 1000) ∧
      (9 / 1000 : ℝ) / (9 / 100000) = 100 ∧ ∀ n : ℕ, (n : ℝ) * (9 / 100000) ≤ 9 / 1000 → n ≤ 100 := by
  have e1 := Guarantee.harmWithin_const P harm (9 / 100000) ha 1000 [] trivial
  have e2 := Guarantee.harmWithin_const P harm (9 / 100000) ha 10000 [] trivial
  have b1 : (249775091 / 250000000 : ℝ) ≤ (1 - 9 / 100000) ^ 10 ∧
      (1 - 9 / 100000 : ℝ) ^ 10 ≤ 199820073 / 200000000 := by norm_num
  have b2 : (991039973 / 1000000000 : ℝ) ≤ (249775091 / 250000000) ^ 10 ∧
      (199820073 / 200000000 : ℝ) ^ 10 ≤ 61939999 / 62500000 := by norm_num
  have b3 : (9139 / 10000 : ℝ) ≤ (991039973 / 1000000000) ^ 10 ∧
      (61939999 / 62500000 : ℝ) ^ 10 ≤ 914 / 1000 := by norm_num
  have p100 : (1 - 9 / 100000 : ℝ) ^ 100 = ((1 - 9 / 100000) ^ 10) ^ 10 := by rw [← pow_mul]
  have p1000 : (1 - 9 / 100000 : ℝ) ^ 1000 = ((1 - 9 / 100000) ^ 100) ^ 10 := by rw [← pow_mul]
  have c2 : (991039973 / 1000000000 : ℝ) ≤ (1 - 9 / 100000) ^ 100 ∧
      (1 - 9 / 100000 : ℝ) ^ 100 ≤ 61939999 / 62500000 := by
    rw [p100]
    exact ⟨b2.1.trans (pow_le_pow_left₀ (by norm_num) b1.1 10),
      (pow_le_pow_left₀ (by positivity) b1.2 10).trans b2.2⟩
  have y1 : (9139 / 10000 : ℝ) ≤ (1 - 9 / 100000) ^ 1000 := by
    rw [p1000]; exact b3.1.trans (pow_le_pow_left₀ (by norm_num) c2.1 10)
  have y2 : (1 - 9 / 100000 : ℝ) ^ 1000 ≤ 914 / 1000 := by
    rw [p1000]; exact (pow_le_pow_left₀ (by positivity) c2.2 10).trans b3.2
  have z : (1 - 9 / 100000 : ℝ) ^ 10000 = ((1 - 9 / 100000) ^ 1000) ^ 10 := by rw [← pow_mul]
  have z1 : ((9139 / 10000 : ℝ)) ^ 10 ≤ ((1 - 9 / 100000 : ℝ) ^ 1000) ^ 10 :=
    pow_le_pow_left₀ (by norm_num) y1 10
  have z2 : ((1 - 9 / 100000 : ℝ) ^ 1000) ^ 10 ≤ (914 / 1000 : ℝ) ^ 10 :=
    pow_le_pow_left₀ (by positivity) y2 10
  have w1 : (405 / 1000 : ℝ) < (9139 / 10000) ^ 10 := by norm_num
  have w2 : (914 / 1000 : ℝ) ^ 10 ≤ 415 / 1000 := by norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by norm_num, fun n hn => ?_⟩
  · rw [e1]
    generalize (1 - 9 / 100000 : ℝ) ^ 1000 = y at y2 ⊢
    linarith only [y2]
  · rw [e1]
    generalize (1 - 9 / 100000 : ℝ) ^ 1000 = y at y1 ⊢
    linarith only [y1]
  · rw [e2, z]
    generalize ((1 - 9 / 100000 : ℝ) ^ 1000) ^ 10 = y at z2 ⊢
    linarith only [z2, w2]
  · rw [e2, z]
    generalize ((1 - 9 / 100000 : ℝ) ^ 1000) ^ 10 = y at z1 ⊢
    linarith only [z1, w1]
  have : (n : ℝ) ≤ 100 := by linarith only [hn]
  exact_mod_cast this

/-- **The restart is possible.** There is a process (a coin with chance `9/100000` each round) whose next round harms
with chance exactly `9/100000` at every history, so the figures of `worked_restart` are attained. -/
theorem restart_process_exists :
    ∃ (P : Process Bool) (harm : List Bool → Bool → Bool), ∀ h, harmNext P harm h = 9 / 100000 := by
  refine ⟨⟨fun _ b => if b then 9 / 100000 else 1 - 9 / 100000, fun _ b => by split_ifs <;> norm_num,
    fun _ => by norm_num [Fintype.sum_bool]⟩, fun _ b => b, fun h => ?_⟩
  simp [harmNext]

/-- **Proposition 5.6, worked (`examples/assignment_cover.py`).** A hundred equally likely cases; procedure `k ∈ {0, 1}`
fails on case `k` alone, so each fails with chance `1/100`. The assignment that sends case `1` to procedure `1` and
every other case to procedure `0`, each procedure the case on which it fails, fails with chance `2/100`; the assignment
that ignores the observation fails with chance `1/100`; and the sum of the rates, Proposition 5.6(2)'s bound, is
`2/100`. -/
theorem worked_assignment :
    (∀ k : Fin 2, ∑ x : Fin 100, (1 / 100 : ℝ) * (if decide ((x : ℕ) = (k : ℕ)) then 1 else 0) = 1 / 100) ∧
      ∑ x : Fin 100, (1 / 100 : ℝ) *
        (if decide ((x : ℕ) = (((if (x : ℕ) = 1 then 1 else 0 : Fin 2)) : ℕ)) then 1 else 0) = 2 / 100 ∧
      ∑ x : Fin 100, (1 / 100 : ℝ) * (if decide ((x : ℕ) = ((0 : Fin 2) : ℕ)) then 1 else 0) = 1 / 100 ∧
      ∑ k : Fin 2, ∑ x : Fin 100, (1 / 100 : ℝ) * (if decide ((x : ℕ) = (k : ℕ)) then 1 else 0) = 2 / 100 := by
  have hk : ∀ k : Fin 2, ∑ x : Fin 100, (1 / 100 : ℝ) * (if decide ((x : ℕ) = (k : ℕ)) then 1 else 0) = 1 / 100 := by
    intro k
    rw [← Finset.mul_sum, Finset.sum_boole]
    have : (Finset.univ.filter fun x : Fin 100 => decide ((x : ℕ) = (k : ℕ)) = true).card = 1 := by
      fin_cases k <;> decide
    rw [this]; norm_num
  refine ⟨hk, ?_, hk 0, ?_⟩
  · rw [← Finset.mul_sum, Finset.sum_boole]
    have : (Finset.univ.filter fun x : Fin 100 =>
        decide ((x : ℕ) = (((if (x : ℕ) = 1 then 1 else 0 : Fin 2)) : ℕ)) = true).card = 2 := by decide
    rw [this]; norm_num
  · rw [Fin.sum_univ_two, hk 0, hk 1]; norm_num

/-- **Spells of blind rounds, the spell law (Section 2, `examples/spells.py`).** Forty rounds; under the law that makes
all forty blind together with chance `1/20` and none blind otherwise, each round is blind with chance `1/20` (the share),
and the chance of at least `h` escapes, an attempt in every round that only a blind round lets through, is `1/20` for
every `h` from `1` to `40`. -/
theorem worked_spell_law :
    (∀ i : Fin 40, ∑ ω : Fin 40 → Bool,
      (if ω = (fun _ => true) then (1 / 20 : ℝ) else if ω = (fun _ => false) then 19 / 20 else 0) *
        (if ω i then 1 else 0) = 1 / 20) ∧
    (∀ h : ℕ, 1 ≤ h → h ≤ 40 → ∑ ω : Fin 40 → Bool,
      (if ω = (fun _ => true) then (1 / 20 : ℝ) else if ω = (fun _ => false) then 19 / 20 else 0) *
        (if h ≤ (Finset.univ.filter fun i => ω i = true).card then 1 else 0) = 1 / 20) := by
  have hne : (fun _ : Fin 40 => true) ≠ (fun _ => false) := by
    intro h; have := congrFun h 0; simp at this
  have key : ∀ F : (Fin 40 → Bool) → ℝ, F (fun _ => false) = 0 →
      ∑ ω : Fin 40 → Bool,
        (if ω = (fun _ => true) then (1 / 20 : ℝ) else if ω = (fun _ => false) then 19 / 20 else 0) * F ω =
        1 / 20 * F (fun _ => true) := by
    intro F hF
    rw [Fintype.sum_eq_add (fun _ => true) (fun _ => false) hne]
    · rw [if_pos rfl, if_neg hne.symm, if_pos rfl, hF, mul_zero, add_zero]
    · intro ω ⟨h1, h2⟩
      rw [if_neg h1, if_neg h2, zero_mul]
  refine ⟨fun i => ?_, fun h h1 h40 => ?_⟩
  · rw [key (fun ω => if ω i then 1 else 0) (by simp)]; simp
  · rw [key (fun ω => if h ≤ (Finset.univ.filter fun i => ω i = true).card then 1 else 0)
      (by simp; omega)]
    have hc : (Finset.univ.filter fun i : Fin 40 => (fun _ : Fin 40 => true) i = true).card = 40 := by
      simp
    show 1 / 20 * (if h ≤ (Finset.univ.filter fun i : Fin 40 => (fun _ : Fin 40 => true) i = true).card
      then (1 : ℝ) else 0) = 1 / 20
    rw [hc, if_pos h40]; ring

end Numbers

end

end Veil.LedgerForever
