/-
veil: the ledger on what the bottleneck observes, and what records certify (Section 5, Corollary 5.2; Appendix D, Propositions D.1, D.3 and D.4). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Measured_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Definitions are the package's: `Veil.Process`, `Reach`, `harmWithin`, `failWithin`, `harmNext`, `remaining`
(`Veil.Ledger`) and `Veil.hazard m c u e = c·Top_m(e) + Σ_p u p·e p` (`Veil.Round`). One round given what the controller
has observed is a finite set of outcomes with weights; over time, the tree of a process on a finite alphabet of WORLD
outcomes (newest first), of which the bottleneck sees the image under `obs`.
Relation to `Veil.Effects`: `Veil.Effects.ledger_observed` states Corollary 5.2's FIRST form, in which what the
bottleneck sees includes the harm and certificate flags; it stays true. `ledger_joint_cover` below is the SECOND form,
in which neither flag need be seen. `mass` here is `Veil.Effects.pathWeight`, and `wealth` repeats
`Veil.Records.wealth`; this module imports neither, so the definitions are repeated.
-/
import Veil.Round
import Veil.Guarantee

open scoped BigOperators

namespace Veil.Measured

open Veil

noncomputable section

/-! ## Corollary 5.2, second form: cover of the joint event, given what the bottleneck observes -/

section Observed

variable {α : Type} [Fintype α]

/-- (definition) The chance of the world history `h` (newest outcome first): the product of the laws along it. -/
def mass (P : Process α) : List α → ℝ
  | [] => 1
  | x :: h => mass P h * P.law h x

/-- (definition) The chance that the first `t` rounds are seen by the bottleneck as the observed history `o`: the
total chance of the world histories of length `t` whose image under `obs` is `o`. -/
def obsMass {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (t : ℕ) (o : List β) : ℝ :=
  ∑ f : Fin t → α, if (List.ofFn f).map obs = o then mass P (List.ofFn f) else 0

/-- (definition) The chance that the first `t` rounds are seen as `o`, the certificate event `G` holds after them,
and the next round brings a harm. -/
def jointHarm {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (harm : List α → α → Bool)
    (G : List α → Bool) (t : ℕ) (o : List β) : ℝ :=
  ∑ f : Fin t → α, if (List.ofFn f).map obs = o then
    mass P (List.ofFn f) * (if G (List.ofFn f) then harmNext P harm (List.ofFn f) else 0) else 0

/-- (helper) The chance of a history is nonnegative. -/
theorem mass_nonneg (P : Process α) : ∀ h, 0 ≤ mass P h
  | [] => by simp [mass]
  | x :: h => by simp only [mass]; exact mul_nonneg (mass_nonneg P h) (P.nonneg h x)

/-- (helper) The chance of an observed history is nonnegative. -/
theorem obsMass_nonneg {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (t : ℕ) (o : List β) :
    0 ≤ obsMass P obs t o :=
  Finset.sum_nonneg fun f _ => by split_ifs; exacts [mass_nonneg P _, le_rfl]

/-- (helper) The mean of `F` over the next `t` rounds from the history `h`: the tower of the laws, the newest round
averaged first inside. -/
def extMean (P : Process α) : ℕ → List α → (List α → ℝ) → ℝ
  | 0, h, F => F h
  | t + 1, h, F => extMean P t h (fun h' => ∑ x, P.law h' x * F (x :: h'))

/-- (helper) The same mean, with the next round averaged outside. -/
theorem extMean_succ' (P : Process α) : ∀ (t : ℕ) (h : List α) (F : List α → ℝ),
    extMean P (t + 1) h F = ∑ x, P.law h x * extMean P t (x :: h) F := by
  intro t
  induction t with
  | zero => intro h F; rfl
  | succ t ih =>
    intro h F
    rw [show extMean P (t + 1 + 1) h F = extMean P (t + 1) h (fun h' => ∑ x, P.law h' x * F (x :: h')) from rfl,
      ih]
    rfl

/-- (helper) The mean of a nonnegative function is nonnegative. -/
theorem extMean_nonneg (P : Process α) : ∀ (t : ℕ) (h : List α) (F : List α → ℝ), (∀ h', 0 ≤ F h') →
    0 ≤ extMean P t h F := by
  intro t
  induction t with
  | zero => intro h F hF; exact hF h
  | succ t ih =>
    intro h F hF
    exact ih h _ fun h' => Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h' x) (hF _)

/-- (helper) From the start, the mean over the next `t` rounds is the sum over the histories of length `t`, each
weighted by its chance. -/
theorem extMean_root (P : Process α) : ∀ (t : ℕ) (F : List α → ℝ),
    extMean P t [] F = ∑ f : Fin t → α, mass P (List.ofFn f) * F (List.ofFn f) := by
  intro t
  induction t with
  | zero => intro F; simp [extMean, mass]
  | succ t ih =>
    intro F
    rw [show extMean P (t + 1) [] F = extMean P t [] (fun h' => ∑ x, P.law h' x * F (x :: h')) from rfl, ih]
    rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => α)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, mass]
    ring

/-- (helper) Spend on every reachable history bounds the sum of the means of the allotment over the next `n + 1`
rounds by what remains. -/
theorem extMean_spend (P : Process α) (L₀ : ℝ) (A : List α → ℝ)
    (hspend : ∀ h, Reach P h → A h ≤ remaining L₀ A h) :
    ∀ (n : ℕ) (h : List α), Reach P h → ∑ t ∈ Finset.range (n + 1), extMean P t h A ≤ remaining L₀ A h := by
  intro n
  induction n with
  | zero => intro h hr; simpa [extMean] using hspend h hr
  | succ n ih =>
    intro h hr
    have key : ∀ x, P.law h x * ∑ t ∈ Finset.range (n + 1), extMean P t (x :: h) A ≤
        P.law h x * (remaining L₀ A h - A h) := by
      intro x
      rcases (P.nonneg h x).lt_or_eq with hpos | hzero
      · exact mul_le_mul_of_nonneg_left (ih (x :: h) ⟨hr, hpos⟩) hpos.le
      · rw [← hzero]; simp
    have hsplit : ∑ t ∈ Finset.range (n + 1 + 1), extMean P t h A =
        ∑ x, P.law h x * ∑ t ∈ Finset.range (n + 1), extMean P t (x :: h) A + A h := by
      rw [Finset.sum_range_succ']
      congr 1
      simp only [extMean_succ', Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsplit]
    calc ∑ x, P.law h x * ∑ t ∈ Finset.range (n + 1), extMean P t (x :: h) A + A h
        ≤ ∑ x, P.law h x * (remaining L₀ A h - A h) + A h :=
          add_le_add_left (Finset.sum_le_sum fun x _ => key x) _
      _ = remaining L₀ A h := by rw [← Finset.sum_mul, P.total, one_mul]; ring

/-- (helper) The first harm within `n` rounds from a history where `G` holds: either `G` fails first, or some round
starts where `G` holds and brings a harm. -/
theorem harm_le_fail_add (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) :
    ∀ (n : ℕ) (h : List α), G h = true → harmWithin P harm n h ≤ failWithin P G n h +
      ∑ t ∈ Finset.range n, extMean P t h (fun h' => if G h' then harmNext P harm h' else 0) := by
  have g0 : ∀ h', 0 ≤ (if G h' then harmNext P harm h' else 0) := fun h' => by
    split_ifs
    · exact Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h' x) (by split_ifs <;> norm_num)
    · exact le_rfl
  intro n
  induction n with
  | zero => intro h _; simp [harmWithin, failWithin]
  | succ n ih =>
    intro h hG
    have hJ : ∀ x, 0 ≤ ∑ t ∈ Finset.range n,
        extMean P t (x :: h) (fun h' => if G h' then harmNext P harm h' else 0) :=
      fun x => Finset.sum_nonneg fun t _ => extMean_nonneg P t _ _ g0
    have key : ∀ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) ≤
        P.law h x * (if harm h x then 1 else 0) +
          P.law h x * (if G (x :: h) then failWithin P G n (x :: h) else 1) +
          P.law h x * ∑ t ∈ Finset.range n,
            extMean P t (x :: h) (fun h' => if G h' then harmNext P harm h' else 0) := by
      intro x
      rw [← mul_add, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (P.nonneg h x)
      have hf0 : 0 ≤ (if G (x :: h) then failWithin P G n (x :: h) else 1) := by
        split_ifs
        · exact failWithin_nonneg P G n (x :: h)
        · norm_num
      by_cases hx : harm h x = true
      · simp only [hx, ite_true]; linarith [hJ x]
      · simp only [hx, Bool.false_eq_true, ite_false, zero_add]
        by_cases hgx : G (x :: h) = true
        · simp only [hgx, ite_true]; exact ih (x :: h) hgx
        · simp only [hgx, Bool.false_eq_true, ite_false]
          linarith [harmWithin_le_one P harm n (x :: h), hJ x]
    have hsplit : ∑ t ∈ Finset.range (n + 1),
        extMean P t h (fun h' => if G h' then harmNext P harm h' else 0) =
        ∑ x, P.law h x * ∑ t ∈ Finset.range n,
          extMean P t (x :: h) (fun h' => if G h' then harmNext P harm h' else 0) + harmNext P harm h := by
      rw [Finset.sum_range_succ']
      congr 1
      · simp only [extMean_succ', Finset.mul_sum]
        exact Finset.sum_comm
      · simp [extMean, hG]
    have hf : failWithin P G (n + 1) h =
        ∑ x, P.law h x * (if G (x :: h) then failWithin P G n (x :: h) else 1) := rfl
    have hh : harmNext P harm h = ∑ x, P.law h x * (if harm h x then 1 else 0) := rfl
    calc harmWithin P harm (n + 1) h
        = ∑ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) := rfl
      _ ≤ ∑ x, (P.law h x * (if harm h x then 1 else 0) +
          P.law h x * (if G (x :: h) then failWithin P G n (x :: h) else 1) +
          P.law h x * ∑ t ∈ Finset.range n,
            extMean P t (x :: h) (fun h' => if G h' then harmNext P harm h' else 0)) :=
          Finset.sum_le_sum fun x _ => key x
      _ = failWithin P G (n + 1) h + ∑ t ∈ Finset.range (n + 1),
          extMean P t h (fun h' => if G h' then harmNext P harm h' else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsplit, hf, hh]
          ring

/-- (helper) Cover of the joint event at every observed history bounds the mean, at round `t`, of "`G` holds and the
next round harms" by the mean of the allotment: the sum is split by the observed history. -/
theorem joint_mean_le {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (harm : List α → α → Bool)
    (G : List α → Bool) (a : List β → ℝ)
    (hcover : ∀ (t : ℕ) (o : List β), jointHarm P obs harm G t o ≤ a o * obsMass P obs t o) (t : ℕ) :
    extMean P t [] (fun h' => if G h' then harmNext P harm h' else 0) ≤
      extMean P t [] (fun h' => a (h'.map obs)) := by
  simp only [extMean_root]
  have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin t → α)),
      (List.ofFn f).map obs ∈ (Finset.univ : Finset (Fin t → α)).image (fun f => (List.ofFn f).map obs) :=
    fun f _ => Finset.mem_image_of_mem _ (Finset.mem_univ f)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun f => mass P (List.ofFn f) * (if G (List.ofFn f) then harmNext P harm (List.ofFn f) else 0)),
    ← Finset.sum_fiberwise_of_maps_to hmaps (fun f => mass P (List.ofFn f) * a ((List.ofFn f).map obs))]
  refine Finset.sum_le_sum fun o _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  have h1 := hcover t o
  simp only [jointHarm, obsMass, Finset.mul_sum] at h1
  refine h1.trans (le_of_eq (Finset.sum_congr rfl fun f _ => ?_))
  split_ifs with hf
  · rw [hf]; ring
  · simp

/-- **Corollary 5.2, second form (the ledger on what the bottleneck observes).** The world is a process on a finite
alphabet; the bottleneck sees of each outcome only its image under `obs`, and neither the certificate event `G` nor,
unless `obs` shows it, the harm. Let the allotment `a o` be a function of the observed history `o`. Suppose that for
every observed history, the chance, given it, that the certificates hold and the next round brings a harm is at most
the allotment (stated without division: the joint chance is at most the allotment times the chance of the observed
history); and that along every reachable world history the allotment does not exceed what remains of the allowance
`L₀`. Then, if `G` holds at the start, the chance of a harm within `T` rounds is at most the chance that `G` fails
within them plus `L₀`. Nothing is conditioned on `G`, which the bottleneck does not observe. -/
theorem ledger_joint_cover {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (harm : List α → α → Bool)
    (G : List α → Bool) (L₀ : ℝ) (a : List β → ℝ)
    (hcover : ∀ (t : ℕ) (o : List β), jointHarm P obs harm G t o ≤ a o * obsMass P obs t o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) (T : ℕ) :
    harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  have h1 := harm_le_fail_add P harm G T [] hG
  have h2 := joint_mean_le P obs harm G a hcover
  have g0 : 0 ≤ extMean P 0 [] (fun h' => if G h' then harmNext P harm h' else 0) := by
    simp only [extMean, hG, ite_true]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg [] x) (by split_ifs <;> norm_num)
  cases T with
  | zero =>
    have h3 := extMean_spend P L₀ (fun h' => a (h'.map obs)) hspend 0 [] trivial
    simp only [zero_add, Finset.sum_range_one, remaining] at h3
    have := h2 0
    simp only [harmWithin, failWithin]
    linarith
  | succ n =>
    have h3 := extMean_spend P L₀ (fun h' => a (h'.map obs)) hspend n [] trivial
    simp only [remaining] at h3
    calc harmWithin P harm (n + 1) []
        ≤ failWithin P G (n + 1) [] + ∑ t ∈ Finset.range (n + 1),
            extMean P t [] (fun h' => if G h' then harmNext P harm h' else 0) := h1
      _ ≤ failWithin P G (n + 1) [] + ∑ t ∈ Finset.range (n + 1),
            extMean P t [] (fun h' => a (h'.map obs)) :=
          add_le_add_right (Finset.sum_le_sum fun t _ => h2 t) _
      _ ≤ failWithin P G (n + 1) [] + L₀ := add_le_add_right h3 _

/-- **Cover given the observations does not give cover given the observations and the certificate flag (Section 5, after
Corollary 5.2).** Two equally likely states of the world that the bottleneck cannot tell apart; the certificates hold in
one of them, and a harm follows exactly there. The chance of the harm is `1/2`, its chance together with the
certificates holding is `1/2`, and its chance given that they hold is `1`. -/
theorem observed_cover_not_augmented :
    ∃ (w : Bool → ℝ) (cert harm : Bool → Bool), (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧
      ∑ ω, w ω * (if harm ω then 1 else 0) = 1 / 2 ∧
      ∑ ω, w ω * (if cert ω && harm ω then 1 else 0) = 1 / 2 ∧
      (∑ ω, w ω * (if cert ω && harm ω then 1 else 0)) / (∑ ω, w ω * (if cert ω then 1 else 0)) = 1 := by
  refine ⟨fun _ => 1 / 2, fun b => b, fun b => b, fun _ => by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fintype.sum_bool] <;> norm_num

end Observed

/-! ## Proposition D.1 with the certificate event inside the chance -/

section OneRound

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- (helper) A set of at most `m` parties holds at most `Top_m` of nonnegative exposures. -/
theorem sum_le_topSum_of_card_le (m : ℕ) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (hm : m ≤ Fintype.card ι)
    (B : Finset ι) (hB : B.card ≤ m) : ∑ p ∈ B, e p ≤ topSum m e := by
  obtain ⟨C, hBC, hC⟩ := Finset.exists_superset_card_eq hB hm
  calc ∑ p ∈ B, e p ≤ ∑ p ∈ C, e p := Finset.sum_le_sum_of_subset_of_nonneg hBC fun p _ _ => he p
    _ ≤ topSum m e := le_topSum m e C hC

/-- **Proposition D.1, one round, joint form.** Given what the controller has observed, the round's outcome `ω` (its
state, whether the certificates hold, `cert ω`, and everything the adversary knows) has weights `P` summing to one. The
round is blind while the certificates hold with chance at most `s̄`. Where the certificates hold, the adversary holds at
most `m` parties, an escape harms with chance at most `γ·e p`, and in a round that is not blind an attempt passes all
its authorizers with chance at most `ρ_k` (a bound on the joint verdict: `ρ_A^k` when the verdicts are independent given
the state, the bound of Proposition 7.3(a) otherwise). The adversary attempts through party `p` with chance
`att ω p ∈ [0, 1]`, any function of what it knows. If the chance of a harm through the bottleneck while the certificates
hold is at most the union bound over the adversary's parties plus the parties' own term, it is at most
`γ·ῑ·Top_m(e) + Σ_p u p·e p` with `ῑ = s̄ + (1 − s̄)·ρ_k`. -/
theorem foresight_cover_joint (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Ω → ℝ) (blind cert : Ω → Bool)
    (A : Ω → Finset ι) (att esc hm : Ω → ι → ℝ) (u e : ι → ℝ)
    (hm_le : m ≤ Fintype.card ι) (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (hs : ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar)
    (hγ : 0 ≤ γ) (hρ0 : 0 ≤ ρk) (hρ1 : ρk ≤ 1) (he : ∀ p, 0 ≤ e p)
    (hA : ∀ ω, cert ω = true → (A ω).card ≤ m)
    (hatt0 : ∀ ω p, 0 ≤ att ω p) (hatt1 : ∀ ω p, att ω p ≤ 1)
    (hesc0 : ∀ ω p, 0 ≤ esc ω p) (hesc1 : ∀ ω p, esc ω p ≤ 1)
    (hdraw : ∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk)
    (hhm0 : ∀ ω p, 0 ≤ hm ω p) (hhm : ∀ ω p, cert ω = true → hm ω p ≤ γ * e p)
    (hown : own ≤ ∑ p, u p * e p)
    (hS : pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own) :
    pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  have hTop : 0 ≤ topSum m e := by
    obtain ⟨B, -, hB⟩ := exists_topSum_eq m e hm_le
    rw [← hB]; exact Finset.sum_nonneg fun p _ => he p
  have hterm : ∀ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) ≤
      γ * topSum m e * (P ω * ((1 - ρk) * (if blind ω && cert ω then 1 else 0) +
        ρk * (if cert ω then 1 else 0))) := by
    intro ω
    by_cases hc : cert ω = true
    · have hb0 : 0 ≤ (if blind ω then (1 : ℝ) else ρk) := by split_ifs <;> linarith
      have hsum : ∑ p ∈ A ω, att ω p * esc ω p * hm ω p ≤
          (if blind ω then (1 : ℝ) else ρk) * (γ * topSum m e) := by
        calc ∑ p ∈ A ω, att ω p * esc ω p * hm ω p
            ≤ ∑ p ∈ A ω, (if blind ω then (1 : ℝ) else ρk) * (γ * e p) := by
              refine Finset.sum_le_sum fun p _ => ?_
              have hesc : esc ω p ≤ (if blind ω then (1 : ℝ) else ρk) := by
                cases hbl : blind ω
                · simpa using hdraw ω p hc hbl
                · simpa using hesc1 ω p
              have h1 : att ω p * esc ω p * hm ω p ≤ esc ω p * hm ω p := by
                have := mul_nonneg (hesc0 ω p) (hhm0 ω p)
                nlinarith [hatt1 ω p]
              calc att ω p * esc ω p * hm ω p ≤ esc ω p * hm ω p := h1
                _ ≤ (if blind ω then (1 : ℝ) else ρk) * hm ω p := mul_le_mul_of_nonneg_right hesc (hhm0 ω p)
                _ ≤ (if blind ω then (1 : ℝ) else ρk) * (γ * e p) := mul_le_mul_of_nonneg_left (hhm ω p hc) hb0
          _ = (if blind ω then (1 : ℝ) else ρk) * (γ * ∑ p ∈ A ω, e p) := by
              rw [Finset.mul_sum, Finset.mul_sum]
          _ ≤ (if blind ω then (1 : ℝ) else ρk) * (γ * topSum m e) := by
              apply mul_le_mul_of_nonneg_left _ hb0
              exact mul_le_mul_of_nonneg_left (sum_le_topSum_of_card_le m e he hm_le _ (hA ω hc)) hγ
      have hPs := mul_le_mul_of_nonneg_left hsum (hP0 ω)
      cases hbl : blind ω
      · simp only [hc, hbl, ite_true, Bool.false_and, Bool.false_eq_true, ite_false] at hPs ⊢
        nlinarith
      · simp only [hc, hbl, ite_true, Bool.and_self] at hPs ⊢
        nlinarith
    · have hc' : cert ω = false := by simpa using hc
      simp [hc']
  have hy : ∑ ω, P ω * (if cert ω then 1 else 0) ≤ 1 := by
    calc ∑ ω, P ω * (if cert ω then 1 else 0) ≤ ∑ ω, P ω :=
          Finset.sum_le_sum fun ω _ => by split_ifs <;> nlinarith [hP0 ω]
      _ = 1 := hP1
  have hsumc : ∑ ω, P ω * ((1 - ρk) * (if blind ω && cert ω then 1 else 0) + ρk * (if cert ω then 1 else 0)) =
      (1 - ρk) * ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) +
        ρk * ∑ ω, P ω * (if cert ω then 1 else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hι : (1 - ρk) * ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) +
      ρk * ∑ ω, P ω * (if cert ω then 1 else 0) ≤ sbar + (1 - sbar) * ρk := by
    nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.2 hρ1), mul_le_mul_of_nonneg_left hy hρ0]
  calc pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own := hS
    _ ≤ ∑ ω, γ * topSum m e * (P ω * ((1 - ρk) * (if blind ω && cert ω then 1 else 0) +
          ρk * (if cert ω then 1 else 0))) + ∑ p, u p * e p :=
        add_le_add (Finset.sum_le_sum fun ω _ => hterm ω) hown
    _ = γ * topSum m e * ((1 - ρk) * ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) +
          ρk * ∑ ω, P ω * (if cert ω then 1 else 0)) + ∑ p, u p * e p := by
        rw [← Finset.mul_sum, hsumc]
    _ ≤ γ * topSum m e * (sbar + (1 - sbar) * ρk) + ∑ p, u p * e p := by
        have := mul_le_mul_of_nonneg_left hι (mul_nonneg hγ hTop)
        linarith
    _ = hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
        simp only [hazard]; ring

/-- **Each verdict at most `ρ` does not bound the joint verdict by `ρ^k` (Proposition D.1's premise).** Two authorizers
whose verdicts always agree each pass with chance `1/2` and both pass with chance `1/2 > (1/2)^2`. -/
theorem agreeing_verdicts_exceed_product :
    ∃ (w : Bool → ℝ) (v₁ v₂ : Bool → Bool), (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧
      ∑ ω, w ω * (if v₁ ω then 1 else 0) = 1 / 2 ∧ ∑ ω, w ω * (if v₂ ω then 1 else 0) = 1 / 2 ∧
      (1 / 2 : ℝ) ^ 2 < ∑ ω, w ω * (if v₁ ω && v₂ ω then 1 else 0) := by
  refine ⟨fun _ => 1 / 2, fun b => b, fun b => b, fun _ => by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fintype.sum_bool] <;> norm_num

end OneRound

section ObservedLedger

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- **Proposition D.1 with Corollary 5.2's second form.** On the world's histories, with exposures `e o` and records
`u o` functions of the observed history `o`: if at every observed history the chance, given it, of a harm through the
bottleneck while the certificates hold is at most the certified hazard `γ·ῑ·Top_m(e o) + Σ_p u o p·e o p`,
`ῑ = s̄ + (1 − s̄)·ρ_k` (the conclusion of `foresight_cover_joint`), the allotment covers that hazard, and it is within
what remains of `L₀` along every reachable history, then the chance of a harm within `T` rounds is at most the chance
that the certificates fail within them plus `L₀`, whatever the adversary knows. -/
theorem foresight_ledger_joint {β : Type} [DecidableEq β] (P : Process α) (obs : α → β)
    (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List β → ℝ) (m : ℕ) (γ ρk sbar : ℝ)
    (u e : List β → ι → ℝ)
    (hjoint : ∀ (t : ℕ) (o : List β), jointHarm P obs harm G t o ≤
      hazard m (γ * (sbar + (1 - sbar) * ρk)) (u o) (e o) * obsMass P obs t o)
    (hcap : ∀ o, hazard m (γ * (sbar + (1 - sbar) * ρk)) (u o) (e o) ≤ a o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) (T : ℕ) :
    harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  refine ledger_joint_cover P obs harm G L₀ a (fun t o => (hjoint t o).trans ?_) hspend hG T
  exact mul_le_mul_of_nonneg_right (hcap o) (obsMass_nonneg P obs t o)

end ObservedLedger

/-! ## Appendix D, item 1: a battery drawn by the rule understates blind rounds -/

/-- **A plant battery can understate shared blindness (Appendix D; Section 7).** Ten seats, one adversarial, every round
blind, batteries of two distinct seats: both pass a plant with chance `C(9,2)/C(10,2) = 4/5 < 1`, the chance of a blind
round; divided by `(1 − q̄_2)^2`, `q̄_2 = 1/9` (Proposition 7.3(b)), it is `81/80 ≥ 1`. -/
theorem battery_understates_blind :
    ((Nat.choose 9 2 : ℝ) / (Nat.choose 10 2 : ℝ) = 4 / 5) ∧ (4 / 5 : ℝ) < 1 ∧
      (4 / 5 : ℝ) / (1 - 1 / 9) ^ 2 = 81 / 80 ∧ (1 : ℝ) ≤ 81 / 80 := by
  rw [show Nat.choose 9 2 = 36 by decide, show Nat.choose 10 2 = 45 by decide]
  norm_num

/-! ## Appendix D, item 4, and Proposition D.3: the test's null, selection and transport -/

section Sequential

variable {α : Type} [Fintype α]

/-- (definition) **Item 4, the test's wealth.** Along a history (newest first), the wealth starts at `1` and each step
multiplies it by `1 + λ_h·(x₀ − X_h(x))`: the bet `λ_h` is fixed at the history `h`, before the next rate `X_h(x)` is
seen. (The definition of `Veil.Records.wealth`, repeated.) -/
def wealth (x0 : ℝ) (lam : List α → ℝ) (X : List α → α → ℝ) : List α → ℝ
  | [] => 1
  | x :: h => wealth x0 lam X h * (1 + lam h * (x0 - X h x))

/-- **Item 4 and Proposition D.3 as repaired: the test on selected observations, with transport.** Each step's rate
`X ∈ [0, 1]`; the bet satisfies `0 ≤ λ_h ≤ 1/(1 − x₀)` (`x₀ < 1`) and is `0` at every step that is not selected,
selection being fixed at the history; and `π*` is the chance to be certified (the largest chance, at the loads and
states the change can induce, that the `k` authorizers all pass). Premise of transport: at every selected step the
rate's mean GIVEN THE PAST is at least `π*`. Then, if `π* ≥ x₀`, the chance that the wealth ever reaches `1/δ` within
`n` steps is at most `δ`: certifying `π* < x₀` at that crossing errs with chance at most `δ`, however often it is
checked. -/
theorem transport_test_valid (P : Process α) (sel : List α → Bool) (lam : List α → ℝ) (X : List α → α → ℝ)
    (x0 δ pistar : ℝ) (hx0 : x0 < 1) (hδ : 0 < δ) (hX0 : ∀ h x, 0 ≤ X h x) (hX1 : ∀ h x, X h x ≤ 1)
    (hlam0 : ∀ h, 0 ≤ lam h) (hlam1 : ∀ h, lam h ≤ 1 / (1 - x0)) (hsel : ∀ h, sel h = false → lam h = 0)
    (htransport : ∀ h, Reach P h → sel h = true → pistar ≤ ∑ x, P.law h x * X h x)
    (hnull : x0 ≤ pistar) (n : ℕ) :
    harmWithin P (fun h x => decide (1 / δ ≤ wealth x0 lam X (x :: h))) n [] ≤ δ := by
  have h1x : 0 < 1 - x0 := by linarith
  have hfac : ∀ h x, 0 ≤ 1 + lam h * (x0 - X h x) := by
    intro h x
    have h2 : lam h * (1 - x0) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (hlam1 h) h1x.le
      rwa [one_div, inv_mul_cancel₀ h1x.ne'] at this
    nlinarith [mul_nonneg (hlam0 h) (sub_nonneg.2 (hX1 h x))]
  have hW0 : ∀ h, 0 ≤ wealth x0 lam X h := by
    intro h
    induction h with
    | nil => simp [wealth]
    | cons x h ih => simp only [wealth]; exact mul_nonneg ih (hfac h x)
  have hsup : ∀ h, Reach P h → ∑ x, P.law h x * wealth x0 lam X (x :: h) ≤ wealth x0 lam X h := by
    intro h hr
    have hmean : lam h * (x0 - ∑ x, P.law h x * X h x) ≤ 0 := by
      by_cases hs : sel h = true
      · have := htransport h hr hs
        nlinarith [hlam0 h]
      · rw [hsel h (by simpa using hs)]; simp
    have e : ∀ x, P.law h x * wealth x0 lam X (x :: h) =
        wealth x0 lam X h * (P.law h x + lam h * x0 * P.law h x) -
          wealth x0 lam X h * lam h * (P.law h x * X h x) := fun x => by simp only [wealth]; ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum, P.total]
    nlinarith [mul_nonneg (hW0 h) (neg_nonneg.2 hmean)]
  have key : ∀ k h, Reach P h →
      harmWithin P (fun h x => decide (1 / δ ≤ wealth x0 lam X (x :: h))) k h ≤ δ * wealth x0 lam X h := by
    intro k
    induction k with
    | zero => intro h _; simp only [harmWithin]; exact mul_nonneg hδ.le (hW0 h)
    | succ k ih =>
      intro h hr
      calc harmWithin P (fun h x => decide (1 / δ ≤ wealth x0 lam X (x :: h))) (k + 1) h
          = ∑ x, P.law h x * (if decide (1 / δ ≤ wealth x0 lam X (x :: h)) then 1 else
              harmWithin P (fun h x => decide (1 / δ ≤ wealth x0 lam X (x :: h))) k (x :: h)) := rfl
        _ ≤ ∑ x, P.law h x * (δ * wealth x0 lam X (x :: h)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rcases (P.nonneg h x).lt_or_eq with hpos | hzero
          · apply mul_le_mul_of_nonneg_left _ hpos.le
            split_ifs with hc
            · have hc' : 1 / δ ≤ wealth x0 lam X (x :: h) := by simpa using hc
              calc (1 : ℝ) = δ * (1 / δ) := (mul_one_div_cancel hδ.ne').symm
                _ ≤ δ * wealth x0 lam X (x :: h) := mul_le_mul_of_nonneg_left hc' hδ.le
            · exact ih (x :: h) ⟨hr, hpos⟩
          · rw [← hzero]; simp
        _ = δ * ∑ x, P.law h x * wealth x0 lam X (x :: h) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        _ ≤ δ * wealth x0 lam X h := mul_le_mul_of_nonneg_left (hsup h hr) hδ.le
  have := key n [] trivial
  simpa [wealth] using this

/-- (helper) One fair bit, then the first outcome repeated: the law at the empty history is fair, and at any other
history it puts weight one on the oldest outcome. -/
def repLaw (h : List Bool) (x : Bool) : ℝ :=
  match h.getLast? with
  | none => 1 / 2
  | some b => if x = b then 1 else 0

/-- (helper) The process of `repLaw`. -/
def repProcess : Process Bool where
  law := repLaw
  nonneg := by
    intro h x
    unfold repLaw
    split
    · norm_num
    · split_ifs <;> norm_num
  total := by
    intro h
    simp only [Fintype.sum_bool]
    unfold repLaw
    split
    · norm_num
    · rename_i b _
      cases b <;> simp

/-- (helper) The rate of the newest outcome: `1` for `true`, `0` for `false`, `0` at the empty history. -/
def headRate : List Bool → ℝ
  | [] => 0
  | y :: _ => if y then 1 else 0

/-- (helper) From a history whose oldest and newest outcomes are `b`, every later outcome is `b`. -/
theorem rep_extMean (b : Bool) : ∀ (t : ℕ) (h : List Bool), h.getLast? = some b → h.head? = some b →
    extMean repProcess t h headRate = if b then 1 else 0 := by
  intro t
  induction t with
  | zero =>
    intro h _ hh
    cases h with
    | nil => simp at hh
    | cons y h' =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      simp [extMean, headRate]
  | succ t ih =>
    intro h hl hh
    have hlast : ∀ y, (y :: h).getLast? = some b := fun y => by simp [List.getLast?_cons, hl]
    rw [extMean_succ', Fintype.sum_bool]
    have hlaw : ∀ x, repProcess.law h x = if x = b then 1 else 0 := fun x => by
      show repLaw h x = _
      unfold repLaw
      rw [hl]
    rw [hlaw, hlaw]
    cases b
    · simp only [Bool.true_eq_false, ite_false, zero_mul, ite_true, one_mul, zero_add]
      exact ih (false :: h) (hlast false) rfl
    · simp only [ite_true, one_mul, Bool.false_eq_true, ite_false, zero_mul, add_zero]
      exact ih (true :: h) (hlast true) rfl

/-- **The mean of each observation alone is not the test's null.** There is a process on two outcomes (one fair bit,
repeated) in which the rate `X` (the bit) has mean `1/2` at every step, taken over the whole past, and the test with
`x₀ = 1/2` and the bet `2 = 1/(1 − x₀)` reaches the wealth `20 = 1/δ` within five steps with chance `1/2`, ten times
`δ = 1/20`. -/
theorem marginal_null_insufficient :
    ∃ P : Process Bool,
      (∀ t : ℕ, ∑ f : Fin t → Bool, mass P (List.ofFn f) *
          ∑ x, P.law (List.ofFn f) x * (if x then (1 : ℝ) else 0) = 1 / 2) ∧
      harmWithin P (fun h x => decide ((20 : ℝ) ≤
          wealth (1 / 2) (fun _ => 2) (fun _ x => if x then (1 : ℝ) else 0) (x :: h))) 5 [] = 1 / 2 := by
  refine ⟨repProcess, fun t => ?_, ?_⟩
  · have e := (extMean_root repProcess t (fun h => ∑ x, repProcess.law h x * (if x then (1 : ℝ) else 0))).symm
    rw [e]
    rw [show extMean repProcess t [] (fun h => ∑ x, repProcess.law h x * (if x then (1 : ℝ) else 0)) =
      extMean repProcess (t + 1) [] headRate from rfl, extMean_succ', Fintype.sum_bool,
      rep_extMean true t [true] rfl rfl, rep_extMean false t [false] rfl rfl]
    show repLaw [] true * _ + repLaw [] false * _ = _
    simp [repLaw]
  · simp [harmWithin, wealth, repProcess, repLaw, Fintype.sum_bool]
    norm_num

end Sequential

section Selection

variable {Ω R : Type} [Fintype Ω] [DecidableEq R]

/-- (helper) The number of sets of `k` seats that all pass is `C(y, k)`, `y` the number of passing seats. -/
theorem choose_filter_eq_sum {N : ℕ} (s : Finset (Fin N)) (q : Fin N → Bool) (k : ℕ) :
    (((s.filter (fun i => q i = true)).card.choose k : ℕ) : ℝ) =
      ∑ K ∈ s.powersetCard k, (if ∀ i ∈ K, q i = true then (1 : ℝ) else 0) := by
  rw [← Finset.card_powersetCard, Finset.sum_boole]
  congr 2
  ext K
  simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun i hi => (h1 hi).1, h2⟩, fun i hi => (h1 hi).2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun i hi => ⟨h1 hi, h3 i hi⟩, h2⟩

/-- **Proposition D.3 as repaired: selection by the seats drawn, a seat without an answer counted as passing.** Each
plant's record `r` (its class, the load of its round, the seats drawn, `seats r`) is fixed before any seat sees the
plant; the plants selected are those whose record passes `sel` (class `j`, a load the change can induce, at least `k`
seats drawn). `pass ω i` is what seat `i` would answer and `ans ω i` whether it answers; the record shows `pass` only
where the seat answered. Let `π r` be the chance, given the record `r`, that `k` seats drawn uniformly from the plant's
seats would all pass (the bottleneck's rule). Then the estimate `C(c, k)/C(n, k)`, with `n` seats drawn and `c` of them
passing or not answering, has mean over the selected plants at least that of `π`: it never understates, whatever decides
which seats answer. -/
theorem drawn_seats_conservative (N k : ℕ) (P : Ω → ℝ) (rec : Ω → R) (seats : R → Finset (Fin N)) (sel : R → Bool)
    (pass ans : Ω → Fin N → Bool) (π : R → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (hsel : ∀ r, sel r = true → k ≤ (seats r).card)
    (hdraw : ∀ r, sel r = true →
      ∑ K ∈ (seats r).powersetCard k,
          ∑ ω, P ω * (if rec ω = r ∧ ∀ i ∈ K, pass ω i = true then 1 else 0) =
        ((seats r).card.choose k : ℝ) * π r * ∑ ω, P ω * (if rec ω = r then 1 else 0)) :
    ∑ ω, P ω * (if sel (rec ω) then π (rec ω) else 0) ≤
      ∑ ω, P ω * (if sel (rec ω) then
        ((((seats (rec ω)).filter (fun i => pass ω i = true ∨ ans ω i = false)).card.choose k : ℕ) : ℝ) /
          (((seats (rec ω)).card.choose k : ℕ) : ℝ) else 0) := by
  -- first: the estimate with the passing seats alone has the mean of `π` over the selected plants
  have hfib : ∀ Φ : Ω → ℝ, ∑ ω, Φ ω = ∑ r ∈ Finset.univ.image rec, ∑ ω, (if rec ω = r then Φ ω else 0) := by
    intro Φ
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image rec) (g := rec)
      (fun ω _ => Finset.mem_image_of_mem rec (Finset.mem_univ ω)) Φ]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_filter _ _
  have heq : ∑ ω, P ω * (if sel (rec ω) then π (rec ω) else 0) =
      ∑ ω, P ω * (if sel (rec ω) then
        ((((seats (rec ω)).filter (fun i => pass ω i = true)).card.choose k : ℕ) : ℝ) /
          (((seats (rec ω)).card.choose k : ℕ) : ℝ) else 0) := by
    rw [hfib, hfib (fun ω => P ω * (if sel (rec ω) then
        ((((seats (rec ω)).filter (fun i => pass ω i = true)).card.choose k : ℕ) : ℝ) /
          (((seats (rec ω)).card.choose k : ℕ) : ℝ) else 0))]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hs : sel r = true
    · have hC : (((seats r).card.choose k : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (hsel r hs)).ne'
      have e1 : ∀ ω, (if rec ω = r then P ω * (if sel (rec ω) then π (rec ω) else 0) else 0) =
          π r * (P ω * (if rec ω = r then 1 else 0)) := by
        intro ω
        by_cases h1 : rec ω = r
        · simp [h1, hs]; ring
        · simp [h1]
      have e2 : ∀ ω, (if rec ω = r then P ω * (if sel (rec ω) then
          ((((seats (rec ω)).filter (fun i => pass ω i = true)).card.choose k : ℕ) : ℝ) /
            (((seats (rec ω)).card.choose k : ℕ) : ℝ) else 0) else 0) =
          (1 / (((seats r).card.choose k : ℕ) : ℝ)) * ∑ K ∈ (seats r).powersetCard k,
            P ω * (if rec ω = r ∧ ∀ i ∈ K, pass ω i = true then 1 else 0) := by
        intro ω
        by_cases h1 : rec ω = r
        · rw [if_pos h1, h1, if_pos hs, choose_filter_eq_sum, Finset.sum_div]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun K _ => ?_
          by_cases h2 : ∀ i ∈ K, pass ω i = true
          · rw [if_pos h2, if_pos ⟨trivial, h2⟩]; ring
          · rw [if_neg h2, if_neg fun h => h2 h.2]; ring
        · simp [h1]
      rw [Finset.sum_congr rfl fun ω _ => e1 ω, Finset.sum_congr rfl fun ω _ => e2 ω, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_comm, hdraw r hs]
      field_simp
    · have hs' : sel r = false := by simpa using hs
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h1 : rec ω = r
      · simp [h1, hs']
      · simp [h1]
  rw [heq]
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hP ω)
  split_ifs
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.choose_le_choose k (Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, Or.inl hi.2⟩)
  · exact le_rfl

end Selection

/-- **Selecting on the number of answers biases the estimate (Proposition D.3, "at least `k` answers").** Two seats are
drawn; each would pass with chance `1/2`, independently; a seat that would pass answers with chance `1/2` and one that
would refuse always answers. Both answer with chance `9/16`, both answer and pass with chance `1/16`, so among the
plants with two answers both pass with chance `1/9`, against the rule's chance `1/4`. -/
theorem answers_selection_biased :
    ((1 / 2 : ℝ) * (1 / 2) + 1 / 2) ^ 2 = 9 / 16 ∧ ((1 / 2 : ℝ) * (1 / 2)) ^ 2 = 1 / 16 ∧
      (1 / 16 : ℝ) / (9 / 16) = 1 / 9 ∧ (1 / 9 : ℝ) < (1 / 2) ^ 2 := by
  norm_num

/-- **A band's recorded mixture does not bound the chance at the load a change induces (Proposition D.3).** Two loads in
one band; all `k` pass with chance `0` at the lower and `1` at the higher. Recorded plants spend `1/100` of their rounds
at the higher load, so the mean of their chances is `1/100 < 2/100`; the change runs every round at the higher load,
where the chance is `1`. -/
theorem band_mixture_misses_change :
    (1 / 100 : ℝ) * 1 + (1 - 1 / 100) * 0 = 1 / 100 ∧ (1 / 100 : ℝ) < 2 / 100 ∧ (2 / 100 : ℝ) < 1 := by
  norm_num

/-! ## Proposition D.4: what a contrast inside a pool identifies; unresolved work; follow-up in two phases -/

/-- (definition) The worked example's escape chance with `k` authorizers when honest seats miss with chance `x`:
`s + (1 − s)·(q̄ + (1 − q̄)·x)^k`, `s = 1/100`, `q̄ = 6/100` (Section 7). -/
def iotaW (k : ℕ) (x : ℝ) : ℝ := 1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * x) ^ k

/-- (definition) The worked round's deliberate hazard per unit of exposure and of `γ` when a third authorizer is given
to a share `r` of the class that holds half of every party's exposure, and honest seats miss with chance `x` at the
load that this induces. -/
def rolloutHazard (r x : ℝ) : ℝ := 1 / 2 * (r * iotaW 3 x + (1 - r) * iotaW 2 x) + 1 / 2 * iotaW 2 x

/-- **Proposition D.4, the worked numbers.** At the honest miss chance `1/10`: a request with the third authorizer
escapes with chance `0.013616`, one without it `0.033479`, so inside a pool at any share the contrast favors the
change; the plan in force has hazard `0.033479`; the change at its full extent has `0.023547` if the miss chance stays
`1/10` at its load and `0.047995` if it is `1/5` there; and it raises the hazard exactly when the miss chance at its
load exceeds a threshold that is `0.1478` to four decimals. -/
theorem worked_rollout :
    |iotaW 3 (1 / 10) - 13616 / 1000000| ≤ 1 / 2000000 ∧ |iotaW 2 (1 / 10) - 33479 / 1000000| ≤ 1 / 2000000 ∧
      iotaW 3 (1 / 10) < iotaW 2 (1 / 10) ∧
      rolloutHazard 0 (1 / 10) = iotaW 2 (1 / 10) ∧
      |rolloutHazard 1 (1 / 10) - 23547 / 1000000| ≤ 1 / 2000000 ∧
      |rolloutHazard 1 (1 / 5) - 47995 / 1000000| ≤ 1 / 2000000 ∧
      rolloutHazard 1 (1 / 10) < rolloutHazard 0 (1 / 10) ∧ rolloutHazard 0 (1 / 10) < rolloutHazard 1 (1 / 5) ∧
      rolloutHazard 1 (1477 / 10000) < rolloutHazard 0 (1 / 10) ∧
      rolloutHazard 0 (1 / 10) < rolloutHazard 1 (1479 / 10000) := by
  simp only [iotaW, rolloutHazard]
  norm_num [abs_le]

/-- **Proposition D.4 (a contrast inside a pool does not identify the change).** Loads are in units of the present
load: the change at share `r` induces the load `1 + r/4`, so `9/8` at `r = 1/2` and `5/4` at its full extent. Let the
record of every trial run at shares up to `1/2` be any function `rec` of the load response `x` (the honest miss chance
at each load) that depends on it only through the loads up to `9/8`. Then no verdict computed from that record says,
for every load response, whether the change at its full extent lowers the round's hazard below that of the plan in
force. -/
theorem rollout_not_identified {R : Type} (rec : (ℝ → ℝ) → R)
    (hrec : ∀ x x' : ℝ → ℝ, (∀ l, l ≤ 9 / 8 → x l = x' l) → rec x = rec x') :
    ¬ ∃ verdict : R → Bool, ∀ x : ℝ → ℝ, (∀ l, 0 ≤ x l ∧ x l ≤ 1) →
      (verdict (rec x) = true ↔ rolloutHazard 1 (x (5 / 4)) < rolloutHazard 0 (x 1)) := by
  rintro ⟨verdict, hv⟩
  have hAB : rec (fun _ => 1 / 10) = rec (fun l => if l ≤ 9 / 8 then 1 / 10 else 1 / 5) :=
    hrec _ _ fun l hl => by simp [hl]
  have hA := hv (fun _ => 1 / 10) fun l => by norm_num
  have hB := hv (fun l => if l ≤ 9 / 8 then 1 / 10 else 1 / 5) fun l => by split_ifs <;> norm_num
  rw [← hAB] at hB
  have h1 : rolloutHazard 1 (1 / 10) < rolloutHazard 0 (1 / 10) := by
    simp only [rolloutHazard, iotaW]; norm_num
  have h2 : ¬ rolloutHazard 1 (1 / 5) < rolloutHazard 0 (1 / 10) := by
    simp only [rolloutHazard, iotaW]; norm_num
  have e1 : (if (5 / 4 : ℝ) ≤ 9 / 8 then (1 / 10 : ℝ) else 1 / 5) = 1 / 5 := by norm_num
  have e2 : (if (1 : ℝ) ≤ 9 / 8 then (1 / 10 : ℝ) else 1 / 5) = 1 / 10 := by norm_num
  simp only [e1, e2] at hB
  exact h2 (hB.mp (hA.mpr h1))

/-- **Unresolved work at the worst case (Appendix D, after Proposition D.4).** Under plan `k ∈ {0, 1}` let `a_k` be the
share of pool-rounds with a known event and `m_k ≥ 0` the share whose event is not resolved, so that the true share
`p_k` lies in `[a_k, a_k + m_k]`. Then `p_1 − p_0 ≤ a_1 + m_1 − a_0`, and the bound is attained. -/
theorem unresolved_difference_le (a₀ a₁ m₀ m₁ : ℝ) (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) :
    (∀ p₀ p₁ : ℝ, a₀ ≤ p₀ → p₀ ≤ a₀ + m₀ → a₁ ≤ p₁ → p₁ ≤ a₁ + m₁ → p₁ - p₀ ≤ a₁ + m₁ - a₀) ∧
      ∃ p₀ p₁ : ℝ, a₀ ≤ p₀ ∧ p₀ ≤ a₀ + m₀ ∧ a₁ ≤ p₁ ∧ p₁ ≤ a₁ + m₁ ∧ p₁ - p₀ = a₁ + m₁ - a₀ := by
  exact ⟨fun p₀ p₁ h0 _ _ h3 => by linarith, a₀, a₁ + m₁, le_rfl, by linarith, by linarith, le_rfl, by ring⟩

/-- **Following refused work in two phases (Section 10, "Who runs refused work, and on what").** Of refused units a
share `a` is seen to run elsewhere and a share `v` is not resolved; of the unresolved, traced, a share `a₂` is seen to
run elsewhere and a share `v₂` is still unresolved, of which an unknown share `w ∈ [0, v₂]` ran elsewhere. Then the
share that ran elsewhere, `λ_H = a + v·(a₂ + w)`, lies between `a + v·a₂` and `a + v·(a₂ + v₂)`: an interval of width
`v·v₂` inside the first phase's `[a, a + v]` (given `a₂ + v₂ ≤ 1`). -/
theorem two_phase_bounds (a v a₂ v₂ w : ℝ) (hv : 0 ≤ v) (ha₂ : 0 ≤ a₂) (hw0 : 0 ≤ w) (hw : w ≤ v₂)
    (h1 : a₂ + v₂ ≤ 1) :
    a + v * a₂ ≤ a + v * (a₂ + w) ∧ a + v * (a₂ + w) ≤ a + v * (a₂ + v₂) ∧
      a ≤ a + v * a₂ ∧ a + v * (a₂ + v₂) ≤ a + v ∧
      (a + v * (a₂ + v₂)) - (a + v * a₂) = v * v₂ := by
  refine ⟨by nlinarith [mul_nonneg hv hw0], by nlinarith [mul_nonneg hv (sub_nonneg.2 hw)],
    by nlinarith [mul_nonneg hv ha₂], by nlinarith [mul_nonneg hv (sub_nonneg.2 h1)], by ring⟩

end

end Veil.Measured
