/-
veil: risk aversion, refused work that runs elsewhere, and the wrongful-finding budget. PROOFS, 4 December 2026.
The definitions and statements are those of statements/Risk_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs were first written by a blind reader that saw only the statements and
their intended text, then checked here: the word-for-word check, a build, the axiom audit and a replay. Three
helpers prove stated results under weaker premises (`maxmin_corner_weak`, `riskHazard_ge_weak`,
`expected_charge_le_weak`), and `stakes_limit_not_uniform` shows the uniform reading of `stakes_limit` false.
The premise: one severe harm may be total (a single system, misaligned or misused, may end the world). A chooser who
prefers no catastrophe ranks plans by its chance; if the catastrophe destroys a value `V` and work adds at most `B`,
plans whose chance exceeds the least by more than `B/V` lose, and as `V` grows the order becomes lexicographic. The
inputs are known within ranges, and the plan least harmful in the worst case is the least-harm plan at the ranges'
upper ends. Refused work may run elsewhere, unchecked, with chance `lam p`: if party `p` is the adversary's, each unit
it is refused then does harm `g` there, against `g·ib` inside, where `ib` is the escape chance through the checks.
The worst-case total hazard takes the adversary's `m` most harmful parties. The statements compare serving and
refusing, give the rule for excluding one party, show that this hazard is at least Proposition 10.6's, and give the
budget for wrongful findings that keeps an honest party through the horizon.
-/
import Veil.Round

open scoped BigOperators

namespace Veil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition 10.7, the worst-case total hazard.** The adversary holds the `m` parties where its harm is largest
(`topSum m`); its unit `p` does harm `g·(ib·e p + lam p·(D p − e p))`: the share `ib` of what it is served escapes the
checks, and the share `lam p` of what it is refused runs elsewhere with no check. Every party adds its own
`u p·e p + lam p·uo p·(D p − e p)`: its own hazard per unit served, and its own hazard per unit run elsewhere on the
refused work that runs there. -/
noncomputable def riskHazard (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) : ℝ :=
  topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) + ∑ p, (u p * e p + lam p * uo p * (D p - e p))

/-- **Only the chance counts.** If the catastrophe's utility `uK` is below survival's `uS`, expected utility ranks two
plans that differ only in the catastrophe's chance by that chance: `(1 − P)·uS + P·uK ≤ (1 − P')·uS + P'·uK` exactly
when `P' ≤ P`. -/
theorem binary_rank (uS uK P P' : ℝ) (hu : uK < uS) :
    (1 - P) * uS + P * uK ≤ (1 - P') * uS + P' * uK ↔ P' ≤ P := by
  have h : 0 < uS - uK := sub_pos.mpr hu
  constructor
  · intro h1
    by_contra h2
    have h3 : 0 < (P' - P) * (uS - uK) := mul_pos (by linarith [not_le.mp h2]) h
    linarith
  · intro h1
    have h3 : 0 ≤ (P - P') * (uS - uK) := mul_nonneg (by linarith) h.le
    linarith

/-- **The stakes bound.** A world surviving with chance `1 − P` is worth `V + B`, where `B ≥ 0` is what the plan's
work adds. If a plan with chance `P'` adds `B' ≥ B` and its excess chance is at least its extra work as a share of
`V + B'`, `B' − B ≤ (P' − P)·(V + B')`, it is worth no more than the plan with chance `P ≥ 0`. -/
theorem stakes_bound (V B B' P P' : ℝ) (hP0 : 0 ≤ P) (hBB : B ≤ B')
    (hstake : B' - B ≤ (P' - P) * (V + B')) :
    (1 - P') * (V + B') ≤ (1 - P) * (V + B) := by
  linarith [mul_nonneg hP0 (sub_nonneg.mpr hBB)]

/-- (helper) The uniform reading of `stakes_limit` is false: with `P = 0` and `P' = 1/2` no single `V₀` serves every
`B` and `B'`. -/
theorem stakes_limit_not_uniform :
    ¬ ∃ V₀ : ℝ, ∀ B B' V : ℝ, V₀ ≤ V → (1 - 1 / 2) * (V + B') < (1 - 0) * (V + B) := by
  rintro ⟨V₀, h⟩
  have h1 := h 0 (2 * |V₀| + 2) |V₀| (le_abs_self V₀)
  have h0 := abs_nonneg V₀
  linarith

/-- **The lexicographic limit.** If `P < P'`, then for every large enough `V` the plan with the smaller chance is worth
more, whatever the two plans' work `B` and `B'` add. -/
theorem stakes_limit (B B' P P' : ℝ) (hPP : P < P') :
    ∃ V₀ : ℝ, ∀ V : ℝ, V₀ ≤ V → (1 - P') * (V + B') < (1 - P) * (V + B) := by
  have hd : 0 < P' - P := sub_pos.mpr hPP
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q * (P' - P) = (1 - P') * B' - (1 - P) * B :=
    ⟨((1 - P') * B' - (1 - P) * B) / (P' - P), div_mul_cancel₀ _ (ne_of_gt hd)⟩
  refine ⟨Q + 1, fun V hV => ?_⟩
  have h2 : (Q + 1) * (P' - P) ≤ V * (P' - P) := mul_le_mul_of_nonneg_right hV hd.le
  linarith

/-- (helper) `maxmin_corner` with the corner premise asked of the plan `x` alone, not of every plan. -/
theorem maxmin_corner_weak {X Θ : Type} (H : X → Θ → ℝ) (S : Set Θ) (θbar : Θ) (x : X) (hbar : θbar ∈ S)
    (hcornerx : ∀ θ ∈ S, H x θ ≤ H x θbar) (hx : ∀ e : X, H x θbar ≤ H e θbar) :
    ∀ e : X, ∀ θ ∈ S, ∃ θ' ∈ S, H x θ ≤ H e θ' := by
  intro e θ hθ
  exact ⟨θbar, hbar, (hcornerx θ hθ).trans (hx e)⟩

/-- **Ambiguity takes the upper ends.** Let `H x θ` be a plan's hazard at inputs `θ`, and let `θ̄ ∈ S` be an input at
which every plan's hazard is at least its hazard at any input in `S`. If `x` has the least hazard at `θ̄`, then for
every plan `e` and every input `θ ∈ S` there is an input in `S` (namely `θ̄`) at which `e` does at least as much harm
as `x` does at `θ`: `x` minimizes the worst case over `S`. -/
theorem maxmin_corner {X Θ : Type} (H : X → Θ → ℝ) (S : Set Θ) (θbar : Θ) (x : X) (hbar : θbar ∈ S)
    (hcorner : ∀ e : X, ∀ θ ∈ S, H e θ ≤ H e θbar) (hx : ∀ e : X, H x θbar ≤ H e θbar) :
    ∀ e : X, ∀ θ ∈ S, ∃ θ' ∈ S, H x θ ≤ H e θ' := by
  intro e θ hθ
  exact ⟨θbar, hbar, (hcorner x θ hθ).trans (hx e)⟩

/-- **The worst-case hazard rises with every input (Proposition 10.7).** For `0 ≤ e ≤ D`, raising the potency `g`,
the escape chance `ib`, the chances `lam` that refused work runs elsewhere, the parties' own hazards `u` and their
hazards elsewhere `uo` never lowers `riskHazard`. With `maxmin_corner`, the plan least harmful in the worst case over a
box of inputs is the least-harm plan at the box's upper corner. -/
theorem riskHazard_mono (m : ℕ) (g g' ib ib' : ℝ) (lam lam' u u' uo uo' D e : ι → ℝ)
    (hg : 0 ≤ g) (hgg : g ≤ g') (hib : 0 ≤ ib) (hibb : ib ≤ ib')
    (hlam : ∀ p, 0 ≤ lam p) (hlaml : ∀ p, lam p ≤ lam' p) (huu : ∀ p, u p ≤ u' p)
    (huo : ∀ p, 0 ≤ uo p) (huouo : ∀ p, uo p ≤ uo' p)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) :
    riskHazard m g ib lam u uo D e ≤ riskHazard m g' ib' lam' u' uo' D e := by
  unfold riskHazard
  have hin : ∀ p, 0 ≤ ib * e p + lam p * (D p - e p) := fun p =>
    add_nonneg (mul_nonneg hib (he0 p)) (mul_nonneg (hlam p) (sub_nonneg.mpr (heD p)))
  have hin' : ∀ p, ib * e p + lam p * (D p - e p) ≤ ib' * e p + lam' p * (D p - e p) := fun p =>
    add_le_add (mul_le_mul_of_nonneg_right hibb (he0 p))
      (mul_le_mul_of_nonneg_right (hlaml p) (sub_nonneg.mpr (heD p)))
  have h1 : topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) ≤
      topSum m (fun p => g' * (ib' * e p + lam' p * (D p - e p))) := by
    apply topSum_mono
    intro p
    calc g * (ib * e p + lam p * (D p - e p)) ≤ g * (ib' * e p + lam' p * (D p - e p)) :=
          mul_le_mul_of_nonneg_left (hin' p) hg
      _ ≤ g' * (ib' * e p + lam' p * (D p - e p)) :=
          mul_le_mul_of_nonneg_right hgg ((hin p).trans (hin' p))
  have h2 : ∑ p, (u p * e p + lam p * uo p * (D p - e p)) ≤
      ∑ p, (u' p * e p + lam' p * uo' p * (D p - e p)) := by
    apply Finset.sum_le_sum
    intro p _
    have hlu : lam p * uo p ≤ lam' p * uo' p :=
      mul_le_mul (hlaml p) (huouo p) (huo p) ((hlam p).trans (hlaml p))
    exact add_le_add (mul_le_mul_of_nonneg_right (huu p) (he0 p))
      (mul_le_mul_of_nonneg_right hlu (sub_nonneg.mpr (heD p)))
  exact add_le_add h1 h2

/-- (helper) For every real `c`, whatever its sign, `c·topSum m e ≤ topSum m (c·e)`. -/
theorem mul_topSum_le (m : ℕ) (e : ι → ℝ) (c : ℝ) :
    c * topSum m e ≤ topSum m (fun p => c * e p) := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m e hm
    rw [← hAe, Finset.mul_sum]
    exact le_topSum m (fun p => c * e p) A hA
  · rw [topSum_of_lt e hm, topSum_of_lt _ hm, mul_zero]

/-- (helper) `riskHazard_ge` without its premises `0 ≤ ib` and `0 ≤ e`. -/
theorem riskHazard_ge_weak (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g)
    (hlam : ∀ p, 0 ≤ lam p) (heD : ∀ p, e p ≤ D p) :
    hazard m (g * ib) u e + ∑ p, lam p * uo p * (D p - e p) ≤ riskHazard m g ib lam u uo D e := by
  unfold hazard riskHazard
  have h1 := mul_topSum_le m e (g * ib)
  have h2 : topSum m (fun p => g * ib * e p) ≤
      topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) := by
    apply topSum_mono
    intro p
    have := mul_nonneg hg (mul_nonneg (hlam p) (sub_nonneg.mpr (heD p)))
    linarith
  have h3 : ∑ p, (u p * e p + lam p * uo p * (D p - e p)) =
      ∑ p, u p * e p + ∑ p, lam p * uo p * (D p - e p) := Finset.sum_add_distrib
  linarith

/-- **At least Proposition 10.6's hazard (Proposition 10.7).** With `0 ≤ g`, `0 ≤ ib`, `0 ≤ lam` and `0 ≤ e ≤ D`, the
worst-case total hazard is at least the total hazard of Proposition 10.6 with deliberate charge `c = g·ib` and outside
hazard `h p = lam p·uo p`, which leaves out the adversary's refused work that runs elsewhere. -/
theorem riskHazard_ge (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib)
    (hlam : ∀ p, 0 ≤ lam p) (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) :
    hazard m (g * ib) u e + ∑ p, lam p * uo p * (D p - e p) ≤ riskHazard m g ib lam u uo D e := by
  exact riskHazard_ge_weak m g ib lam u uo D e hg hlam heD

/-- (helper) `riskHazard` compares as its two parts do, party by party. -/
theorem riskHazard_le_pt (m : ℕ) (g ib : ℝ) (lam u uo D e e' : ι → ℝ)
    (h1 : ∀ p, g * (ib * e p + lam p * (D p - e p)) ≤ g * (ib * e' p + lam p * (D p - e' p)))
    (h2 : ∀ p, u p * e p + lam p * uo p * (D p - e p) ≤ u p * e' p + lam p * uo p * (D p - e' p)) :
    riskHazard m g ib lam u uo D e ≤ riskHazard m g ib lam u uo D e' := by
  unfold riskHazard
  exact add_le_add
    (topSum_mono m (fun p => g * (ib * e p + lam p * (D p - e p)))
      (fun p => g * (ib * e' p + lam p * (D p - e' p))) h1)
    (Finset.sum_le_sum fun p _ => h2 p)

/-- **When serving everyone is least (Proposition 10.7(b)).** With `0 ≤ g`, if every party's refused work runs
elsewhere with chance at least the escape chance (`ib ≤ lam p`) and its hazard there is at least its own inside
(`u p ≤ lam p·uo p`), serving all demand has worst-case total hazard at most that of every `e` with `e ≤ D`. -/
theorem serve_all_le (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g)
    (hlam : ∀ p, ib ≤ lam p) (hown : ∀ p, u p ≤ lam p * uo p) (heD : ∀ p, e p ≤ D p) :
    riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  apply riskHazard_le_pt
  · intro p
    have := mul_nonneg hg (mul_nonneg (sub_nonneg.mpr (hlam p)) (sub_nonneg.mpr (heD p)))
    linarith
  · intro p
    have := mul_nonneg (sub_nonneg.mpr (hown p)) (sub_nonneg.mpr (heD p))
    linarith

/-- **When refusing everyone is least (Proposition 10.7(b)).** With `0 ≤ g`, if every party's refused work runs
elsewhere with chance at most the escape chance (`lam p ≤ ib`) and its hazard there is at most its own inside
(`lam p·uo p ≤ u p`), refusing all demand has worst-case total hazard at most that of every `e` with `0 ≤ e`. -/
theorem refuse_all_le (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g)
    (hlam : ∀ p, lam p ≤ ib) (hown : ∀ p, lam p * uo p ≤ u p) (he0 : ∀ p, 0 ≤ e p) :
    riskHazard m g ib lam u uo D (fun _ => 0) ≤ riskHazard m g ib lam u uo D e := by
  apply riskHazard_le_pt
  · intro p
    have := mul_nonneg hg (mul_nonneg (sub_nonneg.mpr (hlam p)) (he0 p))
    linarith
  · intro p
    have := mul_nonneg (sub_nonneg.mpr (hown p)) (he0 p)
    linarith

/-- **Excluding one party (Proposition 10.7(c)).** With `0 ≤ g`, if party `q`'s refused work runs elsewhere with
chance at most the escape chance (`lam q ≤ ib`), its hazard there is at most its own inside (`lam q·uo q ≤ u q`), and
`0 ≤ e q`, setting `e q` to `0` (others unchanged) does not raise the worst-case total hazard. -/
theorem exclude_lowers_risk (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (hlam : lam q ≤ ib) (hown : lam q * uo q ≤ u q) (he : 0 ≤ e q) :
    riskHazard m g ib lam u uo D (Function.update e q 0) ≤ riskHazard m g ib lam u uo D e := by
  apply riskHazard_le_pt
  · intro p
    rw [Function.update_apply]
    split_ifs with hp
    · subst hp
      have := mul_nonneg hg (mul_nonneg (sub_nonneg.mpr hlam) he)
      linarith
    · exact le_rfl
  · intro p
    rw [Function.update_apply]
    split_ifs with hp
    · subst hp
      have := mul_nonneg (sub_nonneg.mpr hown) he
      linarith
    · exact le_rfl

/-- **Serving one party in full (Proposition 10.7(c)).** With `0 ≤ g`, if party `q`'s refused work runs elsewhere
with chance at least the escape chance (`ib ≤ lam q`), its hazard there is at least its own inside
(`u q ≤ lam q·uo q`), and `e q ≤ D q`, raising `e q` to `D q` (others unchanged) does not raise the worst-case total
hazard. -/
theorem include_lowers_risk (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (q : ι) (hg : 0 ≤ g)
    (hlam : ib ≤ lam q) (hown : u q ≤ lam q * uo q) (he : e q ≤ D q) :
    riskHazard m g ib lam u uo D (Function.update e q (D q)) ≤ riskHazard m g ib lam u uo D e := by
  apply riskHazard_le_pt
  · intro p
    rw [Function.update_apply]
    split_ifs with hp
    · subst hp
      have := mul_nonneg hg (mul_nonneg (sub_nonneg.mpr hlam) (sub_nonneg.mpr he))
      linarith
    · exact le_rfl
  · intro p
    rw [Function.update_apply]
    split_ifs with hp
    · subst hp
      have := mul_nonneg (sub_nonneg.mpr hown) (sub_nonneg.mpr he)
      linarith
    · exact le_rfl

/-- **The switch for equal demands (Proposition 10.7).** With `m` at most the number of parties, unit demands and a
common chance `L` that refused work runs elsewhere, serving everyone has a smaller worst-case total hazard than
refusing everyone exactly when `m·g·ib + Σ u < L·(m·g + Σ uo)`. -/
theorem switch_iff (m : ℕ) (g ib L : ℝ) (u uo : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    riskHazard m g ib (fun _ => L) u uo (fun _ => 1) (fun _ => 1) <
        riskHazard m g ib (fun _ => L) u uo (fun _ => 1) (fun _ => 0) ↔
      m * g * ib + ∑ p, u p < L * (m * g + ∑ p, uo p) := by
  have hA : riskHazard m g ib (fun _ => L) u uo (fun _ => 1) (fun _ => 1) =
      topSum m (fun _ : ι => g * (ib * 1 + L * (1 - 1))) + ∑ p, (u p * 1 + L * uo p * (1 - 1)) := rfl
  have hB : riskHazard m g ib (fun _ => L) u uo (fun _ => 1) (fun _ => 0) =
      topSum m (fun _ : ι => g * (ib * 0 + L * (1 - 0))) + ∑ p, (u p * 0 + L * uo p * (1 - 0)) := rfl
  have hA' : ∑ p, (u p * 1 + L * uo p * (1 - 1)) = ∑ p, u p :=
    Finset.sum_congr rfl fun p _ => by ring
  have hB' : ∑ p, (u p * 0 + L * uo p * (1 - 0)) = L * ∑ p, uo p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hA, hB, topSum_const m _ hm, topSum_const m _ hm, hA', hB']
  constructor <;> intro h <;> linarith

/-- **The tail of the referral count.** For a distribution `pr` on the counts `0, 1, …, K` (`pr n ≥ 0`), the chance
that an honest party faces more than `J` trials, `Σ_{J < n ≤ K} pr n`, never rises with `J` and is `0` at `J = K`. -/
theorem tail_antitone (pr : ℕ → ℝ) (K J J' : ℕ) (hpr : ∀ n, 0 ≤ pr n) (hJ : J ≤ J') :
    ∑ n ∈ Finset.Ioc J' K, pr n ≤ ∑ n ∈ Finset.Ioc J K, pr n ∧ ∑ n ∈ Finset.Ioc K K, pr n = 0 := by
  refine ⟨Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left hJ) fun n _ _ => hpr n, ?_⟩
  rw [Finset.Ioc_self, Finset.sum_empty]

/-- (helper) `expected_charge_le` with the total of `pr` at most `1` in place of equal to `1`. -/
theorem expected_charge_le_weak (pr : ℕ → ℝ) (K J : ℕ) (w : ℝ) (hpr : ∀ n, 0 ≤ pr n)
    (hsum : ∑ n ∈ Finset.range (K + 1), pr n ≤ 1) (hw : 0 ≤ w) :
    w * ∑ n ∈ Finset.range (K + 1), pr n * (min n J : ℕ) ≤ w * J := by
  refine mul_le_mul_of_nonneg_left ?_ hw
  calc ∑ n ∈ Finset.range (K + 1), pr n * ((min n J : ℕ) : ℝ)
      ≤ ∑ n ∈ Finset.range (K + 1), pr n * (J : ℝ) :=
        Finset.sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right n J)) (hpr n)
    _ = (∑ n ∈ Finset.range (K + 1), pr n) * (J : ℝ) := by rw [Finset.sum_mul]
    _ ≤ 1 * (J : ℝ) := mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg J)
    _ = (J : ℝ) := one_mul _

/-- **The expected wrongful charge (Proposition 7.15(a)).** If each trial is charged at most `w ≥ 0` and the cap is `J`,
an honest party whose count of trials is distributed as `pr` on `0, …, K` (`pr n ≥ 0`, total `1`) is charged in
expectation `w·Σ_n pr n·min(n, J)`, which is at most `w·J`. -/
theorem expected_charge_le (pr : ℕ → ℝ) (K J : ℕ) (w : ℝ) (hpr : ∀ n, 0 ≤ pr n)
    (hsum : ∑ n ∈ Finset.range (K + 1), pr n = 1) (hw : 0 ≤ w) :
    w * ∑ n ∈ Finset.range (K + 1), pr n * (min n J : ℕ) ≤ w * J := by
  exact expected_charge_le_weak pr K J w hpr hsum.le hw

/-- **Negative control.** False: refusing everyone is least whenever the bottleneck lets refused work run elsewhere
less often than not (`lam p ≤ 1/2`) and own hazards are as `refuse_all_le` asks. The statement asserts its negation:
there is a case with `lam p ≤ 1/2` and `lam p·uo p ≤ u p` for every party where serving some demand gives a smaller
worst-case total hazard than refusing all. -/
theorem refuse_all_half_false :
    ∃ (g ib : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ g ∧ (∀ p, lam p ≤ 1 / 2) ∧ (∀ p, lam p * uo p ≤ u p) ∧
      (∀ p, 0 ≤ e p) ∧ riskHazard 1 g ib lam u uo D e < riskHazard 1 g ib lam u uo D (fun _ => 0) := by
  refine ⟨1, 0, fun _ => 1 / 2, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 1, zero_le_one,
    fun _ => le_rfl, fun _ => by norm_num, fun _ => zero_le_one, ?_⟩
  have hc : (1 : ℕ) ≤ Fintype.card (Fin 1) := by simp
  have hA : riskHazard 1 1 0 (fun _ : Fin 1 => (1 : ℝ) / 2) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) =
      topSum 1 (fun _ : Fin 1 => (1 : ℝ) * (0 * 1 + 1 / 2 * (1 - 1))) +
        ∑ _p : Fin 1, ((0 : ℝ) * 1 + 1 / 2 * 0 * (1 - 1)) := rfl
  have hB : riskHazard 1 1 0 (fun _ : Fin 1 => (1 : ℝ) / 2) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) =
      topSum 1 (fun _ : Fin 1 => (1 : ℝ) * (0 * 0 + 1 / 2 * (1 - 0))) +
        ∑ _p : Fin 1, ((0 : ℝ) * 0 + 1 / 2 * 0 * (1 - 0)) := rfl
  rw [hA, hB, topSum_const 1 _ hc, topSum_const 1 _ hc]
  norm_num

end Veil
