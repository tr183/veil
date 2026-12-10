/-
veil: the objective, caps and generations, as the paper states them (Sections 3, 6 and 8). PROOFS, 5 December 2026.
The definitions and statements are those of statements/LevelsII_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs are checked here: the word-for-word check, a build,
the axiom audit and a replay.
This module completes the coverage of Sections 3, 6 and 8 left by `Veil.Shares`, `Veil.TopSum`, `Veil.Caps`,
`Veil.Generations`, `Veil.Sustain`, `Veil.Evidence`, `Veil.Levels`, `Veil.Levers` and `Veil.Routing`, whose theorems it
cites and does not repeat. Section 3: the proportional rule's share at `m = n`, the floor on timely completions, the
uniform rule as the common cap at `m = n`, the two ends of the role lottery, and the linear-programming form of
`Top_m` as Ogryczak and Tamir state it (the `m`-th largest exposure a minimizer). Section 6: the conditional equal
division lower bound, the recomputed level, and the prices of a unit of cap and a unit of room. Section 8: the level of
Proposition 8.1(c) against the cap `W*` and its equality case, the charge with unequal exposures, the geometric form of
Proposition 8.2(b), the chain from a total below one to summable floors, the world part of the common cause, the full
statement of Proposition 8.4 with its equality case and the growth `t^((1+ν)/F)`, factors with floors of their own,
Proposition 8.6(c)'s `P_i/i → ∞`, the two samplers' density bounds on any space of traces, and the untaken trace.
The worked numbers of these sections that are exact rationals are certified exactly; those that need `log` or real
powers are pinned by interval bounds. `topSum` is that of `Veil.TopSum`.
-/
import Veil.Levels
import Veil.Sustain
import Veil.Evidence
import Veil.Levers
import Veil.Shares
import Veil.Routing

open scoped BigOperators ENNReal
open MeasureTheory

namespace Veil.LevelsII

open Veil

/-! ## Section 3: the objective -/

/-- **The proportional rule at `m = n` (Section 3).** When every party but `p` states the demand `D' ≥ 0`, `p` states
`1`, and every party is counted (`m = n`), the proportional rule gives `p` exactly `K/(1 + (n − 1)·D')`, for
`K ≤ 1 + (n − 1)·D'`. -/
theorem prop_share_all {ι : Type} [Fintype ι] [DecidableEq ι] (K D' : ℝ) (p : ι) (hD : 0 ≤ D')
    (hK : K ≤ 1 + ((Fintype.card ι : ℝ) - 1) * D') :
    Shares.propRule (Fintype.card ι) K (Function.update (fun _ => D') p 1) p =
      K / (1 + ((Fintype.card ι : ℝ) - 1) * D') := by
  have hsum : ∑ q, Function.update (fun _ : ι => D') p 1 q = 1 + ((Fintype.card ι : ℝ) - 1) * D' := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ p), Finset.sum_const, Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.2 (Finset.mem_univ p)), Finset.card_univ, Finset.card_singleton, nsmul_eq_mul]
    have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨p⟩
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hT := Shares.topSum_card_eq_sum (Function.update (fun _ : ι => D') p 1)
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨p⟩
  have hpos : 0 < 1 + ((Fintype.card ι : ℝ) - 1) * D' := by nlinarith
  have h1 : K / (1 + ((Fintype.card ι : ℝ) - 1) * D') ≤ 1 := (div_le_one hpos).2 hK
  simp only [Shares.propRule, hT, hsum, Function.update_self, one_mul]
  exact min_eq_right h1

/-- **The proportional share at `m = n` vanishes (Section 3).** With at least two parties, `p`'s allocation under the
proportional rule at `m = n` tends to `0` as the others' stated demand `D'` grows. -/
theorem prop_share_all_tendsto {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℝ) (p : ι)
    (hn : 2 ≤ Fintype.card ι) :
    Filter.Tendsto (fun D' : ℝ => Shares.propRule (Fintype.card ι) K (Function.update (fun _ => D') p 1) p)
      Filter.atTop (nhds 0) := by
  have hn1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  have hden : Filter.Tendsto (fun D' : ℝ => 1 + ((Fintype.card ι : ℝ) - 1) * D') Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ _ (Filter.Tendsto.const_mul_atTop hn1 Filter.tendsto_id)
  have h0 : Filter.Tendsto (fun D' : ℝ => K / (1 + ((Fintype.card ι : ℝ) - 1) * D')) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  refine Filter.Tendsto.congr' ?_ h0
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ), hden.eventually_ge_atTop K] with D' hD hK
  exact (prop_share_all K D' p hD hK).symm

/-- **The greatest common floor on timely completions (Section 3).** Let parties turn a unit of exposure into `q i > 0`
expected timely completions, and let `K` units of exposure be shared (`Σ_i e i ≤ K`, `e ≥ 0`). The least completions
`min_i q i·e i` is at most `K/Σ_i 1/q i`; and the exposures `e i = (K/Σ_j 1/q j)/q i` use `K` and give every party
exactly that floor. -/
theorem completions_floor {ι : Type} [Fintype ι] [Nonempty ι] (K : ℝ) (q : ι → ℝ) (hq : ∀ i, 0 < q i) :
    (∀ e : ι → ℝ, ∑ i, e i ≤ K →
      Finset.univ.inf' Finset.univ_nonempty (fun i => q i * e i) ≤ K / ∑ i, 1 / q i) ∧
      ∑ i, (K / ∑ j, 1 / q j) / q i = K ∧ ∀ i, q i * ((K / ∑ j, 1 / q j) / q i) = K / ∑ j, 1 / q j := by
  have hS : 0 < ∑ j, 1 / q j := Finset.sum_pos (fun j _ => one_div_pos.2 (hq j)) Finset.univ_nonempty
  refine ⟨fun e he => ?_, ?_, fun i => ?_⟩
  · set c := Finset.univ.inf' Finset.univ_nonempty (fun i => q i * e i)
    have hci : ∀ i, c / q i ≤ e i := fun i => by
      rw [div_le_iff₀ (hq i), mul_comm]
      exact Finset.inf'_le _ (Finset.mem_univ i)
    have h1 : c * ∑ j, 1 / q j ≤ K := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) he
      rw [mul_one_div]
      exact hci i
    rw [le_div_iff₀ hS]
    exact h1
  · rw [Finset.sum_congr rfl fun i _ => (div_eq_mul_one_div (K / ∑ j, 1 / q j) (q i)),
      ← Finset.mul_sum, div_mul_cancel₀ _ hS.ne']
  · field_simp [(hq i).ne']

/-- (helper) `Top_1` is the largest exposure. -/
theorem topSum_one {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (e : ι → ℝ) :
    topSum 1 e = Finset.univ.sup' Finset.univ_nonempty e := by
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 inferInstance
  apply le_antisymm
  · refine (topSum_le_iff 1 e _ h1).2 fun A hA => ?_
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA
    rw [Finset.sum_singleton]
    exact Finset.le_sup' e (Finset.mem_univ a)
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty e
    rw [ha]
    simpa using le_topSum 1 e {a} (Finset.card_singleton a)

/-- **The uniform rule is the common cap at `m = n` (Section 3; Sprumont 1991).** Let every party be counted
(`m = n`), with no records, so that the round's bound is `Top_n(min(D, θ)) ≤ K`, and let the demands exceed what the
bound allows, `K < Σ_p D_p`, with `D ≥ 0`. A level `θ` is the round's common cap (it meets the bound and no larger level
does) exactly when `Σ_p min(D_p, θ) = K`: the allocation `min(D_p, θ)` is then the uniform rule, each party served its
demand up to a common level that exhausts `K`. Sprumont's characterization of that rule is cited, not stated. -/
theorem common_cap_uniform {ι : Type} [Fintype ι] [DecidableEq ι] (K θ : ℝ) (D : ι → ℝ)
    (hex : K < ∑ p, D p) :
    (topSum (Fintype.card ι) (fun p => min (D p) θ) ≤ K ∧
        ∀ θ' : ℝ, θ < θ' → K < topSum (Fintype.card ι) (fun p => min (D p) θ')) ↔
      ∑ p, min (D p) θ = K := by
  simp only [Shares.topSum_card_eq_sum]
  constructor
  · rintro ⟨hle, hmax⟩
    by_contra hne
    have hlt : ∑ p, min (D p) θ < K := lt_of_le_of_ne hle hne
    set δ := (K - ∑ p, min (D p) θ) / (Fintype.card ι + 1) with hδ
    have hn : (0 : ℝ) < Fintype.card ι + 1 := by positivity
    have hδ0 : 0 < δ := div_pos (by linarith) hn
    have h1 := hmax (θ + δ) (by linarith)
    have h2 : ∑ p, min (D p) (θ + δ) ≤ ∑ p, min (D p) θ + Fintype.card ι * δ := by
      have : ∑ p, min (D p) (θ + δ) ≤ ∑ p, (min (D p) θ + δ) := Finset.sum_le_sum fun p _ => by
        rcases le_total (D p) θ with h | h
        · rw [min_eq_left h, min_eq_left (by linarith)]; linarith
        · rw [min_eq_right h]; exact min_le_right _ _
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      exact this
    have h3 : (Fintype.card ι : ℝ) * δ < K - ∑ p, min (D p) θ := by
      rw [hδ, mul_div_assoc']
      rw [div_lt_iff₀ hn]
      nlinarith
    linarith
  · intro heq
    refine ⟨heq.le, fun θ' hθ' => ?_⟩
    obtain ⟨p, hp⟩ : ∃ p, θ < D p := by
      by_contra hcon
      push Not at hcon
      have : ∑ p, min (D p) θ = ∑ p, D p := Finset.sum_congr rfl fun p _ => min_eq_left (hcon p)
      linarith
    rw [← heq]
    refine Finset.sum_lt_sum (fun q _ => min_le_min_left _ hθ'.le) ⟨p, Finset.mem_univ p, ?_⟩
    rw [min_eq_right hp.le]
    exact lt_min hp hθ'

/-- **The two ends of the role lottery (Section 3).** The value `(1 − ϖ)·Σ_r π₀ r·v r + ϖ·min_r v r` is the worst
role's value, position 2, at `ϖ = 1`, and the mean over roles, position 3, at `ϖ = 0`. -/
theorem lottery_ends {ι : Type} [Fintype ι] [Nonempty ι] (π₀ v : ι → ℝ) :
    (1 - 1) * ∑ r, π₀ r * v r + 1 * Finset.univ.inf' Finset.univ_nonempty v =
        Finset.univ.inf' Finset.univ_nonempty v ∧
      (1 - 0) * ∑ r, π₀ r * v r + 0 * Finset.univ.inf' Finset.univ_nonempty v = ∑ r, π₀ r * v r := by
  constructor <;> ring

/-- **The linear-programming form of `Top_m` (Section 6 and the credits; Ogryczak and Tamir 2003, Lemma 1).** For
`0 < m ≤ n`, `Top_m(e)` is the least value of `m·θ + Σ_p (e_p − θ)⁺` over real `θ`, and the `m`-th largest exposure is a
minimizer: some party `q` has fewer than `m` exposures above `e q` and at least `m` at or above it, and `θ = e q`
attains the least value. -/
theorem topSum_lp_min {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (e : ι → ℝ) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) :
    IsLeast (Set.range fun θ : ℝ => m * θ + ∑ p, max (e p - θ) 0) (topSum m e) ∧
      ∃ q : ι, (Finset.univ.filter fun p => e q < e p).card < m ∧
        m ≤ (Finset.univ.filter fun p => e q ≤ e p).card ∧
        topSum m e = m * e q + ∑ p, max (e p - e q) 0 := by
  obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m e hm
  have hex : ∀ p ∉ A, ∀ q ∈ A, e p ≤ e q := by
    intro p hp q hq
    have hpq : p ∉ A.erase q := fun h => hp (Finset.mem_of_mem_erase h)
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨q, hq⟩
    have hcard : (insert p (A.erase q)).card = m := by
      rw [Finset.card_insert_of_notMem hpq, Finset.card_erase_of_mem hq]
      omega
    have h1 := le_topSum m e _ hcard
    have h2 := Finset.sum_erase_add A e hq
    rw [Finset.sum_insert hpq] at h1
    linarith
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q₀, hq₀, hq₀e⟩ := Finset.exists_mem_eq_inf' hne e
  have hin : ∀ p ∈ A, e q₀ ≤ e p := fun p hp => by rw [← hq₀e]; exact Finset.inf'_le e hp
  have hout : ∀ p ∉ A, e p ≤ e q₀ := fun p hp => hex p hp q₀ hq₀
  have hval : topSum m e = m * e q₀ + ∑ p, max (e p - e q₀) 0 := by
    have hsplit : ∑ p ∈ A, max (e p - e q₀) 0 + ∑ p ∈ Aᶜ, max (e p - e q₀) 0 = ∑ p, max (e p - e q₀) 0 :=
      Finset.sum_add_sum_compl A _
    have hAin : ∑ p ∈ A, max (e p - e q₀) 0 = ∑ p ∈ A, (e p - e q₀) :=
      Finset.sum_congr rfl fun p hp => max_eq_left (by linarith [hin p hp])
    have hAout : ∑ p ∈ Aᶜ, max (e p - e q₀) 0 = 0 :=
      Finset.sum_eq_zero fun p hp => max_eq_right (by linarith [hout p (Finset.mem_compl.mp hp)])
    have hc : ∑ p ∈ A, (e p - e q₀) = ∑ p ∈ A, e p - (m : ℝ) * e q₀ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hA, nsmul_eq_mul]
    linarith
  refine ⟨⟨⟨e q₀, hval.symm⟩, ?_⟩, q₀, ?_, ?_, hval⟩
  · rintro x ⟨θ, rfl⟩
    exact topSum_le_lp m e θ hm
  · have hsub : (Finset.univ.filter fun p => e q₀ < e p) ⊆ A.erase q₀ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpA : p ∈ A := by
        by_contra h
        linarith [hout p h, hp.2]
      exact Finset.mem_erase.2 ⟨fun h => by rw [h] at hp; exact lt_irrefl _ hp.2, hpA⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hq₀, hA] at this
    omega
  · have hsub : A ⊆ (Finset.univ.filter fun p => e q₀ ≤ e p) := fun p hp =>
      Finset.mem_filter.2 ⟨Finset.mem_univ p, hin p hp⟩
    have := Finset.card_le_card hsub
    rwa [hA] at this

/-! ## Section 6: caps from the veil -/

/-- The conditional equal division lower bound of a claims problem with estate `E` and claims `c` among `n` claimants:
`min(c_i, E/n)`. -/
noncomputable def cedLower {ι : Type} [Fintype ι] (E : ℝ) (c : ι → ℝ) (i : ι) : ℝ :=
  min (c i) (E / Fintype.card ι)

/-- **At `m = n` the cap's guarantee is the conditional equal division lower bound (Section 6; the related work of Section 1).**
With every party counted, the cap rule gives each party `cedLower K D`, and its allocation is a division of the estate
`K`: its total is at most `K` when `K ≥ 0` and the demands are nonnegative (`Top_n` is the total). -/
theorem cap_guarantee_ced {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℝ) (D : ι → ℝ) (hK : 0 ≤ K)
    (hD : ∀ p, 0 ≤ D p) (hn : 0 < Fintype.card ι) :
    capRule (Fintype.card ι) K D = cedLower K D ∧ ∑ p, capRule (Fintype.card ι) K D p ≤ K := by
  refine ⟨rfl, ?_⟩
  rw [← Shares.topSum_card_eq_sum]
  exact ((capRule_safe (Fintype.card ι) K hK hn) D hD).2

/-- **A recomputed level serves more where others demand little (Section 6).** With `m = n = 2`, `K = 1` and demands
`D = (1/4, 1)`: the fixed level `K/m = 1/2` serves `(1/4, 1/2)`; the level recomputed on the demands is `3/4`, the
largest that meets the bound, and serves `(1/4, 3/4)`. -/
theorem worked_price_tie :
    (fun i : Fin 2 => capRule 2 1 (![1 / 4, 1] : Fin 2 → ℝ) i) = ![1 / 4, 1 / 2] ∧
      (topSum 2 (fun i : Fin 2 => min ((![1 / 4, 1] : Fin 2 → ℝ) i) (3 / 4)) ≤ 1 ∧
        ∀ θ' : ℝ, 3 / 4 < θ' → 1 < topSum 2 (fun i : Fin 2 => min ((![1 / 4, 1] : Fin 2 → ℝ) i) θ')) ∧
      (fun i : Fin 2 => min ((![1 / 4, 1] : Fin 2 → ℝ) i) (3 / 4)) = ![1 / 4, 3 / 4] := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [capRule]
  · have h := (common_cap_uniform (ι := Fin 2) 1 (3 / 4) ![1 / 4, 1] (by norm_num [Fin.sum_univ_two])).2
      (by norm_num [Fin.sum_univ_two])
    simpa using h
  · funext i
    fin_cases i <;> norm_num

/-- **What a unit of cap and a unit of room cost and buy (Section 6, "Newcomers").** For `m ≤ n`, raising the common
cap by one raises the worst case `Top_m` by `m` and the work by `n`; the room `R`, which an adversary may fill entirely,
enters the worst case `Top_m(e) + R` and the work `Σ_p e_p + R` at full weight, so a unit of room costs one and buys
one. -/
theorem cap_and_room_prices {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (θ R : ℝ) (e : ι → ℝ) :
    topSum m (fun _ : ι => θ + 1) - topSum m (fun _ : ι => θ) = m ∧
      ∑ _p : ι, (θ + 1) - ∑ _p : ι, θ = Fintype.card ι ∧
      (topSum m e + (R + 1)) - (topSum m e + R) = 1 ∧ (∑ p, e p + (R + 1)) - (∑ p, e p + R) = 1 := by
  refine ⟨?_, ?_, by ring, by ring⟩
  · rw [topSum_const m _ hm, topSum_const m _ hm]
    ring
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-! ## Section 8: the charge, the level and the floor -/

/-- **Proposition 8.1(c), the last sentence.** A charge is at least its floor: if in some round `t` the certified
hazard of work `W > 0` lies between its floor `φ₀·ζ^t·W` and the upper bound `χ₀·ζ^t·W`, with `ζ > 0`, then
`χ₀ ≥ φ₀`. And for `0 < φ₀ ≤ χ₀`, `ζ < 1` (the paper's `0 ≤ ζ` is not needed) and `0 ≤ C ≤ L`, the sustained
level `(L − C)(1 − ζ)/χ₀` is at most `W* = L(1 − ζ)/φ₀`; for `L > 0` the two are equal exactly when `χ₀ = φ₀` and `C = 0`. -/
theorem sustained_level_le_cap (φ₀ χ₀ ζ L C : ℝ) (hφ₀ : 0 < φ₀) (hζ1 : ζ < 1) (hC0 : 0 ≤ C)
    (hCL : C ≤ L) :
    (∀ (W h : ℝ) (t : ℕ), 0 < W → 0 < ζ → φ₀ * ζ ^ t * W ≤ h → h ≤ χ₀ * ζ ^ t * W → φ₀ ≤ χ₀) ∧
      (φ₀ ≤ χ₀ → (L - C) * (1 - ζ) / χ₀ ≤ L * (1 - ζ) / φ₀) ∧
      (φ₀ ≤ χ₀ → 0 < L → ((L - C) * (1 - ζ) / χ₀ = L * (1 - ζ) / φ₀ ↔ χ₀ = φ₀ ∧ C = 0)) := by
  have h1ζ : 0 < 1 - ζ := by linarith
  refine ⟨fun W h t hW hζ hlo hhi => ?_, fun hχ => ?_, fun hχ hL => ?_⟩
  · have hp : 0 < ζ ^ t * W := mul_pos (pow_pos hζ t) hW
    have : φ₀ * (ζ ^ t * W) ≤ χ₀ * (ζ ^ t * W) := by nlinarith
    exact le_of_mul_le_mul_right this hp
  · have hχ0 : 0 < χ₀ := lt_of_lt_of_le hφ₀ hχ
    rw [div_le_div_iff₀ hχ0 hφ₀]
    have hLC : 0 ≤ L - C := by linarith
    have hL : 0 ≤ L := hC0.trans hCL
    nlinarith [mul_nonneg (mul_nonneg hLC h1ζ.le) (sub_nonneg.2 hχ), mul_nonneg (mul_nonneg hC0 h1ζ.le) hφ₀.le]
  · have hχ0 : 0 < χ₀ := lt_of_lt_of_le hφ₀ hχ
    rw [div_eq_div_iff hχ0.ne' hφ₀.ne']
    constructor
    · intro heq
      -- (L − C)(1 − ζ)φ₀ = L(1 − ζ)χ₀ with L(1 − ζ)χ₀ ≥ L(1 − ζ)φ₀ ≥ (L − C)(1 − ζ)φ₀
      have hA : 0 ≤ L * (1 - ζ) * (χ₀ - φ₀) := mul_nonneg (mul_nonneg hL.le h1ζ.le) (sub_nonneg.2 hχ)
      have hB : 0 ≤ C * (1 - ζ) * φ₀ := mul_nonneg (mul_nonneg hC0 h1ζ.le) hφ₀.le
      have hsum : L * (1 - ζ) * (χ₀ - φ₀) + C * (1 - ζ) * φ₀ = 0 := by linarith
      have hA0 : L * (1 - ζ) * (χ₀ - φ₀) = 0 := by linarith
      have hB0 : C * (1 - ζ) * φ₀ = 0 := by linarith
      have hLζ : L * (1 - ζ) ≠ 0 := (mul_pos hL h1ζ).ne'
      have h1 := (mul_eq_zero.mp hA0).resolve_left hLζ
      have h2 := (mul_eq_zero.mp hB0).resolve_right hφ₀.ne'
      have h3 := (mul_eq_zero.mp h2).resolve_right h1ζ.ne'
      exact ⟨by linarith, h3⟩
    · rintro ⟨rfl, rfl⟩
      ring

/-- **The charge with unequal exposures (Section 8, "The charge the ledger debits").** For nonnegative exposures `e`
with work `W = Σ_p e_p`, `m ≤ n` and `c = γ·ῑ ≥ 0`: the deliberate term `c·Top_m(e)` is at least its value
`c·(m/n)·W` under equal exposures with the same work, and the whole charge `c·Top_m(e) + Σ_p u_p·e_p` is at least
`(c·m/n + min_p u_p)·W`. -/
theorem charge_unequal {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (c : ℝ) (hc : 0 ≤ c) (u e : ι → ℝ) (he : ∀ p, 0 ≤ e p) :
    c * topSum m (fun _ : ι => (∑ p, e p) / Fintype.card ι) ≤ c * topSum m e ∧
      (c * ((m : ℝ) / Fintype.card ι) + Finset.univ.inf' Finset.univ_nonempty u) * ∑ p, e p ≤
        c * topSum m e + ∑ p, u p * e p := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨-, hX⟩ := Levels.topSum_avg m hm e he
  have hconst : topSum m (fun _ : ι => (∑ p, e p) / Fintype.card ι) = (m : ℝ) / Fintype.card ι * ∑ p, e p := by
    rw [topSum_const m _ hm]
    ring
  refine ⟨?_, ?_⟩
  · rw [hconst]
    exact mul_le_mul_of_nonneg_left hX hc
  · have hu : Finset.univ.inf' Finset.univ_nonempty u * ∑ p, e p ≤ ∑ p, u p * e p := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_right (Finset.inf'_le u (Finset.mem_univ p)) (he p)
    have hd := mul_le_mul_of_nonneg_left hX hc
    nlinarith

/-- **The charge equals the floor only at `ῑ = s` with no own hazard (Section 8).** For nonnegative exposures with
positive work `W = Σ_p e_p`, `1 ≤ m ≤ n`, potency `γ > 0`, a certified escape chance `ῑ ≥ s` and own hazards
`u ≥ 0`: if the charge `γ·ῑ·Top_m(e) + Σ_p u_p·e_p` equals the floor `γ·s·(m/n)·W`, then `ῑ = s` and the parties' own
term `Σ_p u_p·e_p` is zero. -/
theorem charge_eq_floor {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm0 : 1 ≤ m) (hm : m ≤ Fintype.card ι)
    (γ s iota : ℝ) (hγ : 0 < γ) (hs : s ≤ iota) (hs0 : 0 ≤ s) (u e : ι → ℝ) (hu : ∀ p, 0 ≤ u p)
    (he : ∀ p, 0 ≤ e p) (hW : 0 < ∑ p, e p)
    (heq : γ * iota * topSum m e + ∑ p, u p * e p = γ * s * ((m : ℝ) / Fintype.card ι) * ∑ p, e p) :
    iota = s ∧ ∑ p, u p * e p = 0 := by
  have hn : (0 : ℝ) < Fintype.card ι := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have : (m : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
    linarith
  obtain ⟨htop0, hX⟩ := Levels.topSum_avg m hm e he
  have hmn : 0 < (m : ℝ) / Fintype.card ι := div_pos (by exact_mod_cast hm0) hn
  have hA : 0 < (m : ℝ) / Fintype.card ι * ∑ p, e p := mul_pos hmn hW
  have hU : 0 ≤ ∑ p, u p * e p := Finset.sum_nonneg fun p _ => mul_nonneg (hu p) (he p)
  have h1 : γ * s * ((m : ℝ) / Fintype.card ι * ∑ p, e p) ≤ γ * iota * topSum m e := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left hs hγ.le) hX hA.le (mul_nonneg hγ.le (hs0.trans hs))
    linarith
  have h2 : γ * iota * topSum m e = γ * s * ((m : ℝ) / Fintype.card ι * ∑ p, e p) := by
    have : γ * s * ((m : ℝ) / Fintype.card ι) * ∑ p, e p = γ * s * ((m : ℝ) / Fintype.card ι * ∑ p, e p) := by ring
    linarith
  have hU0 : ∑ p, u p * e p = 0 := by linarith
  refine ⟨?_, hU0⟩
  by_contra hne
  have hlt : s < iota := lt_of_le_of_ne hs (Ne.symm hne)
  have : γ * s * ((m : ℝ) / Fintype.card ι * ∑ p, e p) < γ * iota * ((m : ℝ) / Fintype.card ι * ∑ p, e p) := by
    have := mul_lt_mul_of_pos_left hlt hγ
    nlinarith
  have h3 : γ * iota * ((m : ℝ) / Fintype.card ι * ∑ p, e p) ≤ γ * iota * topSum m e :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg hγ.le (hs0.trans hs))
  linarith

/-- **A fall in `s` alone (Section 8).** With `ῑ = s + (1 − s)·ρ_A^k`, `γ ≥ 0`, `s ≥ 0` and `m/n ≥ 0`, the charge rate
`γ·ῑ·m/n + ū` is at least `γ·(1 − s)·ρ_A^k·m/n + ū`, whatever `s` is. -/
theorem charge_after_s_falls (γ s ρA r ubar : ℝ) (k : ℕ) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    γ * (1 - s) * ρA ^ k * r + ubar ≤ γ * (s + (1 - s) * ρA ^ k) * r + ubar := by
  have : 0 ≤ γ * s * r := mul_nonneg (mul_nonneg hγ hs) hr
  nlinarith

/-- **Proposition 8.2(b) for a geometric schedule (Section 8).** If the projections are never revised and are the
charges `χ₀·ζ^s`, `χ₀ > 0`, `0 < ζ < 1`, the rule of Proposition 8.2 serves `L₀(1 − ζ)/χ₀` in every round. -/
theorem share_rule_geometric (L₀ χ₀ ζ : ℝ) (κ : ℕ → ℕ → ℝ) (hχ : 0 < χ₀) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hκ : ∀ t j, κ t (t + j) = χ₀ * ζ ^ (t + j)) (t : ℕ) :
    Levels.allot L₀ κ t / (χ₀ * ζ ^ t) = L₀ * (1 - ζ) / χ₀ := by
  have hk : ∀ s, 0 < χ₀ * ζ ^ s := fun s => mul_pos hχ (pow_pos hζ0 s)
  have hks : Summable (fun s => χ₀ * ζ ^ s) := (summable_geometric_of_lt_one hζ0.le hζ1).mul_left χ₀
  rw [Levels.share_rule_equal L₀ κ (fun s => χ₀ * ζ ^ s) hk hks hκ t, tsum_mul_left,
    tsum_geometric_of_lt_one hζ0.le hζ1]
  have : (1 - ζ) ≠ 0 := by linarith
  field_simp

/-- **A certificate alone gives no time by which harm is likely (Section 8).** Whatever certified hazards `c t ≥ 0`
are debited, the law under which no round harms (`x t = 0 ≤ c t`) meets every certificate, and under it no harm
occurs in any number of rounds: a certificate is an upper bound and bounds the chance of harm from above only.
The lower bound needs an exhibited adversary (`Veil.Levels.intrinsic_floor`). -/
theorem certificate_no_time (c : ℕ → ℝ) (hc : ∀ t, 0 ≤ c t) :
    ∃ x : ℕ → ℝ, (∀ t, 0 ≤ x t ∧ x t ≤ c t) ∧ ∀ T : ℕ, ∏ t ∈ Finset.range T, (1 - x t) = 1 := by
  refine ⟨fun _ => 0, fun t => ⟨le_rfl, hc t⟩, fun T => by simp⟩

/-- **A total below one needs summable charges, and so summable floors (Section 8, "The rule under the regime's
reading").** If every round's certified hazard `h t` is at least its charge `χ t` times its work, the work is at least
`W > 0` in every round, every charge is at least its floor `φ t ≥ 0`, and the hazards of every horizon stay within
`L`, then the charges have a finite sum, and so do the floors. -/
theorem total_needs_summable (χ φ w h : ℕ → ℝ) (W L : ℝ) (hW0 : 0 < W) (hW : ∀ t, W ≤ w t)
    (hφ0 : ∀ t, 0 ≤ φ t) (hφχ : ∀ t, φ t ≤ χ t) (hh : ∀ t, χ t * w t ≤ h t)
    (hL : ∀ T : ℕ, ∑ t ∈ Finset.range T, h t ≤ L) :
    Summable χ ∧ Summable φ := by
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => (hφ0 t).trans (hφχ t)
  have hχ : Summable χ := by
    refine summable_of_sum_range_le (c := L / W) hχ0 fun T => ?_
    rw [le_div_iff₀ hW0, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun t _ => ?_) (hL T)
    exact (mul_le_mul_of_nonneg_left (hW t) (hχ0 t)).trans (hh t)
  exact ⟨hχ, Summable.of_nonneg_of_le hφ0 hφχ hχ⟩

/-- **The world part of the common cause (Section 8, after Proposition 8.3).** If the part of the floor that lives in
the world is at least `g > 0` times the zero-record bound `a/(N t + a)`, and its draws come from the regime's own rounds,
at most `B` a round after `N₀` (`N t ≤ N₀ + B·t`, `B > 0`), the floors have no finite sum: only evidence from outside
the regime (more draws) or a fall in the other factors (`g` not bounded below) can make the sum finite. -/
theorem world_part_not_summable (φ N : ℕ → ℝ) (g a B N₀ : ℝ) (hg : 0 < g) (ha : 0 < a) (hB : 0 < B)
    (hN₀ : 0 ≤ N₀) (hN0 : ∀ t, 0 ≤ N t) (hN : ∀ t, N t ≤ N₀ + B * t) (hφ : ∀ t, g * (a / (N t + a)) ≤ φ t) :
    ¬ Summable φ := by
  refine Evidence.evidence_floors_not_summable φ g a B N₀ hg ha hB hN₀ fun t => le_trans ?_ (hφ t)
  refine mul_le_mul_of_nonneg_left ?_ hg.le
  have h1 : 0 < N t + a := by linarith [hN0 t]
  exact div_le_div_of_nonneg_left ha.le h1 (by linarith [hN t])

/-! ## Proposition 8.4 (spreading the fall), as stated -/

/-- (helper) AM-GM with its equality case, unweighted: for positive `x`, `F·(Π x)^(1/F) ≤ Σ x`, with equality exactly
when all `x i` are equal. -/
theorem amgm_iff {F : ℕ} (hF : 0 < F) (x : Fin F → ℝ) (hx : ∀ i, 0 < x i) :
    (F : ℝ) * (∏ i, x i) ^ ((1 : ℝ) / F) ≤ ∑ i, x i ∧
      ((F : ℝ) * (∏ i, x i) ^ ((1 : ℝ) / F) = ∑ i, x i ↔ ∀ i j, x i = x j) := by
  have hFpos : (0 : ℝ) < F := by exact_mod_cast hF
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin F)), (0 : ℝ) < 1 / F := fun _ _ => by positivity
  have hw1 : ∑ _i : Fin F, (1 : ℝ) / F = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hprod : ∏ i, x i ^ ((1 : ℝ) / F) = (∏ i, x i) ^ ((1 : ℝ) / F) :=
    Real.finsetProd_rpow _ _ (fun i _ => (hx i).le) _
  have hsum : ∑ i, (1 : ℝ) / F * x i = (∑ i, x i) / F := by
    rw [← Finset.mul_sum]
    field_simp
  have hle := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / F) x
    (fun i hi => (hw i hi).le) hw1 (fun i _ => (hx i).le)
  have hiff := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ (fun _ => (1 : ℝ) / F) x hw hw1
    (fun i _ => (hx i).le)
  rw [hprod, hsum] at hle hiff
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hle hFpos.le
    rwa [mul_div_cancel₀ _ hFpos.ne'] at this
  · constructor
    · intro h
      have h' : (∏ i, x i) ^ ((1 : ℝ) / F) = (∑ i, x i) / F := by
        rw [eq_div_iff hFpos.ne', mul_comm]; exact h
      intro i j
      exact hiff.1 h' i (Finset.mem_univ i) j (Finset.mem_univ j)
    · intro h
      have := hiff.2 fun i _ j _ => h i j
      rw [this]
      field_simp

/-- **Proposition 8.4 (spreading the fall), as stated.** Let a floor be `φ = φ₀·Π_i y_{i,0}/y_i` with `φ₀ > 0` and
`F > 0` factors, each stock `y_i ≥ y_{i,0} > 0` costing `v_i > 0` a unit, and let `φ ≤ φ* ` with `φ* > 0`. The cost
`Σ_i v_i·y_i` is at least `F·((φ₀/φ*)·Π_i v_i·y_{i,0})^(1/F)`, and equals it exactly when every factor gets the same
spending (`v_i·y_i` all equal) and the floor is exactly `φ*`. -/
theorem spread_cost_paper {F : ℕ} (hF : 0 < F) (φ₀ φs : ℝ) (hφ₀ : 0 < φ₀) (hφs : 0 < φs) (v y y0 : Fin F → ℝ)
    (hv : ∀ i, 0 < v i) (hy0 : ∀ i, 0 < y0 i) (hy : ∀ i, y0 i ≤ y i)
    (hφ : φ₀ * ∏ i, (y0 i / y i) ≤ φs) :
    (F : ℝ) * (φ₀ / φs * ∏ i, (v i * y0 i)) ^ ((1 : ℝ) / F) ≤ ∑ i, v i * y i ∧
      ((F : ℝ) * (φ₀ / φs * ∏ i, (v i * y0 i)) ^ ((1 : ℝ) / F) = ∑ i, v i * y i ↔
        (∀ i j, v i * y i = v j * y j) ∧ φ₀ * ∏ i, (y0 i / y i) = φs) := by
  have hFpos : (0 : ℝ) < F := by exact_mod_cast hF
  have hypos : ∀ i, 0 < y i := fun i => lt_of_lt_of_le (hy0 i) (hy i)
  have hx : ∀ i, 0 < v i * y i := fun i => mul_pos (hv i) (hypos i)
  obtain ⟨hamgm, hamgm_iff⟩ := amgm_iff hF (fun i => v i * y i) hx
  have hPy : 0 < ∏ i, y i := Finset.prod_pos fun i _ => hypos i
  have hPy0 : 0 < ∏ i, y0 i := Finset.prod_pos fun i _ => hy0 i
  have hPv : 0 < ∏ i, v i := Finset.prod_pos fun i _ => hv i
  have hratio : ∏ i, (y0 i / y i) = (∏ i, y0 i) / ∏ i, y i := by rw [Finset.prod_div_distrib]
  have hT : φ₀ / φs * ∏ i, (v i * y0 i) = (φ₀ * ∏ i, (y0 i / y i)) / φs * ∏ i, (v i * y i) := by
    rw [hratio, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    field_simp
  have hT0 : 0 < φ₀ / φs * ∏ i, (v i * y0 i) :=
    mul_pos (div_pos hφ₀ hφs) (Finset.prod_pos fun i _ => mul_pos (hv i) (hy0 i))
  have hPx : 0 < ∏ i, (v i * y i) := Finset.prod_pos fun i _ => hx i
  have hle1 : φ₀ / φs * ∏ i, (v i * y0 i) ≤ ∏ i, (v i * y i) := by
    rw [hT]
    have hq : (φ₀ * ∏ i, (y0 i / y i)) / φs ≤ 1 := (div_le_one hφs).2 hφ
    calc (φ₀ * ∏ i, (y0 i / y i)) / φs * ∏ i, (v i * y i) ≤ 1 * ∏ i, (v i * y i) :=
          mul_le_mul_of_nonneg_right hq hPx.le
      _ = ∏ i, (v i * y i) := one_mul _
  have hrp : (φ₀ / φs * ∏ i, (v i * y0 i)) ^ ((1 : ℝ) / F) ≤ (∏ i, (v i * y i)) ^ ((1 : ℝ) / F) :=
    Real.rpow_le_rpow hT0.le hle1 (by positivity)
  have hstep : (F : ℝ) * (φ₀ / φs * ∏ i, (v i * y0 i)) ^ ((1 : ℝ) / F) ≤
      (F : ℝ) * (∏ i, (v i * y i)) ^ ((1 : ℝ) / F) := mul_le_mul_of_nonneg_left hrp hFpos.le
  refine ⟨hstep.trans hamgm, ?_⟩
  constructor
  · intro heq
    have h1 : (F : ℝ) * (∏ i, (v i * y i)) ^ ((1 : ℝ) / F) = ∑ i, v i * y i := le_antisymm hamgm (by linarith)
    have h2 : (φ₀ / φs * ∏ i, (v i * y0 i)) ^ ((1 : ℝ) / F) = (∏ i, (v i * y i)) ^ ((1 : ℝ) / F) := by
      have : (F : ℝ) * (φ₀ / φs * ∏ i, (v i * y0 i)) ^ ((1 : ℝ) / F) =
          (F : ℝ) * (∏ i, (v i * y i)) ^ ((1 : ℝ) / F) := by linarith
      exact mul_left_cancel₀ hFpos.ne' this
    have h3 : φ₀ / φs * ∏ i, (v i * y0 i) = ∏ i, (v i * y i) := by
      have := congrArg (fun z => z ^ (F : ℝ)) h2
      rwa [← Real.rpow_mul hT0.le, ← Real.rpow_mul hPx.le, one_div_mul_cancel hFpos.ne', Real.rpow_one,
        Real.rpow_one] at this
    refine ⟨hamgm_iff.1 h1, ?_⟩
    rw [hT] at h3
    have h4 : (φ₀ * ∏ i, (y0 i / y i)) / φs = 1 := by
      have := mul_right_cancel₀ hPx.ne' (h3.trans (one_mul _).symm)
      exact this
    field_simp at h4
    linarith
  · rintro ⟨heq, hφeq⟩
    have h1 := hamgm_iff.2 heq
    rw [hT, hφeq, div_self hφs.ne', one_mul]
    exact h1

/-- **Proposition 8.4, the growth of each stock.** With `F > 0` factors, costs `v_i > 0`, starting stocks
`y_{i,0} > 0` and `φ₀ > 0`, let the floor that must be met fall as `φ*(t) = A·t^(−(1+ν))`, `A > 0`. The stocks of
equal spending, `y_i(t) = ((φ₀/φ*(t))·Π_j v_j·y_{j,0})^(1/F)/v_i`, meet it exactly, cost the least that Proposition
8.4 allows, and grow as `t^((1+ν)/F)`: `y_i(t) = y_i(1)·t^((1+ν)/F)` for `t > 0`. For `ν > 0` the floors `A·t^(−(1+ν))`
have a finite sum. -/
theorem spread_growth {F : ℕ} (hF : 0 < F) (φ₀ A ν : ℝ) (hφ₀ : 0 < φ₀) (hA : 0 < A) (v y0 : Fin F → ℝ)
    (hv : ∀ i, 0 < v i) (hy0 : ∀ i, 0 < y0 i) :
    let φs : ℝ → ℝ := fun t => A * t ^ (-(1 + ν))
    let y : ℝ → Fin F → ℝ := fun t i => (φ₀ / φs t * ∏ j, (v j * y0 j)) ^ ((1 : ℝ) / F) / v i
    ∀ t : ℝ, 0 < t →
      φ₀ * ∏ i, (y0 i / y t i) = φs t * ((φ₀ / φs t * ∏ j, (v j * y0 j)) ^ ((1 : ℝ) / F)) ^ (F : ℝ) /
        (φ₀ / φs t * ∏ j, (v j * y0 j)) ∧
      φ₀ * ∏ i, (y0 i / y t i) = φs t ∧
      ∑ i, v i * y t i = (F : ℝ) * (φ₀ / φs t * ∏ j, (v j * y0 j)) ^ ((1 : ℝ) / F) ∧
      (∀ i, y t i = y 1 i * t ^ ((1 + ν) / F)) ∧
      (0 < ν → Summable fun n : ℕ => φs n) := by
  intro φs y t ht
  have hFpos : (0 : ℝ) < F := by exact_mod_cast hF
  have hφst : 0 < φs t := mul_pos hA (Real.rpow_pos_of_pos ht _)
  set P0 := ∏ j, (v j * y0 j) with hP0
  have hP0pos : 0 < P0 := Finset.prod_pos fun j _ => mul_pos (hv j) (hy0 j)
  set X := φ₀ / φs t * P0 with hX
  have hXpos : 0 < X := mul_pos (div_pos hφ₀ hφst) hP0pos
  have hr : 0 < X ^ ((1 : ℝ) / F) := Real.rpow_pos_of_pos hXpos _
  have hXF : (X ^ ((1 : ℝ) / F)) ^ (F : ℝ) = X := by
    rw [← Real.rpow_mul hXpos.le, one_div_mul_cancel hFpos.ne', Real.rpow_one]
  have hXF' : (X ^ ((1 : ℝ) / F)) ^ F = X := by
    rw [← Real.rpow_natCast, hXF]
  have hprod : φ₀ * ∏ i, (y0 i / y t i) = φs t := by
    have hyt : ∀ i, y0 i / y t i = v i * y0 i / X ^ ((1 : ℝ) / F) := fun i => by
      simp only [y]
      rw [← hX]
      field_simp [(hv i).ne']
    rw [Finset.prod_congr rfl fun i _ => hyt i, Finset.prod_div_distrib, ← hP0, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hXF', hX]
    field_simp
  refine ⟨?_, hprod, ?_, fun i => ?_, fun hν => ?_⟩
  · rw [hprod, hXF, mul_div_assoc, div_self hXpos.ne', mul_one]
  · have : ∀ i, v i * y t i = X ^ ((1 : ℝ) / F) := fun i => by
      simp only [y]
      rw [← hX]
      field_simp [(hv i).ne']
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  · simp only [y, φs]
    have h1 : (1 : ℝ) ^ (-(1 + ν)) = 1 := Real.one_rpow _
    rw [h1, mul_one]
    have hpow : t ^ (-(1 + ν)) = (t ^ (1 + ν))⁻¹ := Real.rpow_neg ht.le _
    have hA0 : 0 < φ₀ / A * P0 := mul_pos (div_pos hφ₀ hA) hP0pos
    have e1 : φ₀ / (A * t ^ (-(1 + ν))) * P0 = (φ₀ / A * P0) * t ^ (1 + ν) := by
      rw [hpow]
      field_simp
    rw [← hP0, e1, Real.mul_rpow hA0.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
    rw [show (1 + ν) * (1 / (F : ℝ)) = (1 + ν) / F by ring]
    field_simp [(hv i).ne']
  · have hs : Summable fun n : ℕ => ((n : ℝ) ^ (1 + ν))⁻¹ :=
      Real.summable_nat_rpow_inv.2 (by linarith)
    refine (hs.mul_left A).congr fun n => ?_
    simp only [φs]
    rw [Real.rpow_neg (Nat.cast_nonneg n)]

/-- **A factor with a floor of its own stops helping there (Section 8).** Let a floor be `φ t = φ₀·Π_i f i t` with
`φ₀ > 0` and nonnegative factors, and let the factors in `S` have floors of their own, `f i t ≥ c i > 0`. Then
`φ t ≥ φ₀·(Π_{i∈S} c i)·Π_{i∉S} f i t`, so the floors have a finite sum only if the factors with no floor have a
product with a finite sum; and if every factor has a floor, `φ t ≥ φ₀·Π_i c i > 0` and the floors have no finite
sum. -/
theorem floored_factors {F : ℕ} (φ₀ : ℝ) (hφ₀ : 0 < φ₀) (f : Fin F → ℕ → ℝ) (hf : ∀ i t, 0 ≤ f i t)
    (S : Finset (Fin F)) (c : Fin F → ℝ) (hc : ∀ i ∈ S, 0 < c i) (hcf : ∀ i ∈ S, ∀ t, c i ≤ f i t) :
    (∀ t, φ₀ * (∏ i ∈ S, c i) * ∏ i ∈ Sᶜ, f i t ≤ φ₀ * ∏ i, f i t) ∧
      (Summable (fun t => φ₀ * ∏ i, f i t) → Summable (fun t => ∏ i ∈ Sᶜ, f i t)) ∧
      (S = Finset.univ → (∀ t, 0 < φ₀ * ∏ i, c i ∧ φ₀ * ∏ i, c i ≤ φ₀ * ∏ i, f i t) ∧
        ¬ Summable (fun t => φ₀ * ∏ i, f i t)) := by
  have hcS : 0 < ∏ i ∈ S, c i := Finset.prod_pos hc
  have hbound : ∀ t, φ₀ * (∏ i ∈ S, c i) * ∏ i ∈ Sᶜ, f i t ≤ φ₀ * ∏ i, f i t := fun t => by
    rw [← Finset.prod_mul_prod_compl S (fun i => f i t), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hφ₀.le)
      (Finset.prod_nonneg fun i _ => hf i t)
    exact Finset.prod_le_prod₀ (fun i hi => (hc i hi).le) fun i hi => hcf i hi t
  refine ⟨hbound, fun hs => ?_, fun hS => ?_⟩
  · have hk : 0 < φ₀ * ∏ i ∈ S, c i := mul_pos hφ₀ hcS
    have h1 : Summable (fun t => φ₀ * (∏ i ∈ S, c i) * ∏ i ∈ Sᶜ, f i t) :=
      Summable.of_nonneg_of_le (fun t => mul_nonneg hk.le (Finset.prod_nonneg fun i _ => hf i t)) hbound hs
    refine (h1.mul_left (φ₀ * ∏ i ∈ S, c i)⁻¹).congr fun t => ?_
    field_simp
  · subst hS
    have hpos : 0 < φ₀ * ∏ i, c i := mul_pos hφ₀ (Finset.prod_pos hc)
    have hle : ∀ t, φ₀ * ∏ i, c i ≤ φ₀ * ∏ i, f i t := fun t => by
      have := hbound t
      simpa using this
    refine ⟨fun t => ⟨hpos, hle t⟩, fun hs => ?_⟩
    have h0 := hs.tendsto_atTop_zero
    have hev := h0.eventually (gt_mem_nhds hpos)
    obtain ⟨t, ht⟩ := hev.exists
    linarith [hle t]

/-! ## Proposition 8.6(c): the evidence before each level -/

/-- (helper) A nonincreasing, nonnegative sequence with a finite sum has `n·f n → 0`. -/
theorem antitone_summable_mul_tendsto (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hanti : Antitone f) (hs : Summable f) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * f n) Filter.atTop (nhds 0) := by
  have htail : Filter.Tendsto (fun n => ∑' k, f (k + n)) Filter.atTop (nhds 0) := tendsto_sum_nat_add f
  -- n·f(2n) ≤ Σ_{k<n} f(n + k) ≤ tail at n
  have hhalf : ∀ n : ℕ, (n : ℝ) * f (2 * n) ≤ ∑' k, f (k + n) := fun n => by
    have hsn : Summable fun k => f (k + n) := (summable_nat_add_iff n).2 hs
    calc (n : ℝ) * f (2 * n) = ∑ k ∈ Finset.range n, f (2 * n) := by simp
      _ ≤ ∑ k ∈ Finset.range n, f (k + n) := Finset.sum_le_sum fun k hk => by
          have := Finset.mem_range.1 hk
          exact hanti (by omega)
      _ ≤ ∑' k, f (k + n) := hsn.sum_le_tsum _ fun k _ => hf0 (k + n)
  -- i·f(i) ≤ 3·⌊i/2⌋·f(2⌊i/2⌋) for i ≥ 2
  have hbound : ∀ i : ℕ, 2 ≤ i → (i : ℝ) * f i ≤ 3 * ∑' k, f (k + i / 2) := fun i hi => by
    have h1 : f i ≤ f (2 * (i / 2)) := hanti (by omega)
    have h2 : (i : ℝ) ≤ 3 * ((i / 2 : ℕ) : ℝ) := by
      have : i ≤ 3 * (i / 2) := by omega
      exact_mod_cast this
    calc (i : ℝ) * f i ≤ (3 * ((i / 2 : ℕ) : ℝ)) * f (2 * (i / 2)) :=
          mul_le_mul h2 h1 (hf0 i) (by positivity)
      _ = 3 * (((i / 2 : ℕ) : ℝ) * f (2 * (i / 2))) := by ring
      _ ≤ 3 * ∑' k, f (k + i / 2) := mul_le_mul_of_nonneg_left (hhalf _) (by norm_num)
  have hdiv : Filter.Tendsto (fun i : ℕ => i / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun a ha => by omega⟩
  have hup : Filter.Tendsto (fun i : ℕ => 3 * ∑' k, f (k + i / 2)) Filter.atTop (nhds 0) := by
    have := (htail.comp hdiv).const_mul 3
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Filter.Eventually.of_forall fun i => mul_nonneg (Nat.cast_nonneg i) (hf0 i)
  · filter_upwards [Filter.eventually_ge_atTop 2] with i hi
    exact hbound i hi

/-- **Proposition 8.6(c), the last clause.** Under the premises of `Veil.Levels.levels_without_end` (level `i`'s
first-round certified hazard at least `g·β(P_i)`, `g > 0`, `δ ∈ (0, 1)`, the hazards of every finite set of levels paid
from one allowance `L`), if the evidence graded before each level never falls from one level to the next, then
`P_i/i` tends to infinity. -/
theorem levels_ratio_tendsto (δ g L : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hg : 0 < g) (P : ℕ → ℕ) (hP : Monotone P)
    (h : ℕ → ℝ) (hh : ∀ i, g * Levels.zeroBound δ (P i) ≤ h i) (hL : ∀ N, ∑ i ∈ Finset.range N, h i ≤ L) :
    Filter.Tendsto (fun i : ℕ => (P i : ℝ) / i) Filter.atTop Filter.atTop := by
  have hs := Levels.levels_without_end δ g L hδ0 hδ1 hg P h hh hL
  obtain ⟨ha, -⟩ := Levels.zeroBound_ge δ hδ0 hδ1 0
  generalize Real.log (1 / δ) = a at ha hs
  set f : ℕ → ℝ := fun i => 1 / ((P i : ℝ) + a) with hfdef
  have hfpos : ∀ i, 0 < f i := fun i => one_div_pos.2 (by positivity)
  have hanti : Antitone f := fun i j hij => by
    have : (P i : ℝ) ≤ P j := by exact_mod_cast hP hij
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h0 := antitone_summable_mul_tendsto f (fun i => (hfpos i).le) hanti hs
  -- i·f i → 0⁺ gives (P i + a)/i → ∞
  have h1 : Filter.Tendsto (fun i : ℕ => ((P i : ℝ) + a) / i) Filter.atTop Filter.atTop := by
    have hpos : ∀ᶠ i : ℕ in Filter.atTop, 0 < (i : ℝ) * f i :=
      Filter.eventually_atTop.2 ⟨1, fun i hi => mul_pos (by exact_mod_cast hi) (hfpos i)⟩
    have h2 : Filter.Tendsto (fun i : ℕ => (i : ℝ) * f i) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨h0, hpos⟩
    have h3 := h2.inv_tendsto_nhdsGT_zero
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with i hi
    have hi' : (0 : ℝ) < i := by exact_mod_cast hi
    simp only [Pi.inv_apply, hfdef]
    have : (0 : ℝ) < (P i : ℝ) + a := by positivity
    field_simp
  have h4 : Filter.Tendsto (fun i : ℕ => a / (i : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h5 := Filter.tendsto_atTop_add_right_of_le' _ (-1) (h1) (by
    filter_upwards [h4.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hi
    have : -(a / (i : ℝ)) ≥ -1 := by linarith
    exact this)
  refine h5.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with i hi
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  field_simp
  ring

/-! ## Section 8, before Proposition 8.7: the two samplers on any space of traces -/

/-- (helper) A finite law within `c < ∞` of `P₀` on every measurable event has a density with respect to `P₀`, and that
density is at most `c` almost everywhere. -/
theorem density_of_le_smul {Y : Type} [MeasurableSpace Y] (Q P₀ : Measure Y) [IsFiniteMeasure Q] [IsFiniteMeasure P₀]
    (c : ℝ≥0∞) (h : ∀ A, MeasurableSet A → Q A ≤ c * P₀ A) :
    ∃ f : Y → ℝ≥0∞, Measurable f ∧ (∀ᵐ y ∂P₀, f y ≤ c) ∧ Q = P₀.withDensity f := by
  have hle : Q ≤ c • P₀ := Measure.le_iff.2 fun A hA => by simpa using h A hA
  have hac : Q ≪ P₀ := Measure.absolutelyContinuous_of_le_smul hle
  refine ⟨Q.rnDeriv P₀, Measure.measurable_rnDeriv Q P₀, ?_, (Measure.withDensity_rnDeriv_eq Q P₀ hac).symm⟩
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv Q P₀) fun A hA _ => ?_
  rw [setLIntegral_const]
  exact (Measure.setLIntegral_rnDeriv_le A).trans (h A hA)

/-- **Best of `n` on any space of traces (Section 8, "A change with a certified ratio").** A sampler draws `n` traces
independently from a law `P₀` on any measurable space and keeps one of them by any measurable rule `pick`. The kept
trace lies in a measurable event `A` only if one of the draws does, so it lies there with chance at most `n·P₀(A)`; the
law of the kept trace therefore has a density with respect to `P₀` that is at most `n`. -/
theorem best_of_n_density {Y : Type} [MeasurableSpace Y] (P₀ : Measure Y) [IsProbabilityMeasure P₀] (n : ℕ)
    (pick : (Fin n → Y) → Fin n) (hpick : Measurable pick) :
    (∀ A : Set Y, MeasurableSet A →
      (Measure.pi fun _ : Fin n => P₀) {ω | ω (pick ω) ∈ A} ≤ n * P₀ A) ∧
      ∃ f : Y → ℝ≥0∞, Measurable f ∧ (∀ᵐ y ∂P₀, f y ≤ n) ∧
        (Measure.pi fun _ : Fin n => P₀).map (fun ω => ω (pick ω)) = P₀.withDensity f := by
  have hev : ∀ A : Set Y, MeasurableSet A →
      (Measure.pi fun _ : Fin n => P₀) {ω | ω (pick ω) ∈ A} ≤ n * P₀ A := by
    intro A hA
    have hsub : {ω : Fin n → Y | ω (pick ω) ∈ A} ⊆ ⋃ i, (fun ω : Fin n → Y => ω i) ⁻¹' A := fun ω hω =>
      Set.mem_iUnion.2 ⟨pick ω, hω⟩
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (le_of_eq ?_))
    have hi : ∀ i : Fin n, (Measure.pi fun _ : Fin n => P₀) ((fun ω : Fin n → Y => ω i) ⁻¹' A) = P₀ A :=
      fun i => (measurePreserving_eval (fun _ : Fin n => P₀) i).measure_preimage hA.nullMeasurableSet
    rw [tsum_fintype, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hkeep : Measurable fun ω : Fin n → Y => ω (pick ω) := by
    intro A hA
    have : (fun ω : Fin n → Y => ω (pick ω)) ⁻¹' A = ⋃ i, pick ⁻¹' {i} ∩ (fun ω : Fin n → Y => ω i) ⁻¹' A := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨pick ω, rfl, h⟩, fun ⟨i, hi, h⟩ => hi ▸ h⟩
    rw [this]
    exact MeasurableSet.iUnion fun i => (hpick (measurableSet_singleton i)).inter (measurable_pi_apply i hA)
  refine ⟨hev, ?_⟩
  exact density_of_le_smul _ P₀ n fun A hA => by
    rw [Measure.map_apply hkeep hA]
    exact hev A hA

/-- **A draw from the top share `q` on any space of traces (Section 8; Taylor 2016).** A sampler that draws from the
law `P₀` conditioned on a measurable set `S` of chance at least `q > 0` has the density `1_S/P₀(S)` with respect to
`P₀`, which is at most `1/q`. -/
theorem quantilizer_density {Y : Type} [MeasurableSpace Y] (P₀ : Measure Y) (S : Set Y) (hS : MeasurableSet S)
    (q : ℝ≥0∞) (hq : q ≤ P₀ S) :
    (P₀ S)⁻¹ • P₀.restrict S = P₀.withDensity (S.indicator fun _ => (P₀ S)⁻¹) ∧
      ∀ y, S.indicator (fun _ => (P₀ S)⁻¹) y ≤ q⁻¹ := by
  refine ⟨?_, fun y => ?_⟩
  · rw [withDensity_indicator hS, withDensity_const]
  · by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      exact ENNReal.inv_le_inv.2 hq
    · rw [Set.indicator_of_notMem hy]
      exact zero_le

/-- **No sample shows a ratio (Section 8, after Proposition 8.7).** Let a trace `y₀` be one the old law `P₀` never
takes. For any number `n` of draws and any `η ∈ (0, 1]`, the law `P = (1 − ε)·P₀ + ε·1_{y₀}`, for some `ε > 0`, gives
`y₀` a positive chance, so no ratio `K` bounds it by `P₀` on every trace; yet its `n` draws avoid `y₀` with chance at
least `1 − η`, and on every other trace it is `P₀` scaled, so a sample that avoids `y₀` looks the same under both. -/
theorem untaken_trace {Y : Type} [Fintype Y] [DecidableEq Y] (P₀ : Y → ℝ) (hP₀ : ∀ y, 0 ≤ P₀ y)
    (hP₁ : ∑ y, P₀ y = 1) (y₀ : Y) (hy₀ : P₀ y₀ = 0) (n : ℕ) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∀ y, 0 ≤ (1 - ε) * P₀ y + ε * (if y = y₀ then 1 else 0)) ∧
      ∑ y, ((1 - ε) * P₀ y + ε * (if y = y₀ then 1 else 0)) = 1 ∧
      (∀ K : ℝ, ¬ ∀ y, (1 - ε) * P₀ y + ε * (if y = y₀ then 1 else 0) ≤ K * P₀ y) ∧
      1 - η ≤ (1 - ((1 - ε) * P₀ y₀ + ε * (if y₀ = y₀ then 1 else 0))) ^ n ∧
      ∀ y, y ≠ y₀ → (1 - ε) * P₀ y + ε * (if y = y₀ then 1 else 0) = (1 - ε) * P₀ y := by
  set ε := η / (n + 1) with hε
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hε0 : 0 < ε := div_pos hη hn
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one hn]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine ⟨ε, hε0, hε1, fun y => ?_, ?_, fun K hK => ?_, ?_, fun y hy => by simp [hy]⟩
  · have := hP₀ y
    split_ifs <;> nlinarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP₁, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ y₀]
    simp
  · have := hK y₀
    simp [hy₀] at this
    linarith
  · simp only [hy₀, ite_true, mul_zero, zero_add, mul_one]
    have hb := one_add_mul_le_pow (a := -ε) (by linarith) n
    have hnε : (n : ℝ) * ε ≤ η := by
      rw [hε, mul_div_assoc']
      rw [div_le_iff₀ hn]
      nlinarith
    have e : (1 + -ε) = 1 - ε := by ring
    rw [e] at hb
    linarith

/-! ## Worked numbers: evidence, caps and levels -/


/-- (helper) The two-sided bound on `log(1 + 1/x)` from its series: `2/(2x + 1) ≤ log(1 + 1/x) ≤ (2x + 1)/(2x(x + 1))`. -/
theorem log_one_add_inv_bounds (x : ℝ) (hx : 0 < x) :
    2 / (2 * x + 1) ≤ Real.log (1 + 1 / x) ∧ Real.log (1 + 1 / x) ≤ (2 * x + 1) / (2 * x * (x + 1)) := by
  have hs := Real.hasSum_log_one_add_inv hx
  rw [← one_div] at hs
  set z := 1 / (2 * x + 1) with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z < 1 := by rw [hz, div_lt_one (by linarith)]; linarith
  have hterm0 : ∀ k : ℕ, 0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * z ^ (2 * k + 1) := fun k => by positivity
  constructor
  · have := le_hasSum hs 0 (fun k _ => hterm0 k)
    simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at this
    rw [hz] at this
    calc 2 / (2 * x + 1) = 2 * (1 / (2 * x + 1)) := by ring
      _ ≤ _ := this
  · have hz2 : z ^ 2 < 1 := by nlinarith
    have hg : HasSum (fun k : ℕ => 2 * z * (z ^ 2) ^ k) (2 * z * (1 - z ^ 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) hz2).mul_left (2 * z)
    have hle := hasSum_le (fun k => ?_) hs hg
    · have e : 2 * z * (1 - z ^ 2)⁻¹ = (2 * x + 1) / (2 * x * (x + 1)) := by
        have h2 : (2 * x + 1) ≠ 0 := by linarith
        have hd : 1 - z ^ 2 = 4 * x * (x + 1) / (2 * x + 1) ^ 2 := by
          rw [hz]; field_simp; ring
        rw [hd, hz]
        have : x + 1 ≠ 0 := by linarith
        field_simp
        ring
      linarith
    · have h1 : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have e : z ^ (2 * k + 1) = z * (z ^ 2) ^ k := by ring
      rw [e]
      have : 0 ≤ z * (z ^ 2) ^ k := by positivity
      nlinarith

/-- (helper) A lower bound on `Σ_{t<T} 1/(c + t)` by the trapezoid rule. -/
theorem harm_lower (c : ℝ) (hc : 0 < c) (T : ℕ) :
    Real.log ((c + T) / c) + (1 / c - 1 / (c + T)) / 2 ≤ ∑ t ∈ Finset.range T, 1 / (c + t) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hx : 0 < c + T := by positivity
    have hb := (log_one_add_inv_bounds (c + T) hx).2
    have e1 : (c + ((T + 1 : ℕ) : ℝ)) / c = ((c + T) / c) * (1 + 1 / (c + T)) := by
      push_cast; field_simp; ring
    rw [e1, Real.log_mul (by positivity) (by positivity)]
    have e2 : (2 * (c + T) + 1) / (2 * (c + T) * ((c + T) + 1)) = (1 / (c + T) + 1 / (c + ((T + 1 : ℕ) : ℝ))) / 2 := by
      push_cast; field_simp; ring
    rw [e2] at hb
    push_cast at hb ⊢
    linarith

/-- (helper) The midpoint bound in the variable `d = c − 1/2 > 0`. -/
theorem harm_upper_d (d : ℝ) (hd : 0 < d) (T : ℕ) :
    ∑ t ∈ Finset.range T, 1 / (d + 1 / 2 + t) ≤ Real.log ((d + T) / d) := by
  induction T with
  | zero => simp [div_self hd.ne']
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hx : 0 < d + T := by positivity
    have hb := (log_one_add_inv_bounds (d + T) hx).1
    have e1 : (d + ((T + 1 : ℕ) : ℝ)) / d = ((d + T) / d) * (1 + 1 / (d + T)) := by
      push_cast; field_simp; ring
    rw [e1, Real.log_mul (div_pos hx hd).ne' (by positivity)]
    have e2 : 2 / (2 * (d + T) + 1) = 1 / (d + 1 / 2 + T) := by
      field_simp; ring
    rw [e2] at hb
    linarith

/-- (helper) An upper bound on `Σ_{t<T} 1/(c + t)` by the midpoint rule, for `c > 1/2`. -/
theorem harm_upper (c : ℝ) (hc : 1 / 2 < c) (T : ℕ) :
    ∑ t ∈ Finset.range T, 1 / (c + t) ≤ Real.log ((c + T - 1 / 2) / (c - 1 / 2)) := by
  have h := harm_upper_d (c - 1 / 2) (by linarith) T
  have e : c - 1 / 2 + T = c + T - 1 / 2 := by ring
  rw [e] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) h
  congr 1
  ring

/-- (helper) Bounds on `log y` from `log 2` and the series of `log(1 − x)`, `x = 1 − y/2^k ∈ [0, 1)`. -/
theorem log_bracket (y : ℝ) (k n : ℕ) (hy : 0 < y) (hx0 : 0 ≤ 1 - y / 2 ^ k) (hx1 : 1 - y / 2 ^ k < 1) :
    k * (6931471803 / 10000000000) - ∑ i ∈ Finset.range n, (1 - y / 2 ^ k) ^ (i + 1) / (i + 1) -
        (1 - y / 2 ^ k) ^ (n + 1) / (1 - (1 - y / 2 ^ k)) ≤ Real.log y ∧
      Real.log y ≤ k * (6931471808 / 10000000000) - ∑ i ∈ Finset.range n, (1 - y / 2 ^ k) ^ (i + 1) / (i + 1) +
        (1 - y / 2 ^ k) ^ (n + 1) / (1 - (1 - y / 2 ^ k)) := by
  set x := 1 - y / 2 ^ k with hxdef
  have habs : |x| = x := abs_of_nonneg hx0
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [habs]; exact hx1) n
  rw [habs] at h
  have hy' : 1 - x = y / 2 ^ k := by rw [hxdef]; ring
  rw [hy'] at h
  have hlog : Real.log y = k * Real.log 2 + Real.log (y / 2 ^ k) := by
    rw [Real.log_div hy.ne' (by positivity), Real.log_pow]; ring
  have h2a : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; exact this
  have h2b : Real.log 2 < (6931471808 / 10000000000 : ℝ) := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; exact this
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_le] at h
  have hk1 : k * (6931471803 / 10000000000 : ℝ) ≤ k * Real.log 2 := mul_le_mul_of_nonneg_left h2a.le hk
  have hk2 : k * Real.log 2 ≤ k * (6931471808 / 10000000000 : ℝ) := mul_le_mul_of_nonneg_left h2b.le hk
  rw [hy', hlog]
  constructor <;> linarith [h.1, h.2]

/-- (helper) `a = log 6000` to seven decimals. -/
theorem log6000_bounds : (86995147 / 10000000 : ℝ) ≤ Real.log 6000 ∧ Real.log 6000 ≤ 86995148 / 10000000 := by
  have h := log_bracket 6000 13 16 (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith [h.1, h.2]

/-- The sum over `T` rounds of the zero-record bounds `a/(N₀ + B·t + a)`, `a = log 6000`, after `N₀ + B·t` draws. -/
noncomputable def evidSum (N₀ B : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, Real.log 6000 / (N₀ + B * t + Real.log 6000)

/-- (helper) Bounds on `Σ_{t<T} A/(N₀ + B·t + A)` from `harm_lower` and `harm_upper`, for `A ∈ [A₁, A₂]`. -/
theorem evid_bounds (A A₁ A₂ N₀ B : ℝ) (hA₁ : 0 < A₁) (hA1 : A₁ ≤ A) (hA2 : A ≤ A₂) (hN₀ : 0 ≤ N₀) (hB : 0 < B)
    (T : ℕ) (hc : 1 / 2 < (N₀ + A₂) / B) :
    A₁ / B * (Real.log (((N₀ + A₁) / B + T) / ((N₀ + A₁) / B)) + (1 / ((N₀ + A₁) / B) - 1 / ((N₀ + A₁) / B + T)) / 2)
        ≤ ∑ t ∈ Finset.range T, A / (N₀ + B * t + A) ∧
      ∑ t ∈ Finset.range T, A / (N₀ + B * t + A) ≤
        A₂ / B * Real.log (((N₀ + A₂) / B + T - 1 / 2) / ((N₀ + A₂) / B - 1 / 2)) := by
  have hA₂ : 0 < A₂ := by linarith
  have hform : ∀ A' : ℝ, 0 < A' → ∑ t ∈ Finset.range T, A' / (N₀ + B * t + A') =
      A' / B * ∑ t ∈ Finset.range T, 1 / ((N₀ + A') / B + t) := fun A' hA' => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 : N₀ + B * t + A' ≠ 0 := by positivity
    field_simp
    ring
  have hmono : ∀ A' A'' : ℝ, 0 < A' → A' ≤ A'' → ∑ t ∈ Finset.range T, A' / (N₀ + B * t + A') ≤
      ∑ t ∈ Finset.range T, A'' / (N₀ + B * t + A'') := fun A' A'' h1 h2 =>
    Finset.sum_le_sum fun t _ => by
      have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have hX : 0 ≤ N₀ + B * t := by positivity
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
  constructor
  · refine le_trans ?_ (hmono A₁ A hA₁ hA1)
    rw [hform A₁ hA₁]
    exact mul_le_mul_of_nonneg_left (harm_lower _ (by positivity) T) (by positivity)
  · refine le_trans (hmono A A₂ (by linarith) hA2) ?_
    rw [hform A₂ hA₂]
    exact mul_le_mul_of_nonneg_left (harm_upper _ hc T) (by positivity)

/-- (helper) `β(P) = 1 − exp(−log 6000/P)` at `δ = 1/6000`, for `P ≥ 1`. -/
theorem zeroBound_eq (P : ℕ) (hP : 0 < P) :
    Levels.zeroBound (1 / 6000) P = 1 - Real.exp (-(Real.log 6000 / P)) := by
  unfold Levels.zeroBound
  rw [ite_eq_right_iff.2 (fun h => absurd h hP.ne'), Real.rpow_def_of_pos (by norm_num)]
  congr 2
  rw [one_div, Real.log_inv]
  ring

/-- (helper) Second-order bounds on `1 − e^(−y)` for `0 ≤ y ≤ 1`. -/
theorem one_sub_exp_neg_bounds (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y - y ^ 2 / 2 ≤ 1 - Real.exp (-y) ∧ 1 - Real.exp (-y) ≤ y - y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 16 := by
  constructor
  · have h1 := Real.quadratic_le_exp_of_nonneg hy0
    have hpos : 0 < 1 + y + y ^ 2 / 2 := by positivity
    have h2 : Real.exp (-y) ≤ 1 / (1 + y + y ^ 2 / 2) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hpos h1
    have h3 : y - y ^ 2 / 2 ≤ 1 - 1 / (1 + y + y ^ 2 / 2) := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hpos]
      nlinarith [pow_nonneg hy0 4, pow_nonneg hy0 3]
    linarith
  · have h := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1) (n := 4) (by norm_num)
    rw [abs_le] at h
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hy0] at h
    nlinarith [h.1, pow_nonneg hy0 4]

/-- (helper) Telescoping bounds on `Σ_{t<T} 1/(N₀ + B·t)²`. -/
theorem sq_sum_bounds (N₀ B : ℝ) (hB : 0 < B) (hN : B / 2 < N₀) (T : ℕ) :
    (1 / N₀ - 1 / (N₀ + B * T)) / B ≤ ∑ t ∈ Finset.range T, 1 / (N₀ + B * t) ^ 2 ∧
      ∑ t ∈ Finset.range T, 1 / (N₀ + B * t) ^ 2 ≤ (1 / (N₀ - B / 2) - 1 / (N₀ + B * T - B / 2)) / B := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have hx : 0 < N₀ + B * T := by nlinarith
    have hxl : 0 < N₀ + B * T - B / 2 := by nlinarith
    have hN0 : N₀ ≠ 0 := by linarith
    have hNh : N₀ - B / 2 ≠ 0 := by linarith
    have hBn : B ≠ 0 := hB.ne'
    have hxB : N₀ + B * ((T + 1 : ℕ) : ℝ) = (N₀ + B * T) + B := by push_cast; ring
    have hxB' : N₀ + B * ((T + 1 : ℕ) : ℝ) - B / 2 = (N₀ + B * T) + B / 2 := by push_cast; ring
    rw [hxB', hxB]
    generalize N₀ + B * T = x at hx hxl ⊢ ih
    have h1 : x + B ≠ 0 := by linarith
    have h2 : x + B / 2 ≠ 0 := by linarith
    have h3 : x - B / 2 ≠ 0 := hxl.ne'
    have h4 : x ≠ 0 := hx.ne'
    have e1 : (1 / N₀ - 1 / (x + B)) / B = (1 / N₀ - 1 / x) / B + 1 / (x * (x + B)) := by
      field_simp; ring
    have e2 : (1 / (N₀ - B / 2) - 1 / (x + B / 2)) / B =
        (1 / (N₀ - B / 2) - 1 / (x - B / 2)) / B + 1 / ((x - B / 2) * (x + B / 2)) := by
      have hw : x + B / 2 = (x - B / 2) + B := by ring
      rw [hw] at h2 ⊢
      generalize x - B / 2 = u at h2 h3 ⊢
      generalize N₀ - B / 2 = M at hNh ⊢
      field_simp; ring
    rw [e1, e2]
    have l1 : 1 / (x * (x + B)) ≤ 1 / x ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have l2 : 1 / x ^ 2 ≤ 1 / ((x - B / 2) * (x + B / 2)) :=
      one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    constructor <;> linarith [ih.1, ih.2]

/-- The sum over `T` rounds of the least valid bounds `β(N₀ + B·t)` at `δ_s = 1/6000`. -/
noncomputable def betaSum (N₀ B : ℕ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, Levels.zeroBound (1 / 6000) (N₀ + B * t)

/-- (helper) Bounds on `betaSum`, for `a = log 6000 ∈ [A₁, A₂]`, `B ≥ 1` and `N₀ ≥ max(B, 9)`. -/
theorem beta_bounds (N₀ B : ℕ) (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA1 : A₁ ≤ Real.log 6000) (hA2 : Real.log 6000 ≤ A₂)
    (hB : 1 ≤ B) (hNB : B ≤ N₀) (hN9 : A₂ ≤ N₀) (T : ℕ) :
    A₁ * ((Real.log (((N₀ : ℝ) / B + T) / ((N₀ : ℝ) / B)) +
        (1 / ((N₀ : ℝ) / B) - 1 / ((N₀ : ℝ) / B + T)) / 2) / B) -
        A₂ ^ 2 / 2 * ((1 / ((N₀ : ℝ) - B / 2) - 1 / ((N₀ : ℝ) + B * T - B / 2)) / B) ≤ betaSum N₀ B T ∧
      betaSum N₀ B T ≤ A₂ * (Real.log (((N₀ : ℝ) / B + T - 1 / 2) / ((N₀ : ℝ) / B - 1 / 2)) / B) -
        A₁ ^ 2 / 2 * ((1 / (N₀ : ℝ) - 1 / ((N₀ : ℝ) + B * T)) / B) +
        (A₂ ^ 3 / 6 / N₀ + A₂ ^ 4 / 16 / (N₀ : ℝ) ^ 2) *
          ((1 / ((N₀ : ℝ) - B / 2) - 1 / ((N₀ : ℝ) + B * T - B / 2)) / B) := by
  set a := Real.log 6000 with ha
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hNBr : (B : ℝ) ≤ N₀ := by exact_mod_cast hNB
  have hN0 : (0 : ℝ) < N₀ := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le hA₁ hA1
  set x : ℕ → ℝ := fun t => (N₀ : ℝ) + B * t with hxdef
  have hx : ∀ t, (N₀ : ℝ) ≤ x t := fun t => by
    have : (0 : ℝ) ≤ (B : ℝ) * t := by positivity
    simp only [hxdef]; linarith
  have hterm : ∀ t, a / x t - a ^ 2 / 2 * (1 / x t ^ 2) ≤ Levels.zeroBound (1 / 6000) (N₀ + B * t) ∧
      Levels.zeroBound (1 / 6000) (N₀ + B * t) ≤ a / x t - a ^ 2 / 2 * (1 / x t ^ 2) +
        (a ^ 3 / 6 / N₀ + a ^ 4 / 16 / (N₀ : ℝ) ^ 2) * (1 / x t ^ 2) := by
    intro t
    have hxt := hx t
    have hxpos : 0 < x t := by linarith
    have hP : 0 < N₀ + B * t := by omega
    rw [zeroBound_eq _ hP]
    have hcast : ((N₀ + B * t : ℕ) : ℝ) = x t := by simp [hxdef]
    rw [hcast]
    have hy0 : 0 ≤ a / x t := by positivity
    have hy1 : a / x t ≤ 1 := by rw [div_le_one hxpos]; linarith
    obtain ⟨b1, b2⟩ := one_sub_exp_neg_bounds (a / x t) hy0 hy1
    have e2 : (a / x t) ^ 2 / 2 = a ^ 2 / 2 * (1 / x t ^ 2) := by field_simp
    have h3 : (a / x t) ^ 3 / 6 ≤ a ^ 3 / 6 / N₀ * (1 / x t ^ 2) := by
      rw [div_pow, show a ^ 3 / 6 / (N₀ : ℝ) * (1 / x t ^ 2) = a ^ 3 / (6 * N₀ * x t ^ 2) by field_simp]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : a ^ 3 * (6 * N₀ * x t ^ 2) ≤ a ^ 3 * (x t ^ 3 * 6) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hxt (sq_nonneg (x t))]
      linarith
    have h4 : (a / x t) ^ 4 / 16 ≤ a ^ 4 / 16 / (N₀ : ℝ) ^ 2 * (1 / x t ^ 2) := by
      rw [div_pow, show a ^ 4 / 16 / (N₀ : ℝ) ^ 2 * (1 / x t ^ 2) = a ^ 4 / (16 * (N₀ : ℝ) ^ 2 * x t ^ 2) by
        field_simp]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (N₀ : ℝ) ^ 2 ≤ x t ^ 2 := pow_le_pow_left₀ hN0.le hxt 2
      nlinarith [sq_nonneg (x t)]
    constructor <;> nlinarith
  have hsplit : ∀ t, a / x t = a * (1 / B * (1 / ((N₀ : ℝ) / B + t))) := fun t => by
    simp only [hxdef]
    have : (B : ℝ) ≠ 0 := by positivity
    field_simp
  obtain ⟨q1, q2⟩ := sq_sum_bounds N₀ B (by linarith) (by linarith) T
  have hl := harm_lower ((N₀ : ℝ) / B) (by positivity) T
  have hu := harm_upper ((N₀ : ℝ) / B) (by rw [lt_div_iff₀ (by linarith)]; linarith) T
  set Q := ∑ t ∈ Finset.range T, 1 / x t ^ 2 with hQ
  set H := ∑ t ∈ Finset.range T, 1 / ((N₀ : ℝ) / B + t) with hH
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun t _ => by positivity
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun t _ => by positivity
  have hS1 : ∑ t ∈ Finset.range T, (a / x t - a ^ 2 / 2 * (1 / x t ^ 2)) = a * (H / B) - a ^ 2 / 2 * Q := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_congr rfl fun t _ => hsplit t, ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring
  have hS2 : ∑ t ∈ Finset.range T, (a / x t - a ^ 2 / 2 * (1 / x t ^ 2) +
      (a ^ 3 / 6 / N₀ + a ^ 4 / 16 / (N₀ : ℝ) ^ 2) * (1 / x t ^ 2)) =
      a * (H / B) - a ^ 2 / 2 * Q + (a ^ 3 / 6 / N₀ + a ^ 4 / 16 / (N₀ : ℝ) ^ 2) * Q := by
    rw [Finset.sum_add_distrib, ← hS1, ← Finset.mul_sum]
  have hlo := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => (hterm t).1
  have hhi := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => (hterm t).2
  rw [hS1] at hlo
  rw [hS2] at hhi
  unfold betaSum
  have hBpos : (0 : ℝ) < B := by linarith
  have hHl : (Real.log (((N₀ : ℝ) / B + T) / ((N₀ : ℝ) / B)) + (1 / ((N₀ : ℝ) / B) - 1 / ((N₀ : ℝ) / B + T)) / 2) / B
      ≤ H / B := div_le_div_of_nonneg_right hl hBpos.le
  have hHu : H / B ≤ Real.log (((N₀ : ℝ) / B + T - 1 / 2) / ((N₀ : ℝ) / B - 1 / 2)) / B :=
    div_le_div_of_nonneg_right hu hBpos.le
  have hHB : 0 ≤ H / B := by positivity
  have hq1 : 0 ≤ (1 / (N₀ : ℝ) - 1 / ((N₀ : ℝ) + B * T)) / B := by
    have : 1 / ((N₀ : ℝ) + B * T) ≤ 1 / N₀ := one_div_le_one_div_of_le hN0 (by
      have : (0 : ℝ) ≤ B * T := by positivity
      linarith)
    exact div_nonneg (by linarith) hBpos.le
  constructor
  · have e1 : A₁ * ((Real.log (((N₀ : ℝ) / B + T) / ((N₀ : ℝ) / B)) +
        (1 / ((N₀ : ℝ) / B) - 1 / ((N₀ : ℝ) / B + T)) / 2) / B) ≤ a * (H / B) := by
      rcases le_total 0 ((Real.log (((N₀ : ℝ) / B + T) / ((N₀ : ℝ) / B)) +
        (1 / ((N₀ : ℝ) / B) - 1 / ((N₀ : ℝ) / B + T)) / 2) / B) with h0 | h0
      · exact mul_le_mul hA1 hHl h0 ha0.le
      · nlinarith
    have e2 : a ^ 2 / 2 * Q ≤ A₂ ^ 2 / 2 * ((1 / ((N₀ : ℝ) - B / 2) - 1 / ((N₀ : ℝ) + B * T - B / 2)) / B) := by
      have : a ^ 2 ≤ A₂ ^ 2 := pow_le_pow_left₀ ha0.le hA2 2
      exact mul_le_mul (by linarith) q2 hQ0 (by positivity)
    linarith
  · have e1 : a * (H / B) ≤ A₂ * (Real.log (((N₀ : ℝ) / B + T - 1 / 2) / ((N₀ : ℝ) / B - 1 / 2)) / B) :=
      mul_le_mul hA2 hHu hHB (by linarith)
    have e2 : A₁ ^ 2 / 2 * ((1 / (N₀ : ℝ) - 1 / ((N₀ : ℝ) + B * T)) / B) ≤ a ^ 2 / 2 * Q := by
      have : A₁ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hA₁.le hA1 2
      exact mul_le_mul (by linarith) q1 hq1 (by positivity)
    have e3 : (a ^ 3 / 6 / N₀ + a ^ 4 / 16 / (N₀ : ℝ) ^ 2) * Q ≤ (A₂ ^ 3 / 6 / N₀ + A₂ ^ 4 / 16 / (N₀ : ℝ) ^ 2) *
        ((1 / ((N₀ : ℝ) - B / 2) - 1 / ((N₀ : ℝ) + B * T - B / 2)) / B) := by
      have h3 : a ^ 3 ≤ A₂ ^ 3 := pow_le_pow_left₀ ha0.le hA2 3
      have h4 : a ^ 4 ≤ A₂ ^ 4 := pow_le_pow_left₀ ha0.le hA2 4
      have : a ^ 3 / 6 / N₀ + a ^ 4 / 16 / (N₀ : ℝ) ^ 2 ≤ A₂ ^ 3 / 6 / N₀ + A₂ ^ 4 / 16 / (N₀ : ℝ) ^ 2 := by
        gcongr
      have hA₂ : 0 < A₂ := by linarith
      exact mul_le_mul this q2 hQ0 (add_nonneg (div_nonneg (div_nonneg (pow_nonneg hA₂.le 3) (by norm_num))
        hN0.le) (div_nonneg (div_nonneg (pow_nonneg hA₂.le 4) (by norm_num)) (by positivity)))
    linarith



/-- (helper) A cap from a bracketed sum: if `lo ≤ S ≤ hi` with `lo > 0`, `g > 0`, `L ≥ 0`, and the window holds at the
ends, then `|L/(g·S) − v| ≤ e`. -/
theorem window (L g S lo hi v e : ℝ) (hg : 0 < g) (hlo : 0 < lo) (h1 : lo ≤ S) (h2 : S ≤ hi) (hL : 0 ≤ L)
    (c1 : v - e ≤ L / (g * hi)) (c2 : L / (g * lo) ≤ v + e) : |L / (g * S) - v| ≤ e := by
  have hS : 0 < S := lt_of_lt_of_le hlo h1
  have d1 : L / (g * hi) ≤ L / (g * S) :=
    div_le_div_of_nonneg_left hL (mul_pos hg hS) (mul_le_mul_of_nonneg_left h2 hg.le)
  have d2 : L / (g * S) ≤ L / (g * lo) :=
    div_le_div_of_nonneg_left hL (mul_pos hg hlo) (mul_le_mul_of_nonneg_left h1 hg.le)
  rw [abs_le]
  constructor <;> linarith

/-- (helper) `evidSum` over `m + K` rounds splits at `m`. -/
theorem evidSum_add (N₀ B : ℝ) (m K : ℕ) : evidSum N₀ B (m + K) = evidSum N₀ B m + evidSum (N₀ + B * m) B K := by
  unfold evidSum
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  push_cast
  ring_nf

/-- (helper) Each zero-record term `A/(X + A)`, `X ≥ 0`, rises with `A > 0`. -/
theorem evid_mono (N₀ B A₁ A₂ : ℝ) (hN₀ : 0 ≤ N₀) (hB : 0 ≤ B) (hA₁ : 0 < A₁) (h : A₁ ≤ A₂) (T : ℕ) :
    ∑ t ∈ Finset.range T, A₁ / (N₀ + B * t + A₁) ≤ ∑ t ∈ Finset.range T, A₂ / (N₀ + B * t + A₂) :=
  Finset.sum_le_sum fun t _ => by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hX : 0 ≤ N₀ + B * t := by positivity
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith

/-- **What evidence allows: the caps (Section 8, after Proposition 8.3).** With `γ = 1/1000`, `m/n = 6/100`,
`L = 9/1000` and draws that start at `866` and grow by ten a round, none blind, the most constant work that `T` rounds
allow, `L/(γ·(m/n)·Σ_{t<T} b_t)`, is `36.27` and `18.44` (to `±0.01`) for `T = 10⁴` and `10⁶` when `b_t` is the bound
`a/(N_t + a)`, `a = log 6000`, which the paper's figures `36.3` and `18.4` use; and `36.24` and `18.43` when `b_t` is
the least valid bound itself, `β(N_t) = 1 − δ_s^(1/N_t)`. -/
theorem worked_evidence_caps :
    |(9 / 1000 : ℝ) / (1 / 1000 * (6 / 100) * evidSum 866 10 10000) - 3627 / 100| ≤ 1 / 100 ∧
      |(9 / 1000 : ℝ) / (1 / 1000 * (6 / 100) * evidSum 866 10 1000000) - 1844 / 100| ≤ 1 / 100 ∧
      |(9 / 1000 : ℝ) / (1 / 1000 * (6 / 100) * betaSum 866 10 10000) - 3624 / 100| ≤ 1 / 100 ∧
      |(9 / 1000 : ℝ) / (1 / 1000 * (6 / 100) * betaSum 866 10 1000000) - 1843 / 100| ≤ 1 / 100 := by
  have e1 : (10338113 / 2500000 : ℝ) ≤ evidSum 866 10 10000 ∧ evidSum 866 10 10000 ≤ 20676299 / 5000000 := by
    obtain ⟨ha1, ha2⟩ := log6000_bounds
    obtain ⟨hlo, hhi⟩ := evid_bounds (Real.log 6000) (86995147 / 10000000) (86995148 / 10000000) 866 10
      (by norm_num) ha1 ha2 (by norm_num) (by norm_num) 10000 (by norm_num)
    have l1 := (log_bracket (((((866 : ℝ) + 86995147 / 10000000) / 10 + ((10000 : ℕ) : ℝ)) /
      ((866 + 86995147 / 10000000) / 10))) 7 11 (by norm_num) (by norm_num) (by norm_num)).1
    have l2 := (log_bracket (((((866 : ℝ) + 86995148 / 10000000) / 10 + ((10000 : ℕ) : ℝ) - 1 / 2) /
      ((866 + 86995148 / 10000000) / 10 - 1 / 2))) 7 11 (by norm_num) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ] at l1 l2
    unfold evidSum
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · norm_num at l1 ⊢
      linarith
    · norm_num at l2 ⊢
      linarith
  have e2 : (81340621 / 10000000 : ℝ) ≤ evidSum 866 10 1000000 ∧ evidSum 866 10 1000000 ≤ 2541899 / 312500 := by
    obtain ⟨ha1, ha2⟩ := log6000_bounds
    obtain ⟨hlo, hhi⟩ := evid_bounds (Real.log 6000) (86995147 / 10000000) (86995148 / 10000000) 866 10
      (by norm_num) ha1 ha2 (by norm_num) (by norm_num) 1000000 (by norm_num)
    have l1 := (log_bracket (((((866 : ℝ) + 86995147 / 10000000) / 10 + ((1000000 : ℕ) : ℝ)) /
      ((866 + 86995147 / 10000000) / 10))) 14 22 (by norm_num) (by norm_num) (by norm_num)).1
    have l2 := (log_bracket (((((866 : ℝ) + 86995148 / 10000000) / 10 + ((1000000 : ℕ) : ℝ) - 1 / 2) /
      ((866 + 86995148 / 10000000) / 10 - 1 / 2))) 14 22 (by norm_num) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ] at l1 l2
    unfold evidSum
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · norm_num at l1 ⊢
      linarith
    · norm_num at l2 ⊢
      linarith
  have b1 : (20697791 / 5000000 : ℝ) ≤ betaSum 866 10 10000 ∧ betaSum 866 10 10000 ≤ 10349033 / 2500000 := by
    obtain ⟨ha1, ha2⟩ := log6000_bounds
    obtain ⟨hlo, hhi⟩ := beta_bounds 866 10 (86995147 / 10000000) (86995148 / 10000000) (by norm_num) ha1 ha2
      (by norm_num) (by norm_num) (by norm_num) 10000
    have l1 := (log_bracket ((((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) + ((10000 : ℕ) : ℝ)) / (((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)))
      7 11 (by norm_num) (by norm_num) (by norm_num)).1
    have l2 := (log_bracket ((((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) + ((10000 : ℕ) : ℝ) - 1 / 2) /
      (((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) - 1 / 2)) 7 11 (by norm_num) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ] at l1 l2
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · norm_num at l1 ⊢
      linarith
    · norm_num at l2 ⊢
      linarith
  have b2 : (81384123 / 10000000 : ℝ) ≤ betaSum 866 10 1000000 ∧ betaSum 866 10 1000000 ≤ 40692337 / 5000000 := by
    obtain ⟨ha1, ha2⟩ := log6000_bounds
    obtain ⟨hlo, hhi⟩ := beta_bounds 866 10 (86995147 / 10000000) (86995148 / 10000000) (by norm_num) ha1 ha2
      (by norm_num) (by norm_num) (by norm_num) 1000000
    have l1 := (log_bracket ((((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) + ((1000000 : ℕ) : ℝ)) / (((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)))
      14 22 (by norm_num) (by norm_num) (by norm_num)).1
    have l2 := (log_bracket ((((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) + ((1000000 : ℕ) : ℝ) - 1 / 2) /
      (((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) - 1 / 2)) 14 21 (by norm_num) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ] at l1 l2
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · norm_num at l1 ⊢
      linarith
    · norm_num at l2 ⊢
      linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact window _ _ _ _ _ _ _ (by norm_num) (by norm_num) e1.1 e1.2 (by norm_num) (by norm_num) (by norm_num)
  · exact window _ _ _ _ _ _ _ (by norm_num) (by norm_num) e2.1 e2.2 (by norm_num) (by norm_num) (by norm_num)
  · exact window _ _ _ _ _ _ _ (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num) (by norm_num)
  · exact window _ _ _ _ _ _ _ (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num) (by norm_num)

/-- **How long Section 10's work can last on evidence alone (Section 8).** With the round's work
`W = 100·1125000/3873413` (`29.04`), `γ·(m/n) = 6/100000` and `L = 9/1000`: on the bounds `a/(N_t + a)` after
`N_t = 866 + 10·t` draws, the floors of `32,843` rounds fit `L` and those of `32,845` rounds do not; on the least valid
bounds `β(N_t)` themselves, the floors of `32,681` rounds already exceed `L`. At the constant floor `s = 1/100` the work
fits `516` rounds and not `517`. -/
theorem worked_evidence_rounds :
    (1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * evidSum 866 10 32843 ≤ (9 / 1000 : ℝ) ∧
      (9 / 1000 : ℝ) < 1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * evidSum 866 10 32845) ∧
      (9 / 1000 : ℝ) < 1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * betaSum 866 10 32681 ∧
      (1 / 1000 * (1 / 100) * (6 / 100) * (100 * (1125000 / 3873413)) * 516 ≤ (9 / 1000 : ℝ) ∧
        (9 / 1000 : ℝ) < 1 / 1000 * (1 / 100) * (6 / 100) * (100 * (1125000 / 3873413)) * 517) := by
  have e1 : (403478 / 78125 : ℝ) ≤ evidSum 866 10 32843 ∧ evidSum 866 10 32843 ≤ 5164533 / 1000000 := by
    obtain ⟨ha1, ha2⟩ := log6000_bounds
    obtain ⟨hlo, hhi⟩ := evid_bounds (Real.log 6000) (86995147 / 10000000) (86995148 / 10000000) 866 10
      (by norm_num) ha1 ha2 (by norm_num) (by norm_num) 32843 (by norm_num)
    have l1 := (log_bracket (((((866 : ℝ) + 86995147 / 10000000) / 10 + ((32843 : ℕ) : ℝ)) /
      ((866 + 86995147 / 10000000) / 10))) 9 20 (by norm_num) (by norm_num) (by norm_num)).1
    have l2 := (log_bracket (((((866 : ℝ) + 86995148 / 10000000) / 10 + ((32843 : ℕ) : ℝ) - 1 / 2) /
      ((866 + 86995148 / 10000000) / 10 - 1 / 2))) 9 20 (by norm_num) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ] at l1 l2
    unfold evidSum
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · norm_num at l1 ⊢
      linarith
    · norm_num at l2 ⊢
      linarith
  have e2 : (51645713 / 10000000 : ℝ) ≤ evidSum 866 10 32845 ∧ evidSum 866 10 32845 ≤ 51645859 / 10000000 := by
    obtain ⟨ha1, ha2⟩ := log6000_bounds
    obtain ⟨hlo, hhi⟩ := evid_bounds (Real.log 6000) (86995147 / 10000000) (86995148 / 10000000) 866 10
      (by norm_num) ha1 ha2 (by norm_num) (by norm_num) 32845 (by norm_num)
    have l1 := (log_bracket (((((866 : ℝ) + 86995147 / 10000000) / 10 + ((32845 : ℕ) : ℝ)) /
      ((866 + 86995147 / 10000000) / 10))) 9 20 (by norm_num) (by norm_num) (by norm_num)).1
    have l2 := (log_bracket (((((866 : ℝ) + 86995148 / 10000000) / 10 + ((32845 : ℕ) : ℝ) - 1 / 2) /
      ((866 + 86995148 / 10000000) / 10 - 1 / 2))) 9 20 (by norm_num) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ] at l1 l2
    unfold evidSum
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · norm_num at l1 ⊢
      linarith
    · norm_num at l2 ⊢
      linarith
  have b1 : (51645671 / 10000000 : ℝ) ≤ betaSum 866 10 32681 ∧ betaSum 866 10 32681 ≤ 25823111 / 5000000 := by
    obtain ⟨ha1, ha2⟩ := log6000_bounds
    obtain ⟨hlo, hhi⟩ := beta_bounds 866 10 (86995147 / 10000000) (86995148 / 10000000) (by norm_num) ha1 ha2
      (by norm_num) (by norm_num) (by norm_num) 32681
    have l1 := (log_bracket ((((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) + ((32681 : ℕ) : ℝ)) / (((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)))
      9 20 (by norm_num) (by norm_num) (by norm_num)).1
    have l2 := (log_bracket ((((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) + ((32681 : ℕ) : ℝ) - 1 / 2) /
      (((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) - 1 / 2)) 9 19 (by norm_num) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ] at l1 l2
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · norm_num at l1 ⊢
      linarith
    · norm_num at l2 ⊢
      linarith
  generalize evidSum 866 10 32843 = S1 at e1 ⊢
  generalize evidSum 866 10 32845 = S2 at e2 ⊢
  generalize betaSum 866 10 32681 = S3 at b1 ⊢
  refine ⟨⟨?_, ?_⟩, ?_, by norm_num, by norm_num⟩
  · nlinarith [e1.2]
  · nlinarith [e2.1]
  · nlinarith [b1.1]

/-- (helper) A policy whose floors are at least `g·β(N₀ + B·t)`, whose hazards are at least floor times work and whose
work is at least `W ≥ 0` spends at least `g·W·betaSum N₀ B T` over `T` rounds. -/
theorem policy_spends (T N₀ B : ℕ) (g W : ℝ) (hg : 0 ≤ g) (hW0 : 0 ≤ W) (φ w h : ℕ → ℝ)
    (hφ : ∀ t, g * Levels.zeroBound (1 / 6000) (N₀ + B * t) ≤ φ t) (hh : ∀ t, φ t * w t ≤ h t)
    (hW : ∀ t, W ≤ w t) :
    g * W * betaSum N₀ B T ≤ ∑ t ∈ Finset.range T, h t := by
  have hz : ∀ t, 0 ≤ Levels.zeroBound (1 / 6000) (N₀ + B * t) := fun t =>
    ((Levels.blind_zeroBound (1 / 6000) (by norm_num) (by norm_num)).1 _).1.le
  unfold betaSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have h1 := hφ t
  have h2 := hh t
  have h3 := hW t
  have h0 : 0 ≤ g * Levels.zeroBound (1 / 6000) (N₀ + B * t) := mul_nonneg hg (hz t)
  nlinarith

/-- **The work of Section 10 cannot last forever on evidence (Section 8, after Proposition 8.3).** If every round's
floor per unit of work is at least `γ·(m/n)·β(866 + 10·t)` (`γ·(m/n) = 6/100000`, `δ_s = 1/6000`), every round's
certified hazard is at least its floor times its work, and every round's work is at least `W = 100·1125000/3873413`
(`29.04`), then the certified hazards of any `T ≥ 32,681` rounds exceed `L = 9/1000`: such work lasts at most `32,680`
rounds. -/
theorem evidence_rounds_policy (φ w h : ℕ → ℝ)
    (hφ : ∀ t, 1 / 1000 * (6 / 100) * Levels.zeroBound (1 / 6000) (866 + 10 * t) ≤ φ t)
    (hh : ∀ t, φ t * w t ≤ h t) (hW : ∀ t, (100 * (1125000 / 3873413) : ℝ) ≤ w t) (T : ℕ) (hT : 32681 ≤ T) :
    (9 / 1000 : ℝ) < ∑ t ∈ Finset.range T, h t := by
  obtain ⟨N, hN, key⟩ : ∃ N : ℕ, N ≤ T ∧ (9 / 1000 : ℝ) < ∑ t ∈ Finset.range N, h t := by
    refine ⟨32681, hT, ?_⟩
    have b1 : (51645671 / 10000000 : ℝ) ≤ betaSum 866 10 32681 ∧ betaSum 866 10 32681 ≤ 25823111 / 5000000 := by
      obtain ⟨ha1, ha2⟩ := log6000_bounds
      obtain ⟨hlo, hhi⟩ := beta_bounds 866 10 (86995147 / 10000000) (86995148 / 10000000) (by norm_num) ha1 ha2
        (by norm_num) (by norm_num) (by norm_num) 32681
      have l1 := (log_bracket ((((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) + ((32681 : ℕ) : ℝ)) / (((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)))
        9 20 (by norm_num) (by norm_num) (by norm_num)).1
      have l2 := (log_bracket ((((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) + ((32681 : ℕ) : ℝ) - 1 / 2) /
        (((866 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) - 1 / 2)) 9 19 (by norm_num) (by norm_num) (by norm_num)).2
      norm_num [Finset.sum_range_succ] at l1 l2
      refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
      · norm_num at l1 ⊢
        linarith
      · norm_num at l2 ⊢
        linarith
    have hp := policy_spends 32681 866 10 (1 / 1000 * (6 / 100)) (100 * (1125000 / 3873413)) (by norm_num)
      (by norm_num) φ w h hφ hh hW
    generalize betaSum 866 10 32681 = S at b1 hp
    generalize ∑ t ∈ Finset.range 32681, h t = H at hp ⊢
    nlinarith [b1.1]
  have hnn : ∀ t, 0 ≤ h t := fun t => by
    have hz := ((Levels.blind_zeroBound (1 / 6000) (by norm_num) (by norm_num)).1 (866 + 10 * t)).1.le
    have h1 := hφ t
    have h2 := hW t
    have h3 := hh t
    have hφ0 : 0 ≤ φ t := le_trans (by positivity) h1
    nlinarith
  exact lt_of_lt_of_le key
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) (fun t _ _ => hnn t))

/-- **Sums of the bounds at ten draws a round (Section 8).** With `N_t = 10·t` and `a = log 6000`, the sums of
`a/(N_t + a)` from `t = 3` to `10⁴`, `10⁵` and `10⁶` rounds are `6.95`, `8.96` and `10.96` to the digits shown (each
within `0.005`). -/
theorem worked_evidence_sums :
    |∑ t ∈ Finset.Ico (3 : ℕ) 10000, Real.log 6000 / (10 * (t : ℝ) + Real.log 6000) - 695 / 100| ≤ 1 / 200 ∧
      |∑ t ∈ Finset.Ico (3 : ℕ) 100000, Real.log 6000 / (10 * (t : ℝ) + Real.log 6000) - 896 / 100| ≤ 1 / 200 ∧
      |∑ t ∈ Finset.Ico (3 : ℕ) 1000000, Real.log 6000 / (10 * (t : ℝ) + Real.log 6000) - 1096 / 100| ≤ 1 / 200 := by
  have hconv : ∀ T : ℕ, 23 ≤ T → ∑ t ∈ Finset.Ico 3 T, Real.log 6000 / (10 * t + Real.log 6000) =
      evidSum 30 10 20 + evidSum 230 10 (T - 23) := by
    intro T hT
    rw [Finset.sum_Ico_eq_sum_range]
    have e : T - 3 = 20 + (T - 23) := by omega
    rw [e, ← show evidSum 30 10 20 + evidSum (30 + 10 * (20 : ℕ)) 10 (T - 23) =
      evidSum 30 10 20 + evidSum 230 10 (T - 23) by norm_num, ← evidSum_add]
    unfold evidSum
    refine Finset.sum_congr rfl fun t _ => ?_
    push_cast
    ring_nf
  obtain ⟨ha1, ha2⟩ := log6000_bounds
  have hfirst : ∑ t ∈ Finset.range 20, (86995147 / 10000000 : ℝ) / (30 + 10 * t + 86995147 / 10000000) ≤
      evidSum 30 10 20 ∧ evidSum 30 10 20 ≤
        ∑ t ∈ Finset.range 20, (86995148 / 10000000 : ℝ) / (30 + 10 * t + 86995148 / 10000000) :=
    ⟨evid_mono 30 10 _ _ (by norm_num) (by norm_num) (by norm_num) ha1 20,
      evid_mono 30 10 _ _ (by norm_num) (by norm_num) (by linarith) ha2 20⟩
  norm_num [Finset.sum_range_succ] at hfirst
  have e1 : (52707781 / 10000000 : ℝ) ≤ evidSum 230 10 9977 ∧ evidSum 230 10 9977 ≤ 1317743 / 250000 := by
    obtain ⟨ha1, ha2⟩ := log6000_bounds
    obtain ⟨hlo, hhi⟩ := evid_bounds (Real.log 6000) (86995147 / 10000000) (86995148 / 10000000) 230 10
      (by norm_num) ha1 ha2 (by norm_num) (by norm_num) 9977 (by norm_num)
    have l1 := (log_bracket (((((230 : ℝ) + 86995147 / 10000000) / 10 + ((9977 : ℕ) : ℝ)) /
      ((230 + 86995147 / 10000000) / 10))) 9 15 (by norm_num) (by norm_num) (by norm_num)).1
    have l2 := (log_bracket (((((230 : ℝ) + 86995148 / 10000000) / 10 + ((9977 : ℕ) : ℝ) - 1 / 2) /
      ((230 + 86995148 / 10000000) / 10 - 1 / 2))) 9 15 (by norm_num) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ] at l1 l2
    unfold evidSum
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · norm_num at l1 ⊢
      linarith
    · norm_num at l2 ⊢
      linarith
  have e2 : (4546179 / 625000 : ℝ) ≤ evidSum 230 10 99977 ∧ evidSum 230 10 99977 ≤ 18185201 / 2500000 := by
    obtain ⟨ha1, ha2⟩ := log6000_bounds
    obtain ⟨hlo, hhi⟩ := evid_bounds (Real.log 6000) (86995147 / 10000000) (86995148 / 10000000) 230 10
      (by norm_num) ha1 ha2 (by norm_num) (by norm_num) 99977 (by norm_num)
    have l1 := (log_bracket (((((230 : ℝ) + 86995147 / 10000000) / 10 + ((99977 : ℕ) : ℝ)) /
      ((230 + 86995147 / 10000000) / 10))) 13 37 (by norm_num) (by norm_num) (by norm_num)).1
    have l2 := (log_bracket (((((230 : ℝ) + 86995148 / 10000000) / 10 + ((99977 : ℕ) : ℝ) - 1 / 2) /
      ((230 + 86995148 / 10000000) / 10 - 1 / 2))) 13 36 (by norm_num) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ] at l1 l2
    unfold evidSum
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · norm_num at l1 ⊢
      linarith
    · norm_num at l2 ⊢
      linarith
  have e3 : (2899069 / 312500 : ℝ) ≤ evidSum 230 10 999977 ∧ evidSum 230 10 999977 ≤ 23193037 / 2500000 := by
    obtain ⟨ha1, ha2⟩ := log6000_bounds
    obtain ⟨hlo, hhi⟩ := evid_bounds (Real.log 6000) (86995147 / 10000000) (86995148 / 10000000) 230 10
      (by norm_num) ha1 ha2 (by norm_num) (by norm_num) 999977 (by norm_num)
    have l1 := (log_bracket (((((230 : ℝ) + 86995147 / 10000000) / 10 + ((999977 : ℕ) : ℝ)) /
      ((230 + 86995147 / 10000000) / 10))) 16 26 (by norm_num) (by norm_num) (by norm_num)).1
    have l2 := (log_bracket (((((230 : ℝ) + 86995148 / 10000000) / 10 + ((999977 : ℕ) : ℝ) - 1 / 2) /
      ((230 + 86995148 / 10000000) / 10 - 1 / 2))) 16 25 (by norm_num) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ] at l1 l2
    unfold evidSum
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · norm_num at l1 ⊢
      linarith
    · norm_num at l2 ⊢
      linarith
  rw [hconv 10000 (by norm_num), hconv 100000 (by norm_num), hconv 1000000 (by norm_num)]
  norm_num only
  generalize evidSum 30 10 20 = S0 at hfirst ⊢
  generalize evidSum 230 10 9977 = S1 at e1 ⊢
  generalize evidSum 230 10 99977 = S2 at e2 ⊢
  generalize evidSum 230 10 999977 = S3 at e3 ⊢
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [hfirst.1, hfirst.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- **A level held a hundred rounds (Section 8, after Proposition 8.6).** A level that starts with `866` draws and is
held `100` rounds at nine draws a round, at Section 10's work `W` (`29.04`), `γ = 1/1000` and `m/n = 6/100`, spends at
least `Σ_{t<100} γ·(m/n)·W·β(866 + 9·t)`, which is `1.20·10⁻³` to the digits shown; seven such levels fit
`L = 9/1000` and eight do not. -/
theorem worked_level_held :
    |1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * betaSum 866 9 100 - (12 / 10000 : ℝ)| ≤ 5 / 1000000 ∧
      7 * (1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * betaSum 866 9 100) ≤ (9 / 1000 : ℝ) ∧
      (9 / 1000 : ℝ) < 8 * (1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * betaSum 866 9 100) := by
  have b1 : (3444311 / 5000000 : ℝ) ≤ betaSum 866 9 100 ∧ betaSum 866 9 100 ≤ 6889001 / 10000000 := by
    obtain ⟨ha1, ha2⟩ := log6000_bounds
    obtain ⟨hlo, hhi⟩ := beta_bounds 866 9 (86995147 / 10000000) (86995148 / 10000000) (by norm_num) ha1 ha2
      (by norm_num) (by norm_num) (by norm_num) 100
    have l1 := (log_bracket ((((866 : ℕ) : ℝ) / ((9 : ℕ) : ℝ) + ((100 : ℕ) : ℝ)) / (((866 : ℕ) : ℝ) / ((9 : ℕ) : ℝ)))
      2 37 (by norm_num) (by norm_num) (by norm_num)).1
    have l2 := (log_bracket ((((866 : ℕ) : ℝ) / ((9 : ℕ) : ℝ) + ((100 : ℕ) : ℝ) - 1 / 2) /
      (((866 : ℕ) : ℝ) / ((9 : ℕ) : ℝ) - 1 / 2)) 2 37 (by norm_num) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ] at l1 l2
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · norm_num at l1 ⊢
      linarith
    · norm_num at l2 ⊢
      linarith
  generalize betaSum 866 9 100 = S at b1 ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> nlinarith [b1.1, b1.2]
  · nlinarith [b1.2]
  · nlinarith [b1.1]

/-! ## Worked numbers: generations, the bottleneck's draw, routing, completions and `Top_m` -/

/-- The charge per unit of work of the common cap in the round of Section 10 at `k` authorizers:
`κ_k = γ·ῑ_k·m/n + U/n` with `γ = 1/1000`, `ῑ_k = 1/100 + (99/100)·(77/500)^k`, `m/n = 6/100` and
`U/n = (90·10⁻⁷ + 10·10⁻⁵)/100` (`Veil.Sustain.kappa2` is `k = 2`). -/
noncomputable def kappaGen (k : ℕ) : ℝ :=
  1 / 1000 * (1 / 100 + 99 / 100 * (77 / 500) ^ k) * (6 / 100) + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) / 100

open Filter Topology in
/-- **The worked example of Section 8 at three authorizers and at any number.** With the allowance `L = 9/1000` and
full service `100` a round: at `k = 3` the charge is `1191840301/625000000000000`, full service lasts `47` rounds and
not `48`, and a charge falling by `0.99` or `0.999` a round sustains `47.20` and `4.72` a round. At every `k` the charge
exceeds its limit `169/100000000 = φ + U/n`, so full service never lasts `54` rounds and the sustained work stays below
`53.26` and `5.3255`; the charge tends to that limit, at which full service lasts `53` rounds and the two works are
`53.25` and `5.325` to the digits shown. -/
theorem worked_generations :
    kappaGen 3 = 1191840301 / 625000000000000 ∧
      47 * (100 * kappaGen 3) ≤ (9 / 1000 : ℝ) ∧ (9 / 1000 : ℝ) < 48 * (100 * kappaGen 3) ∧
      |(9 / 1000 : ℝ) * (1 - 99 / 100) / kappaGen 3 - 4720 / 100| ≤ 1 / 200 ∧
      |(9 / 1000 : ℝ) * (1 - 999 / 1000) / kappaGen 3 - 472 / 100| ≤ 1 / 2000 ∧
      (∀ k, (169 / 100000000 : ℝ) < kappaGen k) ∧
      Tendsto kappaGen atTop (𝓝 (169 / 100000000)) ∧
      (∀ k, (9 / 1000 : ℝ) < 54 * (100 * kappaGen k)) ∧
      (∀ k, (9 / 1000 : ℝ) * (1 - 99 / 100) / kappaGen k < 5326 / 100) ∧
      (∀ k, (9 / 1000 : ℝ) * (1 - 999 / 1000) / kappaGen k < 53255 / 10000) ∧
      53 * (100 * (169 / 100000000 : ℝ)) ≤ 9 / 1000 ∧
      |(9 / 1000 : ℝ) * (1 - 99 / 100) / (169 / 100000000) - 5325 / 100| ≤ 1 / 200 ∧
      |(9 / 1000 : ℝ) * (1 - 999 / 1000) / (169 / 100000000) - 5325 / 1000| ≤ 1 / 2000 := by
  have h3 : kappaGen 3 = 1191840301 / 625000000000000 := by
    unfold kappaGen
    norm_num
  have hgt : ∀ k, (169 / 100000000 : ℝ) < kappaGen k := fun k => by
    unfold kappaGen
    have : (0 : ℝ) < (77 / 500) ^ k := by positivity
    nlinarith
  refine ⟨h3, ?_, ?_, ?_, ?_, hgt, ?_, fun k => ?_, fun k => ?_, fun k => ?_, by norm_num, ?_, ?_⟩
  · rw [h3]; norm_num
  · rw [h3]; norm_num
  · rw [h3, abs_le]; constructor <;> norm_num
  · rw [h3, abs_le]; constructor <;> norm_num
  · have hp : Tendsto (fun k : ℕ => (77 / 500 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := ((hp.const_mul (99 / 100 : ℝ)).const_add (1 / 100 : ℝ)).const_mul (1 / 1000 : ℝ)
    have := (this.mul_const (6 / 100 : ℝ)).add_const ((90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) / 100 : ℝ)
    have e : (169 / 100000000 : ℝ) =
        1 / 1000 * (1 / 100 + 99 / 100 * 0) * (6 / 100) + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) / 100 := by
      norm_num
    rw [e]
    exact this
  · nlinarith [hgt k]
  · have hk := hgt k
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  · have hk := hgt k
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  · rw [abs_le]; constructor <;> norm_num
  · rw [abs_le]; constructor <;> norm_num

/-- The chance that a flaw passes a panel of `k` seats drawn without replacement from `N` seats of which `S` belong to
the new level, when each seat of the level below misses it with chance `4/5` and the new level's seats always miss
it: `Σ_x [C(S, x)·C(N − S, k − x)/C(N, k)]·(4/5)^(k − x)`. -/
noncomputable def hyperPass (S N k : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (k + 1),
    ((Nat.choose S x * Nat.choose (N - S) (k - x) : ℕ) : ℝ) / (Nat.choose N k : ℕ) * (4 / 5 : ℝ) ^ (k - x)

/-- **The bottleneck's own draw (Section 8, after Proposition 8.5).** Drawn without replacement from `95` seats, of
which `19` (a fifth) or `48` (half) belong to the new level, a panel of ten seats lets the flaw pass with chance
`0.1741` and `0.3507`, and a panel of twenty with `0.0300` and `0.1214`, to the digits shown; with none of them, `0.1074`
and `0.0115`. -/
theorem worked_newlevel_hyper :
    |hyperPass 0 95 10 - 1074 / 10000| ≤ 1 / 20000 ∧ |hyperPass 0 95 20 - 115 / 10000| ≤ 1 / 20000 ∧
      |hyperPass 19 95 10 - 1741 / 10000| ≤ 1 / 20000 ∧ |hyperPass 19 95 20 - 300 / 10000| ≤ 1 / 20000 ∧
      |hyperPass 48 95 10 - 3507 / 10000| ≤ 1 / 20000 ∧ |hyperPass 48 95 20 - 1214 / 10000| ≤ 1 / 20000 := by
  unfold hyperPass
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial, abs_le]

/-- **Routing part of the work (Section 6, Proposition 6.1 part 4, with `Veil.Routing.routed_independent` and
`routed_any`).** Routing `1/20` of the units to a change with `u_p = 10⁻⁷`, the rest staying at `u₀ = 10⁻⁵`'s
certified policy charged `u_p`: by an independent draw it costs `(19/20)·10⁻⁷ + 10⁻⁵/20 = 5.95·10⁻⁷` a unit, and under
any route `10⁻⁷ + 10⁻⁵/20 = 6.0·10⁻⁷`. -/
theorem worked_routing :
    (19 / 20 : ℝ) * (1 / 10 ^ 7) + 1 / 20 * (1 / 10 ^ 5) = 119 / 200000000 ∧
      (1 / 10 ^ 7 : ℝ) + 1 / 20 * (1 / 10 ^ 5) = 3 / 5000000 := by
  norm_num

/-- **Exposure and timely completions (Section 3).** Two units shared by group A (one completion a unit) and group B
(one half): equal exposure gives completions `1` and `1/2`; the greatest common floor on completions,
`K/Σ 1/q_i = 2/3`, gives exposures `2/3` and `4/3` and each group `2/3`; and the deliberate term at `m = 1` is `γ` times
`Top_1`, which is `1` under equal exposure and `4/3` under the floor on completions. -/
theorem worked_completions :
    (2 : ℝ) / ∑ i : Fin 2, 1 / (![1, 1 / 2] : Fin 2 → ℝ) i = 2 / 3 ∧
      (fun i : Fin 2 => (![1, 1 / 2] : Fin 2 → ℝ) i * 1) = ![1, 1 / 2] ∧
      (fun i : Fin 2 => (2 / 3 : ℝ) / (![1, 1 / 2] : Fin 2 → ℝ) i) = ![2 / 3, 4 / 3] ∧
      (fun i : Fin 2 => (![1, 1 / 2] : Fin 2 → ℝ) i * (![2 / 3, 4 / 3] : Fin 2 → ℝ) i) = ![2 / 3, 2 / 3] ∧
      ∑ i : Fin 2, (![2 / 3, 4 / 3] : Fin 2 → ℝ) i = 2 ∧
      topSum 1 (fun _ : Fin 2 => (1 : ℝ)) = 1 ∧ topSum 1 (![2 / 3, 4 / 3] : Fin 2 → ℝ) = 4 / 3 := by
  refine ⟨by norm_num [Fin.sum_univ_two], ?_, ?_, ?_, by norm_num [Fin.sum_univ_two], ?_, ?_⟩
  · funext i; fin_cases i <;> simp
  · funext i; fin_cases i <;> norm_num
  · funext i; fin_cases i <;> norm_num
  · rw [topSum_one]
    simp
  · rw [topSum_one]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      fin_cases i <;> norm_num
    · exact le_trans (by norm_num) (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 2)))

/-- **The caption of the `Top_m` figure (Section 6).** On `D = (10, 3, 3)` with `K = 6`, the proportional rule's
exposures `(6/13)·D` have least `18/13` and total `96/13`, which is `7.38` to the digits shown; the common cap `3`
serves `(3, 3, 3)`, whose least is `3`. (`Veil.Worked.worked_proportional` has `Top_2`, `6/13`, `96/13` and `9`.) -/
theorem worked_topm_caption :
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 3 => 6 / 13 * (![10, 3, 3] : Fin 3 → ℝ) i) = 18 / 13 ∧
      ∑ i : Fin 3, 6 / 13 * (![10, 3, 3] : Fin 3 → ℝ) i = 96 / 13 ∧ |(96 / 13 : ℝ) - 738 / 100| ≤ 1 / 200 ∧
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 3 => min ((![10, 3, 3] : Fin 3 → ℝ) i) 3) = 3 := by
  refine ⟨?_, by norm_num [Fin.sum_univ_three], by rw [abs_le]; constructor <;> norm_num, ?_⟩
  · apply le_antisymm
    · exact le_trans (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))) (by norm_num)
    · refine Finset.le_inf' _ _ fun i _ => ?_
      fin_cases i <;> norm_num
  · apply le_antisymm
    · exact le_trans (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))) (by norm_num)
    · refine Finset.le_inf' _ _ fun i _ => ?_
      fin_cases i <;> norm_num

open Real in
/-- **The first-round costs of all levels (Section 8, after Proposition 8.6).** With `866·i²` draws graded before level
`i`, at Section 10's work `W` (`29.04`), `γ = 1/1000` and `m/n = 6/100`, the first-round costs `γ·(m/n)·W·β(866·i²)`
of all levels `i ≥ 1` have a finite sum, `2.9·10⁻⁵` to the digits shown. -/
theorem worked_levels_sum :
    Summable (fun i : ℕ => 1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) *
      Levels.zeroBound (1 / 6000) (866 * (i + 1) ^ 2)) ∧
    |∑' i : ℕ, 1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) *
      Levels.zeroBound (1 / 6000) (866 * (i + 1) ^ 2) - (29 / 1000000 : ℝ)| ≤ 1 / 2000000 := by
  obtain ⟨ha1, ha2⟩ := log6000_bounds
  generalize hc : (1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) : ℝ) = c
  have hc0 : 0 < c := by rw [← hc]; norm_num
  have hz : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this
  have hb : ∀ i : ℕ, Real.log 6000 / 866 * (1 - Real.log 6000 / 1732) * (1 / ((i : ℝ) + 1) ^ 2) ≤
      Levels.zeroBound (1 / 6000) (866 * (i + 1) ^ 2) ∧
      Levels.zeroBound (1 / 6000) (866 * (i + 1) ^ 2) ≤ Real.log 6000 / 866 * (1 / ((i : ℝ) + 1) ^ 2) := by
    intro i
    rw [zeroBound_eq _ (by positivity)]
    have hcast : ((866 * (i + 1) ^ 2 : ℕ) : ℝ) = 866 * ((i : ℝ) + 1) ^ 2 := by push_cast; ring
    rw [hcast]
    have hi : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hyeq : Real.log 6000 / (866 * ((i : ℝ) + 1) ^ 2) = Real.log 6000 / 866 * (1 / ((i : ℝ) + 1) ^ 2) := by
      field_simp
    rw [hyeq]
    generalize hq : (1 / ((i : ℝ) + 1) ^ 2) = q
    have hq0 : 0 < q := by rw [← hq]; positivity
    have hq1 : q ≤ 1 := by rw [← hq, div_le_one (by positivity)]; exact hi
    generalize hy : Real.log 6000 / 866 * q = y
    have hy0 : 0 ≤ y := by rw [← hy]; positivity
    have hyle : y ≤ Real.log 6000 / 866 := by
      rw [← hy]; nlinarith [show 0 ≤ Real.log 6000 / 866 by positivity]
    obtain ⟨l, -⟩ := one_sub_exp_neg_bounds y hy0 (by linarith)
    have u := Real.add_one_le_exp (-y)
    constructor
    · nlinarith
    · linarith
  have hfs : Summable (fun i : ℕ => c * Levels.zeroBound (1 / 6000) (866 * (i + 1) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => mul_le_mul_of_nonneg_left (hb i).2 hc0.le)
      ((hz.summable.mul_left (Real.log 6000 / 866)).mul_left c)
    have := (hb i).1
    have : 0 ≤ Real.log 6000 / 866 * (1 - Real.log 6000 / 1732) * (1 / ((i : ℝ) + 1) ^ 2) := by
      have : 0 ≤ 1 - Real.log 6000 / 1732 := by linarith
      positivity
    exact mul_nonneg hc0.le (by linarith)
  refine ⟨hfs, ?_⟩
  have up := hasSum_le (fun i => mul_le_mul_of_nonneg_left (hb i).2 hc0.le) hfs.hasSum
    ((hz.mul_left (Real.log 6000 / 866)).mul_left c)
  have lo := hasSum_le (fun i => mul_le_mul_of_nonneg_left (hb i).1 hc0.le)
    ((hz.mul_left (Real.log 6000 / 866 * (1 - Real.log 6000 / 1732))).mul_left c) hfs.hasSum
  generalize ∑' i : ℕ, c * Levels.zeroBound (1 / 6000) (866 * (i + 1) ^ 2) = S at up lo ⊢
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have q1 : (3.141592 : ℝ) ^ 2 ≤ π ^ 2 := by gcongr
  have q2 : π ^ 2 ≤ (3.141593 : ℝ) ^ 2 := by gcongr
  have up' : S ≤ c * (86995148 / 10000000 / 866 * ((3.141593 : ℝ) ^ 2 / 6)) := by
    refine le_trans up ?_
    gcongr
  have lo' : c * ((86995147 / 10000000 / 866 * (1 - 86995148 / 10000000 / 1732)) * ((3.141592 : ℝ) ^ 2 / 6)) ≤ S := by
    refine le_trans ?_ lo
    gcongr
    · have : 0 ≤ 1 - Real.log 6000 / 1732 := by linarith
      have : 0 ≤ Real.log 6000 := by linarith
      positivity
  rw [← hc] at up' lo'
  rw [abs_le]
  constructor <;> norm_num at up' lo' ⊢ <;> linarith

end Veil.LevelsII
