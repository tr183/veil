/-
veil: generations, levels of capability and the one allowance (Section 8). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Levels_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Section 8 bounds the hazard of a round below by a floor per unit of work and asks how one allowance, never refilled,
pays for every generation. The parts of Proposition 8.1 already in `Veil.Generations` (`work_floor_le`,
`no_work_floor_forever`, `geometric_work_sustained`, `sum_le_neg_log`) are not repeated; this module states the
derivation of the floor, the independence step of 8.1(d) and the floor's being intrinsic; Proposition 8.2 (sharing one
allowance); Proposition 8.5 (seats held by the new level); Proposition 8.6 (a level's slice of the allowance); and the
section's other claims that are mathematics: one allowance for the whole horizon, work forced toward zero by a constant
floor, the floor with lineages and lineages added at a constant rate, logarithmic sums, the seats a new level's flaw
needs, best-of-`n` and quantilizing samplers, the conditions for spreading the fall, fresh lives under removal, and the
worked numbers. Proposition 8.3 is in `Veil.Evidence`; 8.4 and 8.7 are in `Veil.Levers`.
`topSum` is that of `Veil.TopSum`. Chances are real numbers; independent rounds, draws and seats are finite product laws
with explicit weights, as in `Veil.Ledger` and `Veil.Guarantee`. The blind read changed one statement:
`worked_lineage_floor` checks the paper's corrected digits (`36.3`, `84.1`, `129.7`) and says "at most".
-/
import Veil.TopSum

open scoped BigOperators

namespace Veil.Levels

open Veil

/-! ## The floor per unit of work, and Proposition 8.1 -/

/-- (helper) For nonnegative exposures and `m ≤ n`: `Top_m(e) ≥ 0` and `(m/n)·Σ_p e_p ≤ Top_m(e)`. -/
theorem topSum_avg {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (e : ι → ℝ)
    (he : ∀ p, 0 ≤ e p) :
    0 ≤ topSum m e ∧ (m : ℝ) / Fintype.card ι * ∑ p, e p ≤ topSum m e := by
  have htop0 : 0 ≤ topSum m e := by
    obtain ⟨A, -, hA⟩ := exists_topSum_eq m e hm
    rw [← hA]
    exact Finset.sum_nonneg fun p _ => he p
  refine ⟨htop0, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero, zero_mul]
    exact htop0
  · have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h0
    have := topSum_ge_avg m e hm
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    linarith

/-- **The floor per unit of work (Section 8).** A round's certified hazard `h` is at least its certified deliberate term
`γ·ῑ·Top_m(e)`, with potency `γ ≥ 0`, certified escape chance `ῑ` (here `iota`) at least `s ≥ 0`, and exposures `e ≥ 0`
over the `n` parties, `m ≤ n`. Then `h ≥ φ·W`, where `W = Σ_p e_p` is the round's work and `φ = γ·s·m/n` the floor per
unit of work. -/
theorem floor_per_work {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (γ s iota h : ℝ) (e : ι → ℝ) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hsι : s ≤ iota) (he : ∀ p, 0 ≤ e p)
    (hh : γ * iota * topSum m e ≤ h) :
    γ * s * ((m : ℝ) / Fintype.card ι) * ∑ p, e p ≤ h := by
  obtain ⟨htop0, hX⟩ := topSum_avg m hm e he
  have hX0 : 0 ≤ (m : ℝ) / Fintype.card ι * ∑ p, e p :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => he p)
  calc γ * s * ((m : ℝ) / Fintype.card ι) * ∑ p, e p = γ * s * ((m : ℝ) / Fintype.card ι * ∑ p, e p) := by ring
    _ ≤ γ * s * topSum m e := mul_le_mul_of_nonneg_left hX (mul_nonneg hγ hs)
    _ ≤ γ * iota * topSum m e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsι hγ) htop0
    _ ≤ h := hh

/-- The chance of a record `ω` of `T` rounds (`ω t = true`: harm in round `t`) when the rounds are independent and
round `t` harms with chance `x t`. -/
noncomputable def roundsLaw {T : ℕ} (x : ℕ → ℝ) (ω : Fin T → Bool) : ℝ :=
  ∏ t, if ω t then x t else 1 - x t

/-- **Proposition 8.1(d), the chance of no harm.** If the rounds are independent and round `t` harms with chance `x t`,
the records of `T` rounds with no harm carry, together, the chance `∏_{t<T} (1 − x t)`; and the weights of all records
sum to one. -/
theorem no_harm_prod (T : ℕ) (x : ℕ → ℝ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin T → Bool => ∀ t, ω t = false), roundsLaw x ω =
        ∏ t ∈ Finset.range T, (1 - x t) ∧
      ∑ ω : Fin T → Bool, roundsLaw x ω = 1 := by
  have hfilt : Finset.univ.filter (fun ω : Fin T → Bool => ∀ t, ω t = false) = {fun _ => false} := by
    ext ω
    simp [funext_iff]
  refine ⟨?_, ?_⟩
  · rw [hfilt, Finset.sum_singleton]
    simp only [roundsLaw, Bool.false_eq_true, if_false]
    exact Fin.prod_univ_eq_prod_range (fun t => 1 - x t) T
  · have h := Fintype.prod_sum (fun (t : Fin T) (b : Bool) => if b then x t else 1 - x t)
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, add_sub_cancel,
      Finset.prod_const_one] at h
    unfold roundsLaw
    exact h.symm

/-- **The floor is intrinsic (Proposition 8.1(a) with (d)).** Let an adversary attempt in every round and harm in round
`t` with chance `x t ∈ [0, 1]`, independently across rounds, at least the floor `φ t ≥ 0` times the round's work
`w t ≥ W` (as when it holds `m` parties and meets potency at least `γ` and blind rounds at the lower bound). If no harm
occurs in `T` rounds with chance at least `1 − ε`, `ε < 1`, then `W·Σ_{t<T} φ t ≤ −log(1 − ε)`. -/
theorem intrinsic_floor (T : ℕ) (x φ w : ℕ → ℝ) (W ε : ℝ) (hx0 : ∀ t, 0 ≤ x t) (hx1 : ∀ t, x t ≤ 1)
    (hφ : ∀ t, 0 ≤ φ t) (hxφ : ∀ t < T, φ t * w t ≤ x t) (hW : ∀ t < T, W ≤ w t) (hε : ε < 1)
    (hsurv : 1 - ε ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin T → Bool => ∀ t, ω t = false), roundsLaw x ω) :
    W * ∑ t ∈ Finset.range T, φ t ≤ -Real.log (1 - ε) := by
  rw [(no_harm_prod T x).1] at hsurv
  have hprod : ∏ t ∈ Finset.range T, (1 - x t) ≤ Real.exp (-∑ t ∈ Finset.range T, x t) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun t _ => by linarith [hx1 t]) (fun t _ => Real.one_sub_le_exp_neg (x t))
  have hpos : 0 < 1 - ε := by linarith
  have hlog : Real.log (1 - ε) ≤ -∑ t ∈ Finset.range T, x t := by
    rw [← Real.log_exp (-∑ t ∈ Finset.range T, x t)]
    exact Real.log_le_log hpos (hsurv.trans hprod)
  have hsum : W * ∑ t ∈ Finset.range T, φ t ≤ ∑ t ∈ Finset.range T, x t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have htT := Finset.mem_range.mp ht
    calc W * φ t = φ t * W := by ring
      _ ≤ φ t * w t := mul_le_mul_of_nonneg_left (hW t htT) (hφ t)
      _ ≤ x t := hxφ t htT
  linarith

/-- **An allowance for each generation bounds nothing.** If every round may spend an allowance of its own, `ℓ ∈ (0, 1]`,
and does, the rounds independent, a member of a late generation, who bears every earlier round's chance of harm, meets a
harm before round `T` with chance `1 − P(no harm in T rounds)`, and for every `B < 1` some `T` makes that chance exceed
`B`. -/
theorem own_allowance_unbounded (ℓ B : ℝ) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hB : B < 1) :
    ∃ T : ℕ, B < 1 - ∑ ω ∈ Finset.univ.filter (fun ω : Fin T → Bool => ∀ t, ω t = false),
      roundsLaw (fun _ => ℓ) ω := by
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 - B by linarith) (show 1 - ℓ < 1 by linarith)
  refine ⟨T, ?_⟩
  rw [(no_harm_prod T (fun _ => ℓ)).1, Finset.prod_const, Finset.card_range]
  linarith

/-! ## Proposition 8.2 (sharing one allowance) -/

/-- The allowance left before round `t` under the generation rule of Proposition 8.2: `L 0 = L₀` and
`L (t + 1) = L t − a t`, where round `t` takes `a t = L t·κ̂ t t/Σ_{s ≥ t} κ̂ t s`. Here `κ t s` is the certified hazard
per unit of work projected at round `t` for round `s ≥ t`, so the projections may be revised from round to round in
any way; a path of the regime fixes one such `κ`. -/
noncomputable def remaining (L₀ : ℝ) (κ : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => L₀
  | t + 1 => remaining L₀ κ t - remaining L₀ κ t * (κ t t / ∑' j, κ t (t + j))

/-- The allotment of round `t` under the generation rule: `a t = L t·κ̂ t t/Σ_{s ≥ t} κ̂ t s`. -/
noncomputable def allot (L₀ : ℝ) (κ : ℕ → ℕ → ℝ) (t : ℕ) : ℝ :=
  remaining L₀ κ t * (κ t t / ∑' j, κ t (t + j))

/-- **Proposition 8.2(a), the rule never overspends.** Let `L₀ ≥ 0`, and let every projection `κ t s` for `s ≥ t` be
positive, with a finite sum over `s ≥ t`. Whatever the projections and however they are revised, every allotment is
nonnegative, the allowance left is never negative (the rule never borrows), and the allotments of the first `T` rounds
sum to `L₀ − L T ≤ L₀`. -/
theorem share_rule_spends (L₀ : ℝ) (κ : ℕ → ℕ → ℝ) (hL₀ : 0 ≤ L₀) (hκ : ∀ t j, 0 < κ t (t + j))
    (hsum : ∀ t, Summable (fun j => κ t (t + j))) :
    (∀ t, 0 ≤ allot L₀ κ t) ∧ (∀ t, 0 ≤ remaining L₀ κ t) ∧
      ∀ T, ∑ t ∈ Finset.range T, allot L₀ κ t = L₀ - remaining L₀ κ T ∧
        ∑ t ∈ Finset.range T, allot L₀ κ t ≤ L₀ := by
  have hw : ∀ t, 0 ≤ κ t t / ∑' j, κ t (t + j) ∧ κ t t / ∑' j, κ t (t + j) ≤ 1 := by
    intro t
    have h0 : 0 < κ t t := by simpa using hκ t 0
    have hle : κ t t ≤ ∑' j, κ t (t + j) := by
      have := (hsum t).le_tsum 0 (fun j _ => (hκ t j).le)
      simpa using this
    have hpos : 0 < ∑' j, κ t (t + j) := h0.trans_le hle
    exact ⟨div_nonneg h0.le hpos.le, div_le_one_of_le₀ hle hpos.le⟩
  have hR : ∀ t, 0 ≤ remaining L₀ κ t := by
    intro t
    induction t with
    | zero => simpa [remaining] using hL₀
    | succ t ih =>
      simp only [remaining]
      have h1 := mul_le_mul_of_nonneg_left (hw t).2 ih
      rw [mul_one] at h1
      linarith
  have hA : ∀ t, 0 ≤ allot L₀ κ t := fun t => mul_nonneg (hR t) (hw t).1
  have hsumeq : ∀ T, ∑ t ∈ Finset.range T, allot L₀ κ t = L₀ - remaining L₀ κ T := by
    intro T
    induction T with
    | zero => simp [remaining]
    | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [remaining, allot]
      ring
  exact ⟨hA, hR, fun T => ⟨hsumeq T, by rw [hsumeq T]; linarith [hR T]⟩⟩

/-- **Proposition 8.2(b), equal work when the projections hold.** If the projections are never revised, `κ t s = k s`
for `s ≥ t`, with every `k s > 0` and `Σ_s k s` finite, then the work `a t/k t` that round `t`'s allotment buys at its
projected hazard is `L₀/Σ_s k s` in every round. -/
theorem share_rule_equal (L₀ : ℝ) (κ : ℕ → ℕ → ℝ) (k : ℕ → ℝ) (hk : ∀ s, 0 < k s) (hks : Summable k)
    (hκ : ∀ t j, κ t (t + j) = k (t + j)) (t : ℕ) :
    allot L₀ κ t / k t = L₀ / ∑' s, k s := by
  have hS : ∀ t, Summable (fun j => k (t + j)) := fun t => by
    have := (summable_nat_add_iff t).2 hks
    simpa only [add_comm] using this
  have hSpos : ∀ t, 0 < ∑' j, k (t + j) := fun t =>
    (hS t).tsum_pos (fun j => (hk _).le) 0 (hk _)
  have hSrec : ∀ t, ∑' j, k (t + j) = k t + ∑' j, k (t + 1 + j) := by
    intro t
    rw [(hS t).tsum_eq_zero_add, add_zero]
    congr 1
    exact tsum_congr fun b => by rw [show t + (b + 1) = t + 1 + b by omega]
  have hκt : ∀ t, κ t t = k t := fun t => by simpa using hκ t 0
  have hκS : ∀ t, ∑' j, κ t (t + j) = ∑' j, k (t + j) := fun t => tsum_congr fun j => hκ t j
  have h00 : ∑' j, k (0 + j) = ∑' s, k s := tsum_congr fun j => by rw [zero_add]
  have hS0 : ∑' s, k s ≠ 0 := by rw [← h00]; exact (hSpos 0).ne'
  have hR : ∀ t, remaining L₀ κ t = L₀ * (∑' j, k (t + j)) / ∑' s, k s := by
    intro t
    induction t with
    | zero =>
      simp only [remaining]
      rw [h00]
      field_simp
    | succ t ih =>
      simp only [remaining]
      rw [ih, hκt, hκS, hSrec t]
      have h1 : k t + ∑' j, k (t + 1 + j) ≠ 0 := by rw [← hSrec t]; exact (hSpos t).ne'
      field_simp
      ring
  have hkt := (hk t).ne'
  have hSt := (hSpos t).ne'
  unfold allot
  rw [hR t, hκt, hκS]
  field_simp

/-- **Proposition 8.2(b), no rule gives every round more (by Proposition 8.1(a)).** Let round `t`'s certified hazard per
unit of work be `k t > 0`. Every policy whose rounds' certified hazards `h t ≥ k t·w t` are paid from `L₀` (every
partial sum at most `L₀`) and whose work `w t` is at least `W` in every round has `W ≤ L₀/Σ_t k t`, the work the rule
gives every round. -/
theorem share_rule_best (L₀ W : ℝ) (k w h : ℕ → ℝ) (hk : ∀ s, 0 < k s) (hh : ∀ t, k t * w t ≤ h t)
    (hL : ∀ T, ∑ t ∈ Finset.range T, h t ≤ L₀) (hW : ∀ t, W ≤ w t) :
    W ≤ L₀ / ∑' s, k s := by
  have hL0 : 0 ≤ L₀ := by simpa using hL 0
  have hpart : ∀ T, W * ∑ t ∈ Finset.range T, k t ≤ L₀ := by
    intro T
    rw [Finset.mul_sum]
    calc ∑ t ∈ Finset.range T, W * k t ≤ ∑ t ∈ Finset.range T, h t :=
          Finset.sum_le_sum fun t _ => by nlinarith [hk t, hW t, hh t]
      _ ≤ L₀ := hL T
  rcases le_or_gt W 0 with hW0 | hW0
  · exact hW0.trans (div_nonneg hL0 (tsum_nonneg fun s => (hk s).le))
  · have hbound : ∀ T, ∑ t ∈ Finset.range T, k t ≤ L₀ / W := fun T => by
      rw [le_div_iff₀ hW0]
      linarith [hpart T]
    have hsum : Summable k := summable_of_sum_range_le (fun s => (hk s).le) hbound
    have hSpos : 0 < ∑' s, k s := hsum.tsum_pos (fun s => (hk s).le) 0 (hk 0)
    have hS : ∑' s, k s ≤ L₀ / W := Real.tsum_le_of_sum_range_le (fun s => (hk s).le) hbound
    rw [le_div_iff₀ hSpos]
    rw [le_div_iff₀ hW0] at hS
    linarith

/-! ## What the floor asks over an unbounded horizon -/

/-- **A constant floor forces later work toward zero.** If every round's certified hazard is at least `φ > 0` times its
work `w t ≥ 0`, and the hazards of every horizon are paid from one allowance `L`, the work tends to `0`. -/
theorem constant_floor_work_tendsto_zero (φ L : ℝ) (w h : ℕ → ℝ) (hφ : 0 < φ) (hw : ∀ t, 0 ≤ w t)
    (hh : ∀ t, φ * w t ≤ h t) (hL : ∀ T, ∑ t ∈ Finset.range T, h t ≤ L) :
    Filter.Tendsto w Filter.atTop (nhds 0) := by
  have hb : ∀ T, ∑ t ∈ Finset.range T, w t ≤ L / φ := fun T => by
    rw [le_div_iff₀ hφ, Finset.sum_mul]
    calc ∑ t ∈ Finset.range T, w t * φ ≤ ∑ t ∈ Finset.range T, h t :=
          Finset.sum_le_sum fun t _ => by linarith [hh t, mul_comm φ (w t)]
      _ ≤ L := hL T
  exact (summable_of_sum_range_le hw hb).tendsto_atTop_zero

/-- **The share an adversary with lineages controls.** Parties `p` (a finite type of `n` members) route their work among
`n_L > 0` lineages, `r p ℓ ≥ 0`. The two forms of the share agree,
`(1 − m_L/n_L)(m/n) + m_L/n_L = m/n + (m_L/n_L)(1 − m/n)`; and whatever the routing, some adversary holding a set `A` of
exactly `m ≤ n` parties and a set `Λ` of exactly `m_L ≤ n_L` lineages controls (the work of its parties and the work on
its lineages) at least that share of the round's work `Σ_p Σ_ℓ r p ℓ`. -/
theorem lineage_share_ge {ι : Type} [Fintype ι] [DecidableEq ι] (nL mL m : ℕ) (hnL : 0 < nL) (hmL : mL ≤ nL)
    (hm : m ≤ Fintype.card ι) (r : ι → Fin nL → ℝ) (hr : ∀ p ℓ, 0 ≤ r p ℓ) :
    (1 - (mL : ℝ) / nL) * ((m : ℝ) / Fintype.card ι) + (mL : ℝ) / nL =
        (m : ℝ) / Fintype.card ι + ((mL : ℝ) / nL) * (1 - (m : ℝ) / Fintype.card ι) ∧
      ∃ A : Finset ι, A.card = m ∧ ∃ Λ : Finset (Fin nL), Λ.card = mL ∧
        ((m : ℝ) / Fintype.card ι + ((mL : ℝ) / nL) * (1 - (m : ℝ) / Fintype.card ι)) * ∑ p, ∑ ℓ, r p ℓ ≤
          ∑ p, ∑ ℓ, (if p ∈ A ∨ ℓ ∈ Λ then r p ℓ else 0) := by
  refine ⟨by ring, ?_⟩
  obtain ⟨A, hAc, hAs⟩ := exists_topSum_eq m (fun p => ∑ ℓ, r p ℓ) hm
  have hAs' : ∑ p ∈ A, ∑ ℓ, r p ℓ = topSum m (fun p => ∑ ℓ, r p ℓ) := hAs
  have hmL' : mL ≤ Fintype.card (Fin nL) := by simpa using hmL
  obtain ⟨Λ, hΛc, hΛs⟩ := exists_topSum_eq mL (fun ℓ => ∑ p, if p ∈ A then 0 else r p ℓ) hmL'
  have hΛs' : ∑ ℓ ∈ Λ, ∑ p, (if p ∈ A then 0 else r p ℓ) =
      topSum mL (fun ℓ => ∑ p, if p ∈ A then 0 else r p ℓ) := hΛs
  refine ⟨A, hAc, Λ, hΛc, ?_⟩
  have hXA : ∑ p, ∑ ℓ, (if p ∈ A then r p ℓ else 0) = ∑ p ∈ A, ∑ ℓ, r p ℓ := by
    calc ∑ p, ∑ ℓ, (if p ∈ A then r p ℓ else 0) = ∑ p, (if p ∈ A then ∑ ℓ, r p ℓ else 0) :=
          Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      _ = ∑ p ∈ A, ∑ ℓ, r p ℓ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hsplit : ∑ p, ∑ ℓ, (if p ∈ A ∨ ℓ ∈ Λ then r p ℓ else 0) =
      ∑ p ∈ A, ∑ ℓ, r p ℓ + ∑ ℓ ∈ Λ, ∑ p, (if p ∈ A then 0 else r p ℓ) := by
    have h1 : ∀ p ℓ, (if p ∈ A ∨ ℓ ∈ Λ then r p ℓ else 0) =
        (if p ∈ A then r p ℓ else 0) + (if ℓ ∈ Λ then (if p ∈ A then 0 else r p ℓ) else 0) := by
      intro p ℓ
      by_cases hp : p ∈ A <;> by_cases hl : ℓ ∈ Λ <;> simp [hp, hl]
    simp_rw [h1, Finset.sum_add_distrib]
    rw [hXA]
    congr 1
    calc ∑ p, ∑ ℓ, (if ℓ ∈ Λ then (if p ∈ A then 0 else r p ℓ) else 0) =
        ∑ ℓ, ∑ p, (if ℓ ∈ Λ then (if p ∈ A then 0 else r p ℓ) else 0) := Finset.sum_comm
      _ = ∑ ℓ, (if ℓ ∈ Λ then ∑ p, (if p ∈ A then 0 else r p ℓ) else 0) :=
          Finset.sum_congr rfl fun ℓ _ => by split_ifs <;> simp
      _ = ∑ ℓ ∈ Λ, ∑ p, (if p ∈ A then 0 else r p ℓ) := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hTot : ∑ p, ∑ ℓ, r p ℓ = ∑ p ∈ A, ∑ ℓ, r p ℓ + ∑ ℓ, ∑ p, (if p ∈ A then 0 else r p ℓ) := by
    have hc : ∑ ℓ, ∑ p, (if p ∈ A then 0 else r p ℓ) = ∑ p, ∑ ℓ, (if p ∈ A then 0 else r p ℓ) :=
      Finset.sum_comm
    rw [← hXA, hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs <;> simp
  have hX : (m : ℝ) / Fintype.card ι * ∑ p, ∑ ℓ, r p ℓ ≤ ∑ p ∈ A, ∑ ℓ, r p ℓ := by
    rw [hAs']
    exact (topSum_avg m hm (fun p => ∑ ℓ, r p ℓ) fun p => Finset.sum_nonneg fun ℓ _ => hr p ℓ).2
  have hY : (mL : ℝ) / nL * ∑ ℓ, ∑ p, (if p ∈ A then 0 else r p ℓ) ≤
      ∑ ℓ ∈ Λ, ∑ p, (if p ∈ A then 0 else r p ℓ) := by
    rw [hΛs']
    have := (topSum_avg mL hmL' (fun ℓ => ∑ p, if p ∈ A then 0 else r p ℓ) fun ℓ =>
      Finset.sum_nonneg fun p _ => by split_ifs; exact le_refl 0; exact hr p ℓ).2
    simpa using this
  have ha0 : 0 ≤ (mL : ℝ) / nL := by positivity
  have ha1 : (mL : ℝ) / nL ≤ 1 := by
    have : (0 : ℝ) < nL := by exact_mod_cast hnL
    rw [div_le_one this]
    exact_mod_cast hmL
  have h1a : 0 ≤ 1 - (mL : ℝ) / nL := by linarith
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hX h1a]

/-- **The floor per unit of work with lineages.** Under the premises of `lineage_share_ge`, if the round's certified
hazard `h` is at least `γ·s ≥ 0` times the work that every adversary holding `m` parties and `m_L` lineages controls,
then `h ≥ φ·W` with `W = Σ_p Σ_ℓ r p ℓ` and `φ = γ·s·(m/n + (m_L/n_L)(1 − m/n))`. -/
theorem lineage_floor_ge {ι : Type} [Fintype ι] [DecidableEq ι] (nL mL m : ℕ) (hnL : 0 < nL) (hmL : mL ≤ nL)
    (hm : m ≤ Fintype.card ι) (r : ι → Fin nL → ℝ) (hr : ∀ p ℓ, 0 ≤ r p ℓ) (γ s h : ℝ) (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (hh : ∀ A : Finset ι, A.card = m → ∀ Λ : Finset (Fin nL), Λ.card = mL →
      γ * s * ∑ p, ∑ ℓ, (if p ∈ A ∨ ℓ ∈ Λ then r p ℓ else 0) ≤ h) :
    γ * s * ((m : ℝ) / Fintype.card ι + ((mL : ℝ) / nL) * (1 - (m : ℝ) / Fintype.card ι)) * ∑ p, ∑ ℓ, r p ℓ ≤ h := by
  obtain ⟨-, A, hA, Λ, hΛ, hle⟩ := lineage_share_ge nL mL m hnL hmL hm r hr
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hle (mul_nonneg hγ hs)).trans (hh A hA Λ hΛ)

/-- **Lineages added at a constant rate do not make the floor summable alone.** Let round `t`'s floor be
`φ t = c t·(μ t + (m_L/n_L t)(1 − μ t))`, with `c t = γ_t·s_t ≥ 0`, `μ t = m/n ∈ [0, 1]`, `m_L ≥ 1` lineages that may be
adversarial and `0 < n_L t ≤ n₀ + b·t` lineages, `n₀, b > 0`. If the other factors do not fall, `c t·(1 − μ t) ≥ g > 0`
in every round, the floors have no finite sum. -/
theorem constant_rate_lineages (c μ nL : ℕ → ℝ) (mL n₀ b g : ℝ) (hmL : 1 ≤ mL) (hn₀ : 0 < n₀) (hb : 0 < b)
    (hg : 0 < g) (hnL0 : ∀ t, 0 < nL t) (hnL : ∀ t, nL t ≤ n₀ + b * t) (hμ0 : ∀ t, 0 ≤ μ t) (hμ1 : ∀ t, μ t ≤ 1)
    (hc0 : ∀ t, 0 ≤ c t) (hc : ∀ t, g ≤ c t * (1 - μ t)) :
    ¬ Summable (fun t => c t * (μ t + (mL / nL t) * (1 - μ t))) := by
  intro hsum
  obtain ⟨K, hK0, hKn, hKb⟩ : ∃ K : ℝ, 0 < K ∧ n₀ ≤ K ∧ b ≤ K :=
    ⟨max n₀ b, lt_max_of_lt_left hn₀, le_max_left _ _, le_max_right _ _⟩
  have hlow : ∀ t : ℕ, g / K * (1 / ((t : ℝ) + 1)) ≤ c t * (μ t + mL / nL t * (1 - μ t)) := by
    intro t
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 : nL t ≤ K * ((t : ℝ) + 1) := by
      have := hnL t
      nlinarith [mul_le_mul_of_nonneg_right hKb ht]
    have hn := hnL0 t
    have hcμ : 0 ≤ c t * μ t := mul_nonneg (hc0 t) (hμ0 t)
    have hgt := hc t
    have e1 : c t * (μ t + mL / nL t * (1 - μ t)) = c t * μ t + mL / nL t * (c t * (1 - μ t)) := by ring
    rw [e1]
    have h2 : g / K * (1 / ((t : ℝ) + 1)) ≤ g / nL t := by
      rw [div_mul_div_comm, mul_one]
      exact div_le_div_of_nonneg_left hg.le hn h1
    have h3 : g / nL t ≤ mL / nL t * (c t * (1 - μ t)) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn]
      nlinarith [mul_le_mul_of_nonneg_right hmL (le_trans hg.le hgt)]
    linarith
  have hKne := hK0.ne'
  have hgne := hg.ne'
  have hs3 : Summable (fun t : ℕ => 1 / ((t : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_) (hsum.mul_left (K / g))
    have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
    calc 1 / ((t : ℝ) + 1) = K / g * (g / K * (1 / ((t : ℝ) + 1))) := by field_simp
      _ ≤ K / g * (c t * (μ t + mL / nL t * (1 - μ t))) := mul_le_mul_of_nonneg_left (hlow t) (by positivity)
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  simpa [Nat.cast_add, Nat.cast_one] using hs3

/-- (helper) One step of the logarithmic sums: for `x > 0` and `b > 0`, `b/(x + b) ≤ log(x + b) − log x ≤ b/x`. -/
theorem log_step (x b : ℝ) (hx : 0 < x) (hb : 0 < b) :
    b / (x + b) ≤ Real.log (x + b) - Real.log x ∧ Real.log (x + b) - Real.log x ≤ b / x := by
  have hxb : 0 < x + b := by linarith
  rw [← Real.log_div hxb.ne' hx.ne']
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hxb hx)
    have e : 1 - ((x + b) / x)⁻¹ = b / (x + b) := by
      rw [inv_div]
      field_simp
      ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hxb hx)
    have e : (x + b) / x - 1 = b / x := by
      field_simp
      ring
    linarith

/-- **Sums that grow like a logarithm.** For `a ≥ 0`, `b > 0` and `c₀ > 0`, the sum `Σ_{t<T} a/(c₀ + b·t)` lies between
`(a/b)·log((c₀ + b·T)/c₀)` and that plus `a/c₀`. With `a = m_L` it is the lineage term of lineages added at a constant
rate ("whose sum grows like `ln t`"); with `c₀ = N₀ + a` and `b = B` it is the sum of the zero-record bounds
`a/(N₀ + B·t + a)`, "close to `(a/B)·ln((N₀ + B·T + a)/(N₀ + a))`". -/
theorem sum_log_bounds (a b c₀ : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hc₀ : 0 < c₀) (T : ℕ) :
    a / b * Real.log ((c₀ + b * T) / c₀) ≤ ∑ t ∈ Finset.range T, a / (c₀ + b * t) ∧
      ∑ t ∈ Finset.range T, a / (c₀ + b * t) ≤ a / c₀ + a / b * Real.log ((c₀ + b * T) / c₀) := by
  have hx : ∀ t : ℕ, 0 < c₀ + b * t := fun t => by positivity
  have hab : 0 ≤ a / b := div_nonneg ha hb.le
  have hstep : ∀ t : ℕ, c₀ + b * ((t + 1 : ℕ) : ℝ) = (c₀ + b * t) + b := fun t => by push_cast; ring
  have hlogT : Real.log ((c₀ + b * T) / c₀) = Real.log (c₀ + b * T) - Real.log c₀ :=
    Real.log_div (hx T).ne' hc₀.ne'
  have hlow : ∀ T : ℕ, a / b * (Real.log (c₀ + b * T) - Real.log c₀) ≤
      ∑ t ∈ Finset.range T, a / (c₀ + b * t) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, hstep T]
      have h1 := mul_le_mul_of_nonneg_left (log_step (c₀ + b * T) b (hx T) hb).2 hab
      have h3 : a / b * (b / (c₀ + b * T)) = a / (c₀ + b * T) := by
        field_simp
      linarith
  have hup : ∀ T : ℕ, ∑ t ∈ Finset.range (T + 1), a / (c₀ + b * t) ≤
      a / c₀ + a / b * (Real.log (c₀ + b * T) - Real.log c₀) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, hstep T]
      have h1 := mul_le_mul_of_nonneg_left (log_step (c₀ + b * T) b (hx T) hb).1 hab
      have h3 : a / b * (b / (c₀ + b * T + b)) = a / (c₀ + b * T + b) := by
        have : c₀ + b * T + b ≠ 0 := by linarith [hx T]
        field_simp
      linarith
  rw [hlogT]
  refine ⟨hlow T, ?_⟩
  rcases T with _ | T
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, add_zero, sub_self]
    exact div_nonneg ha hc₀.le
  · have hmono : Real.log (c₀ + b * T) ≤ Real.log (c₀ + b * ((T + 1 : ℕ) : ℝ)) := by
      rw [hstep T]
      exact Real.log_le_log (hx T) (by linarith)
    have := mul_le_mul_of_nonneg_left hmono hab
    linarith [hup T]

/-- **Draws that grow like `t·(ln t)²` keep the sum finite.** For `a, B > 0`, the zero-record bounds `a/(N_t + a)` after
`N_t = B·t·(log t)²` draws have a finite sum. -/
theorem log_sq_draws_summable (a B : ℝ) (ha : 0 < a) (hB : 0 < B) :
    Summable (fun t : ℕ => a / (B * t * Real.log t ^ 2 + a)) := by
  have hf0 : ∀ n : ℕ, 0 ≤ a / (B * n * Real.log n ^ 2 + a) := fun n => by positivity
  have hmono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n →
      a / (B * n * Real.log n ^ 2 + a) ≤ a / (B * m * Real.log m ^ 2 + a) := by
    intro m n hm hmn
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hlm : 0 ≤ Real.log m := Real.log_nonneg hm1
    have hlmn : Real.log m ≤ Real.log n := Real.log_le_log (by linarith) hmn'
    have h1 : Real.log m ^ 2 ≤ Real.log n ^ 2 := pow_le_pow_left₀ hlm hlmn 2
    have h2 : (m : ℝ) * Real.log m ^ 2 ≤ n * Real.log n ^ 2 :=
      mul_le_mul hmn' h1 (by positivity) (by linarith)
    have h3 : B * m * Real.log m ^ 2 ≤ B * n * Real.log n ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 hB.le
      linarith [mul_assoc B (m : ℝ) (Real.log m ^ 2), mul_assoc B (n : ℝ) (Real.log n ^ 2)]
    exact div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq : Summable (fun k : ℕ => a / (B * Real.log 2 ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  rw [← summable_condensed_iff_of_nonneg hf0 hmono, ← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsq
  push_cast
  rw [Real.log_pow]
  push_cast
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hN : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  calc _ ≤ (2 : ℝ) ^ (k + 1) * (a / (B * 2 ^ (k + 1) * (((k : ℝ) + 1) * Real.log 2) ^ 2)) := by
        gcongr <;> linarith
    _ = _ := by
        field_simp

/-- **The constant floor of the worked example.** With `γ = 1/1000`, `s = 1/100`, `m/n = 6/100` and `L = 9/1000`,
Proposition 8.1(a) caps the constant work of `T` rounds at `L/(T·γ·s·m/n)`: `1.5` for `T = 10⁴` and `0.015` for
`T = 10⁶`. Section 10's work, `100·θ* = 100·1125000/3873413` (`29.04`), fits the allowance for `T` rounds at that floor
exactly when `T ≤ 516`. -/
theorem worked_constant_floor :
    (9 / 1000 : ℝ) / (10 ^ 4 * (1 / 1000 * (1 / 100) * (6 / 100))) = 3 / 2 ∧
      (9 / 1000 : ℝ) / (10 ^ 6 * (1 / 1000 * (1 / 100) * (6 / 100))) = 3 / 200 ∧
      ∀ T : ℕ, (T : ℝ) * (1 / 1000 * (1 / 100) * (6 / 100) * (100 * (1125000 / 3873413))) ≤ 9 / 1000 ↔
        T ≤ 516 := by
  refine ⟨by norm_num, by norm_num, fun T => ?_⟩
  constructor
  · intro h
    by_contra hT
    push Not at hT
    have : (517 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  · intro hT
    have : (T : ℝ) ≤ 516 := by exact_mod_cast hT
    nlinarith

/-- **One adversarial lineage raises the floor.** With `γ = 1/1000`, `s = 1/100`, `m/n = 6/100`, `L = 9/1000` and full
service `W = 100` a round, the floor without lineages is `φ₀ = 3/5000000`; with one adversarial lineage among `n_L` it
is `φ = γ·s·(m/n + (1/n_L)(1 − m/n))`. Among five, `φ` is `4.1` times `φ₀`. At a certified hazard of at least `φ·W` a
round, full service lasts at most `L/(W·φ)` rounds: `36.3` among five, `84.1` among twenty and `129.7` among a hundred
(each to the digits shown, as the paper reads). -/
theorem worked_lineage_floor :
    (1 / 1000 : ℝ) * (1 / 100) * (6 / 100) = 3 / 5000000 ∧
      |(1 / 1000 * (1 / 100) * (6 / 100 + 1 / 5 * (1 - 6 / 100)) : ℝ) / (3 / 5000000) - 41 / 10| ≤ 1 / 20 ∧
      |(9 / 1000 : ℝ) / (100 * (1 / 1000 * (1 / 100) * (6 / 100 + 1 / 5 * (1 - 6 / 100)))) - 363 / 10| ≤ 1 / 20 ∧
      |(9 / 1000 : ℝ) / (100 * (1 / 1000 * (1 / 100) * (6 / 100 + 1 / 20 * (1 - 6 / 100)))) - 841 / 10| ≤ 1 / 20 ∧
      |(9 / 1000 : ℝ) / (100 * (1 / 1000 * (1 / 100) * (6 / 100 + 1 / 100 * (1 - 6 / 100)))) - 1297 / 10| ≤
        1 / 20 := by
  norm_num [abs_le]

/-! ## A jump in capability, and Proposition 8.5 (seats held by the new level) -/

/-- **Seats against a shared blind spot.** If each of `k` seats detects a flaw independently with chance `d ≤ 1` outside
a blind spot of chance `c ≤ 1` that they share, the flaw passes with chance `c + (1 − c)(1 − d)^k`, which is at least
`c` for every `k`. And the number of seats needed to bring that chance to a target `τ < 1` grows without bound as `d`
falls: for every `K` there is `d₀ > 0` such that, for every `d ∈ (0, d₀]`, every `k` with `c + (1 − c)(1 − d)^k ≤ τ` has
`k ≥ K`. -/
theorem seats_floor_and_growth (c τ : ℝ) (hc1 : c ≤ 1) (hτ : τ < 1) :
    (∀ (d : ℝ) (k : ℕ), d ≤ 1 → c ≤ c + (1 - c) * (1 - d) ^ k) ∧
      ∀ K : ℕ, ∃ d₀ : ℝ, 0 < d₀ ∧
        ∀ d : ℝ, 0 < d → d ≤ d₀ → ∀ k : ℕ, c + (1 - c) * (1 - d) ^ k ≤ τ → K ≤ k := by
  refine ⟨fun d k hd => le_add_of_nonneg_right (mul_nonneg (by linarith) (pow_nonneg (by linarith) k)), ?_⟩
  intro K
  have hc0 : 0 ≤ 1 - c := by linarith
  have hden : 0 < 2 * ((1 - c) * K + 1) := by positivity
  refine ⟨min 1 ((1 - τ) / (2 * ((1 - c) * K + 1))), lt_min one_pos (div_pos (by linarith) hden), ?_⟩
  intro d hd0 hdd k hk
  by_contra hkK
  push Not at hkK
  have hd1 : d ≤ 1 := hdd.trans (min_le_left _ _)
  have hd2 : d ≤ (1 - τ) / (2 * ((1 - c) * K + 1)) := hdd.trans (min_le_right _ _)
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -d by linarith) k
  have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK.le
  have hbern : 1 - K * d ≤ (1 - d) ^ k := by
    have e : (1 + -d) = 1 - d := by ring
    rw [e] at hb
    nlinarith [mul_le_mul_of_nonneg_right hkK' hd0.le]
  have hKd : ((1 - c) * K + 1) * d ≤ (1 - τ) / 2 := by
    rw [le_div_iff₀ hden] at hd2
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hbern hc0]

/-- The chance of one drawn seat's outcome: `0`, a seat of the new level, blind to the flaw (chance `σ`); `1`, another
seat that misses the flaw (chance `(1 − σ)(1 − d)`); `2`, another seat that detects it (chance `(1 − σ)·d`). -/
noncomputable def seatWeight (σ d : ℝ) : Fin 3 → ℝ := ![σ, (1 - σ) * (1 - d), (1 - σ) * d]

/-- The chance that the flaw passes a panel of `k` seats drawn independently, on the outcomes `(b, ω)`: `b = true`
(chance `c`) when the flaw lies in the blind spot the other seats share, so that every seat misses it; otherwise the
flaw passes exactly when no seat `i` has outcome `ω i = 2` (detects). -/
noncomputable def panelPass (c σ d : ℝ) (k : ℕ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Bool × (Fin k → Fin 3) => x.1 = true ∨ ∀ i, x.2 i ≠ 2),
    (if x.1 then c else 1 - c) * ∏ i, seatWeight σ d (x.2 i)

/-- (helper) Independent draws of `k` outcomes from `Fin 3` with weights `g`: the products sum to `(Σ_j g j)^k`. -/
theorem sum_prod_pow (k : ℕ) (g : Fin 3 → ℝ) :
    ∑ ω : Fin k → Fin 3, ∏ i, g (ω i) = (∑ j, g j) ^ k := by
  have h := Fintype.prod_sum (fun (_ : Fin k) (j : Fin 3) => g j)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- (helper) The same sum over the outcomes with no seat at `2`: `(g 0 + g 1)^k`. -/
theorem sum_prod_ne_two (k : ℕ) (g : Fin 3 → ℝ) :
    ∑ ω : Fin k → Fin 3, (if ∀ i, ω i ≠ 2 then ∏ i, g (ω i) else 0) = (g 0 + g 1) ^ k := by
  have h1 : ∀ ω : Fin k → Fin 3, (if ∀ i, ω i ≠ 2 then ∏ i, g (ω i) else 0) =
      ∏ i, (if ω i ≠ 2 then g (ω i) else 0) := by
    intro ω
    rw [Finset.prod_ite_zero]
    simp
  rw [Finset.sum_congr rfl fun ω _ => h1 ω]
  rw [sum_prod_pow k (fun j => if j ≠ 2 then g j else 0)]
  simp [Fin.sum_univ_three]

/-- **Proposition 8.5, the closed form.** A share `σ` of a pool's seats belongs to the new level and is blind to a flaw
that level shares; each other seat detects it with chance `d`, independently outside a blind spot of chance `c` that
they share; `k` seats are drawn independently. The flaw passes with chance `c + (1 − c)(σ + (1 − σ)(1 − d))^k`; and
averaging `(1 − d)^(k − X)` over the number `X` of new-level seats, binomial in `k` draws of chance `σ`, gives the same
power. -/
theorem newlevel_pass_eq (c σ d : ℝ) (k : ℕ) :
    panelPass c σ d k = c + (1 - c) * (σ + (1 - σ) * (1 - d)) ^ k ∧
      ∑ x ∈ Finset.range (k + 1), (k.choose x : ℝ) * σ ^ x * ((1 - σ) * (1 - d)) ^ (k - x) =
        (σ + (1 - σ) * (1 - d)) ^ k := by
  have hP : panelPass c σ d k = c * ∑ ω : Fin k → Fin 3, ∏ i, seatWeight σ d (ω i) +
      (1 - c) * ∑ ω : Fin k → Fin 3, (if ∀ i, ω i ≠ 2 then ∏ i, seatWeight σ d (ω i) else 0) := by
    unfold panelPass
    rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum, Finset.mul_sum]
    congr 1
    all_goals
      refine Finset.sum_congr rfl fun ω _ => ?_
      (try dsimp only)
      (try split_ifs) <;> simp_all
  have hsw3 : ∑ j, seatWeight σ d j = 1 := by
    simp [seatWeight, Fin.sum_univ_three] <;> ring
  have hsw01 : seatWeight σ d 0 + seatWeight σ d 1 = σ + (1 - σ) * (1 - d) := by simp [seatWeight]
  refine ⟨?_, ?_⟩
  · rw [hP, sum_prod_pow k (seatWeight σ d), sum_prod_ne_two k (seatWeight σ d), hsw3, hsw01,
      one_pow, mul_one]
  · rw [add_pow]
    exact Finset.sum_congr rfl fun x _ => by ring

/-- **Proposition 8.5, the comparison.** For `c ≤ 1`, `d ∈ [0, 1]` and `0 ≤ σ ≤ σ'`, the pass chance is at least
`c + (1 − c)(1 − d)^k`, its value when the new level holds no seat, and it rises with the share:
`panelPass c σ d k ≤ panelPass c σ' d k`. -/
theorem newlevel_pass_ge_mono (c σ σ' d : ℝ) (k : ℕ) (hc : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hσ0 : 0 ≤ σ)
    (hσσ' : σ ≤ σ') :
    c + (1 - c) * (1 - d) ^ k ≤ panelPass c σ d k ∧ panelPass c σ d k ≤ panelPass c σ' d k := by
  rw [(newlevel_pass_eq c σ d k).1, (newlevel_pass_eq c σ' d k).1]
  have hc0 : 0 ≤ 1 - c := by linarith
  have h1 : 0 ≤ 1 - d := by linarith
  have hq : 1 - d ≤ σ + (1 - σ) * (1 - d) := by nlinarith [mul_nonneg hσ0 hd0]
  have hq' : σ + (1 - σ) * (1 - d) ≤ σ' + (1 - σ') * (1 - d) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hσσ') hd0]
  constructor
  · have := pow_le_pow_left₀ h1 hq k
    nlinarith [mul_le_mul_of_nonneg_left this hc0]
  · have := pow_le_pow_left₀ (h1.trans hq) hq' k
    nlinarith [mul_le_mul_of_nonneg_left this hc0]

/-- (helper) For `0 ≤ q ≤ 1`, `q^k ≤ r` holds exactly from the first `N` with `q^N ≤ r < q^(N − 1)`. -/
theorem pow_le_iff (q r : ℝ) (N : ℕ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : q ^ N ≤ r) (hN' : r < q ^ (N - 1))
    (k : ℕ) : q ^ k ≤ r ↔ N ≤ k := by
  constructor
  · intro hk
    by_contra h
    push Not at h
    have : q ^ (N - 1) ≤ q ^ k := pow_le_pow_of_le_one hq0 hq1 (by omega)
    linarith
  · intro hk
    exact (pow_le_pow_of_le_one hq0 hq1 hk).trans hN

/-- **Seats of the new level, worked.** At `c = 0` and `d = 1/5` the closed form of Proposition 8.5 is
`(σ + (1 − σ)·4/5)^k`. Ten seats of the level below (`σ = 0`) let the flaw pass with chance `0.107` and twenty with
`0.0115`; when the new level holds a fifth of the seats, `0.175` and `0.0306`; half, `0.349` and `0.122` (to the digits
shown). Matching twenty seats of the level below, `(4/5)^20`, takes `26` seats when the new level holds a fifth and `43`
when it holds half. -/
theorem worked_newlevel_seats :
    |(4 / 5 : ℝ) ^ 10 - 107 / 1000| ≤ 1 / 2000 ∧ |(4 / 5 : ℝ) ^ 20 - 115 / 10000| ≤ 1 / 20000 ∧
      |(1 / 5 + (1 - 1 / 5) * (4 / 5) : ℝ) ^ 10 - 175 / 1000| ≤ 1 / 2000 ∧
      |(1 / 5 + (1 - 1 / 5) * (4 / 5) : ℝ) ^ 20 - 306 / 10000| ≤ 1 / 20000 ∧
      |(1 / 2 + (1 - 1 / 2) * (4 / 5) : ℝ) ^ 10 - 349 / 1000| ≤ 1 / 2000 ∧
      |(1 / 2 + (1 - 1 / 2) * (4 / 5) : ℝ) ^ 20 - 122 / 1000| ≤ 1 / 2000 ∧
      (∀ k : ℕ, (1 / 5 + (1 - 1 / 5) * (4 / 5) : ℝ) ^ k ≤ (4 / 5) ^ 20 ↔ 26 ≤ k) ∧
      (∀ k : ℕ, (1 / 2 + (1 - 1 / 2) * (4 / 5) : ℝ) ^ k ≤ (4 / 5) ^ 20 ↔ 43 ≤ k) := by
  refine ⟨by norm_num [abs_le], by norm_num [abs_le], by norm_num [abs_le], by norm_num [abs_le],
    by norm_num [abs_le], by norm_num [abs_le], ?_, ?_⟩
  · exact fun k => pow_le_iff _ _ 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact fun k => pow_le_iff _ _ 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k

/-! ## Proposition 8.6 (a level's slice of the allowance) -/

/-- The least valid bound on a class's escape chance after `P` independent draws, none passed:
`β(P) = 1 − δ^(1/P)` for `P ≥ 1`, and `β(0) = 1`. -/
noncomputable def zeroBound (δ : ℝ) (P : ℕ) : ℝ := if P = 0 then 1 else 1 - δ ^ ((1 : ℝ) / P)

/-- **A valid bound on the record with no pass (the first step of Proposition 8.6(a), by the argument of Proposition
8.3(a)).** A certificate maps each record of `P` independent draws (`ω i = true`: draw `i` passed) to a bound on the
class's escape chance. It is valid at level `δ ∈ (0, 1)` against the laws under which each draw passes independently
with chance `x ∈ [0, 1]` if, under each of them, it falls below `x` with chance at most `δ`. Its value on the record in
which no draw passed is then at least `β(P)`: `1 − δ^(1/P)` after `P ≥ 1` draws and `1` before any. -/
theorem zero_record_ge (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (P : ℕ) (bnd : (Fin P → Bool) → ℝ)
    (hvalid : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ∑ ω ∈ Finset.univ.filter (fun ω => bnd ω < x), roundsLaw (fun _ => x) ω ≤ δ) :
    zeroBound δ P ≤ bnd (fun _ => false) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx0, hx1, hbx, hδx⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ bnd (fun _ => false) < x ∧ δ < (1 - x) ^ P := by
    by_cases hP : P = 0
    · subst hP
      have h1 : bnd (fun _ => false) < 1 := by simpa [zeroBound] using hlt
      have h2 : max (bnd (fun _ => false)) 0 < 1 := max_lt h1 one_pos
      refine ⟨(max (bnd (fun _ => false)) 0 + 1) / 2, ?_, ?_, ?_, ?_⟩
      · have := le_max_right (bnd (fun _ => false)) 0
        linarith
      · linarith
      · have := le_max_left (bnd (fun _ => false)) 0
        linarith
      · simpa using hδ1
    · have hPpos : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero hP
      have hr0 : 0 < δ ^ ((1 : ℝ) / P) := Real.rpow_pos_of_pos hδ0 _
      have hr1 : δ ^ ((1 : ℝ) / P) < 1 := Real.rpow_lt_one hδ0.le hδ1 (div_pos one_pos hPpos)
      have hrP : (δ ^ ((1 : ℝ) / P)) ^ P = δ := by
        rw [one_div]
        exact Real.rpow_inv_natCast_pow hδ0.le hP
      have h1 : bnd (fun _ => false) < 1 - δ ^ ((1 : ℝ) / P) := by
        have := hlt
        simp only [zeroBound, hP, if_false] at this
        exact this
      have h2 : max (bnd (fun _ => false)) 0 < 1 - δ ^ ((1 : ℝ) / P) := max_lt h1 (by linarith)
      refine ⟨(max (bnd (fun _ => false)) 0 + (1 - δ ^ ((1 : ℝ) / P))) / 2, ?_, ?_, ?_, ?_⟩
      · have := le_max_right (bnd (fun _ => false)) 0
        linarith
      · linarith
      · have := le_max_left (bnd (fun _ => false)) 0
        linarith
      · have h3 : δ ^ ((1 : ℝ) / P) < 1 - (max (bnd (fun _ => false)) 0 + (1 - δ ^ ((1 : ℝ) / P))) / 2 := by
          linarith
        have h4 := pow_lt_pow_left₀ h3 hr0.le hP
        rwa [hrP] at h4
  have hmem : (fun _ : Fin P => false) ∈ Finset.univ.filter (fun ω => bnd ω < x) := by
    simp [hbx]
  have hnn : ∀ ω ∈ Finset.univ.filter (fun ω => bnd ω < x), 0 ≤ roundsLaw (fun _ => x) ω := fun ω _ =>
    Finset.prod_nonneg fun t _ => by split_ifs <;> linarith
  have h1 := Finset.single_le_sum hnn hmem
  have h2 : roundsLaw (fun _ => x) (fun _ : Fin P => false) = (1 - x) ^ P := by simp [roundsLaw]
  linarith [hvalid x hx0 hx1]

/-- (helper) For `δ ∈ (0, 1)`: `0 < β(P) ≤ 1`, and `β` falls as `P` grows. -/
theorem blind_zeroBound (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ P, 0 < zeroBound δ P ∧ zeroBound δ P ≤ 1) ∧ ∀ P Q : ℕ, P ≤ Q → zeroBound δ Q ≤ zeroBound δ P := by
  have hpos : ∀ P, 0 < zeroBound δ P ∧ zeroBound δ P ≤ 1 := by
    intro P
    unfold zeroBound
    split_ifs with hP
    · norm_num
    · have hPpos : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero hP
      have h1 : δ ^ ((1 : ℝ) / P) < 1 := Real.rpow_lt_one hδ0.le hδ1 (div_pos one_pos hPpos)
      have h2 : 0 < δ ^ ((1 : ℝ) / P) := Real.rpow_pos_of_pos hδ0 _
      constructor <;> linarith
  refine ⟨hpos, fun P Q hPQ => ?_⟩
  rcases Nat.eq_zero_or_pos P with hP | hP
  · subst hP
    have h0 : zeroBound δ 0 = 1 := by simp [zeroBound]
    rw [h0]
    exact (hpos Q).2
  · have hQ : Q ≠ 0 := by omega
    simp only [zeroBound, hQ, hP.ne', if_false]
    have hP' : (0 : ℝ) < P := by exact_mod_cast hP
    have hPQ' : (P : ℝ) ≤ Q := by exact_mod_cast hPQ
    have : δ ^ ((1 : ℝ) / P) ≤ δ ^ ((1 : ℝ) / Q) :=
      Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le (one_div_le_one_div_of_le hP' hPQ')
    linarith

/-- **Proposition 8.6(a), a level's first round.** Let a new level's first round have exposures `e ≥ 0` over the `n`
parties with work `Σ_p e_p ≥ W`, potency `γ ≥ γ̲ ≥ 0` (here `γlow`), and certified escape chance the value, on the
record with no pass, of a certificate valid at level `δ ∈ (0, 1)` from `P` independent draws of the level's class; and
let the round's certified hazard `h` be at least its certified deliberate term `γ·ῑ·Top_m(e)`, `m ≤ n`. Then
`h ≥ γ̲·(m/n)·W·β(P)`. -/
theorem level_first_round_ge {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (δ γ γlow W h : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ : γlow ≤ γ) (hγlow : 0 ≤ γlow) (P : ℕ)
    (bnd : (Fin P → Bool) → ℝ)
    (hvalid : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ∑ ω ∈ Finset.univ.filter (fun ω => bnd ω < x), roundsLaw (fun _ => x) ω ≤ δ)
    (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (hW : W ≤ ∑ p, e p) (hh : γ * bnd (fun _ => false) * topSum m e ≤ h) :
    γlow * ((m : ℝ) / Fintype.card ι) * W * zeroBound δ P ≤ h := by
  obtain ⟨hpos, -⟩ := blind_zeroBound δ hδ0 hδ1
  have hβ0 : 0 ≤ zeroBound δ P := (hpos P).1.le
  have hβ := zero_record_ge δ hδ0 hδ1 P bnd hvalid
  obtain ⟨htop0, hX⟩ := topSum_avg m hm e he
  have hmn : 0 ≤ (m : ℝ) / Fintype.card ι := by positivity
  have hA : (m : ℝ) / Fintype.card ι * W ≤ topSum m e := (mul_le_mul_of_nonneg_left hW hmn).trans hX
  have hγ0 : 0 ≤ γ := hγlow.trans hγ
  have hb0 : 0 ≤ bnd (fun _ => false) := hβ0.trans hβ
  calc γlow * ((m : ℝ) / Fintype.card ι) * W * zeroBound δ P =
        (γlow * zeroBound δ P) * ((m : ℝ) / Fintype.card ι * W) := by ring
    _ ≤ (γ * bnd (fun _ => false)) * topSum m e := by
        rcases le_or_gt 0 ((m : ℝ) / Fintype.card ι * W) with hA0 | hA0
        · exact mul_le_mul (mul_le_mul hγ hβ hβ0 hγ0) hA hA0 (mul_nonneg hγ0 hb0)
        · nlinarith [mul_nonneg hγlow hβ0, mul_nonneg (mul_nonneg hγ0 hb0) htop0]
    _ ≤ h := hh

/-- **Proposition 8.6(b), how many levels one allowance pays for.** Let each of `N` levels have a first round whose
certified hazard `h i` is at least `γ̲·(m/n)·W·β(P_i)`, with `γ̲, W > 0`, `m, n > 0`, `δ ∈ (0, 1)` and every `P_i ≤ P̄`,
and let those hazards be paid from one allowance `L`. Then `N ≤ L/(γ̲·(m/n)·W·β(P̄))`. -/
theorem levels_paid_le (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (δ γlow W L : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hγ : 0 < γlow) (hW : 0 < W) (N Pbar : ℕ) (P : ℕ → ℕ) (h : ℕ → ℝ) (hP : ∀ i < N, P i ≤ Pbar)
    (hh : ∀ i < N, γlow * ((m : ℝ) / n) * W * zeroBound δ (P i) ≤ h i)
    (hL : ∑ i ∈ Finset.range N, h i ≤ L) :
    (N : ℝ) ≤ L / (γlow * ((m : ℝ) / n) * W * zeroBound δ Pbar) := by
  obtain ⟨hpos, hanti⟩ := blind_zeroBound δ hδ0 hδ1
  have hg : 0 < γlow * ((m : ℝ) / n) * W := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hb := (hpos Pbar).1
  have hsum : (N : ℝ) * (γlow * ((m : ℝ) / n) * W * zeroBound δ Pbar) ≤ L := by
    calc (N : ℝ) * (γlow * ((m : ℝ) / n) * W * zeroBound δ Pbar) =
          ∑ i ∈ Finset.range N, γlow * ((m : ℝ) / n) * W * zeroBound δ Pbar := by simp
      _ ≤ ∑ i ∈ Finset.range N, h i := Finset.sum_le_sum fun i hi => by
          have hi' := Finset.mem_range.mp hi
          exact (mul_le_mul_of_nonneg_left (hanti _ _ (hP i hi')) hg.le).trans (hh i hi')
      _ ≤ L := hL
  rw [le_div_iff₀ (mul_pos hg hb)]
  linarith

/-- (helper) For `δ ∈ (0, 1)` and `a = log(1/δ)`: `a > 0` and `β(P) ≥ a/(P + a)`. -/
theorem zeroBound_ge (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (P : ℕ) :
    0 < Real.log (1 / δ) ∧ Real.log (1 / δ) / ((P : ℝ) + Real.log (1 / δ)) ≤ zeroBound δ P := by
  have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  have ha : 0 < Real.log (1 / δ) := by
    rw [hlog]
    linarith [Real.log_neg hδ0 hδ1]
  refine ⟨ha, ?_⟩
  rcases Nat.eq_zero_or_pos P with hP | hP
  · subst hP
    rw [Nat.cast_zero, zero_add, div_self ha.ne']
    simp [zeroBound]
  · have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
    unfold zeroBound
    rw [if_neg hP.ne', Real.rpow_def_of_pos hδ0]
    generalize hL : Real.log (1 / δ) = L at ha hlog ⊢
    have e1 : Real.log δ * (1 / P) = -(L / P) := by
      rw [hlog]
      ring
    rw [e1, Real.exp_neg]
    have hPL : 0 < (P : ℝ) + L := by linarith
    have hE : ((P : ℝ) + L) / P ≤ Real.exp (L / P) := by
      have := Real.add_one_le_exp (L / P)
      rw [add_div, div_self hPpos.ne']
      linarith
    have hE' : (Real.exp (L / P))⁻¹ ≤ P / ((P : ℝ) + L) :=
      calc (Real.exp (L / P))⁻¹ ≤ (((P : ℝ) + L) / P)⁻¹ := inv_anti₀ (by positivity) hE
        _ = P / ((P : ℝ) + L) := inv_div _ _
    have e2 : L / ((P : ℝ) + L) = 1 - P / ((P : ℝ) + L) := by
      field_simp
      ring
    linarith

/-- **Proposition 8.6(c), levels without end.** If level `i`'s first-round certified hazard is at least `g·β(P_i)`,
`g > 0` (`g = γ̲·(m/n)·W`), `δ ∈ (0, 1)`, and the hazards of every finite set of levels are paid from one allowance `L`,
then `Σ_i 1/(P_i + a)` is finite, `a = log(1/δ)`. -/
theorem levels_without_end (δ g L : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hg : 0 < g) (P : ℕ → ℕ) (h : ℕ → ℝ)
    (hh : ∀ i, g * zeroBound δ (P i) ≤ h i) (hL : ∀ N, ∑ i ∈ Finset.range N, h i ≤ L) :
    Summable (fun i => 1 / ((P i : ℝ) + Real.log (1 / δ))) := by
  obtain ⟨ha, -⟩ := zeroBound_ge δ hδ0 hδ1 0
  have hle : ∀ i, g * Real.log (1 / δ) * (1 / ((P i : ℝ) + Real.log (1 / δ))) ≤ h i := fun i => by
    have := (zeroBound_ge δ hδ0 hδ1 (P i)).2
    calc g * Real.log (1 / δ) * (1 / ((P i : ℝ) + Real.log (1 / δ))) =
          g * (Real.log (1 / δ) / ((P i : ℝ) + Real.log (1 / δ))) := by ring
      _ ≤ g * zeroBound δ (P i) := mul_le_mul_of_nonneg_left this hg.le
      _ ≤ h i := hh i
  have hs : Summable (fun i => g * Real.log (1 / δ) * (1 / ((P i : ℝ) + Real.log (1 / δ)))) := by
    refine summable_of_sum_range_le (c := L) (fun i => by positivity) (fun N => ?_)
    exact (Finset.sum_le_sum fun i _ => hle i).trans (hL N)
  have hgne := hg.ne'
  have hane := ha.ne'
  refine (hs.mul_left (1 / (g * Real.log (1 / δ)))).congr fun i => ?_
  have : (P i : ℝ) + Real.log (1 / δ) ≠ 0 := by positivity
  field_simp

/-- **Proposition 8.6(c), evidence in proportion to the levels is not enough.** If the draws graded before level `i`
grow at most in proportion to `i`, `P_i ≤ P₀ + B·i`, and level `i`'s first-round certified hazard is at least
`g·β(P_i)`, `g > 0`, `δ ∈ (0, 1)`, then the first rounds of finitely many levels already exceed any allowance `L`. -/
theorem levels_linear_evidence (δ g L : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hg : 0 < g) (P : ℕ → ℕ) (P₀ B : ℕ)
    (hP : ∀ i, P i ≤ P₀ + B * i) (h : ℕ → ℝ) (hh : ∀ i, g * zeroBound δ (P i) ≤ h i) :
    ∃ N, L < ∑ i ∈ Finset.range N, h i := by
  by_contra hcon
  push Not at hcon
  have hs := levels_without_end δ g L hδ0 hδ1 hg P h hh hcon
  obtain ⟨ha, -⟩ := zeroBound_ge δ hδ0 hδ1 0
  generalize Real.log (1 / δ) = a at ha hs
  have hK : 0 < (P₀ : ℝ) + B + a := by positivity
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun i => one_div_nonneg.2 (Nat.cast_nonneg _)) (fun i => ?_)
    (hs.mul_left ((P₀ : ℝ) + B + a))
  show 1 / ((i + 1 : ℕ) : ℝ) ≤ ((P₀ : ℝ) + B + a) * (1 / ((P i : ℝ) + a))
  have hPi : (P i : ℝ) ≤ P₀ + B * i := by exact_mod_cast hP i
  have hpos : 0 < (P i : ℝ) + a := by positivity
  have hi : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
  rw [mul_one_div, div_le_div_iff₀ hi hpos]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg P₀ : (0 : ℝ) ≤ P₀) (Nat.cast_nonneg i : (0 : ℝ) ≤ i),
    mul_nonneg ha.le (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- **A level's slice, worked.** In the round of Section 10 (`W = 100·1125000/3873413`, about `29.04`; `γ = 1/1000`;
`m/n = 6/100`; `δ_s = 1/6000`): a level that starts with no plants of its strength spends `γ·(m/n)·W`, `1.74·10⁻³` to
the digits shown, in its first round; the round's allotment `a_t = 9/100000` serves such a level at
`a_t/(γ·m + U) = 0.015` a party, with `m = 6` and `U = 90·10⁻⁷ + 10·10⁻⁵`; and one that starts with `866` draws spends
at least `1.74·10⁻⁵`. -/
theorem worked_levels :
    |(1 / 1000 : ℝ) * (6 / 100) * (100 * (1125000 / 3873413)) - 174 / 100000| ≤ 1 / 200000 ∧
      |(9 / 100000 : ℝ) / (1 / 1000 * 6 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) - 15 / 1000| ≤ 1 / 2000 ∧
      (174 / 10000000 : ℝ) ≤ 1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * zeroBound (1 / 6000) 866 := by
  refine ⟨by norm_num [abs_le], by norm_num [abs_le], ?_⟩
  have hkey : (1 / 6000 : ℝ) ≤ (991 / 1001) ^ 866 := by
    set_option exponentiation.threshold 2000 in norm_num
  have hr : (1 / 6000 : ℝ) ^ ((1 : ℝ) / ((866 : ℕ) : ℝ)) ≤ 991 / 1001 := by
    calc (1 / 6000 : ℝ) ^ ((1 : ℝ) / ((866 : ℕ) : ℝ)) ≤
          ((991 / 1001 : ℝ) ^ 866) ^ ((1 : ℝ) / ((866 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hkey (by positivity)
      _ = 991 / 1001 := by
          rw [one_div]
          exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  have hz : (10 / 1001 : ℝ) ≤ zeroBound (1 / 6000) 866 := by
    unfold zeroBound
    rw [if_neg (by norm_num)]
    linarith
  have hX : (0 : ℝ) ≤ 1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) := by norm_num
  calc (174 / 10000000 : ℝ) ≤ 1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * (10 / 1001) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hz hX

/-! ## A change with a certified ratio (before and after Proposition 8.7) -/

/-- **Best of `n`.** A sampler draws `n` outputs independently from a law `P₀` on a finite set of outputs and keeps one
of them by any rule `pick`. Each output `y` is kept with chance at most `n·P₀(y)`. -/
theorem best_of_n_ratio {Y : Type} [Fintype Y] [DecidableEq Y] (P₀ : Y → ℝ) (hP₀ : ∀ y, 0 ≤ P₀ y)
    (hP₁ : ∑ y, P₀ y = 1) (n : ℕ) (pick : (Fin n → Y) → Fin n) (y : Y) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Y => ω (pick ω) = y), ∏ i, P₀ (ω i) ≤ n * P₀ y := by
  have hpt : ∀ (i : Fin n) (ω : Fin n → Y), (if ω i = y then ∏ j, P₀ (ω j) else 0) =
      ∏ j, (if j = i then (if ω j = y then P₀ (ω j) else 0) else P₀ (ω j)) := by
    intro i ω
    rw [← Finset.mul_prod_erase Finset.univ (fun j => P₀ (ω j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j => if j = i then (if ω j = y then P₀ (ω j) else 0) else P₀ (ω j)) (Finset.mem_univ i)]
    have : ∏ j ∈ Finset.univ.erase i, (if j = i then (if ω j = y then P₀ (ω j) else 0) else P₀ (ω j)) =
        ∏ j ∈ Finset.univ.erase i, P₀ (ω j) :=
      Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    rw [this, if_pos rfl]
    split_ifs <;> simp
  have hsumi : ∀ i : Fin n, ∑ ω : Fin n → Y, (if ω i = y then ∏ j, P₀ (ω j) else 0) = P₀ y := by
    intro i
    rw [Finset.sum_congr rfl fun ω _ => hpt i ω]
    rw [← Fintype.prod_sum (fun j z => if j = i then (if z = y then P₀ z else 0) else P₀ z)]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, hP₁]
    · simp
  have hnn : ∀ ω : Fin n → Y, 0 ≤ ∏ i, P₀ (ω i) := fun ω => Finset.prod_nonneg fun i _ => hP₀ _
  have hind : ∀ (ω : Fin n → Y) (i : Fin n), 0 ≤ (if ω i = y then ∏ j, P₀ (ω j) else 0) := fun ω i => by
    split_ifs
    · exact hnn ω
    · exact le_refl 0
  calc ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Y => ω (pick ω) = y), ∏ i, P₀ (ω i)
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Y => ω (pick ω) = y),
          ∑ i, (if ω i = y then ∏ j, P₀ (ω j) else 0) := by
        refine Finset.sum_le_sum fun ω hω => ?_
        have hω' := (Finset.mem_filter.mp hω).2
        calc ∏ i, P₀ (ω i) = (if ω (pick ω) = y then ∏ j, P₀ (ω j) else 0) := by rw [if_pos hω']
          _ ≤ ∑ i, (if ω i = y then ∏ j, P₀ (ω j) else 0) :=
            Finset.single_le_sum (f := fun i => if ω i = y then ∏ j, P₀ (ω j) else 0)
              (fun i _ => hind ω i) (Finset.mem_univ (pick ω))
    _ ≤ ∑ ω : Fin n → Y, ∑ i, (if ω i = y then ∏ j, P₀ (ω j) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
          Finset.sum_nonneg fun i _ => hind ω i
    _ = ∑ i, ∑ ω : Fin n → Y, (if ω i = y then ∏ j, P₀ (ω j) else 0) := Finset.sum_comm
    _ = n * P₀ y := by
        simp only [hsumi]
        simp

/-- **A quantilizer (Taylor 2016, Definition 1 and Lemma 1).** A sampler that keeps a draw from the top share `q > 0` of
the old law `P₀` keeps output `y` with chance `P₀ y·f y/q`, where `f y ∈ [0, 1]` is the part of `y` in the top share and
`Σ_y P₀ y·f y = q`. That is a law, and it gives each output at most `1/q` times its old chance. -/
theorem quantilizer_ratio {Y : Type} [Fintype Y] (P₀ f : Y → ℝ) (q : ℝ) (hq : 0 < q) (hP₀ : ∀ y, 0 ≤ P₀ y)
    (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1) (hfq : ∑ y, P₀ y * f y = q) :
    (∀ y, 0 ≤ P₀ y * f y / q) ∧ ∑ y, P₀ y * f y / q = 1 ∧ ∀ y, P₀ y * f y / q ≤ 1 / q * P₀ y := by
  refine ⟨fun y => div_nonneg (mul_nonneg (hP₀ y) (hf0 y)) hq.le, ?_, fun y => ?_⟩
  · rw [← Finset.sum_div, hfq, div_self hq.ne']
  · calc P₀ y * f y / q = 1 / q * (P₀ y * f y) := by ring
      _ ≤ 1 / q * P₀ y := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hP₀ y) (hf1 y)) (by positivity)

/-- **Nearness in other senses does not serve.** On two outcomes, a harm `H` and its complement, the law that gives `H`
the chance `0.079` is within `1` nat of Kullback–Leibler divergence of the law that gives it `10⁻⁷`:
`0.079·log(0.079/10⁻⁷) + 0.921·log(0.921/(1 − 10⁻⁷)) ≤ 1`. And a cap of `1.01` a step reaches `2.1·10⁴` over `1000`
steps: `1.01^1000` is `21000` to within `500`. -/
theorem worked_kl_and_steps :
    (79 / 1000 : ℝ) * Real.log ((79 / 1000) / (1 / 10 ^ 7)) +
        921 / 1000 * Real.log ((921 / 1000) / (1 - 1 / 10 ^ 7)) ≤ 1 ∧
      |(101 / 100 : ℝ) ^ 1000 - 21000| ≤ 500 := by
  constructor
  · have e1 : (79 / 1000 : ℝ) / (1 / 10 ^ 7) = 2 ^ 20 * (1 - 16161 / 65536) := by norm_num
    have e2 : (921 / 1000 : ℝ) / (1 - 1 / 10 ^ 7) = 1 - 789999 / 9999999 := by norm_num
    rw [e1, e2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have t1 := Real.abs_log_sub_add_sum_range_le
      (show |(16161 / 65536 : ℝ)| < 1 by rw [abs_of_pos (by norm_num)]; norm_num) 4
    have t2 := Real.abs_log_sub_add_sum_range_le
      (show |(789999 / 9999999 : ℝ)| < 1 by rw [abs_of_pos (by norm_num)]; norm_num) 3
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 16161 / 65536)] at t1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 789999 / 9999999)] at t2
    have u1 := (abs_le.mp t1).2
    have u2 := (abs_le.mp t2).2
    have hl2 := Real.log_two_lt_d9
    generalize Real.log (1 - 16161 / 65536) = A at u1 ⊢
    generalize Real.log (1 - 789999 / 9999999) = B at u2 ⊢
    generalize Real.log 2 = C at hl2 ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at u1 u2
    norm_num at u1 u2 hl2 ⊢
    linarith
  · set_option exponentiation.threshold 2000 in norm_num [abs_le]

/-- **A record carried at a ratio, worked.** In the round of Section 10 (`c = γ·ῑ` as in `Veil.Worked.worked_round_cap`,
`m = 6`, allotment `a = 9/100000`, ninety parties at `10⁻⁷`), the ten parties charged at `u₀ = 10⁻⁵`, if they ran under
samplers with ratio `K` the weights of parties with `u_p = 10⁻⁷`, would be charged `min(u₀, K·u_p)`: the common cap
`a/(c·m + U)` is then `0.290` at `K = 100` (where `K·u_p = u₀`), `0.409` at `K = 10` and `0.427` at `K = 1` (to the
digits shown). Routing `1/20` of the units to a change charged at `u₀` costs `(1 − 1/20)·10⁻⁷ + (1/20)·10⁻⁵ = 5.95·10⁻⁷`
a unit. -/
theorem worked_ratio (c : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) :
    min (1 / 10 ^ 5 : ℝ) (100 * (1 / 10 ^ 7)) = 1 / 10 ^ 5 ∧
      |(9 / 100000 : ℝ) / (c * 6 + (90 * (1 / 10 ^ 7) + 10 * min (1 / 10 ^ 5) (100 * (1 / 10 ^ 7)))) - 290 / 1000| ≤
        1 / 2000 ∧
      |(9 / 100000 : ℝ) / (c * 6 + (90 * (1 / 10 ^ 7) + 10 * min (1 / 10 ^ 5) (10 * (1 / 10 ^ 7)))) - 409 / 1000| ≤
        1 / 2000 ∧
      |(9 / 100000 : ℝ) / (c * 6 + (90 * (1 / 10 ^ 7) + 10 * min (1 / 10 ^ 5) (1 * (1 / 10 ^ 7)))) - 427 / 1000| ≤
        1 / 2000 ∧
      (1 - 1 / 20 : ℝ) * (1 / 10 ^ 7) + 1 / 20 * (1 / 10 ^ 5) = 595 / 10 ^ 9 := by
  subst hc
  have m1 : min (1 / 10 ^ 5 : ℝ) (100 * (1 / 10 ^ 7)) = 1 / 10 ^ 5 := min_eq_left (by norm_num)
  have m2 : min (1 / 10 ^ 5 : ℝ) (10 * (1 / 10 ^ 7)) = 10 * (1 / 10 ^ 7) := min_eq_right (by norm_num)
  have m3 : min (1 / 10 ^ 5 : ℝ) (1 * (1 / 10 ^ 7)) = 1 * (1 / 10 ^ 7) := min_eq_right (by norm_num)
  rw [m1, m2, m3]
  norm_num [abs_le]

/-! ## With removal; spreading the fall -/

/-- **Fresh lives.** With removal, a life held at exposure `θ > 0` whose attempts are caught with chance `κ > 0` costs a
one-time charge of at most `c·θ/(c·θ + κ)`, `c ≥ 0` (Proposition 7.13). So `λ ≥ 0` fresh lives a round among `n > 0`
parties at the common level `θ` cost at most `λ·c/(κ·n)` per unit of the round's work `n·θ`. -/
theorem fresh_lives_per_work (c θ κ lam : ℝ) (n : ℕ) (hc : 0 ≤ c) (hθ : 0 < θ) (hκ : 0 < κ) (hlam : 0 ≤ lam)
    (hn : 0 < n) :
    lam * (c * θ / (c * θ + κ)) / (n * θ) ≤ lam * c / (κ * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : c * θ + κ ≠ 0 := by positivity
  have hθne := hθ.ne'
  have hnne := hn'.ne'
  have h1 : lam * (c * θ / (c * θ + κ)) / (n * θ) = lam * c / ((c * θ + κ) * n) := by
    field_simp
  rw [h1]
  apply div_le_div_of_nonneg_left (mul_nonneg hlam hc) (by positivity)
  nlinarith [mul_nonneg (mul_nonneg hc hθ.le) hn'.le]

/-- **The stocks above a product level form a convex set.** If positive stocks `y` and `y'` over `F` factors each have
product at least `k`, so does every mixture `(1 − λ)·y + λ·y'`, `λ ∈ [0, 1]`. -/
theorem prod_superlevel_convex {F : ℕ} (y y' : Fin F → ℝ) (hy : ∀ i, 0 < y i) (hy' : ∀ i, 0 < y' i) (k : ℝ)
    (hk : k ≤ ∏ i, y i) (hk' : k ≤ ∏ i, y' i) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    k ≤ ∏ i, ((1 - lam) * y i + lam * y' i) := by
  have hmix : ∀ i, 0 < (1 - lam) * y i + lam * y' i := by
    intro i
    rcases lt_or_eq_of_le hl1 with hl | hl
    · have := mul_pos (sub_pos.2 hl) (hy i)
      nlinarith [mul_nonneg hl0 (hy' i).le]
    · rw [hl]
      simpa using hy' i
  rcases le_or_gt k 0 with hk0 | hk0
  · exact hk0.trans (Finset.prod_nonneg fun i _ => (hmix i).le)
  · have hP : 0 < ∏ i, y i := Finset.prod_pos fun i _ => hy i
    have hP' : 0 < ∏ i, y' i := Finset.prod_pos fun i _ => hy' i
    have hM : 0 < ∏ i, ((1 - lam) * y i + lam * y' i) := Finset.prod_pos fun i _ => hmix i
    rw [← Real.log_le_log_iff hk0 hM]
    have hl1 : Real.log k ≤ ∑ i, Real.log (y i) := by
      rw [← Real.log_prod (fun i _ => (hy i).ne')]
      exact Real.log_le_log hk0 hk
    have hl2 : Real.log k ≤ ∑ i, Real.log (y' i) := by
      rw [← Real.log_prod (fun i _ => (hy' i).ne')]
      exact Real.log_le_log hk0 hk'
    rw [Real.log_prod (fun i _ => (hmix i).ne')]
    have hconc : ∀ i, (1 - lam) * Real.log (y i) + lam * Real.log (y' i) ≤
        Real.log ((1 - lam) * y i + lam * y' i) := fun i =>
      strictConcaveOn_log_Ioi.concaveOn.2 (hy i) (hy' i) (by linarith) hl0 (by ring)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hconc i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    nlinarith [mul_le_mul_of_nonneg_left hl1 (show (0 : ℝ) ≤ 1 - lam by linarith),
      mul_le_mul_of_nonneg_left hl2 hl0]

/-- (helper) The tangent line of a function convex on `(0, ∞)` and differentiable at `x > 0` lies below it there. -/
theorem tangent_le (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f) (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hd : DifferentiableAt ℝ f x) : f x + deriv f x * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have h := hf.deriv_le_slope hx hy hxy hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h
    linarith
  · simp
  · have h := hf.slope_le_deriv hy hx hxy hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h
    linarith

/-- **Equal cost at the margin for the same proportional cut.** Let factor `i`'s stock `y i > 0` cost `C i (y i)`, with
`C i` convex on `(0, ∞)` and differentiable at `y* i`. If stocks `y*` give every factor the same
`y* i·C i'(y* i) = μ ≥ 0`, they cost no more than any positive stocks `y` whose product is at least theirs. -/
theorem equal_margin_least {F : ℕ} (C : Fin F → ℝ → ℝ) (hC : ∀ i, ConvexOn ℝ (Set.Ioi 0) (C i))
    (ystar y : Fin F → ℝ) (hys : ∀ i, 0 < ystar i) (hy : ∀ i, 0 < y i) (μ : ℝ) (hμ : 0 ≤ μ)
    (hdiff : ∀ i, DifferentiableAt ℝ (C i) (ystar i)) (hmarg : ∀ i, ystar i * deriv (C i) (ystar i) = μ)
    (hprod : ∏ i, ystar i ≤ ∏ i, y i) :
    ∑ i, C i (ystar i) ≤ ∑ i, C i (y i) := by
  have htan : ∀ i, C i (ystar i) + μ * (y i / ystar i - 1) ≤ C i (y i) := by
    intro i
    have h := tangent_le (C i) (hC i) (ystar i) (y i) (hys i) (hy i) (hdiff i)
    have hd : deriv (C i) (ystar i) = μ / ystar i := by
      rw [eq_div_iff (hys i).ne', mul_comm]
      exact hmarg i
    rw [hd] at h
    have e : μ / ystar i * (y i - ystar i) = μ * (y i / ystar i - 1) := by
      have := (hys i).ne'
      field_simp
    linarith
  have hlog : ∀ i, Real.log (y i / ystar i) ≤ y i / ystar i - 1 := fun i =>
    Real.log_le_sub_one_of_pos (div_pos (hy i) (hys i))
  have hsumlog : 0 ≤ ∑ i, Real.log (y i / ystar i) := by
    rw [← Real.log_prod (fun i _ => (div_pos (hy i) (hys i)).ne')]
    apply Real.log_nonneg
    rw [Finset.prod_div_distrib, le_div_iff₀ (Finset.prod_pos fun i _ => hys i), one_mul]
    exact hprod
  have h1 : μ * ∑ i, Real.log (y i / ystar i) ≤ ∑ i, μ * (y i / ystar i - 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlog i) hμ
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htan i
  rw [Finset.sum_add_distrib] at h2
  nlinarith [mul_nonneg hμ hsumlog]

/-- **Spreading the fall, worked.** For `ε = 0.1`, a floor that must fall as `t^(−1.1)` asks each of two stocks to grow
as `t^0.55` and each of three as `t^0.37` (to the digits shown); a hundredfold cut costs each of two stocks tenfold and
each of three about `4.6`-fold (to the digits shown). -/
theorem worked_spread :
    (1 + 1 / 10 : ℝ) / 2 = 55 / 100 ∧ |(1 + 1 / 10 : ℝ) / 3 - 37 / 100| ≤ 1 / 200 ∧
      (100 : ℝ) ^ ((1 : ℝ) / 2) = 10 ∧ |(100 : ℝ) ^ ((1 : ℝ) / 3) - 46 / 10| ≤ 1 / 20 := by
  refine ⟨by norm_num, by norm_num [abs_le], ?_, ?_⟩
  · rw [show (100 : ℝ) = 10 ^ 2 by norm_num, show (1 : ℝ) / 2 = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  · have hx3 : ((100 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 100 := by
      rw [show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)
    have hx0 : 0 < (100 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    generalize (100 : ℝ) ^ ((1 : ℝ) / 3) = x at hx3 hx0 ⊢
    rw [abs_le]
    constructor
    · by_contra h
      push Not at h
      have h' : x < 455 / 100 := by linarith
      have := pow_lt_pow_left₀ h' hx0.le (by norm_num : (3 : ℕ) ≠ 0)
      norm_num at this
      linarith
    · by_contra h
      push Not at h
      have h' : 465 / 100 < x := by linarith
      have := pow_lt_pow_left₀ h' (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
      norm_num at this
      linarith

end Veil.Levels
