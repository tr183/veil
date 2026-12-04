/-
veil: what checks can certify when the adversary's share is structural. PROOFS, 4 December 2026.
The definitions and statements are those of statements/Checks_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs were first written by a blind reader that saw only the statements and
their intended text, then checked here. `overshoot_example` was restated after the blind read to show that the
instance meets every premise of `overshoot_le`.
Five groups: what planted items still certify when adversarial authorizers may treat plants as they like; a panel
that finds at a threshold, under any dependence between its judges; lineages; overshoot when cost is known only after
admission; approximate mimicry. Chances are real numbers; expectations are finite sums.
-/
import Mathlib

open scoped BigOperators

namespace Veil

noncomputable section

/-- **One draw (C1).** A drawn authorizer is adversarial with chance `q' ≤ qbar` and otherwise honest. Honest, it
passes a deliberate attempt and a planted item alike with chance `θ`; adversarial, it passes every deliberate attempt
and passes a planted item with some chance `a ≥ 0` of its choosing. Its chance of passing the attempt is at most
`qbar` plus its chance of passing the plant. -/
theorem pass_le (q' qbar θ a : ℝ) (hq : q' ≤ qbar) (hq0 : 0 ≤ q') (ha : 0 ≤ a) :
    q' + (1 - q') * θ ≤ qbar + (q' * a + (1 - q') * θ) := by
  nlinarith [mul_nonneg hq0 ha]

/-- **What plants certify (C1).** Round states `ω` of a finite space have weights `P ω ≥ 0`. In state `ω` each of `k`
authorizers, drawn independently given the state, passes a deliberate attempt with chance `θr ω` and a planted item
with chance `θp ω`, with `0 ≤ θr ω ≤ qbar + θp ω` (by `pass_le`). Then all `k` pass the attempt with chance (the
left side) at most `Σ_j C(k, j)·qbar^(k − j)·π_j`, where `π_j = Σ_ω P ω·θp ω ^ j` is the chance that `j` authorizers
all pass a plant. -/
theorem plants_certify {Ω : Type*} [Fintype Ω] (P θr θp : Ω → ℝ) (qbar : ℝ) (k : ℕ)
    (hP : ∀ ω, 0 ≤ P ω) (hq : 0 ≤ qbar) (hp : ∀ ω, 0 ≤ θp ω) (hr0 : ∀ ω, 0 ≤ θr ω)
    (hr : ∀ ω, θr ω ≤ qbar + θp ω) :
    ∑ ω, P ω * θr ω ^ k ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) * ∑ ω, P ω * θp ω ^ j := by
  have h1 : ∀ ω, P ω * θr ω ^ k ≤ P ω * (qbar + θp ω) ^ k := fun ω =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr0 ω) (hr ω) k) (hP ω)
  calc ∑ ω, P ω * θr ω ^ k ≤ ∑ ω, P ω * (qbar + θp ω) ^ k := Finset.sum_le_sum fun ω _ => h1 ω
    _ = ∑ ω, ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * qbar ^ (k - j) * (P ω * θp ω ^ j) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [add_comm, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]

/-- **The pair form (C1).** Under the premises of `plants_certify` with `θr ω ≤ 1`, for every `k ≥ 2` all `k` pass
the attempt with chance at most `qbar²·Σ P + 2·qbar·π₁ + π₂`. -/
theorem plants_pair {Ω : Type*} [Fintype Ω] (P θr θp : Ω → ℝ) (qbar : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hP : ∀ ω, 0 ≤ P ω) (hq : 0 ≤ qbar) (hp : ∀ ω, 0 ≤ θp ω) (hr0 : ∀ ω, 0 ≤ θr ω) (hr1 : ∀ ω, θr ω ≤ 1)
    (hr : ∀ ω, θr ω ≤ qbar + θp ω) :
    ∑ ω, P ω * θr ω ^ k ≤
      qbar ^ 2 * ∑ ω, P ω + 2 * qbar * ∑ ω, P ω * θp ω + ∑ ω, P ω * θp ω ^ 2 := by
  have key : ∀ ω, P ω * θr ω ^ k ≤ P ω * (qbar + θp ω) ^ 2 := by
    intro ω
    apply mul_le_mul_of_nonneg_left _ (hP ω)
    calc θr ω ^ k ≤ θr ω ^ 2 := pow_le_pow_of_le_one (hr0 ω) (hr1 ω) hk
      _ ≤ (qbar + θp ω) ^ 2 := pow_le_pow_left₀ (hr0 ω) (hr ω) 2
  calc ∑ ω, P ω * θr ω ^ k ≤ ∑ ω, P ω * (qbar + θp ω) ^ 2 :=
        Finset.sum_le_sum fun ω _ => key ω
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      ring

/-- **A threshold panel under any dependence (C2).** Outcomes `ω` of a finite space have weights `P ω ≥ 0`; `X ω`
counts the judges of a panel that vote wrongly. A panel that finds when at least `τ > 0` vote wrongly finds wrongly
with chance at most `E[X]/τ`, whatever the dependence between the judges (Markov's inequality). -/
theorem panel_markov {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (X : Ω → ℕ) (τ : ℕ) (hτ : 0 < τ)
    (hP : ∀ ω, 0 ≤ P ω) :
    ∑ ω, (if τ ≤ X ω then P ω else 0) ≤ (∑ ω, P ω * (X ω : ℝ)) / τ := by
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h
  · rw [le_div_iff₀ hτ']
    have hX : (τ : ℝ) ≤ X ω := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_left hX (hP ω)
  · exact div_nonneg (mul_nonneg (hP ω) (Nat.cast_nonneg _)) hτ'.le

/-- **No routing does better than spreading (C3).** Parties `p` route their work among `L > 0` lineages,
`r p ℓ ≥ 0`. For every coalition of parties `A` there is a set `Λ` of exactly `mL ≤ L` lineages such that the work run
by `A` or on `Λ` is at least `Σ_{p∈A} E_p + (mL/L)·Σ_{p∉A} E_p`, with `E_p = Σ_ℓ r p ℓ` (multiplied through by
`L`). -/
theorem lineage_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (L mL : ℕ) (hL : 0 < L) (hmL : mL ≤ L)
    (r : ι → Fin L → ℝ) (hr : ∀ p ℓ, 0 ≤ r p ℓ) (A : Finset ι) :
    ∃ Λ : Finset (Fin L), Λ.card = mL ∧
      (L : ℝ) * ∑ p ∈ A, ∑ ℓ, r p ℓ + (mL : ℝ) * ∑ p ∈ Aᶜ, ∑ ℓ, r p ℓ ≤
        (L : ℝ) * ∑ p, ∑ ℓ, (if p ∈ A ∨ ℓ ∈ Λ then r p ℓ else 0) := by
  -- Averaging: some `m` of the elements of `s` carry at least the share `m / #s` of the total weight
  -- (drop a lightest element and induct on `#s`).
  have key : ∀ (w : Fin L → ℝ) (n : ℕ) (s : Finset (Fin L)), s.card = n → ∀ m, m ≤ n →
      ∃ Λ ⊆ s, Λ.card = m ∧ (m : ℝ) * ∑ x ∈ s, w x ≤ (n : ℝ) * ∑ x ∈ Λ, w x := by
    intro w n
    induction n with
    | zero =>
      intro s hs m hm
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    | succ n ih =>
      intro s hs m hm
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · have hne : s.Nonempty := by
          rw [← Finset.card_pos, hs]; omega
        obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image s w hne
        have hcard : (s.erase x0).card = n := by
          rw [Finset.card_erase_of_mem hx0, hs]; rfl
        obtain ⟨Λ, hsub, hΛc, hΛ⟩ := ih (s.erase x0) hcard m (by omega)
        refine ⟨Λ, hsub.trans (Finset.erase_subset _ _), hΛc, ?_⟩
        have hlow : (Λ.card : ℝ) * w x0 ≤ ∑ x ∈ Λ, w x := by
          have := Finset.card_nsmul_le_sum Λ w (w x0)
            (fun x hx => hmin x (Finset.mem_of_mem_erase (hsub hx)))
          simpa [nsmul_eq_mul] using this
        rw [hΛc] at hlow
        rw [← Finset.add_sum_erase s w hx0]
        push_cast
        nlinarith [hlow, hΛ]
      · have hm' : m = n + 1 := by omega
        subst hm'
        exact ⟨s, subset_refl _, hs, le_refl _⟩
  obtain ⟨Λ, -, hcard, hΛ⟩ :=
    key (fun ℓ => ∑ p ∈ Aᶜ, r p ℓ) L Finset.univ (by simp) mL hmL
  refine ⟨Λ, hcard, ?_⟩
  have hin : ∀ p ∈ Aᶜ, ∑ ℓ, (if p ∈ A ∨ ℓ ∈ Λ then r p ℓ else 0) = ∑ ℓ ∈ Λ, r p ℓ := by
    intro p hp
    have hp' : p ∉ A := Finset.mem_compl.mp hp
    calc ∑ ℓ, (if p ∈ A ∨ ℓ ∈ Λ then r p ℓ else 0) = ∑ ℓ, (if ℓ ∈ Λ then r p ℓ else 0) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          simp only [hp', false_or]
      _ = ∑ ℓ ∈ Λ, r p ℓ := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h1 : ∑ p, ∑ ℓ, (if p ∈ A ∨ ℓ ∈ Λ then r p ℓ else 0)
      = ∑ p ∈ A, ∑ ℓ, r p ℓ + ∑ ℓ ∈ Λ, ∑ p ∈ Aᶜ, r p ℓ := by
    rw [← Finset.sum_add_sum_compl A]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      simp [hp]
    · rw [Finset.sum_congr rfl hin, Finset.sum_comm]
  have h2 : ∑ p ∈ Aᶜ, ∑ ℓ, r p ℓ = ∑ ℓ, ∑ p ∈ Aᶜ, r p ℓ := Finset.sum_comm
  rw [h1, h2, mul_add]
  linarith

/-- **And spreading attains it (C3).** If every party's work `E p ≥ 0` is spread evenly, `E p / L` on each of the
`L > 0` lineages, the work run by a coalition `A` of parties or on any set `Λ` of at most `mL` lineages is at most
`Σ_{p∈A} E_p + (mL/L)·Σ_{p∉A} E_p` (multiplied through by `L`). -/
theorem lineage_even {ι : Type*} [Fintype ι] [DecidableEq ι] (L mL : ℕ) (hL : 0 < L)
    (E : ι → ℝ) (hE : ∀ p, 0 ≤ E p) (A : Finset ι) (Λ : Finset (Fin L)) (hΛ : Λ.card ≤ mL) :
    (L : ℝ) * ∑ p, ∑ ℓ : Fin L, (if p ∈ A ∨ ℓ ∈ Λ then E p / L else 0) ≤
      (L : ℝ) * ∑ p ∈ A, E p + (mL : ℝ) * ∑ p ∈ Aᶜ, E p := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have h1 : ∀ p ∈ A, ∑ ℓ : Fin L, (if p ∈ A ∨ ℓ ∈ Λ then E p / L else 0) = E p := by
    intro p hp
    calc ∑ ℓ : Fin L, (if p ∈ A ∨ ℓ ∈ Λ then E p / L else 0) = ∑ _ℓ : Fin L, E p / L := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          simp [hp]
      _ = (L : ℝ) * (E p / L) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = E p * (L / L) := by ring
      _ = E p := by rw [div_self hL0, mul_one]
  have h2 : ∀ p ∈ Aᶜ, ∑ ℓ : Fin L, (if p ∈ A ∨ ℓ ∈ Λ then E p / L else 0)
      = (Λ.card : ℝ) * (E p / L) := by
    intro p hp
    have hp' : p ∉ A := Finset.mem_compl.mp hp
    calc ∑ ℓ : Fin L, (if p ∈ A ∨ ℓ ∈ Λ then E p / L else 0)
          = ∑ ℓ : Fin L, (if ℓ ∈ Λ then E p / L else 0) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          simp only [hp', false_or]
      _ = ∑ _ℓ ∈ Λ, E p / L := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = (Λ.card : ℝ) * (E p / L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∑ p, ∑ ℓ : Fin L, (if p ∈ A ∨ ℓ ∈ Λ then E p / L else 0)
      = ∑ p ∈ A, E p + ∑ p ∈ Aᶜ, (Λ.card : ℝ) * (E p / L) := by
    rw [← Finset.sum_add_sum_compl A, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  have hS : 0 ≤ ∑ p ∈ Aᶜ, E p := Finset.sum_nonneg fun p _ => hE p
  have hc : (Λ.card : ℝ) ≤ mL := by exact_mod_cast hΛ
  have e : (L : ℝ) * (∑ p ∈ A, E p + ∑ p ∈ Aᶜ, (Λ.card : ℝ) * (E p / L))
      = L * ∑ p ∈ A, E p + Λ.card * ∑ p ∈ Aᶜ, E p := by
    have : ∑ p ∈ Aᶜ, (Λ.card : ℝ) * (E p / L) = (Λ.card : ℝ) / L * ∑ p ∈ Aᶜ, E p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [this]
    calc (L : ℝ) * (∑ p ∈ A, E p + (Λ.card : ℝ) / L * ∑ p ∈ Aᶜ, E p)
        = L * ∑ p ∈ A, E p + Λ.card * (∑ p ∈ Aᶜ, E p) * (L / L) := by ring
      _ = L * ∑ p ∈ A, E p + Λ.card * ∑ p ∈ Aᶜ, E p := by rw [div_self hL0, mul_one]
  rw [hsplit, e]
  nlinarith [mul_le_mul_of_nonneg_right hc hS]

/-- **Overshoot (C4).** The actions `S` admitted under one decision each reserve at least `r > 0` of its budget `B`,
together at most `B`, and each costs at most `c ≥ 0`, its cost known only after it is admitted. Together they cost at
most `(c/r)·B`. -/
theorem overshoot_le {α : Type*} (S : Finset α) (res cost : α → ℝ) (r c B : ℝ) (hr : 0 < r) (hc : 0 ≤ c)
    (hres : ∀ i ∈ S, r ≤ res i) (hB : ∑ i ∈ S, res i ≤ B) (hcost : ∀ i ∈ S, cost i ≤ c) :
    ∑ i ∈ S, cost i ≤ c / r * B := by
  have h1 : ∑ i ∈ S, cost i ≤ S.card * c := by
    have := Finset.sum_le_card_nsmul S cost c hcost
    simpa [nsmul_eq_mul] using this
  have h2 : (S.card : ℝ) * r ≤ B := by
    have := Finset.card_nsmul_le_sum S res r hres
    rw [nsmul_eq_mul] at this
    linarith
  have hrr : r / r = 1 := div_self hr.ne'
  have h4 : c / r * B - S.card * c = c / r * (B - S.card * r) + S.card * c * (r / r - 1) := by ring
  rw [hrr, sub_self, mul_zero, add_zero] at h4
  have h5 : 0 ≤ c / r * (B - S.card * r) := mul_nonneg (div_nonneg hc hr.le) (by linarith)
  linarith

/-- **The overshoot is attained (C4).** Budget `B = 2`, least reservation `r = 1`, each action costing at most
`c = 5`: two actions, each reserving `1` and costing `5`, meet every premise of `overshoot_le` and cost `10 = (5/1)·2`,
its bound. -/
theorem overshoot_example :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 5 ∧ (∀ i ∈ Finset.range 2, (1 : ℝ) ≤ (fun _ => (1 : ℝ)) i) ∧
      (∑ i ∈ Finset.range 2, (fun _ => (1 : ℝ)) i) ≤ 2 ∧ (∀ i ∈ Finset.range 2, (fun _ => (5 : ℝ)) i ≤ 5) ∧
      (∑ i ∈ Finset.range 2, (fun _ => (5 : ℝ)) i) = 5 / 1 * 2 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;> simp [Finset.sum_range_succ] <;> norm_num

/-- **Approximate mimicry (C5).** Two laws `P` and `Q` on a finite space of histories with the same total mass (an
adversarial party's and an honest one's). For every test `T` (a set of histories on which a record is flagged), the
chance that `P` is flagged exceeds the chance that `Q` is flagged by at most the total variation distance
`(Σ_ω |P ω − Q ω|)/2`. -/
theorem mimicry_tv {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) (hPQ : ∑ ω, P ω = ∑ ω, Q ω) (T : Finset Ω) :
    ∑ ω ∈ T, P ω - ∑ ω ∈ T, Q ω ≤ (∑ ω, |P ω - Q ω|) / 2 := by
  classical
  have hD : ∑ ω ∈ T, (P ω - Q ω) + ∑ ω ∈ Tᶜ, (P ω - Q ω) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, hPQ, sub_self]
  have hA : ∑ ω ∈ T, |P ω - Q ω| + ∑ ω ∈ Tᶜ, |P ω - Q ω| = ∑ ω, |P ω - Q ω| :=
    Finset.sum_add_sum_compl T _
  have h1 : ∑ ω ∈ T, (P ω - Q ω) ≤ ∑ ω ∈ T, |P ω - Q ω| :=
    Finset.sum_le_sum fun ω _ => le_abs_self _
  have h2 : -∑ ω ∈ Tᶜ, (P ω - Q ω) ≤ ∑ ω ∈ Tᶜ, |P ω - Q ω| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun ω _ => neg_le_abs _
  rw [← Finset.sum_sub_distrib]
  linarith

end

end Veil
