/-
Upside study, round G2 (the author's points of 3 December 2026), with proofs.
Statements: verbatim from G2_Statements.lean (written, then reread against the claims of G2_ROUND.md as a separate
step, before any proof); the check script compares them. fiber_bound and coalition_bound are copied verbatim from
G_Rule.lean (round 3), as helpers. Allowed axioms: propext, Classical.choice, Quot.sound.
-/
import Mathlib

namespace G2

open Finset

/-- Helper, copied from G_Rule.lean. -/
theorem fiber_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (capN : ℕ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ capN)
    (S : Finset ι) (hS : ∀ i ∈ S, i ∉ ent) :
    ∑ i ∈ S, h i ≤ (S.image u).card * capN := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image u) (g := u)
        (fun i hi => Finset.mem_image_of_mem u hi) h]
  calc ∑ j ∈ S.image u, ∑ i ∈ S with u i = j, h i
      ≤ ∑ _j ∈ S.image u, capN := by
        apply Finset.sum_le_sum
        intro j _
        calc ∑ i ∈ S with u i = j, h i
            ≤ ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = j), h i := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro i hi
                rw [Finset.mem_filter] at hi ⊢
                exact ⟨Finset.mem_univ _, hS i hi.1, hi.2⟩
              · intro i _ _
                exact Nat.zero_le _
          _ ≤ capN := hcap j
    _ = (S.image u).card * capN := by rw [Finset.sum_const, smul_eq_mul]

-- Helper, copied from G_Rule.lean (Theorem 1, the coalition bound).
theorem coalition_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (capN roomN : ℕ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ capN)
    (hroom : ∑ i ∈ ent, h i ≤ roomN)
    (C : Finset ι) (m : ℕ) (hm : ((C.filter (fun i => i ∉ ent)).image u).card ≤ m) :
    ∑ i ∈ C, h i ≤ m * capN + roomN := by
  have hsplit : ∑ i ∈ C, h i
      = ∑ i ∈ C.filter (fun i => i ∈ ent), h i + ∑ i ∈ C.filter (fun i => i ∉ ent), h i :=
    (Finset.sum_filter_add_sum_filter_not C (fun i => i ∈ ent) h).symm
  have h1 : ∑ i ∈ C.filter (fun i => i ∈ ent), h i ≤ roomN := by
    calc ∑ i ∈ C.filter (fun i => i ∈ ent), h i ≤ ∑ i ∈ ent, h i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            exact (Finset.mem_filter.mp hi).2
          · intro i _ _
            exact Nat.zero_le _
      _ ≤ roomN := hroom
  have h2 := fiber_bound u h ent capN hcap (C.filter (fun i => i ∉ ent))
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have h3 : ((C.filter (fun i => i ∉ ent)).image u).card * capN ≤ m * capN :=
    Nat.mul_le_mul_right _ hm
  calc ∑ i ∈ C, h i
      = ∑ i ∈ C.filter (fun i => i ∈ ent), h i + ∑ i ∈ C.filter (fun i => i ∉ ent), h i := hsplit
    _ ≤ roomN + m * capN := Nat.add_le_add h1 (le_trans h2 h3)
    _ = m * capN + roomN := Nat.add_comm _ _

-- (1) Vesting. A defect that surfaces at rate lam a round surfaces within H rounds with this chance.
theorem surface_within (lam : ℝ) (H : ℕ) :
    ∑ s ∈ Finset.range H, lam * (1 - lam) ^ s = 1 - (1 - lam) ^ H := by
  induction H with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

-- (2) A defect released before its party leaves escapes a lock of H rounds after that with chance at most (1 - lam)^H.
theorem escape_le (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (H k : ℕ) (hk : H ≤ k) :
    (1 - lam) ^ k ≤ (1 - lam) ^ H :=
  pow_le_pow_of_le_one (by linarith) (by linarith) hk

-- (3) A window set for the slowest rate covers every faster one.
theorem escape_anti (lam lam' : ℝ) (h0 : 0 ≤ lam) (hl : lam ≤ lam') (h1 : lam' ≤ 1) (H : ℕ) :
    (1 - lam') ^ H ≤ (1 - lam) ^ H := by
  have _unused := h0  -- the premise 0 ≤ lam is not needed; kept as stated
  exact pow_le_pow_left₀ (by linarith) (by linarith) H

-- (4) The window, exactly: (1 - lam)^H ≤ δ if and only if H ≥ ln(1/δ) / (-ln(1 - lam)).
theorem vest_iff (lam δ : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (hδ : 0 < δ) (H : ℕ) :
    (1 - lam) ^ H ≤ δ ↔ Real.log (1 / δ) / (-Real.log (1 - lam)) ≤ H := by
  have hb : 0 < 1 - lam := by linarith
  have hlog : Real.log (1 - lam) < 0 := Real.log_neg hb (by linarith)
  have hpos : 0 < -Real.log (1 - lam) := by linarith
  rw [div_le_iff₀ hpos, ← Real.log_le_log_iff (pow_pos hb H) hδ, Real.log_pow, one_div, Real.log_inv,
    mul_neg]
  constructor <;> intro hh <;> linarith

-- (5) The simpler window ln(1/δ)/lam is always enough.
theorem vest_simple (lam δ : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (hδ : 0 < δ) (H : ℕ)
    (hH : Real.log (1 / δ) / lam ≤ H) :
    (1 - lam) ^ H ≤ δ := by
  rw [vest_iff lam δ hl0 hl1 hδ H]
  have hb : 0 < 1 - lam := by linarith
  have hle : Real.log (1 - lam) ≤ (1 - lam) - 1 := Real.log_le_sub_one_of_pos hb
  have hlam : lam ≤ -Real.log (1 - lam) := by linarith
  have hposlog : 0 < -Real.log (1 - lam) := by linarith
  rw [div_le_iff₀ hposlog]
  have h2 : Real.log (1 / δ) ≤ H * lam := (div_le_iff₀ hl0).mp hH
  have h3 : (H : ℝ) * lam ≤ H * (-Real.log (1 - lam)) :=
    mul_le_mul_of_nonneg_left hlam (Nat.cast_nonneg H)
  linarith

-- (6) The worked example: lam = 0.02 and δ = 0.05 need 149 rounds, and 148 are not enough.
theorem vest_example :
    ((49 : ℝ) / 50) ^ 149 ≤ 1 / 20 ∧ (1 : ℝ) / 20 < ((49 : ℝ) / 50) ^ 148 := by
  constructor <;> norm_num

-- (7) Several counts at once. Each count k caps the established names of each of its units at cap k; a coalition
--     whose every established name lies in one of the at most m k units A k of some count k holds at most
--     Σ m k · cap k plus the room. (Parties, jurisdictions and implementations are three such counts.)
theorem multi_count_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (u : Fin n → ι → κ) (h : ι → ℕ) (ent : Finset ι) (cap : Fin n → ℕ) (roomN : ℕ)
    (hcap : ∀ k : Fin n, ∀ j : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u k i = j), h i ≤ cap k)
    (hroom : ∑ i ∈ ent, h i ≤ roomN)
    (C : Finset ι) (A : Fin n → Finset κ) (m : Fin n → ℕ) (hA : ∀ k, (A k).card ≤ m k)
    (hC : ∀ i ∈ C, i ∉ ent → ∃ k, u k i ∈ A k) :
    ∑ i ∈ C, h i ≤ ∑ k, m k * cap k + roomN := by
  classical
  have hsplit : ∑ i ∈ C, h i
      = ∑ i ∈ C.filter (fun i => i ∈ ent), h i + ∑ i ∈ C.filter (fun i => i ∉ ent), h i :=
    (Finset.sum_filter_add_sum_filter_not C (fun i => i ∈ ent) h).symm
  have h1 : ∑ i ∈ C.filter (fun i => i ∈ ent), h i ≤ roomN := by
    calc ∑ i ∈ C.filter (fun i => i ∈ ent), h i ≤ ∑ i ∈ ent, h i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            exact (Finset.mem_filter.mp hi).2
          · intro i _ _
            exact Nat.zero_le _
      _ ≤ roomN := hroom
  have hcover : ∑ i ∈ C.filter (fun i => i ∉ ent), h i
      ≤ ∑ i ∈ C.filter (fun i => i ∉ ent), ∑ k, (if u k i ∈ A k then h i else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    obtain ⟨k0, hk0⟩ := hC i hi'.1 hi'.2
    calc h i = (if u k0 i ∈ A k0 then h i else 0) := by simp [hk0]
      _ ≤ ∑ k, (if u k i ∈ A k then h i else 0) :=
          Finset.single_le_sum (f := fun k => if u k i ∈ A k then h i else 0)
            (fun k _ => Nat.zero_le _) (Finset.mem_univ k0)
  have hswap : ∑ i ∈ C.filter (fun i => i ∉ ent), ∑ k, (if u k i ∈ A k then h i else 0)
      = ∑ k, ∑ i ∈ (C.filter (fun i => i ∉ ent)).filter (fun i => u k i ∈ A k), h i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    exact (Finset.sum_filter _ _).symm
  have hper : ∀ k, ∑ i ∈ (C.filter (fun i => i ∉ ent)).filter (fun i => u k i ∈ A k), h i ≤ m k * cap k := by
    intro k
    have hS : ∀ i ∈ (C.filter (fun i => i ∉ ent)).filter (fun i => u k i ∈ A k), i ∉ ent := by
      intro i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hfb := fiber_bound (u k) h ent (cap k) (hcap k)
      ((C.filter (fun i => i ∉ ent)).filter (fun i => u k i ∈ A k)) hS
    have himg : (((C.filter (fun i => i ∉ ent)).filter (fun i => u k i ∈ A k)).image (u k)).card
        ≤ (A k).card := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hi).2
    calc ∑ i ∈ (C.filter (fun i => i ∉ ent)).filter (fun i => u k i ∈ A k), h i
        ≤ (((C.filter (fun i => i ∉ ent)).filter (fun i => u k i ∈ A k)).image (u k)).card * cap k := hfb
      _ ≤ (A k).card * cap k := Nat.mul_le_mul_right _ himg
      _ ≤ m k * cap k := Nat.mul_le_mul_right _ (hA k)
  have h2 : ∑ i ∈ C.filter (fun i => i ∉ ent), h i ≤ ∑ k, m k * cap k := by
    calc ∑ i ∈ C.filter (fun i => i ∉ ent), h i
        ≤ ∑ i ∈ C.filter (fun i => i ∉ ent), ∑ k, (if u k i ∈ A k then h i else 0) := hcover
      _ = ∑ k, ∑ i ∈ (C.filter (fun i => i ∉ ent)).filter (fun i => u k i ∈ A k), h i := hswap
      _ ≤ ∑ k, m k * cap k := Finset.sum_le_sum (fun k _ => hper k)
  calc ∑ i ∈ C, h i
      = ∑ i ∈ C.filter (fun i => i ∈ ent), h i + ∑ i ∈ C.filter (fun i => i ∉ ent), h i := hsplit
    _ ≤ roomN + ∑ k, m k * cap k := Nat.add_le_add h1 h2
    _ = ∑ k, m k * cap k + roomN := Nat.add_comm _ _

-- (8) Every kind of seat at once: Theorem 1 applied to each kind's own seats, counted by controlling party.
theorem every_kind_safe {ρ κ : Type*} {ι : ρ → Type*} [∀ r, Fintype (ι r)] [∀ r, DecidableEq (ι r)]
    [DecidableEq κ]
    (u : ∀ r, ι r → κ) (h : ∀ r, ι r → ℕ) (ent : ∀ r, Finset (ι r)) (cap room hstar : ρ → ℕ)
    (hcap : ∀ r, ∀ j : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent r ∧ u r i = j), h r i ≤ cap r)
    (hroom : ∀ r, ∑ i ∈ ent r, h r i ≤ room r)
    (C : ∀ r, Finset (ι r)) (m : ℕ) (hm : ∀ r, (((C r).filter (fun i => i ∉ ent r)).image (u r)).card ≤ m)
    (hrule : ∀ r, m * cap r + room r < hstar r) :
    ∀ r, ∑ i ∈ C r, h r i < hstar r := by
  intro r
  exact lt_of_le_of_lt
    (coalition_bound (u r) (h r) (ent r) (cap r) (room r) (hcap r) (hroom r) (C r) m (hm r)) (hrule r)

-- (9) A crossing needs more units than the rule tolerates: if a coalition of count M holds hstar roles or more
--     while m·capN + roomN < hstar, then M > m.
theorem crossing_count {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (capN roomN hstar m : ℕ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ capN)
    (hroom : ∑ i ∈ ent, h i ≤ roomN)
    (C : Finset ι) (M : ℕ) (hM : ((C.filter (fun i => i ∉ ent)).image u).card ≤ M)
    (hcross : hstar ≤ ∑ i ∈ C, h i) (hrule : m * capN + roomN < hstar) :
    m < M := by
  have hb := coalition_bound u h ent capN roomN hcap hroom C M hM
  have h1 : m * capN + roomN < M * capN + roomN := lt_of_lt_of_le hrule (le_trans hcross hb)
  have h2 : m * capN < M * capN := Nat.lt_of_add_lt_add_right h1
  exact Nat.lt_of_mul_lt_mul_right h2

-- (10) What a crossing forfeits: an actor whose K units and U others reach a count above m, each of its units
--      having posted D, forfeited with chance p, expects to lose more than V when D > V / (p·(m - U + 1)).
theorem crossing_forfeit (K U m : ℕ) (D V p : ℝ) (hU : U ≤ m) (hp : 0 < p) (hD : 0 < D)
    (hcount : m < K + U) (hdep : V / (p * ((m : ℝ) - U + 1)) < D) :
    V < p * (K * D) := by
  have hUr : (U : ℝ) ≤ m := Nat.cast_le.mpr hU
  have hpos : 0 < p * ((m : ℝ) - U + 1) := mul_pos hp (by linarith)
  have h1 : V < D * (p * ((m : ℝ) - U + 1)) := (div_lt_iff₀ hpos).mp hdep
  have hK : (m : ℝ) - U + 1 ≤ K := by
    have hc : m + 1 ≤ K + U := hcount
    have hc' : ((m + 1 : ℕ) : ℝ) ≤ ((K + U : ℕ) : ℝ) := Nat.cast_le.mpr hc
    push_cast at hc'
    linarith
  calc V < D * (p * ((m : ℝ) - U + 1)) := h1
    _ = (p * D) * ((m : ℝ) - U + 1) := by ring
    _ ≤ (p * D) * K := mul_le_mul_of_nonneg_left hK (mul_pos hp hD).le
    _ = p * (K * D) := by ring

-- (11) Forfeiture uses attacks up: if each found crossing lowers the actor's wealth by at least g > 0 and its
--      wealth cannot go below 0, then n crossings need n·g ≤ W.
theorem crossings_le (W g : ℝ) (n : ℕ) (w : ℕ → ℝ) (hg : 0 < g) (h0 : w 0 = W)
    (hstep : ∀ k < n, w (k + 1) ≤ w k - g) (hnn : 0 ≤ w n) :
    (n : ℝ) * g ≤ W := by
  have _unused := hg  -- the premise 0 < g is not needed; kept as stated
  have key : ∀ k, k ≤ n → w k ≤ W - k * g := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [h0]
    | succ j ih =>
      intro hj
      have hj' : j < n := hj
      have hs := hstep j hj'
      have hi := ih (le_of_lt hj')
      push_cast
      linarith
  have hn := key n le_rfl
  linarith

-- (12) The room bounds entry: if the room holds at most R roles in each of T rounds and each of the entrants in Q
--      needs at least qE role-rounds of room within them to qualify, then |Q|·qE ≤ R·T.
theorem entry_rate {J : Type*} (Q : Finset J) (hold : J → ℕ → ℕ) (R T qE : ℕ)
    (hroom : ∀ t < T, ∑ j ∈ Q, hold j t ≤ R)
    (hrec : ∀ j ∈ Q, qE ≤ ∑ t ∈ Finset.range T, hold j t) :
    Q.card * qE ≤ R * T := by
  calc Q.card * qE = ∑ j ∈ Q, qE := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ Q, ∑ t ∈ Finset.range T, hold j t := Finset.sum_le_sum hrec
    _ = ∑ t ∈ Finset.range T, ∑ j ∈ Q, hold j t := Finset.sum_comm
    _ ≤ ∑ t ∈ Finset.range T, R := Finset.sum_le_sum (fun t ht => hroom t (Finset.mem_range.mp ht))
    _ = R * T := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]

-- (13) The mean number of bad roles: x(t+1) = (1 - Λ) x(t) + ξ gives x(t) = ξ/Λ + (1 - Λ)^t (x(0) - ξ/Λ).
theorem steady_mean (ξ Λ : ℝ) (hΛ : Λ ≠ 0) (x : ℕ → ℝ) (hx : ∀ t, x (t + 1) = (1 - Λ) * x t + ξ) :
    ∀ t, x t = ξ / Λ + (1 - Λ) ^ t * (x 0 - ξ / Λ) := by
  intro t
  induction t with
  | zero => ring
  | succ n ih =>
    rw [hx n, ih, pow_succ]
    field_simp
    ring

-- (14) It never exceeds the larger of its start and ξ/Λ ...
theorem steady_le (ξ Λ : ℝ) (h0 : 0 < Λ) (h1 : Λ ≤ 1) (x : ℕ → ℝ) (hx : ∀ t, x (t + 1) = (1 - Λ) * x t + ξ) :
    ∀ t, x t ≤ max (x 0) (ξ / Λ) := by
  intro t
  have hm := steady_mean ξ Λ h0.ne' x hx t
  have hr0 : 0 ≤ 1 - Λ := by linarith
  have hr1 : 1 - Λ ≤ 1 := by linarith
  have hp0 : 0 ≤ (1 - Λ) ^ t := pow_nonneg hr0 t
  have hp1 : (1 - Λ) ^ t ≤ 1 := pow_le_one₀ hr0 hr1
  rw [hm]
  rcases le_total (ξ / Λ) (x 0) with hle | hle
  · have hd : 0 ≤ x 0 - ξ / Λ := sub_nonneg.mpr hle
    have hq : (1 - Λ) ^ t * (x 0 - ξ / Λ) ≤ x 0 - ξ / Λ := by nlinarith
    exact le_trans (by linarith) (le_max_left _ _)
  · have hd : x 0 - ξ / Λ ≤ 0 := sub_nonpos.mpr hle
    have hq : (1 - Λ) ^ t * (x 0 - ξ / Λ) ≤ 0 := by nlinarith
    exact le_trans (by linarith) (le_max_right _ _)

-- (15) ... and tends to ξ/Λ.
theorem steady_limit (ξ Λ : ℝ) (h0 : 0 < Λ) (h1 : Λ ≤ 1) (x : ℕ → ℝ) (hx : ∀ t, x (t + 1) = (1 - Λ) * x t + ξ) :
    Filter.Tendsto x Filter.atTop (nhds (ξ / Λ)) := by
  have hr0 : 0 ≤ 1 - Λ := by linarith
  have hr1 : 1 - Λ < 1 := by linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have h2 : Filter.Tendsto (fun t : ℕ => ξ / Λ + (1 - Λ) ^ t * (x 0 - ξ / Λ)) Filter.atTop
      (nhds (ξ / Λ + 0 * (x 0 - ξ / Λ))) :=
    tendsto_const_nhds.add (hpow.mul_const _)
  rw [zero_mul, add_zero] at h2
  exact h2.congr (fun t => (steady_mean ξ Λ h0.ne' x hx t).symm)

-- (16) A target b on the mean holds exactly when Λ ≥ ξ/b.
theorem target_rate (ξ Λ b : ℝ) (hΛ : 0 < Λ) (hb : 0 < b) :
    ξ / Λ ≤ b ↔ ξ / b ≤ Λ := by
  rw [div_le_iff₀ hΛ, div_le_iff₀ hb, mul_comm]

-- (17) Two channels of removal that act independently remove with chance between the larger and the sum.
theorem channels (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    max a b ≤ 1 - (1 - a) * (1 - b) ∧ 1 - (1 - a) * (1 - b) ≤ a + b := by
  constructor
  · apply max_le
    · nlinarith [mul_nonneg hb0 (sub_nonneg.mpr ha1)]
    · nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hb1)]
  · nlinarith [mul_nonneg ha0 hb0]

-- (18) The whole-party charge: a bad role whose party holds r bad roles, each found with chance lam, is removed
--      with chance 1 - (1 - lam)^r, between lam and r·lam.
theorem party_charge (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (r : ℕ) (hr : 1 ≤ r) :
    lam ≤ 1 - (1 - lam) ^ r ∧ 1 - (1 - lam) ^ r ≤ r * lam := by
  constructor
  · have hh : (1 - lam) ^ r ≤ (1 - lam) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) hr
    rw [pow_one] at hh
    linarith
  · have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -lam by linarith) r
    have e1 : (1 : ℝ) + r * -lam = 1 - r * lam := by ring
    have e2 : (1 : ℝ) + -lam = 1 - lam := by ring
    rw [e1, e2] at hb
    linarith

-- (19) Re-entry: if a removed party comes back under fresh names unless recognized, with chance ℓ, it has 1/ℓ
--      lives on average.
theorem lives (ℓ : ℝ) (h0 : 0 < ℓ) (h1 : ℓ ≤ 1) :
    ∑' k : ℕ, (1 - ℓ) ^ k = 1 / ℓ := by
  rw [tsum_geometric_of_lt_one (by linarith) (by linarith), sub_sub_cancel, one_div]

end G2

#print axioms G2.surface_within
#print axioms G2.escape_le
#print axioms G2.escape_anti
#print axioms G2.vest_iff
#print axioms G2.vest_simple
#print axioms G2.vest_example
#print axioms G2.multi_count_bound
#print axioms G2.every_kind_safe
#print axioms G2.crossing_count
#print axioms G2.crossing_forfeit
#print axioms G2.crossings_le
#print axioms G2.entry_rate
#print axioms G2.steady_mean
#print axioms G2.steady_le
#print axioms G2.steady_limit
#print axioms G2.target_rate
#print axioms G2.channels
#print axioms G2.party_charge
#print axioms G2.lives
