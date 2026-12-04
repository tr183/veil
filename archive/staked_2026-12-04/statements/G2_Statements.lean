/-
Upside study, round G2 (the author's points of 3 December 2026): statements only, written before any proof.
This file is text for the reread; it is not compiled. G2_Rules.lean repeats each statement verbatim, with its
proof, and the check script compares the two character for character (whitespace normalized).

Reading guide (G2_ROUND.md):
  lam    the chance a round that a defect which ever surfaces does so, given it has not yet (geometric);
  δ      the share of such defects allowed to surface after the deposit is released;
  H      the vesting window in rounds;
  ι, κ, u, h, ent, capN, roomN, C   as in G_Rule.lean (names, units, the desk's count, holdings, entrants,
         cap, room, coalition);
  u k    the k-th count (for instance k = 0 controlling party, 1 jurisdiction, 2 implementation);
  ρ, ι r the kinds of seat (roles, judges, beacon operators, runtime replicas) and each kind's seats;
  K, U, m, D, V   the actor's own units, the independent parties acting with it, the largest count the rule
         tolerates, the deposit, and the value a crossing captures; p the chance that a crossing's deposits
         are forfeited;
  hold j t   room roles held by entrant j in round t; qE the role-rounds of room an entrant needs to qualify;
  x t    the expected number of bad roles after round t; ξ the expected bad roles entering a round; Λ the
         chance a round that a present bad role is removed.
-/

-- (1) Vesting. A defect that surfaces at rate lam a round surfaces within H rounds with this chance.
theorem surface_within (lam : ℝ) (H : ℕ) :
    ∑ s ∈ Finset.range H, lam * (1 - lam) ^ s = 1 - (1 - lam) ^ H

-- (2) A defect released before its party leaves escapes a lock of H rounds after that with chance at most (1 - lam)^H.
theorem escape_le (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (H k : ℕ) (hk : H ≤ k) :
    (1 - lam) ^ k ≤ (1 - lam) ^ H

-- (3) A window set for the slowest rate covers every faster one.
theorem escape_anti (lam lam' : ℝ) (h0 : 0 ≤ lam) (hl : lam ≤ lam') (h1 : lam' ≤ 1) (H : ℕ) :
    (1 - lam') ^ H ≤ (1 - lam) ^ H

-- (4) The window, exactly: (1 - lam)^H ≤ δ if and only if H ≥ ln(1/δ) / (-ln(1 - lam)).
theorem vest_iff (lam δ : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (hδ : 0 < δ) (H : ℕ) :
    (1 - lam) ^ H ≤ δ ↔ Real.log (1 / δ) / (-Real.log (1 - lam)) ≤ H

-- (5) The simpler window ln(1/δ)/lam is always enough.
theorem vest_simple (lam δ : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (hδ : 0 < δ) (H : ℕ)
    (hH : Real.log (1 / δ) / lam ≤ H) :
    (1 - lam) ^ H ≤ δ

-- (6) The worked example: lam = 0.02 and δ = 0.05 need 149 rounds, and 148 are not enough.
theorem vest_example :
    ((49 : ℝ) / 50) ^ 149 ≤ 1 / 20 ∧ (1 : ℝ) / 20 < ((49 : ℝ) / 50) ^ 148

-- (7) Several counts at once. Each count k caps the established names of each of its units at cap k; a coalition
--     whose every established name lies in one of the at most m k units A k of some count k holds at most
--     Σ m k · cap k plus the room. (Parties, jurisdictions and implementations are three such counts.)
theorem multi_count_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (u : Fin n → ι → κ) (h : ι → ℕ) (ent : Finset ι) (cap : Fin n → ℕ) (roomN : ℕ)
    (hcap : ∀ k : Fin n, ∀ j : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u k i = j), h i ≤ cap k)
    (hroom : ∑ i ∈ ent, h i ≤ roomN)
    (C : Finset ι) (A : Fin n → Finset κ) (m : Fin n → ℕ) (hA : ∀ k, (A k).card ≤ m k)
    (hC : ∀ i ∈ C, i ∉ ent → ∃ k, u k i ∈ A k) :
    ∑ i ∈ C, h i ≤ ∑ k, m k * cap k + roomN

-- (8) Every kind of seat at once: Theorem 1 applied to each kind's own seats, counted by controlling party.
theorem every_kind_safe {ρ κ : Type*} {ι : ρ → Type*} [∀ r, Fintype (ι r)] [∀ r, DecidableEq (ι r)]
    [DecidableEq κ]
    (u : ∀ r, ι r → κ) (h : ∀ r, ι r → ℕ) (ent : ∀ r, Finset (ι r)) (cap room hstar : ρ → ℕ)
    (hcap : ∀ r, ∀ j : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent r ∧ u r i = j), h r i ≤ cap r)
    (hroom : ∀ r, ∑ i ∈ ent r, h r i ≤ room r)
    (C : ∀ r, Finset (ι r)) (m : ℕ) (hm : ∀ r, (((C r).filter (fun i => i ∉ ent r)).image (u r)).card ≤ m)
    (hrule : ∀ r, m * cap r + room r < hstar r) :
    ∀ r, ∑ i ∈ C r, h r i < hstar r

-- (9) A crossing needs more units than the rule tolerates: if a coalition of count M holds hstar roles or more
--     while m·capN + roomN < hstar, then M > m.
theorem crossing_count {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ) (h : ι → ℕ) (ent : Finset ι) (capN roomN hstar m : ℕ)
    (hcap : ∀ k : κ, ∑ i ∈ Finset.univ.filter (fun i => i ∉ ent ∧ u i = k), h i ≤ capN)
    (hroom : ∑ i ∈ ent, h i ≤ roomN)
    (C : Finset ι) (M : ℕ) (hM : ((C.filter (fun i => i ∉ ent)).image u).card ≤ M)
    (hcross : hstar ≤ ∑ i ∈ C, h i) (hrule : m * capN + roomN < hstar) :
    m < M

-- (10) What a crossing forfeits: an actor whose K units and U others reach a count above m, each of its units
--      having posted D, forfeited with chance p, expects to lose more than V when D > V / (p·(m - U + 1)).
theorem crossing_forfeit (K U m : ℕ) (D V p : ℝ) (hU : U ≤ m) (hp : 0 < p) (hD : 0 < D)
    (hcount : m < K + U) (hdep : V / (p * ((m : ℝ) - U + 1)) < D) :
    V < p * (K * D)

-- (11) Forfeiture uses attacks up: if each found crossing lowers the actor's wealth by at least g > 0 and its
--      wealth cannot go below 0, then n crossings need n·g ≤ W.
theorem crossings_le (W g : ℝ) (n : ℕ) (w : ℕ → ℝ) (hg : 0 < g) (h0 : w 0 = W)
    (hstep : ∀ k < n, w (k + 1) ≤ w k - g) (hnn : 0 ≤ w n) :
    (n : ℝ) * g ≤ W

-- (12) The room bounds entry: if the room holds at most R roles in each of T rounds and each of the entrants in Q
--      needs at least qE role-rounds of room within them to qualify, then |Q|·qE ≤ R·T.
theorem entry_rate {J : Type*} (Q : Finset J) (hold : J → ℕ → ℕ) (R T qE : ℕ)
    (hroom : ∀ t < T, ∑ j ∈ Q, hold j t ≤ R)
    (hrec : ∀ j ∈ Q, qE ≤ ∑ t ∈ Finset.range T, hold j t) :
    Q.card * qE ≤ R * T

-- (13) The mean number of bad roles: x(t+1) = (1 - Λ) x(t) + ξ gives x(t) = ξ/Λ + (1 - Λ)^t (x(0) - ξ/Λ).
theorem steady_mean (ξ Λ : ℝ) (hΛ : Λ ≠ 0) (x : ℕ → ℝ) (hx : ∀ t, x (t + 1) = (1 - Λ) * x t + ξ) :
    ∀ t, x t = ξ / Λ + (1 - Λ) ^ t * (x 0 - ξ / Λ)

-- (14) It never exceeds the larger of its start and ξ/Λ ...
theorem steady_le (ξ Λ : ℝ) (h0 : 0 < Λ) (h1 : Λ ≤ 1) (x : ℕ → ℝ) (hx : ∀ t, x (t + 1) = (1 - Λ) * x t + ξ) :
    ∀ t, x t ≤ max (x 0) (ξ / Λ)

-- (15) ... and tends to ξ/Λ.
theorem steady_limit (ξ Λ : ℝ) (h0 : 0 < Λ) (h1 : Λ ≤ 1) (x : ℕ → ℝ) (hx : ∀ t, x (t + 1) = (1 - Λ) * x t + ξ) :
    Filter.Tendsto x Filter.atTop (nhds (ξ / Λ))

-- (16) A target b on the mean holds exactly when Λ ≥ ξ/b.
theorem target_rate (ξ Λ b : ℝ) (hΛ : 0 < Λ) (hb : 0 < b) :
    ξ / Λ ≤ b ↔ ξ / b ≤ Λ

-- (17) Two channels of removal that act independently remove with chance between the larger and the sum.
theorem channels (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    max a b ≤ 1 - (1 - a) * (1 - b) ∧ 1 - (1 - a) * (1 - b) ≤ a + b

-- (18) The whole-party charge: a bad role whose party holds r bad roles, each found with chance lam, is removed
--      with chance 1 - (1 - lam)^r, between lam and r·lam.
theorem party_charge (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (r : ℕ) (hr : 1 ≤ r) :
    lam ≤ 1 - (1 - lam) ^ r ∧ 1 - (1 - lam) ^ r ≤ r * lam

-- (19) Re-entry: if a removed party comes back under fresh names unless recognized, with chance ℓ, it has 1/ℓ
--      lives on average.
theorem lives (ℓ : ℝ) (h0 : 0 < ℓ) (h1 : ℓ ≤ 1) :
    ∑' k : ℕ, (1 - ℓ) ^ k = 1 / ℓ
