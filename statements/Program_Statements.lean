/-
veil: the round's program, completed (Section 10 and supplement Section S2). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Program.lean` repeats every definition and statement word for word.
The model is `Veil.Round`'s: parties form a finite type `ι` with `n = Fintype.card ι` members; `e p` is party `p`'s
exposure in one round; with `c = γ·ῑ`, `u p` party `p`'s non-deliberate hazard per unit, and `m` the number of parties
an adversary may hold, the certified hazard of `e` is `hazard m c u e = c·Top_m(e) + Σ_p u p·e p`, and the round's
allotment `a` bounds it. `Veil.Round` proves that the common cap is the most every party can be served to and, at that
floor, the only allocation; the role lottery's bound and its attainment; the cap rule's guarantee; and the room's level.
This file adds what those statements leave out: that the tight cap exists and is the largest; that the common cap is the
unique leximin-optimal allocation; the sets of best records and the closed form of the price of the floor, with
uniqueness above it; that no party gains useful work by misstating its own demand; the room's exchange and displacement;
the round with removal; and the interval of weights of supplement Section S2.
-/
import Veil.Round

open scoped BigOperators

namespace Veil.Program

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The hazard of one unit to each party of a set (Proposition 10.2).** For `m ≤ n`, giving one unit to each party
of `T` and none to the others has `Top_m = min m |T|`, so its certified hazard is `c·min m |T| + Σ_{p ∈ T} u p`. -/
theorem hazard_ind (m : ℕ) (c : ℝ) (u : ι → ℝ) (T : Finset ι) (hm : m ≤ Fintype.card ι) :
    hazard m c u (ind T) = c * ((min m T.card : ℕ) : ℝ) + ∑ p ∈ T, u p := by
  sorry

/-- **The best sets are those of the best records (Proposition 10.2).** If no party of `S` has a larger
non-deliberate hazard than any party outside `S`, then every set `T` of as many parties has at least the hazard of
one unit each that `S` has. So the most work per unit of hazard over sets, `R* = max_k k/(c·min(m, k) + U_(k))` with
`U_(k)` the sum of the `k` smallest `u p`, is attained by the parties with the `k*` best records for some `k*`. -/
theorem best_set_by_record (m : ℕ) (c : ℝ) (u : ι → ℝ) (S T : Finset ι)
    (hS : ∀ p ∈ S, ∀ q ∉ S, u p ≤ u q) (hcard : T.card = S.card) :
    hazard m c u (ind S) ≤ hazard m c u (ind T) := by
  sorry

/-- **The tight cap exists and is the largest (Proposition 10.1).** Let `c > 0`, every `u p ≥ 0`, `0 < m ≤ n`, every
demand `D p ≥ 0` and the allotment `a ≥ 0`. Some cap `θ ≥ 0` is within the allotment (`hazard (min D θ) ≤ a`) and is
tight: either it is at least every demand (demand does not bind) or it uses the whole allotment. It is the largest:
every cap `θ'` within the allotment gives every party at most what `θ` gives it. -/
theorem cap_exists (m : ℕ) (c a : ℝ) (u D : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hD : ∀ p, 0 ≤ D p) (ha : 0 ≤ a) :
    ∃ θ : ℝ, 0 ≤ θ ∧ hazard m c u (fun p => min (D p) θ) ≤ a ∧
      ((∀ q, D q ≤ θ) ∨ hazard m c u (fun p => min (D p) θ) = a) ∧
      ∀ θ' : ℝ, hazard m c u (fun p => min (D p) θ') ≤ a → ∀ p, min (D p) θ' ≤ min (D p) θ := by
  sorry

/-- The exposures of an allocation as a list sorted from the least up: the order in which leximin compares two
allocations (the least exposures first, then the next least, and so on). -/
noncomputable def sortedValues (e : ι → ℝ) : List ℝ :=
  (Finset.univ.val.map e).sort (· ≤ ·)

/-- **The common cap is the unique leximin-optimal allocation (Proposition 10.1).** Let `c > 0`, every `u p ≥ 0` and
`0 < m ≤ n`, and let the cap `θ` be tight: either at least every demand, or using the whole allotment
(`hazard (min D θ) = a`). Every other allocation `e` with `0 ≤ e ≤ D` within the allotment is leximin-worse: its
exposures, sorted from the least up, are lexicographically smaller than those of `min D θ`. -/
theorem cap_leximin (m : ℕ) (c a θ : ℝ) (u D e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι)
    (htight : (∀ q, D q ≤ θ) ∨ hazard m c u (fun p => min (D p) θ) = a)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a)
    (hne : e ≠ fun p => min (D p) θ) :
    List.Lex (· < ·) (sortedValues e) (sortedValues (fun p => min (D p) θ)) := by
  sorry

/-- **The price of the floor in closed form (Proposition 10.2).** Write `U = Σ_p u p` and let `R` be the most work per
unit of hazard over sets (`R*`). The set of all `n` parties has work `n` for hazard `c·m + U`, so
`n ≤ R·(c·m + U)`. With `n > 0`, `c > 0`, `m > 0` and `U ≥ 0`, the critical weight `ϖ* = 1 − n/((c·m + U)·R)` lies
in `[0, 1)`, and the common cap's term `1/(c·m + U)` is at least the best set's term `((1 − ϖ)/n)·R` exactly when
`ϖ ≥ ϖ*`. -/
theorem price_of_floor (n c m U R ϖ : ℝ) (hn : 0 < n) (hc : 0 < c) (hm : 0 < m) (hU : 0 ≤ U)
    (hR : n ≤ R * (c * m + U)) :
    0 ≤ 1 - n / ((c * m + U) * R) ∧ 1 - n / ((c * m + U) * R) < 1 ∧
      ((1 - ϖ) / n * R ≤ 1 / (c * m + U) ↔ 1 - n / ((c * m + U) * R) ≤ ϖ) := by
  sorry

/-- **Above the critical weight the common cap is the only optimum (Proposition 10.2).** Demand does not bind. Let
`c > 0`, every `u p ≥ 0`, `0 < m ≤ n`, `ϖ ∈ [0, 1]`, let `R` bound work per unit of hazard on sets as in
`layer_cake`, and let `ϖ` lie strictly above the critical weight: `((1 − ϖ)/n)·R < 1/(c·m + U)`. If an allocation
`e ≥ 0` within the allotment, with a floor `φ` at most every `e p`, has role-lottery value
`ϖ·φ + ((1 − ϖ)/n)·Σ_p e p` at least the common cap's value `a/(c·m + U)`, then `e` gives every party exactly
`a/(c·m + U)`. -/
theorem lottery_cap_unique (m : ℕ) (c a R ϖ φ : ℝ) (u e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1)
    (hT : ∀ T : Finset ι, T.Nonempty → (T.card : ℝ) ≤ R * hazard m c u (ind T))
    (hcrit : (1 - ϖ) / Fintype.card ι * R < 1 / (c * m + ∑ p, u p))
    (he0 : ∀ p, 0 ≤ e p) (he : hazard m c u e ≤ a) (hφ : ∀ p, φ ≤ e p)
    (hval : a / (c * m + ∑ p, u p) ≤ ϖ * φ + (1 - ϖ) / Fintype.card ι * ∑ p, e p) :
    e = fun _ => a / (c * m + ∑ p, u p) := by
  sorry

/-- **No party gains useful work by misstating its own demand (Proposition 10.3(d)).** Let `c > 0`, every `u q ≥ 0`
and `0 < m ≤ n`. The others report `D` (party `p`'s own entry of `D` is replaced). Party `p`'s true demand is `d`;
reporting it, `p` is served `min d θ` under a tight cap `θ` for the reports `D` with `d` at `p`; reporting `d'`
instead, it is served `min d' θ'` under a tight cap `θ'` for the reports `D` with `d'` at `p`. (Tight: within the
allotment, and either at least every report or using the whole allotment.) The useful work it gets from the
misreport, at most its true demand, `min d (min d' θ')`, is at most what the truth gives it. -/
theorem cap_strategyproof (m : ℕ) (c a θ θ' d d' : ℝ) (u D : ι → ℝ) (p : ι) (hc : 0 < c)
    (hu : ∀ q, 0 ≤ u q) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hθ : hazard m c u (fun q => min (Function.update D p d q) θ) ≤ a)
    (hθt : (∀ q, Function.update D p d q ≤ θ) ∨
      hazard m c u (fun q => min (Function.update D p d q) θ) = a)
    (hθ' : hazard m c u (fun q => min (Function.update D p d' q) θ') ≤ a)
    (hθ't : (∀ q, Function.update D p d' q ≤ θ') ∨
      hazard m c u (fun q => min (Function.update D p d' q) θ') = a) :
    min d (min d' θ') ≤ min d θ := by
  sorry

/-- **Total work never buys the room (Proposition 10.4(a)).** Let `c ≥ 0`. Newcomers share a room `R`, all of which
the adversary may hold, so the round's hazard is `c·(Top_m(e) + R) + Σ_q u q·e q + u₀·R`. Moving `δ ≥ 0` from the
room to an established party `p` with `u p ≤ u₀` keeps total work `Σ_q e q + R` the same and does not raise the
hazard. -/
theorem room_move_le (m : ℕ) (c u₀ R δ : ℝ) (u e : ι → ℝ) (p : ι) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hup : u p ≤ u₀) :
    (∑ q, Function.update e p (e p + δ) q) + (R - δ) = (∑ q, e q) + R ∧
      c * (topSum m (Function.update e p (e p + δ)) + (R - δ)) +
          ∑ q, u q * Function.update e p (e p + δ) q + u₀ * (R - δ) ≤
        c * (topSum m e + R) + ∑ q, u q * e q + u₀ * R := by
  sorry

/-- **What a unit of room displaces (Proposition 10.4).** Demand does not bind, every established party is at a
common level and the room is `R`. If the levels `θ₁` with room `R₁` and `θ₂` with room `R₂` both use the whole
allotment `a` (`c·(Top_m(θ) + R) + Σ_p u p·θ + u₀·R = a`), with `m ≤ n` and `c·m + U > 0`, then the established work
changes by `n·(c + u₀)/(c·m + U)` per unit of room: `n·θ₁ − n·θ₂ = (n·(c + u₀)/(c·m + U))·(R₂ − R₁)`. -/
theorem room_displacement (m : ℕ) (c u₀ a θ₁ θ₂ R₁ R₂ : ℝ) (u : ι → ℝ) (hm : m ≤ Fintype.card ι)
    (hpos : 0 < c * m + ∑ p, u p)
    (h₁ : c * (topSum m (fun _ : ι => θ₁) + R₁) + ∑ p, u p * θ₁ + u₀ * R₁ = a)
    (h₂ : c * (topSum m (fun _ : ι => θ₂) + R₂) + ∑ p, u p * θ₂ + u₀ * R₂ = a) :
    (Fintype.card ι : ℝ) * θ₁ - Fintype.card ι * θ₂ =
      Fintype.card ι * (c + u₀) / (c * m + ∑ p, u p) * (R₂ - R₁) := by
  sorry

/-- **The round with removal: the highest common level (Proposition 10.5, item 1).** Parties in `B` have a trial
left; their lives are charged once, so each of them is served at most `θR`. Parties in `Fs` (past their trial caps,
and the unit of unlinked names) are charged every round: `c·Top_{min(m, |Fs|)}` of their exposures, the exposures
outside `Fs` counted as `0`. `N ≥ 0` newcomers each hold `x` of the room, at `c + u₀` per unit. Let `c > 0`,
`u₀ ≥ 0` and every `u p > 0`. If the round is within the allotment, `B` is nonempty, and every party and every
newcomer is served at least `ℓ`, then `ℓ ≤ θR` and `ℓ ≤ a/(c·min(m, |Fs|) + U + N·(c + u₀))`. -/
theorem removal_round_level (m : ℕ) (N c u₀ a ℓ x θR : ℝ) (u e : ι → ℝ) (B Fs : Finset ι) (hc : 0 < c)
    (hu : ∀ p, 0 < u p) (hu₀ : 0 ≤ u₀) (hN : 0 ≤ N) (hB : B.Nonempty) (hBθ : ∀ p ∈ B, e p ≤ θR)
    (hround : c * topSum (min m Fs.card) (fun p => if p ∈ Fs then e p else 0) + ∑ p, u p * e p +
      N * (c + u₀) * x ≤ a)
    (hℓe : ∀ p, ℓ ≤ e p) (hℓx : ℓ ≤ x) :
    ℓ ≤ θR ∧ ℓ ≤ a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ p, u p + N * (c + u₀)) := by
  sorry

/-- **And that level is attained (Proposition 10.5, item 1).** Under the premises on `c`, `u`, `u₀` and `N` of
`removal_round_level`, with `θR ≥ 0` and `a ≥ 0`: every party and every newcomer at
`ℓ = min θR (a/(c·min(m, |Fs|) + U + N·(c + u₀)))` keeps the round within the allotment (and the parties of `B` within
`θR`, since `ℓ ≤ θR`). -/
theorem removal_round_attained (m : ℕ) (N c u₀ a θR : ℝ) (u : ι → ℝ) (Fs : Finset ι) (hc : 0 < c)
    (hu : ∀ p, 0 < u p) (hu₀ : 0 ≤ u₀) (hN : 0 ≤ N) (hθR : 0 ≤ θR) (ha : 0 ≤ a) :
    c * topSum (min m Fs.card) (fun p => if p ∈ Fs then
          min θR (a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ q, u q + N * (c + u₀))) else 0) +
        ∑ p, u p * min θR (a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ q, u q + N * (c + u₀))) +
        N * (c + u₀) * min θR (a / (c * ((min m Fs.card : ℕ) : ℝ) + ∑ q, u q + N * (c + u₀))) ≤ a := by
  sorry

/-- **The weights at which an allocation is optimal reach up to `1` (Proposition S2.2).** Let `X` be a set of
allocations (the feasible ones), `F` any function of allocations (the floor) and `x` an allocation. Write
`J ϖ e = ϖ·F e + ((1 − ϖ)/n)·Σ_p e p`, the role-lottery objective of supplement Section S2. If `x` maximizes `J ϖ₀` over `X` and
has the largest floor in `X` (it maximizes `J 1`), it maximizes `J ϖ` over `X` for every `ϖ ∈ [ϖ₀, 1]`. -/
theorem weights_up_closed (X : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (ϖ₀ ϖ : ℝ)
    (h₀ : ∀ e ∈ X, ϖ₀ * F e + (1 - ϖ₀) / Fintype.card ι * ∑ p, e p ≤
      ϖ₀ * F x + (1 - ϖ₀) / Fintype.card ι * ∑ p, x p)
    (h₁ : ∀ e ∈ X, F e ≤ F x) (hϖ₀ : ϖ₀ ≤ ϖ) (hϖ₁ : ϖ ≤ 1) :
    ∀ e ∈ X, ϖ * F e + (1 - ϖ) / Fintype.card ι * ∑ p, e p ≤
      ϖ * F x + (1 - ϖ) / Fintype.card ι * ∑ p, x p := by
  sorry

/-- **The critical weight as a supremum (Proposition S2.2).** Let `x` have the largest floor in `X` and the largest
total work among the allocations of `X` with that floor (Proposition 10.1). For `ϖ ∈ [0, 1)`, `x` maximizes `J ϖ`
over `X` exactly when every allocation of `X` with a smaller floor buys at most `ϖ/(1 − ϖ)` units of per-capita work,
`(Σ_p e p − Σ_p x p)/n`, for each unit of floor it gives up. So the least such weight `ϖ*_D` has
`ϖ*_D/(1 − ϖ*_D)` equal to the supremum of those ratios (taken as `0` if negative). -/
theorem weights_ratio_iff (X : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (ϖ : ℝ) (hϖ0 : 0 ≤ ϖ)
    (hϖ1 : ϖ < 1) (hF : ∀ e ∈ X, F e ≤ F x) (htie : ∀ e ∈ X, F e = F x → ∑ p, e p ≤ ∑ p, x p) :
    (∀ e ∈ X, ϖ * F e + (1 - ϖ) / Fintype.card ι * ∑ p, e p ≤
        ϖ * F x + (1 - ϖ) / Fintype.card ι * ∑ p, x p) ↔
      ∀ e ∈ X, F e < F x → (∑ p, e p - ∑ p, x p) / Fintype.card ι ≤ ϖ / (1 - ϖ) * (F x - F e) := by
  sorry

end Veil.Program
