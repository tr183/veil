/-
veil: the program of one round (V9). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Round.lean` repeats every statement word for word.
Parties form a finite type `ι` with `n = Fintype.card ι` members; `e p` is party `p`'s exposure in the round. With
`c = γ·ῑ` the deliberate hazard per unit of an exposure the adversary holds, `u p` party `p`'s non-deliberate hazard
per unit (from its record), and `m` the number of parties an adversary may hold, the certified hazard of `e` is
`c·Top_m(e) + Σ_p u p·e p`, and the round's allotment `a` from the ledger (V1) bounds it.
-/
import Veil.TopSum

open scoped BigOperators

namespace Veil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **V9, the certified hazard of an allocation in one round.** `c·Top_m(e) + Σ_p u p·e p`. -/
noncomputable def hazard (m : ℕ) (c : ℝ) (u e : ι → ℝ) : ℝ :=
  c * topSum m e + ∑ p, u p * e p

/-- **V9, the allocation of one unit to each party of `T`.** -/
noncomputable def ind (T : Finset ι) : ι → ℝ :=
  fun p => if p ∈ T then 1 else 0

/-- **V9, the common cap is the most every party can be served to.** Let `c > 0`, every `u p ≥ 0` and
`0 < m ≤ n`. If the common cap `θ` binds (some party demands more than `θ`) and uses the whole allotment
(`hazard (min D θ) = a`), then every allocation `e` within the allotment that serves every party to at least
`min (D p) φ` (a demand-truncated floor `φ`) has `φ ≤ θ`. -/
theorem floor_le_cap (m : ℕ) (c a θ φ : ℝ) (u D e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hθD : ∃ q, θ < D q) (hcap : hazard m c u (fun p => min (D p) θ) = a)
    (hfloor : ∀ p, min (D p) φ ≤ e p) (he : hazard m c u e ≤ a) :
    φ ≤ θ := by
  sorry

/-- **V9, at that floor the common cap is the only allocation.** Let `c > 0`, every `u p ≥ 0` and `0 < m ≤ n`, and
let the common cap `θ` use the whole allotment (`hazard (min D θ) = a`). Every allocation `e` with
`min (D p) θ ≤ e p ≤ D p` for every party and `hazard e ≤ a` is the common cap allocation `min D θ`. So among
allocations with `e ≤ D`, once the demand-truncated floor is at such a `θ`, no other allocation remains. Neither
statement shows that such a `θ` exists. -/
theorem cap_unique_at_full_floor (m : ℕ) (c a θ : ℝ) (u D e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hcap : hazard m c u (fun p => min (D p) θ) = a)
    (hlo : ∀ p, min (D p) θ ≤ e p) (hhi : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a) :
    e = fun p => min (D p) θ := by
  sorry

/-- **V9, work per unit of hazard is decided by sets (layer cake).** If every nonempty set `T` of parties has
`|T| ≤ R·hazard (ind T)`, then every allocation `z ≥ 0` has `Σ_p z p ≤ R·hazard z`. -/
theorem layer_cake (m : ℕ) (c R : ℝ) (u z : ι → ℝ)
    (hT : ∀ T : Finset ι, T.Nonempty → (T.card : ℝ) ≤ R * hazard m c u (ind T)) (hz : ∀ p, 0 ≤ z p) :
    ∑ p, z p ≤ R * hazard m c u z := by
  sorry

/-- **V9, the role lottery's bound.** Let `c > 0`, every `u p ≥ 0`, `0 < m ≤ n`, `ϖ ∈ [0, 1]`, and let `R` bound
work per unit of hazard on sets as in `layer_cake`. For every allocation `e ≥ 0` and every `φ` at most every
`e p`, the role-lottery value `ϖ·φ + ((1 − ϖ)/n)·Σ_p e p` is at most
`max (1/(c·m + Σ_p u p)) (((1 − ϖ)/n)·R)·hazard e`. -/
theorem role_lottery_bound (m : ℕ) (c R ϖ : ℝ) (u e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1)
    (hT : ∀ T : Finset ι, T.Nonempty → (T.card : ℝ) ≤ R * hazard m c u (ind T)) (he : ∀ p, 0 ≤ e p)
    (φ : ℝ) (hφ : ∀ p, φ ≤ e p) :
    ϖ * φ + (1 - ϖ) / Fintype.card ι * ∑ p, e p ≤
      max (1 / (c * m + ∑ p, u p)) ((1 - ϖ) / Fintype.card ι * R) * hazard m c u e := by
  sorry

/-- **V9, the common cap attains the first term.** Let `c > 0`, every `u p ≥ 0` and `0 < m ≤ n`. The allocation
giving every party `θ = a/(c·m + Σ_p u p)` uses the whole allotment, and its role-lottery value with floor `θ` is
`θ`, for every `ϖ`. -/
theorem role_lottery_cap_attains (m : ℕ) (c a ϖ : ℝ) (u : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) :
    hazard m c u (fun _ => a / (c * m + ∑ p, u p)) = a ∧
      ϖ * (a / (c * m + ∑ p, u p)) + (1 - ϖ) / Fintype.card ι * ∑ _p : ι, a / (c * m + ∑ p, u p) =
        a / (c * m + ∑ p, u p) := by
  sorry

/-- **V9, a set that attains the bound attains the second term.** Let `a ≥ 0`, and let a nonempty set
`T` have `hazard (ind T) > 0` and `|T| = R·hazard (ind T)`. The allocation giving each party of `T` the amount
`a/hazard (ind T)` and every other party `0` uses the whole allotment, and its role-lottery value with floor `0` is
`((1 − ϖ)/n)·R·a`. -/
theorem role_lottery_set_attains (m : ℕ) (c a ϖ R : ℝ) (u : ι → ℝ) (ha : 0 ≤ a) (T : Finset ι)
    (hT : T.Nonempty) (hpos : 0 < hazard m c u (ind T)) (hR : (T.card : ℝ) = R * hazard m c u (ind T)) :
    hazard m c u (fun p => if p ∈ T then a / hazard m c u (ind T) else 0) = a ∧
      ϖ * 0 + (1 - ϖ) / Fintype.card ι * ∑ p, (if p ∈ T then a / hazard m c u (ind T) else 0) =
        (1 - ϖ) / Fintype.card ι * R * a := by
  sorry

/-- **V9, a common cap at the allotment's edge guarantees `min (D p) (a/(c·m + Σ u))`.** Let `c > 0`, every
`u p ≥ 0` and `0 < m ≤ n`. Whatever the demands `D` (reported, unverifiable), if `θ` is a common cap within the
allotment and either it is at least every demand (no cap binds) or every larger cap exceeds the allotment, every
party `p` gets at least `min (D p) (a/(c·m + Σ_q u q))`. (Not all of the premises listed are needed.) -/
theorem cap_guarantee (m : ℕ) (c a θ : ℝ) (u D : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hθ : hazard m c u (fun p => min (D p) θ) ≤ a)
    (hmax : (∀ q, D q ≤ θ) ∨ ∀ θ' : ℝ, θ < θ' → a < hazard m c u (fun p => min (D p) θ')) (p : ι) :
    min (D p) (a / (c * m + ∑ q, u q)) ≤ min (D p) θ := by
  sorry

/-- **V9, and exactly that when the others demand at least as much.** Under the premises of `cap_guarantee`, if
every party other than `p` demands at least `a/(c·m + Σ_q u q)`, then `p` gets exactly
`min (D p) (a/(c·m + Σ_q u q))`. -/
theorem cap_guarantee_exact (m : ℕ) (c a θ : ℝ) (u D : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hθ : hazard m c u (fun p => min (D p) θ) ≤ a)
    (hmax : (∀ q, D q ≤ θ) ∨ ∀ θ' : ℝ, θ < θ' → a < hazard m c u (fun p => min (D p) θ')) (p : ι)
    (hothers : ∀ q, q ≠ p → a / (c * m + ∑ r, u r) ≤ D q) :
    min (D p) θ = min (D p) (a / (c * m + ∑ q, u q)) := by
  sorry

/-- **V9, a rule safe within the allotment.** A rule maps a profile of reported demands `D` to an allocation. It is
safe within the allotment `a` if, at every profile of nonnegative demands, it gives each party between `0` and its
demand and the allocation's hazard is at most `a`. -/
def RoundSafe (m : ℕ) (c a : ℝ) (u : ι → ℝ) (f : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ D : ι → ℝ, (∀ p, 0 ≤ D p) → (∀ p, 0 ≤ f D p ∧ f D p ≤ D p) ∧ hazard m c u (f D) ≤ a

/-- **V9, no safe rule guarantees every party more.** Let `c > 0`, every `u p ≥ 0` and `0 < m ≤ n`. For every rule
safe within the allotment and every common demand `d ≥ 0`, when every party demands `d` some party gets at most
`min d (a/(c·m + Σ_q u q))`. No anonymity is assumed. -/
theorem no_rule_beats_cap (m : ℕ) (c a : ℝ) (u : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (f : (ι → ℝ) → ι → ℝ) (hsafe : RoundSafe m c a u f) (d : ℝ) (hd : 0 ≤ d) :
    ∃ p, f (fun _ => d) p ≤ min d (a / (c * m + ∑ q, u q)) := by
  sorry

/-- **V9, a share no larger than another's guarantees nothing.** Let `c > 0`, every `u p ≥ 0` and `0 < m ≤ n`. If an
allocation `e ≥ 0` is within the allotment and gives party `p`, demanding `d ≥ 0`, no larger a share of its demand
than party `q`, demanding `M > 0`, gets of its own (`e p·M ≤ e q·d`), then `e p ≤ d·a/(c·M)`. The proportional
rule is one such: as another party's report `M` grows, `p`'s allocation tends to `0`. -/
theorem share_rule_bound (m : ℕ) (c a d M : ℝ) (u e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (he0 : ∀ p, 0 ≤ e p) (he : hazard m c u e ≤ a) (p q : ι) (hd : 0 ≤ d)
    (hM : 0 < M) (hshare : e p * M ≤ e q * d) :
    e p ≤ d * a / (c * M) := by
  sorry

/-- **V9, the highest common level with the newcomers' room.** Let `c > 0`, every `u p ≥ 0`, `u₀ ≥ 0`, `0 < m ≤ n`,
and `N > 0` (a real number) newcomers who share a room `R`, all of whom the adversary may hold at once. If the established exposures `e` and the
room are within the allotment, `c·(Top_m(e) + R) + Σ_p u p·e p + u₀·R ≤ a`, and every established party and every
newcomer's equal share `R/N` are at least `ℓ`, then `ℓ ≤ a/(c·m + Σ_p u p + N·(c + u₀))`. -/
theorem room_level (m : ℕ) (N c u₀ a ℓ R : ℝ) (u e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hu₀ : 0 ≤ u₀)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hN : 0 < N)
    (hroom : c * (topSum m e + R) + ∑ p, u p * e p + u₀ * R ≤ a) (hℓe : ∀ p, ℓ ≤ e p) (hℓR : N * ℓ ≤ R) :
    ℓ ≤ a / (c * m + ∑ p, u p + N * (c + u₀)) := by
  sorry

/-- **V9, the room's level is attained.** Under the premises on `c`, `u`, `u₀`, `m` and `N` of `room_level`, every
established party at `ℓ = a/(c·m + Σ_p u p + N·(c + u₀))` and the room `R = N·ℓ` use the whole allotment. -/
theorem room_level_attained (m : ℕ) (N c u₀ a : ℝ) (u : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hu₀ : 0 ≤ u₀)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hN : 0 < N) :
    c * (topSum m (fun _ : ι => a / (c * m + ∑ p, u p + N * (c + u₀))) +
        N * (a / (c * m + ∑ p, u p + N * (c + u₀)))) +
      ∑ p, u p * (a / (c * m + ∑ p, u p + N * (c + u₀))) +
        u₀ * (N * (a / (c * m + ∑ p, u p + N * (c + u₀)))) = a := by
  sorry

end Veil
