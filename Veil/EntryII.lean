/-
veil: gates, entry, stakes and limits, the second pass (Sections 4, 9 and 11). PROOFS, 5 December 2026.
The definitions and statements are those of statements/EntryII_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs are checked here: the word-for-word check, a build,
the axiom audit and a replay.
What the earlier modules (`Veil.Gate`, `Veil.History`, `Veil.Gates`, `Veil.Deposit`, `Veil.Boundary`, `Veil.Levers`,
`Veil.Bottleneck`, `Veil.Defenses`, `Veil.Reports`, `Veil.Limits`, `Veil.Channels`, `Veil.Incentives`) left as
arithmetic or did not state:
A. Section 4: finer observations never raise the least harm at a given service, and no signal lowers the bypass;
   the separation test of Theorem 4.1 is a finite check.
B. Section 9.1–9.2: the cap `θ(b)` derived from the per-round program; the best count without the demand bound and
   with an affordability floor; the worked instances of Proposition 9.2; the cap is flat beyond `β`; the entry example
   for every number of authorizers from four on; the bound `85.2` of Section 9.3.
C. Proposition 9.6 on a model of seats: the draw without replacement, the votes of silent seats, the recomputed
   quorum, and why framing feeds back when holds remove seats.
D. Proposition 9.7 on the law of the round in which evidence surfaces: the hidden chance and the catch chance are
   derived from a per-round surfacing chance, not assumed.
E. Section 9.4's gamble example, and the unseen route.
F. Section 11's numbers: records, insurance, capital multiples, potency, removal without the foresight premise,
   memory, cumulative exposure, evidence allocation, the repeated burden, and the coverage thresholds behind
   Appendix B; the least bound over registered rivals.
G. The items closed in the second commit: the pooled-reward optima for forty and eighty candidates, solved exactly and
   certified by a primal and a dual point (`examples/pooled_lp_exact.py`); the case of Kaufmann, Cappé and Garivier's
   lower bound that Section 11 uses, a clean record cannot certify early; and Section 4's complexity claims in a
   counting model: the reduction from 3-SAT is linear in size, a candidate gate is checked, and the polynomial case
   decided, in a number of steps bounded by a polynomial in the input's size. The model counts inspected visits and
   list lookups; the link to Turing machines and to the class NP is not formalized.
Chances in D are real numbers attached to rounds (a law on the round of surfacing); in F the probability claim on
completion is stated for any measure.
-/
import Mathlib
import Veil.Gate
import Veil.History
import Veil.Gates
import Veil.Boundary
import Veil.Levers
import Veil.Bottleneck
import Veil.Defenses
import Veil.Reports
import Veil.Limits
import Veil.Channels
import Veil.Incentives

open scoped BigOperators

namespace Veil.EntryII

noncomputable section

/-! ## A. Section 4: signals, the bypass, and the finite test -/

/-- **A finer observation does what a coarser one does (Section 4, after Proposition 4.2).** If the coarse
observation is a function `f` of the fine one, a randomized public gate on the coarse observations, run on the fine
ones through `f`, passes every route with the same chance as the coarse gate passes the route seen through `f`. So for
any useful and harmful masses, whatever a mixture of coarse gates serves and lets through, a mixture of fine gates
serves and lets through too: a better signal never raises the least harm at a given service. -/
theorem finer_passProb {O O' ι : Type} [Fintype ι] (f : O' → O) (μ : ι → ℝ) (gs : ι → O → Bool)
    (r : List (Visit O')) :
    passProb μ (fun i => gs i ∘ f) r = passProb μ gs (relabel f r) := by
  unfold passProb
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [passes_relabel]

/-- **And the masses it lets through (Section 4, after Proposition 4.2).** For any masses `w` on fine routes, the
fine mixture `gs i ∘ f` lets through exactly the mass the coarse mixture lets through on the routes seen through
`f`. -/
theorem finer_massPassed {O O' ι : Type} [Fintype ι] (f : O' → O) (routes : Finset (List (Visit O')))
    (w : List (Visit O') → ℝ) (μ : ι → ℝ) (gs : ι → O → Bool) :
    massPassed routes w μ (fun i => gs i ∘ f) = ∑ r ∈ routes, w r * passProb μ gs (relabel f r) := by
  unfold massPassed
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [finer_passProb]

/-- **No signal lowers the bypass (Section 4, after Proposition 4.2).** For any kind of observation, every randomized
public gate lets through at least the harmful mass on the routes that meet no veto-capable visit. -/
theorem bypass_floor {O ι : Type} [Fintype ι] (routes : Finset (List (Visit O))) (wH : List (Visit O) → ℝ)
    (μ : ι → ℝ) (gs : ι → O → Bool) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (hw : ∀ r ∈ routes, 0 ≤ wH r) :
    ∑ r ∈ routes.filter (fun r => vetoable r = false), wH r ≤ massPassed routes wH μ gs := by
  have h := aliasing_bound routes (fun _ => 0) wH 0 μ gs hμ0 hμ1 (fun r hr _ => by simpa using hw r hr)
  simpa using h

/-- **The test of Theorem 4.1 is a finite check (Section 4, "the polynomial case").** With every required route
kept, whether some public gate passes every required route and stops every prohibited one is decided by evaluating
the finite condition of `Veil.gate_iff`: for each prohibited route, a veto-capable visit whose observation occurs at
no veto-capable visit of a required route. The check compares pairs of visits; the time bound itself is not stated. -/
theorem separable_decide {O : Type} [DecidableEq O] (good bad : Finset (List (Visit O))) :
    decide (∀ r ∈ bad, ∃ v ∈ r, v.veto = true ∧ ¬ ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs) = true ↔
      ∃ g : O → Bool, (∀ r ∈ good, passes g r = true) ∧ (∀ r ∈ bad, passes g r = false) := by
  rw [decide_eq_true_iff, gate_iff]

/-! ## B. Sections 9.1–9.3: the deposit, the best count, entry and the incentive bound -/

/-- **The cap a deposit buys, from the per-round program (Section 9.1).** With every party at the common cap `θ`, the
adversary's `m(b) = ⌊β/b⌋₊ + ξ + 1` units and the parties' non-deliberate hazard `U ≥ 0` per unit of cap, the round's
hazard is `(γῑ·m(b) + U)·θ`. For `γῑ > 0` the largest `θ` within the allotment `a` is `a/(γῑ·m(b) + U)`, and it is
`A/(⌊β/b⌋₊ + c)` with `A = a/(γῑ)` and `c = ξ + 1 + U/(γῑ)`. -/
theorem cap_of_program (a γι U β b : ℝ) (ξ : ℕ) (hγ : 0 < γι) (hU : 0 ≤ U) :
    (γι * ((⌊β / b⌋₊ : ℝ) + ξ + 1) + U) * (a / (γι * ((⌊β / b⌋₊ : ℝ) + ξ + 1) + U)) = a ∧
      (∀ x : ℝ, (γι * ((⌊β / b⌋₊ : ℝ) + ξ + 1) + U) * x ≤ a → x ≤ a / (γι * ((⌊β / b⌋₊ : ℝ) + ξ + 1) + U)) ∧
      a / (γι * ((⌊β / b⌋₊ : ℝ) + ξ + 1) + U) = (a / γι) / ((⌊β / b⌋₊ : ℝ) + (ξ + 1 + U / γι)) := by
  have hn : (0 : ℝ) ≤ (⌊β / b⌋₊ : ℝ) + ξ := by positivity
  have hD : 0 < γι * ((⌊β / b⌋₊ : ℝ) + ξ + 1) + U := by nlinarith
  refine ⟨mul_div_cancel₀ a hD.ne', fun x hx => ?_, ?_⟩
  · rw [le_div_iff₀ hD]
    linarith
  · field_simp
    ring

/-- **The best count without the demand bound, with an affordability floor (Proposition 9.2).** Let `c ≥ 1` and
`0 ≤ ν β < A`. There is a first count `j*` at which one more front stops raising `netFree`: before it each front
raises it, from it on none does. Among the counts from any least affordable count `j₀` on, the best is `j*` if `j*`
is affordable and `j₀` otherwise, that is `max j₀ j*`. -/
theorem netFree_best_from (A c β ν : ℝ) (hc : 1 ≤ c) (hνβ : 0 ≤ ν * β) (hA : ν * β < A) :
    ∃ jstar : ℕ, (∀ j : ℕ, j < jstar → Veil.netFree A c β ν j < Veil.netFree A c β ν (j + 1)) ∧
      (∀ j : ℕ, jstar ≤ j → Veil.netFree A c β ν (j + 1) ≤ Veil.netFree A c β ν j) ∧
      ∀ j₀ j : ℕ, j₀ ≤ j → Veil.netFree A c β ν j ≤ Veil.netFree A c β ν (max j₀ jstar) := by
  obtain ⟨jstar, hup, hdown, hmax⟩ := Veil.Boundary.netFree_best_count A c β ν hc hνβ hA
  refine ⟨jstar, hup, hdown, fun j₀ j hj => ?_⟩
  rcases le_total j₀ jstar with h | h
  · rw [max_eq_right h]
    exact hmax j
  · rw [max_eq_left h]
    have hdec : ∀ d : ℕ, Veil.netFree A c β ν (j₀ + d) ≤ Veil.netFree A c β ν j₀ := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have := hdown (j₀ + d) (by omega)
        rw [← add_assoc]
        linarith
    have := hdec (j - j₀)
    rwa [Nat.add_sub_cancel' hj] at this

/-- **Proposition 9.2, the instance with no best count.** With `A = β = ν = D = 1` and `c = 2`, the net service is
`−1/((j + 1)(j + 2))` at every count, with the demand bound and without it. -/
theorem worked_net_instance (j : ℕ) :
    Veil.netAt 1 1 2 1 1 j = -1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ∧
      Veil.netFree 1 2 1 1 j = -1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  have h2 : (0 : ℝ) < (j : ℝ) + 2 := by linarith
  have hmin : min (1 : ℝ) (1 / ((j : ℝ) + 2)) = 1 / ((j : ℝ) + 2) :=
    min_eq_right ((div_le_one h2).mpr (by linarith))
  constructor
  · unfold Veil.netAt
    rw [hmin]
    field_simp
    ring
  · unfold Veil.netFree
    field_simp
    ring

/-- **Proposition 9.2, the tie with the demand bound.** With `c = 1` and `ν β = A`, a count gives net service zero
exactly when `D ≥ A/(j + 1)`, and less than zero otherwise. -/
theorem netAt_tie_iff (A dem β ν : ℝ) (hA : A = ν * β) (j : ℕ) :
    (Veil.netAt A dem 1 β ν j = 0 ↔ A / ((j : ℝ) + 1) ≤ dem) ∧ Veil.netAt A dem 1 β ν j ≤ 0 := by
  have hx : ν * (β / ((j : ℝ) + 1)) = A / ((j : ℝ) + 1) := by rw [hA, mul_div_assoc]
  unfold Veil.netAt
  rw [hx]
  constructor
  · constructor
    · intro h
      by_contra hc
      push Not at hc
      rw [min_eq_left hc.le] at h
      linarith
    · intro h
      rw [min_eq_right h]
      ring
  · linarith [min_le_right dem (A / ((j : ℝ) + 1))]

/-- **Proposition 9.2, the tie worked.** With `A = β = ν = w = 1` and `D = 1/4` the affordable counts are those from
`⌊β/w⌋₊ = 1` on, and `net(1) = −1/4`, `net(3) = 0`. -/
theorem worked_tie_instance :
    ⌊(1 : ℝ) / 1⌋₊ = 1 ∧ Veil.netAt 1 (1 / 4) 1 1 1 1 = -1 / 4 ∧ Veil.netAt 1 (1 / 4) 1 1 1 3 = 0 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · unfold Veil.netAt
    norm_num [min_def]
  · unfold Veil.netAt
    norm_num [min_def]

/-- **The cap stops growing once the fronts are gone (Section 9.1).** A deposit above the adversary's capital `β ≥ 0`
leaves it no front, `⌊β/b⌋₊ = 0`, and the cap `A/(⌊β/b⌋₊ + c)` is `A/c` whatever the deposit. -/
theorem cap_flat_beyond (A c β b : ℝ) (hβ : 0 ≤ β) (hb : β < b) :
    ⌊β / b⌋₊ = 0 ∧ A / ((⌊β / b⌋₊ : ℝ) + c) = A / c := by
  have hb0 : 0 < b := lt_of_le_of_lt hβ hb
  have h0 : ⌊β / b⌋₊ = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hb0).mpr hb)
  refine ⟨h0, ?_⟩
  rw [h0]
  simp

/-- **Above `β` a larger deposit buys nothing (Section 9.2, after Proposition 9.2).** For `ν > 0`, between two
deposits above the adversary's capital the larger has strictly smaller net service. -/
theorem net_falls_beyond (A dem c β ν b b' : ℝ) (hβ : 0 ≤ β) (hν : 0 < ν) (hb : β < b) (hbb : b < b') :
    min dem (A / ((⌊β / b'⌋₊ : ℝ) + c)) - ν * b' < min dem (A / ((⌊β / b⌋₊ : ℝ) + c)) - ν * b := by
  rw [(cap_flat_beyond A c β b hβ hb).2, (cap_flat_beyond A c β b' hβ (lt_trans hb hbb)).2]
  nlinarith

/-- **The relaxed optimum can sit above `β` (Section 9.2, after Proposition 9.2).** With `A = 4`, `c = 1`, `β = 1` and
`ν = 1/16`, the relaxed optimum `b* = (√(Aβ/ν) − β)/c` is `7`, above `β`. -/
theorem worked_relaxed_above :
    (Real.sqrt (4 * 1 / (1 / 16)) - 1) / 1 = (7 : ℝ) ∧ (1 : ℝ) < 7 := by
  have e : (4 * 1 / (1 / 16) : ℝ) = 8 ^ 2 := by norm_num
  rw [e, Real.sqrt_sq (by norm_num)]
  norm_num

/-- (helper) A count `js` before which every front raises `netFree` and at which one more does not is the best count
(`c ≥ 1`, `0 ≤ ν β < A`). -/
theorem netFree_max_of (A c β ν : ℝ) (hc : 1 ≤ c) (hνβ : 0 ≤ ν * β) (hA : ν * β < A) (js : ℕ)
    (hup : ∀ j < js, Veil.netFree A c β ν j < Veil.netFree A c β ν (j + 1))
    (hstop : Veil.netFree A c β ν (js + 1) ≤ Veil.netFree A c β ν js) :
    ∀ j, Veil.netFree A c β ν j ≤ Veil.netFree A c β ν js := by
  obtain ⟨jstar, hup', hdown, hmax⟩ := Veil.Boundary.netFree_best_count A c β ν hc hνβ hA
  have hjs : jstar = js := by
    rcases lt_trichotomy jstar js with h | h | h
    · have h1 := hdown (js - 1) (by omega)
      have h2 := hup (js - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h1 h2
      linarith
    · exact h
    · have := hup' js h
      linarith
  rw [← hjs]
  exact hmax

/-- (helper) Bounds on the relaxed optimum `(√A − √v)²/c` against an exact value `E > 0`, from bounds
`0 ≤ lo ≤ √(A v) ≤ hi`. -/
theorem relaxed_ratio (A v c E r lo hi : ℝ) (hc : 0 < c) (hE : 0 < E) (hA : 0 ≤ A) (hv : 0 ≤ v) (hlo : 0 ≤ lo)
    (hhi : lo ≤ hi) (h1 : lo ^ 2 ≤ A * v) (h2 : A * v ≤ hi ^ 2) (b1 : (r - 5 / 10 ^ 4) * c * E ≤ A - 2 * hi + v)
    (b2 : A - 2 * lo + v ≤ (r + 5 / 10 ^ 4) * c * E) :
    |(Real.sqrt A - Real.sqrt v) ^ 2 / c / E - r| ≤ 5 / 10 ^ 4 := by
  have hs : (Real.sqrt A - Real.sqrt v) ^ 2 = A - 2 * Real.sqrt (A * v) + v := by
    rw [Real.sqrt_mul hA, sub_sq, Real.sq_sqrt hA, Real.sq_sqrt hv]
    ring
  have hx1 : lo ≤ Real.sqrt (A * v) := Real.le_sqrt_of_sq_le h1
  have hx2 : Real.sqrt (A * v) ≤ hi := by
    rw [Real.sqrt_le_left]
    · exact h2
    · linarith
  rw [hs, div_div, abs_le]
  have hcE : 0 < c * E := mul_pos hc hE
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hcE]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hcE]; nlinarith

/-- **The relaxation falls short, worked (Section 9.2, `examples/deposit_checks.py`).** With `β = 1`, `A_k` the `A` of
Section 7's inputs at `k` authorizers (`a = 9·10⁻⁵`, `γ = 1/1000`), and the five pairs `(A, c, νβ)` =
`(A_2, 1, 1/10)`, `(A_3, 1, 1/10)`, `(A_3, 5, 1/10)`, `(A_3, 5, 1)`, `(20, 3, 1/2)`: the exact best net service without
the demand bound is `netFree` at the count `0`, `0`, `0`, `2`, `0`, and the relaxed optimum `(√A − √(νβ))²/c` is
`0.677`, `0.781`, `0.832`, `0.808` and `0.766` of it (each within `5·10⁻⁴`), so it falls `17%` to `32%` short. -/
theorem worked_relaxation_short :
    (∀ j, Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))) 1 1 (1 / 10) j ≤
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))) 1 1 (1 / 10) 0) ∧
      |(Real.sqrt ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))) -
          Real.sqrt (1 / 10)) ^ 2 / 1 /
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))) 1 1 (1 / 10) 0 -
        677 / 1000| ≤ 5 / 10 ^ 4 ∧
    (∀ j, Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 1 1 (1 / 10) j ≤
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 1 1 (1 / 10) 0) ∧
      |(Real.sqrt ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) -
          Real.sqrt (1 / 10)) ^ 2 / 1 /
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 1 1 (1 / 10) 0 -
        781 / 1000| ≤ 5 / 10 ^ 4 ∧
    (∀ j, Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 5 1 (1 / 10) j ≤
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 5 1 (1 / 10) 0) ∧
      |(Real.sqrt ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) -
          Real.sqrt (1 / 10)) ^ 2 / 5 /
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 5 1 (1 / 10) 0 -
        832 / 1000| ≤ 5 / 10 ^ 4 ∧
    (∀ j, Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 5 1 1 j ≤
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 5 1 1 2) ∧
      |(Real.sqrt ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) -
          Real.sqrt 1) ^ 2 / 5 /
        Veil.netFree ((9 / 100000) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3))) 5 1 1 2 -
        808 / 1000| ≤ 5 / 10 ^ 4 ∧
    (∀ j, Veil.netFree 20 3 1 (1 / 2) j ≤ Veil.netFree 20 3 1 (1 / 2) 0) ∧
      |(Real.sqrt 20 - Real.sqrt (1 / 2)) ^ 2 / 3 / Veil.netFree 20 3 1 (1 / 2) 0 - 766 / 1000| ≤ 5 / 10 ^ 4 := by
  refine ⟨netFree_max_of _ _ _ _ (by norm_num) (by norm_num) (by norm_num) 0 (fun j hj => by omega)
      (by norm_num [Veil.netFree]), ?_,
    netFree_max_of _ _ _ _ (by norm_num) (by norm_num) (by norm_num) 0 (fun j hj => by omega)
      (by norm_num [Veil.netFree]), ?_,
    netFree_max_of _ _ _ _ (by norm_num) (by norm_num) (by norm_num) 0 (fun j hj => by omega)
      (by norm_num [Veil.netFree]), ?_,
    netFree_max_of _ _ _ _ (by norm_num) (by norm_num) (by norm_num) 2
      (fun j hj => by interval_cases j <;> norm_num [Veil.netFree]) (by norm_num [Veil.netFree]), ?_,
    netFree_max_of _ _ _ _ (by norm_num) (by norm_num) (by norm_num) 0 (fun j hj => by omega)
      (by norm_num [Veil.netFree]), ?_⟩
  · exact relaxed_ratio _ _ _ _ _ (324053 / 625000) (5184849 / 10000000) (by norm_num)
      (by norm_num [Veil.netFree]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Veil.netFree]) (by norm_num [Veil.netFree])
  · exact relaxed_ratio _ _ _ _ _ (2032547 / 2500000) (8130189 / 10000000) (by norm_num)
      (by norm_num [Veil.netFree]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Veil.netFree]) (by norm_num [Veil.netFree])
  · exact relaxed_ratio _ _ _ _ _ (2032547 / 2500000) (8130189 / 10000000) (by norm_num)
      (by norm_num [Veil.netFree]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Veil.netFree]) (by norm_num [Veil.netFree])
  · exact relaxed_ratio _ _ _ _ _ (25709913 / 10000000) (12854957 / 5000000) (by norm_num)
      (by norm_num [Veil.netFree]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Veil.netFree]) (by norm_num [Veil.netFree])
  · exact relaxed_ratio _ _ _ _ _ (3952847 / 1250000) (31622777 / 10000000) (by norm_num)
      (by norm_num [Veil.netFree]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Veil.netFree]) (by norm_num [Veil.netFree])

/-- **Beyond four authorizers more stop helping (Section 9.1, worked example).** With Section 7's inputs (allotment
`9·10⁻⁵`, `γ = 1/1000`, `s = 1/100`, `ρ_A = 77/500`, `D = 1`, `c = 1`), for every number `k ≥ 4` of authorizers
`J = ⌊A_k − 1⌋ = 7`, so the least deposit for full service is `β/8` whatever `k ≥ 4`: the escape chance is within
`ρ_A^4` of its floor `s`, and `A_k < a/(γ s) = 9`. -/
theorem worked_entry_from_four (k : ℕ) (hk : 4 ≤ k) :
    ⌊(9 / 100000 : ℝ) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ k)) - 1⌋ = 7 := by
  have hp0 : (0 : ℝ) < (77 / 500) ^ k := by positivity
  have hp4 : ((77 : ℝ) / 500) ^ k ≤ (77 / 500) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hD : (0 : ℝ) < 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ k) := by positivity
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hD]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hD]
    nlinarith

/-- **The bound on a stake's gain, worked (Section 9.3).** With three authorizers, `m = 6`,
`G = γ·m·ῑ(3)`, `a = 9·10⁻⁵`, `n = 100`, `U = n·5·10⁻⁶` and `U' = n·5·10⁻⁷`, the bound `(n/G)(a/(G + U))(U − U')` of
Proposition 9.4 is `85.2` (within `0.05`). -/
theorem worked_stake_bound :
    |(100 / (1 / 1000 * 6 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3)) : ℝ) *
        ((9 / 100000) / (1 / 1000 * 6 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3) + 100 * (5 / 10 ^ 6))) *
        (100 * (5 / 10 ^ 6) - 100 * (5 / 10 ^ 7)) - 852 / 10| ≤ 1 / 20 := by
  rw [abs_le]
  constructor <;> norm_num

/-- The chance of `j` failed assessments among `N` candidates when `k` of them get care: care lowers a candidate's
chance of failing from `1/10` to `2/100`, outcomes independent (the convolution of two binomial laws). -/
def failLaw (N k j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (k.choose i : ℝ) * (2 / 100) ^ i * (98 / 100) ^ (k - i) *
    ((N - k).choose (j - i) : ℝ) * (1 / 10) ^ (j - i) * (9 / 10) ^ (N - k - (j - i))

/-- A rule paying `w j ∈ [0, B]` on `j` failures makes care on every candidate a best choice for a developer whose
care costs `1` a candidate: for every `k < N`, `E_N[w] − N ≥ E_k[w] − k`. -/
def rewardWorks (N : ℕ) (B : ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ j ≤ N, 0 ≤ w j ∧ w j ≤ B) ∧
    ∀ k < N, ((N : ℝ) - k) ≤ ∑ j ∈ Finset.range (N + 1), (failLaw N N j - failLaw N k j) * w j

/-- **Pooled rewards, worked (Section 9.3, after Proposition 9.5).** A separate reward needs more than
`1/(1/10 − 2/100) = 12.5` a candidate, `1,000` for eighty. For ten candidates the least fund of any rule on the count
of failures is `B₀ = 10/((98/100)^10 − (9/10)^10)`, `21.3`: the rule that pays `B₀` only if none fails works, and no
rule with a smaller fund does. For eighty candidates the rule that pays only if none fails needs a fund between
`403.15` and `403.25`, `403.2`. -/
theorem worked_pooled_rewards :
    1 / (1 / 10 - 2 / 100 : ℝ) = 125 / 10 ∧ (125 / 10 : ℝ) * 80 = 1000 ∧
      rewardWorks 10 (10 / ((98 / 100) ^ 10 - (9 / 10) ^ 10))
        (fun j => if j = 0 then 10 / ((98 / 100) ^ 10 - (9 / 10) ^ 10) else 0) ∧
      (∀ (B : ℝ) (w : ℕ → ℝ), rewardWorks 10 B w → 10 / ((98 / 100 : ℝ) ^ 10 - (9 / 10) ^ 10) ≤ B) ∧
      |10 / ((98 / 100 : ℝ) ^ 10 - (9 / 10) ^ 10) - 213 / 10| ≤ 5 / 100 ∧
      (∀ k : ℕ, k < 80 → ((80 : ℝ) - k) ≤ 40325 / 100 * ((98 / 100) ^ 80 - (98 / 100) ^ k * (9 / 10) ^ (80 - k))) ∧
      40315 / 100 ≤ 80 / ((98 / 100 : ℝ) ^ 80 - (9 / 10) ^ 80) := by
  have h0 : ∀ N k : ℕ, k ≤ N → failLaw N k 0 = (98 / 100) ^ k * (9 / 10) ^ (N - k) := by
    intro N k _
    simp [failLaw]
  refine ⟨by norm_num, by norm_num, ⟨fun j _ => ?_, fun k hk => ?_⟩, fun B w hw => ?_, ?_, fun k hk => ?_,
    by norm_num⟩
  · by_cases hj : j = 0 <;> simp [hj] <;> norm_num
  · rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun j _ => by simp), zero_add]
    simp only [ite_true]
    rw [h0 10 10 le_rfl, h0 10 k hk.le]
    interval_cases k <;> norm_num
  · obtain ⟨hwB, hcon⟩ := hw
    have h := hcon 0 (by norm_num)
    rw [Finset.sum_range_succ'] at h
    have hrest : ∑ j ∈ Finset.range 10, (failLaw 10 10 (j + 1) - failLaw 10 0 (j + 1)) * w (j + 1) ≤ 0 := by
      refine Finset.sum_nonpos fun j hj => ?_
      have hd : failLaw 10 10 (j + 1) - failLaw 10 0 (j + 1) ≤ 0 := by
        rw [Finset.mem_range] at hj
        interval_cases j <;> norm_num [failLaw, Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]
      exact mul_nonpos_of_nonpos_of_nonneg hd (hwB (j + 1) (by rw [Finset.mem_range] at hj; omega)).1
    rw [h0 10 10 le_rfl, h0 10 0 (by norm_num)] at h
    have hw0 := (hwB 0 (by norm_num)).2
    have hpos : (0 : ℝ) < (98 / 100) ^ 10 - (9 / 10) ^ 10 := by norm_num
    rw [div_le_iff₀ hpos]
    norm_num at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left hw0 hpos.le]
  · rw [abs_le]; constructor <;> norm_num
  · interval_cases k <;> norm_num

/-! ## C. Proposition 9.6 on a model of seats -/

/-- The chance that one seat drawn uniformly from the seats `R` is one of `Adv`: `|R ∩ Adv|/|R|`. -/
def drawChance {α : Type} [DecidableEq α] (R Adv : Finset α) : ℝ :=
  ((R ∩ Adv).card : ℝ) / R.card

/-- **The draw is uniform (Proposition 9.6).** `drawChance R Adv` is the mass that the uniform law on the seats `R`
gives to `Adv`. -/
theorem drawChance_eq_uniform {α : Type} [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (R Adv : Finset α) :
    (MeasureTheory.Measure.uniformOfFinset R (Adv : Set α)).toReal = drawChance R Adv := by
  classical
  rw [MeasureTheory.Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, drawChance]
  congr 3
  ext x
  simp [Finset.mem_filter, Finset.mem_inter]

/-- **Proposition 9.6(1), the draw without replacement.** Let a pool `S` of `N'` eligible seats hold the adversarial
seats `Adv`, at most `A` of them; let the honest seats `H` (`h` of them, none adversarial) be taken out while their
parties are held, and let `D` be the `i ≤ k − 1` seats drawn so far (`h + k ≤ N'`). The next seat, drawn uniformly
from those left, is adversarial with chance at most `A/(N' − h − k + 1)`; and the bound is attained when the earlier
draws were honest, all `A` adversarial seats are in the pool and `i = k − 1`. -/
theorem held_draw_chance {α : Type} [DecidableEq α] (S Adv H D : Finset α) (A h i k : ℕ) (hAdv : Adv ⊆ S)
    (hA : Adv.card ≤ A) (hH : H ⊆ S \ Adv) (hh : H.card = h) (hD : D ⊆ S \ H) (hi : D.card = i)
    (hik : i + 1 ≤ k) (hk : h + k ≤ S.card) :
    drawChance ((S \ H) \ D) Adv ≤ (A : ℝ) / ((S.card - h - k + 1 : ℕ) : ℝ) ∧
      (D ∩ Adv = ∅ → Adv.card = A → i + 1 = k →
        drawChance ((S \ H) \ D) Adv = (A : ℝ) / ((S.card - h - k + 1 : ℕ) : ℝ)) := by
  have hHS : H ⊆ S := fun x hx => (Finset.mem_sdiff.mp (hH hx)).1
  have c1 := Finset.card_sdiff_add_card_eq_card hHS
  have c2 := Finset.card_sdiff_add_card_eq_card hD
  have hcard : ((S \ H) \ D).card = S.card - h - i := by omega
  have hle : (((S \ H) \ D) ∩ Adv).card ≤ A := le_trans (Finset.card_le_card Finset.inter_subset_right) hA
  refine ⟨?_, fun hDA hAc hik' => ?_⟩
  · unfold drawChance
    rw [hcard]
    calc ((((S \ H) \ D) ∩ Adv).card : ℝ) / ((S.card - h - i : ℕ) : ℝ)
        ≤ (A : ℝ) / ((S.card - h - i : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)
      _ ≤ (A : ℝ) / ((S.card - h - k + 1 : ℕ) : ℝ) := Veil.Levers.held_draw_le A S.card h i k hik hk
  · have hall : ((S \ H) \ D) ∩ Adv = Adv := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · exact fun hx => hx.2
      · intro hx
        refine ⟨⟨⟨hAdv hx, fun hxH => (Finset.mem_sdiff.mp (hH hxH)).2 hx⟩, fun hxD => ?_⟩, hx⟩
        have : x ∈ D ∩ Adv := Finset.mem_inter.mpr ⟨hxD, hx⟩
        rw [hDA] at this
        exact absurd this (Finset.notMem_empty x)
    unfold drawChance
    rw [hcard, hall, hAc]
    congr 2
    omega

/-- **Proposition 9.6(1), holds that leave seats in place.** With no seat taken out (`h = 0`), the bound is
`A/(N' − k + 1)`, the `q̄_k` of Proposition 7.3, whatever the number of parties held. -/
theorem kept_draw_chance {α : Type} [DecidableEq α] (S Adv D : Finset α) (A i k : ℕ) (hAdv : Adv ⊆ S)
    (hA : Adv.card ≤ A) (hD : D ⊆ S) (hi : D.card = i) (hik : i + 1 ≤ k) (hk : k ≤ S.card) :
    drawChance (S \ D) Adv ≤ (A : ℝ) / ((S.card - k + 1 : ℕ) : ℝ) := by
  have h := (held_draw_chance S Adv ∅ D A 0 i k hAdv hA (Finset.empty_subset _) rfl (by simpa using hD) hi hik
    (by omega)).1
  simpa using h

/-- **Proposition 9.6(2a), on votes.** Seats `S` (`N` of them) hold a function with quorum `Q`; the coalition `C` and
the silent honest seats `H` are disjoint subsets of `S`. An entry passes when at least `Q` seats approve. With the
coalition withholding and `H` silent, every set of approving seats has fewer than `Q`, so the coalition blocks every
entry, exactly when `N + 1 ≤ |C| + |H| + Q`, that is `|C| ≥ N − Q + 1 − h`. -/
theorem silent_block_vote {α : Type} [DecidableEq α] (S C H : Finset α) (Q : ℕ) (hC : C ⊆ S) (hH : H ⊆ S)
    (hCH : Disjoint C H) :
    (∀ Ap ⊆ S \ (H ∪ C), Ap.card < Q) ↔ S.card + 1 ≤ C.card + H.card + Q := by
  have hU : H ∪ C ⊆ S := Finset.union_subset hH hC
  have c1 := Finset.card_sdiff_add_card_eq_card hU
  have c2 : (H ∪ C).card = H.card + C.card := Finset.card_union_of_disjoint hCH.symm
  constructor
  · intro h
    have := h _ (Finset.Subset.refl _)
    omega
  · intro h Ap hAp
    have := Finset.card_le_card hAp
    omega

/-- **Proposition 9.6(2b), on votes.** If two conflicting entries pass, approved by `A₁` and `A₂` (each at least `Q`
seats, none of them silent), and an honest seat approves at most one of them (`A₁ ∩ A₂ ⊆ C`), then
`2Q + h ≤ N + |C|`, that is `|C| ≥ 2Q − N + h`. -/
theorem silent_conflict_vote {α : Type} [DecidableEq α] (S C H A₁ A₂ : Finset α) (Q : ℕ) (hH : H ⊆ S)
    (h₁ : A₁ ⊆ S \ H) (h₂ : A₂ ⊆ S \ H) (h₁₂ : A₁ ∩ A₂ ⊆ C) (hq₁ : Q ≤ A₁.card) (hq₂ : Q ≤ A₂.card) :
    2 * Q + H.card ≤ S.card + C.card := by
  have c1 := Finset.card_sdiff_add_card_eq_card hH
  have c2 := Finset.card_union_add_card_inter A₁ A₂
  have c3 := Finset.card_le_card (Finset.union_subset h₁ h₂)
  have c4 := Finset.card_le_card h₁₂
  omega

/-- **With the quorum fixed, silent seats can only block (Section 9.4).** More silence (`H ⊆ H'`) never lets an
entry pass that could not pass before: a set of approvals among the seats not silent under `H'` is one under `H`, and
so is any pair of conflicting approvals. -/
theorem silence_only_blocks {α : Type} [DecidableEq α] (S H H' : Finset α) (Q : ℕ) (hHH : H ⊆ H') :
    ((∃ Ap ⊆ S \ H', Q ≤ Ap.card) → ∃ Ap ⊆ S \ H, Q ≤ Ap.card) ∧
      ∀ Ap ⊆ S \ H', Ap ⊆ S \ H := by
  have hsub : S \ H' ⊆ S \ H := Finset.sdiff_subset_sdiff (Finset.Subset.refl S) hHH
  exact ⟨fun ⟨Ap, hAp, hq⟩ => ⟨Ap, hAp.trans hsub, hq⟩, fun Ap hAp => hAp.trans hsub⟩

/-- **Proposition 9.6(2c), the recomputed quorum.** If the quorum `Q'` were recomputed over the seats left after the
silent seats `H` (`N − h` of them), Proposition 12.6 would apply to those seats: a coalition `C` among them blocks every
entry exactly when `N − h + 1 ≤ |C| + Q'`, and when `|C| + (N − h) < 2Q'` any two sets of at least `Q'` voting seats
share a seat outside the coalition. -/
theorem recomputed_quorum {α : Type} [DecidableEq α] (S H C : Finset α) (Q' : ℕ) (hH : H ⊆ S)
    (hC : C ⊆ S \ H) :
    (((S \ H) \ C).card < Q' ↔ S.card - H.card + 1 ≤ C.card + Q') ∧
      ∀ A B : Finset α, A ⊆ S \ H → B ⊆ S \ H → Q' ≤ A.card → Q' ≤ B.card →
        C.card + (S.card - H.card) < 2 * Q' → ∃ i ∈ A ∩ B, i ∉ C := by
  have c1 := Finset.card_sdiff_add_card_eq_card hH
  have c2 := Finset.card_sdiff_add_card_eq_card hC
  refine ⟨by omega, fun A B hA hB hQA hQB hlt => ?_⟩
  by_contra hcon
  have hsub : A ∩ B ⊆ C := fun i hi => by
    by_contra hi'
    exact hcon ⟨i, hi, hi'⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_le_card (Finset.union_subset hA hB)
  have h3 := Finset.card_union_add_card_inter A B
  omega

/-- **If holds removed seats, framing would feed back (Section 9.4).** The adversary's share `A/(N' − h)` of the
seats left rises strictly with the number `h` of honest seats held; the escape chance `s + (1 − s)·ρ^k`, with
`ρ = q + (1 − q)(1 − d)`, and the authorizers' refusal chance `f_A = q + (1 − q) f` do not fall as the share `q`
rises (`s ≤ 1`, `0 ≤ d ≤ 1`, `f ≤ 1`, `0 ≤ q ≤ q'`). -/
theorem framing_feeds_back (A N h h' : ℝ) (hA : 0 < A) (hhh : h < h') (hN : h' < N) (s d f q q' : ℝ) (k : ℕ)
    (hs1 : s ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hf : f ≤ 1) (hq : 0 ≤ q) (hqq : q ≤ q') :
    A / (N - h) < A / (N - h') ∧
      s + (1 - s) * (q + (1 - q) * (1 - d)) ^ k ≤ s + (1 - s) * (q' + (1 - q') * (1 - d)) ^ k ∧
      q + (1 - q) * f ≤ q' + (1 - q') * f := by
  refine ⟨div_lt_div_of_pos_left hA (by linarith) (by linarith), ?_, by nlinarith⟩
  have hρ0 : 0 ≤ q + (1 - q) * (1 - d) := by nlinarith
  have hρ : q + (1 - q) * (1 - d) ≤ q' + (1 - q') * (1 - d) := by nlinarith
  have := pow_le_pow_left₀ hρ0 hρ k
  nlinarith

/-! ## C'. Section 9.4: the feedback when holds remove seats, worked -/

/-- The share of rounds an honest party is held when holds last `5` rounds and it is referred in a free round with
chance `r = π_H·(1 − (1 − f_A)^k)`, `f_A = q + (1 − q) f` (a held party files nothing): `5r/(1 + 5r)`. -/
def holdShare (piH f : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  5 * (piH * (1 - (1 - (q + (1 - q) * f)) ^ k)) / (1 + 5 * (piH * (1 - (1 - (q + (1 - q) * f)) ^ k)))

/-- The adversary's share of the seats left when the held honest seats are removed: `A/(A + H(1 − h(q)))`, for `A`
adversarial and `H` honest seats. Its fixed points are the shares at which the feedback of Section 9.4 settles. -/
def poolMap (A H piH f : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  A / (A + H * (1 - holdShare piH f k q))

/-- The escape chance at `k` authorizers of the round of Section 10 when the adversary's share is `q`:
`s + (1 − s)·(q + (1 − q)(1 − d))^k`, `s = 1/100`, `d = 9/10`. -/
def escapeAt (q : ℝ) (k : ℕ) : ℝ :=
  1 / 100 + (1 - 1 / 100) * (q + (1 - q) * (1 - 9 / 10)) ^ k

/-- (helper) The chance of being referred in a free round, `π_H·(1 − (1 − f_A)^k)`, is nonnegative and does not fall
as `q` rises in `[0, 1]`. -/
theorem refer_mono (piH f : ℝ) (k : ℕ) (q q' : ℝ) (hpi : 0 ≤ piH) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hq : 0 ≤ q)
    (hqq : q ≤ q') (hq1 : q' ≤ 1) :
    0 ≤ piH * (1 - (1 - (q + (1 - q) * f)) ^ k) ∧
      piH * (1 - (1 - (q + (1 - q) * f)) ^ k) ≤ piH * (1 - (1 - (q' + (1 - q') * f)) ^ k) := by
  have e : ∀ x : ℝ, 1 - (x + (1 - x) * f) = (1 - x) * (1 - f) := fun x => by ring
  rw [e, e]
  have hu0 : 0 ≤ (1 - q') * (1 - f) := mul_nonneg (by linarith) (by linarith)
  have hu : (1 - q') * (1 - f) ≤ (1 - q) * (1 - f) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hu1 : (1 - q) * (1 - f) ≤ 1 := by nlinarith
  have h1 := pow_le_pow_left₀ hu0 hu k
  have h2 : ((1 - q) * (1 - f)) ^ k ≤ 1 := pow_le_one₀ (le_trans hu0 hu) hu1
  exact ⟨mul_nonneg hpi (by linarith), mul_le_mul_of_nonneg_left (by linarith) hpi⟩

/-- (helper) `1 − 5r/(1 + 5r) = 1/(1 + 5r)`. -/
theorem one_sub_share (r : ℝ) (hr : 0 ≤ r) : 1 - 5 * r / (1 + 5 * r) = 1 / (1 + 5 * r) := by
  field_simp
  ring

/-- **The held share and the adversary's share rise together (Section 9.4).** For `q ≤ q'` in `[0, 1]`, `π_H ≥ 0`,
`0 ≤ f ≤ 1`, `A > 0` and `H ≥ 0`, the held share and the map `poolMap` do not fall. -/
theorem poolMap_mono (A H piH f : ℝ) (k : ℕ) (q q' : ℝ) (hA : 0 < A) (hH : 0 ≤ H) (hpi : 0 ≤ piH) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) (hq : 0 ≤ q) (hqq : q ≤ q') (hq1 : q' ≤ 1) :
    holdShare piH f k q ≤ holdShare piH f k q' ∧ poolMap A H piH f k q ≤ poolMap A H piH f k q' := by
  obtain ⟨hr0, hrr⟩ := refer_mono piH f k q q' hpi hf0 hf1 hq hqq hq1
  set r := piH * (1 - (1 - (q + (1 - q) * f)) ^ k) with hr
  set r' := piH * (1 - (1 - (q' + (1 - q') * f)) ^ k) with hr'
  have hr0' : 0 ≤ r' := le_trans hr0 hrr
  have hs : holdShare piH f k q = 5 * r / (1 + 5 * r) := rfl
  have hs' : holdShare piH f k q' = 5 * r' / (1 + 5 * r') := rfl
  have hinv : 1 / (1 + 5 * r') ≤ 1 / (1 + 5 * r) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  constructor
  · rw [hs, hs']
    have a1 := one_sub_share r hr0
    have a2 := one_sub_share r' hr0'
    linarith
  · unfold poolMap
    rw [hs, hs', one_sub_share r hr0, one_sub_share r' hr0']
    have hp : 0 < 1 / (1 + 5 * r') := by positivity
    apply div_le_div_of_nonneg_left hA.le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hinv hH]

/-- (helper) `poolMap` is continuous on `[0, 1]` for `π_H ≥ 0`, `0 ≤ f ≤ 1`, `A > 0`, `H ≥ 0`. -/
theorem poolMap_continuousOn (A H piH f : ℝ) (k : ℕ) (hA : 0 < A) (hH : 0 ≤ H) (hpi : 0 ≤ piH) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) : ContinuousOn (poolMap A H piH f k) (Set.Icc 0 1) := by
  have hr : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ piH * (1 - (1 - (q + (1 - q) * f)) ^ k) :=
    fun q hq => (refer_mono piH f k q q hpi hf0 hf1 hq.1 le_rfl hq.2).1
  have hc : Continuous fun q : ℝ => piH * (1 - (1 - (q + (1 - q) * f)) ^ k) := by fun_prop
  have hshare : ContinuousOn (holdShare piH f k) (Set.Icc 0 1) := by
    have e : holdShare piH f k = fun q => 5 * (piH * (1 - (1 - (q + (1 - q) * f)) ^ k)) /
        (1 + 5 * (piH * (1 - (1 - (q + (1 - q) * f)) ^ k))) := rfl
    rw [e]
    refine ((continuous_const.mul hc).continuousOn).div ((continuous_const.add
      (continuous_const.mul hc)).continuousOn) fun q hq => ?_
    have := hr q hq
    positivity
  unfold poolMap
  refine ContinuousOn.div continuousOn_const (continuousOn_const.add (continuousOn_const.mul
    (continuousOn_const.sub hshare))) fun q hq => ?_
  have h1 : 1 - holdShare piH f k q = 1 / (1 + 5 * (piH * (1 - (1 - (q + (1 - q) * f)) ^ k))) :=
    one_sub_share _ (hr q hq)
  show A + H * (1 - holdShare piH f k q) ≠ 0
  rw [h1]
  have := hr q hq
  positivity

/-- (helper) A fixed point of `poolMap` lies in `[lo, hi] ⊆ [0, 1]` when `lo ≤ poolMap lo` and `poolMap hi ≤ hi`. -/
theorem poolMap_fixed (A H piH f : ℝ) (k : ℕ) (lo hi : ℝ) (hA : 0 < A) (hH : 0 ≤ H) (hpi : 0 ≤ piH)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hlo : 0 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ 1)
    (h1 : lo ≤ poolMap A H piH f k lo) (h2 : poolMap A H piH f k hi ≤ hi) :
    ∃ q ∈ Set.Icc lo hi, poolMap A H piH f k q = q := by
  have hc : ContinuousOn (fun q => poolMap A H piH f k q - q) (Set.Icc lo hi) :=
    ((poolMap_continuousOn A H piH f k hA hH hpi hf0 hf1).mono (Set.Icc_subset_Icc hlo hhi)).sub
      continuousOn_id
  obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc' hlh hc (show (0 : ℝ) ∈ Set.Icc _ _ from
    ⟨by linarith, by linarith⟩)
  exact ⟨q, hq, by linarith⟩

/-- (helper) Below a chain `a 0 < a 1 < … < a N` with `a (i + 1) ≤ Φ (a i)`, a map `Φ` that does not fall on
`[0, 1]` has no fixed point: `q < Φ q` on `[a 0, a N)`. -/
theorem chain_below (Φ : ℝ → ℝ) (a : ℕ → ℝ) (N : ℕ) (hmono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → Φ x ≤ Φ y)
    (ha0 : 0 ≤ a 0) (haN : a N ≤ 1) (hstep : ∀ i < N, a i < a (i + 1) ∧ a (i + 1) ≤ Φ (a i)) :
    ∀ q, a 0 ≤ q → q < a N → q < Φ q := by
  induction N with
  | zero => intro q h1 h2; linarith
  | succ N ih =>
    have hNN := (hstep N (Nat.lt_succ_self N)).1
    have hinc : ∀ i ≤ N, a 0 ≤ a i := by
      intro i hi
      induction i with
      | zero => exact le_rfl
      | succ i ihi => linarith [ihi (by omega), (hstep i (by omega)).1]
    intro q h1 h2
    rcases lt_or_ge q (a N) with h | h
    · exact ih (by linarith) (fun i hi => hstep i (by omega)) q h1 h
    · have := hmono (a N) q (le_trans ha0 (hinc N le_rfl)) h (by linarith)
      linarith [(hstep N (Nat.lt_succ_self N)).2]

/-- (helper) The escape chance does not fall as the adversary's share rises in `[0, 1]`. -/
theorem escapeAt_mono (q q' : ℝ) (k : ℕ) (hq : 0 ≤ q) (hqq : q ≤ q') : escapeAt q k ≤ escapeAt q' k := by
  unfold escapeAt
  have h := (framing_feeds_back 1 3 0 1 one_pos one_pos (by norm_num) (1 / 100) (9 / 10) (1 / 100) q q' k
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq hqq).2.1
  exact h

/-- **The feedback when holds remove seats, worked (Section 9.4).** One seat per party, `A = 6` adversarial and
`H = 94` honest seats, `k = 2`, every refusal referred (`π_H = 1`), honest refusal `f = 1/100`, trials of five rounds.
Iterating from `q = 6/100`: there is no fixed point of `poolMap` in `[6/100, lo)` and one in `[lo, lo + 10⁻⁸]`,
`lo = 0.12583619`, so the feedback settles at `q̄ = 0.1258`. There an honest party is held `0.557` of the time, the
escape at two authorizers is `0.0550` (against `0.0335` at `6/100`), the common cap `a/(6γῑ + U)` is `0.2050` (it is
`0.20495…`, at least `0.20495`), and the target `0.015` needs four authorizers, where three suffice at `6/100`. -/
theorem worked_pool_feedback :
    (∃ q ∈ Set.Icc (12583619 / 100000000 : ℝ) (12583620 / 100000000), poolMap 6 94 1 (1 / 100) 2 q = q) ∧
      (∀ q : ℝ, 6 / 100 ≤ q → q < 12583619 / 100000000 → q < poolMap 6 94 1 (1 / 100) 2 q) ∧
      (∀ q ∈ Set.Icc (12583619 / 100000000 : ℝ) (12583620 / 100000000),
        |holdShare 1 (1 / 100) 2 q - 557 / 1000| ≤ 5 / 10 ^ 4 ∧ |escapeAt q 2 - 550 / 10000| ≤ 5 / 10 ^ 5 ∧
        2049 / 10000 + 5 / 10 ^ 5 ≤ (9 / 10 ^ 5) / (1 / 1000 * escapeAt q 2 * 6 + 109 / 10 ^ 6) ∧
        (9 / 10 ^ 5) / (1 / 1000 * escapeAt q 2 * 6 + 109 / 10 ^ 6) < 2050 / 10000 + 5 / 10 ^ 5 ∧
        15 / 1000 < escapeAt q 3 ∧ escapeAt q 4 ≤ 15 / 1000) ∧
      (|escapeAt (6 / 100) 2 - 335 / 10000| ≤ 5 / 10 ^ 5 ∧ 15 / 1000 < escapeAt (6 / 100) 2 ∧
        escapeAt (6 / 100) 3 ≤ 15 / 1000) := by
  have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      poolMap 6 94 1 (1 / 100) 2 x ≤ poolMap 6 94 1 (1 / 100) 2 y := fun x y h0 h h1 =>
    (poolMap_mono 6 94 1 (1 / 100) 2 x y (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h0 h h1).2
  refine ⟨poolMap_fixed 6 94 1 (1 / 100) 2 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [poolMap, holdShare]) (by norm_num [poolMap, holdShare]), ?_, fun q hq => ?_, ?_⟩
  · have hc := chain_below (poolMap 6 94 1 (1 / 100) 2)
      (fun i => ([3 / 50, 19264673 / 200000000, 2827801 / 25000000, 60223527 / 500000000, 1544641 / 12500000,
        62443717 / 500000000, 62719657 / 500000000, 125670271 / 1000000000, 25153369 / 200000000,
        125807213 / 1000000000, 25164817 / 200000000, 3932223 / 31250000, 125834083 / 1000000000,
        62917657 / 500000000, 125835829 / 1000000000, 31459011 / 250000000, 62918067 / 500000000,
        125836171 / 1000000000, 125836187 / 1000000000, 12583619 / 100000000] : List ℝ).getD i 0)
      19 hmono (by norm_num) (by norm_num) (fun i hi => by
        interval_cases i <;> norm_num [poolMap, holdShare])
    intro q h1 h2
    exact hc q (by norm_num; linarith) (by norm_num; linarith)
  · obtain ⟨hq1, hq2⟩ := hq
    have hq0 : (0 : ℝ) ≤ q := le_trans (by norm_num) hq1
    have s1 := (poolMap_mono 6 94 1 (1 / 100) 2 _ q (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hq1 (by linarith)).1
    have s2 := (poolMap_mono 6 94 1 (1 / 100) 2 q _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hq0 hq2 (by norm_num)).1
    have e1 := escapeAt_mono _ q 2 (by norm_num) hq1
    have e2 := escapeAt_mono q _ 2 hq0 hq2
    have e3 := escapeAt_mono _ q 3 (by norm_num) hq1
    have e4 := escapeAt_mono q _ 4 hq0 hq2
    generalize holdShare 1 (1 / 100) 2 q = Hq at s1 s2 ⊢
    generalize escapeAt q 2 = E2 at e1 e2 ⊢
    generalize escapeAt q 3 = E3 at e3 ⊢
    generalize escapeAt q 4 = E4 at e4 ⊢
    norm_num [holdShare, escapeAt] at s1 s2 e1 e2 e3 e4
    have hD : (0 : ℝ) < 1 / 1000 * E2 * 6 + 109 / 10 ^ 6 := by nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [le_div_iff₀ hD]; nlinarith
    · rw [div_lt_iff₀ hD]; nlinarith
    · linarith
    · linarith
  · refine ⟨?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> norm_num [escapeAt]
    · norm_num [escapeAt]
    · norm_num [escapeAt]

/-- **The feedback in the other three cases (Section 9.4).** (a) One seat per party (`A = 6`, `H = 94`, `k = 2`) with
referral that reads evidence (`π_H = 1/100`): from `6/100` the feedback settles at `q̄ = 0.0604` (no fixed point in
`[6/100, lo)`, one in `[lo, lo + 10⁻⁸]`), against `0.0600`. (b) The pool of Section 12 (`A = 32` adversarial of `95`
seats, `H = 63`, `k = 6`), every refusal referred: from `32/95 = 0.3368` it settles at `q̄ = 0.753`, where the target
escape `0.015` needs `22` authorizers (`21` do not), against `6` at `32/95` (`5` do not). (c) The same pool with
referral that reads evidence: it settles at `q̄ = 0.347`. -/
theorem worked_pool_others :
    ((∃ q ∈ Set.Icc (1207593 / 20000000 : ℝ) (3018983 / 50000000), poolMap 6 94 (1 / 100) (1 / 100) 2 q = q) ∧
      (∀ q : ℝ, 6 / 100 ≤ q → q < 1207593 / 20000000 → q < poolMap 6 94 (1 / 100) (1 / 100) 2 q) ∧
      (∀ q ∈ Set.Icc (1207593 / 20000000 : ℝ) (3018983 / 50000000), |q - 604 / 10000| ≤ 5 / 10 ^ 5)) ∧
    ((∃ q ∈ Set.Icc (15058159 / 20000000 : ℝ) (18822699 / 25000000), poolMap 32 63 1 (1 / 100) 6 q = q) ∧
      (∀ q : ℝ, 32 / 95 ≤ q → q < 15058159 / 20000000 → q < poolMap 32 63 1 (1 / 100) 6 q) ∧
      (∀ q ∈ Set.Icc (15058159 / 20000000 : ℝ) (18822699 / 25000000),
        |q - 753 / 1000| ≤ 5 / 10 ^ 4 ∧ 15 / 1000 < escapeAt q 21 ∧ escapeAt q 22 ≤ 15 / 1000) ∧
      |(32 / 95 : ℝ) - 3368 / 10000| ≤ 5 / 10 ^ 5 ∧ 15 / 1000 < escapeAt (32 / 95) 5 ∧
        escapeAt (32 / 95) 6 ≤ 15 / 1000) ∧
    ((∃ q ∈ Set.Icc (3470369 / 10000000 : ℝ) (34703691 / 100000000), poolMap 32 63 (1 / 100) (1 / 100) 6 q = q) ∧
      (∀ q : ℝ, 32 / 95 ≤ q → q < 3470369 / 10000000 → q < poolMap 32 63 (1 / 100) (1 / 100) 6 q) ∧
      (∀ q ∈ Set.Icc (3470369 / 10000000 : ℝ) (34703691 / 100000000), |q - 347 / 1000| ≤ 5 / 10 ^ 4)) := by
  have mono : ∀ (A H piH : ℝ) (k : ℕ), 0 < A → 0 ≤ H → 0 ≤ piH → ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      poolMap A H piH (1 / 100) k x ≤ poolMap A H piH (1 / 100) k y := fun A H piH k hA hH hpi x y h0 h h1 =>
    (poolMap_mono A H piH (1 / 100) k x y hA hH hpi (by norm_num) (by norm_num) h0 h h1).2
  refine ⟨⟨poolMap_fixed 6 94 (1 / 100) (1 / 100) 2 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [poolMap, holdShare]) (by norm_num [poolMap, holdShare]), ?_,
    fun q hq => by rw [abs_le]; constructor <;> linarith [hq.1, hq.2]⟩,
    ⟨poolMap_fixed 32 63 1 (1 / 100) 6 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [poolMap, holdShare]) (by norm_num [poolMap, holdShare]), ?_, fun q hq => ?_,
    by rw [abs_le]; constructor <;> norm_num, by norm_num [escapeAt], by norm_num [escapeAt]⟩,
    ⟨poolMap_fixed 32 63 (1 / 100) (1 / 100) 6 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [poolMap, holdShare]) (by norm_num [poolMap, holdShare]), ?_,
    fun q hq => by rw [abs_le]; constructor <;> linarith [hq.1, hq.2]⟩⟩
  · have hc := chain_below (poolMap 6 94 (1 / 100) (1 / 100) 2)
      (fun i => ([3 / 50, 30188841 / 500000000, 30189821 / 500000000, 1207593 / 20000000] : List ℝ).getD i 0)
      3 (mono 6 94 (1 / 100) 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
      (fun i hi => by interval_cases i <;> norm_num [poolMap, holdShare])
    intro q h1 h2
    exact hc q (by norm_num; linarith) (by norm_num; linarith)
  · have hc := chain_below (poolMap 32 63 1 (1 / 100) 6)
      (fun i => ([32 / 95, 739871001 / 1000000000, 188223987 / 250000000, 376453973 / 500000000,
        15058159 / 20000000] : List ℝ).getD i 0)
      4 (mono 32 63 1 6 (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
      (fun i hi => by interval_cases i <;> norm_num [poolMap, holdShare])
    intro q h1 h2
    exact hc q (by norm_num; linarith) (by norm_num; linarith)
  · obtain ⟨hq1, hq2⟩ := hq
    have hq0 : (0 : ℝ) ≤ q := le_trans (by norm_num) hq1
    have e1 := escapeAt_mono _ q 21 (by norm_num) hq1
    have e2 := escapeAt_mono q _ 22 hq0 hq2
    generalize escapeAt q 21 = E1 at e1 ⊢
    generalize escapeAt q 22 = E2 at e2 ⊢
    norm_num [escapeAt] at e1 e2
    refine ⟨by rw [abs_le]; constructor <;> linarith, by linarith, by linarith⟩
  · have hc := chain_below (poolMap 32 63 (1 / 100) (1 / 100) 6)
      (fun i => ([32 / 95, 86739983 / 250000000, 6940727 / 20000000, 3470369 / 10000000] : List ℝ).getD i 0)
      3 (mono 32 63 (1 / 100) 6 (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
      (fun i hi => by interval_cases i <;> norm_num [poolMap, holdShare])
    intro q h1 h2
    exact hc q (by norm_num; linarith) (by norm_num; linarith)

/-! ## D. Proposition 9.7 on the law of the surfacing round -/

/-- **Proposition 9.7, the evidence still hidden.** Let `p t` be the chance that the evidence surfaces in round `t`
(rounds `0, 1, …` of the lock window; whatever mass is left surfaces later or never), and suppose that in each round,
until it surfaces, it does so with chance at least `μ`: `p t ≥ μ·(1 − Σ_{i<t} p i)`. Then for `μ ≤ 1` it is
still hidden after `T` rounds with chance at most `(1 − μ)^T`. -/
theorem hidden_le (μ : ℝ) (p : ℕ → ℝ) (hμ1 : μ ≤ 1)
    (hrate : ∀ t, μ * (1 - ∑ i ∈ Finset.range t, p i) ≤ p t) (T : ℕ) :
    1 - ∑ i ∈ Finset.range T, p i ≤ (1 - μ) ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := hrate T
    have h1 : 0 ≤ 1 - μ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left ih h1]

/-- **Proposition 9.7, the catch while the deposit is locked.** Let `p t` be the chance that an attempt is found in
round `t` after it is made: at once (`t = 0`) with chance at least `p₀ ≤ 1`, and in each later round, until found,
with chance at least `μ ∈ [0, 1]`. If the attempt was made at or before the round its party left, at least `T` later
rounds pass before the lock ends (`T ≤ k`), and it is found while the deposit is locked with chance at least
`p₀ + (1 − p₀)(1 − (1 − μ)^T)`. -/
theorem found_while_locked (p0 μ : ℝ) (p : ℕ → ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hp0 : p0 ≤ p 0) (hp01 : p0 ≤ 1)
    (hrate : ∀ t, 1 ≤ t → μ * (1 - ∑ i ∈ Finset.range t, p i) ≤ p t) (T k : ℕ) (hk : T ≤ k) :
    p0 + (1 - p0) * (1 - (1 - μ) ^ T) ≤ ∑ i ∈ Finset.range (k + 1), p i := by
  have h1 : 0 ≤ 1 - μ := by linarith
  have key : ∀ d : ℕ, 1 - ∑ i ∈ Finset.range (d + 1), p i ≤ (1 - μ) ^ d * (1 - p0) := by
    intro d
    induction d with
    | zero => simp; linarith
    | succ d ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h := hrate (d + 1) (by omega)
      nlinarith [mul_le_mul_of_nonneg_left ih h1]
  have hkT : (1 - μ) ^ k ≤ (1 - μ) ^ T := pow_le_pow_of_le_one h1 (by linarith) hk
  have hk' := key k
  nlinarith [mul_le_mul_of_nonneg_right hkT (by linarith : (0 : ℝ) ≤ 1 - p0)]

/-- **An effect delayed past the window (Section 9.4).** If nothing surfaces in rounds `1` to `k` (an effect built to
surface only after the window), the chance of finding it by round `k` is the chance `p 0` of finding it at once. -/
theorem delayed_found (p : ℕ → ℝ) (k : ℕ) (hz : ∀ t, 1 ≤ t → t ≤ k → p t = 0) :
    ∑ i ∈ Finset.range (k + 1), p i = p 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (fun t h1 h2 => hz t h1 (by omega)), hz (k + 1) (by omega) le_rfl, add_zero]

/-! ## E. Section 9.4: the gamble example and the unseen route -/

/-- **The gamble example (Section 9.4).** With `p_w = 3/10`, `G = 10`, `p_c = 1/5` and `A = F = 0`: `Ψ = 3`; the
route wins exactly when the party can lose less than `15`; with a deposit of `5` and later service worth `1` a round it
wins in the last `10` rounds (`n < 10` rounds left); with nothing kept when caught, the floor condition of Proposition
9.9 holds exactly when `b_min ≥ 15 − 5X/2`, which is `15`, `10` and `0` at exit pays `0`, `2` and `6`; and a task paying
`10`, completed with chance `1/2` at cost `2`, allows an exit pay of at most `6`. -/
theorem worked_gamble :
    (3 / 10 : ℝ) * 10 + (1 - 3 / 10 - 1 / 5) * 0 - 0 = 3 ∧
      (∀ Z : ℝ, 1 / 5 * Z < 3 ↔ Z < 15) ∧
      (∀ n : ℕ, (1 / 5 : ℝ) * (5 + 1 * n) < 3 ↔ n < 10) ∧
      (∀ X bmin : ℝ, (3 / 10 : ℝ) * (10 - X) ≤ 1 / 5 * (bmin + X - 0) ↔ 15 - 5 / 2 * X ≤ bmin) ∧
      (15 - 5 / 2 * (0 : ℝ) = 15 ∧ 15 - 5 / 2 * (2 : ℝ) = 10 ∧ 15 - 5 / 2 * (6 : ℝ) = 0) ∧
      (∀ X : ℝ, X ≤ 1 / 2 * 10 + (1 - 1 / 2) * X - 2 ↔ X ≤ 6) := by
  refine ⟨by norm_num, fun Z => by constructor <;> intro h <;> linarith, fun n => ?_,
    fun X bmin => by constructor <;> intro h <;> linarith, by norm_num, fun X => ?_⟩
  · rw [show (5 : ℝ) + 1 * n = 5 + n by ring]
    constructor
    · intro h
      have : (n : ℝ) < 10 := by linarith
      exact_mod_cast this
    · intro h
      have : (n : ℝ) < 10 := by exact_mod_cast h
      linarith
  · rw [Veil.exit_pay_le (1 / 2) 2 10 X (by norm_num)]
    norm_num

/-- **A route no check sees (Proposition 9.9, `p̄_c = 0`).** With `p̄_w > 0`, the floor condition with `p̄_c = 0`
holds exactly when `Ḡ ≤ X`, whatever the floor. And a route that pays `G > X` unseen with chance `p_w > 0`, is never
caught and otherwise leaves the exit's value `X` is worth more than the exit for every floor `L`: at exit pay `6`, a
route paying `10` with `p_w = 3/10` beats it by `6/5`. -/
theorem unseen_route (pwbar Gbar X bmin Gcbar : ℝ) (hpw : 0 < pwbar) :
    (pwbar * (Gbar - X) ≤ 0 * (bmin + X - Gcbar) ↔ Gbar ≤ X) ∧
      (∀ pw G L : ℝ, 0 < pw → X < G → X < pw * G + 0 * 0 + (1 - pw - 0) * X - 0 * L) ∧
      (3 / 10 : ℝ) * 10 + (1 - 3 / 10 - 0) * 6 - 6 = 6 / 5 := by
  refine ⟨?_, fun pw G L hp hG => by nlinarith, by norm_num⟩
  rw [zero_mul]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith
  · intro h
    nlinarith

/-! ## F. Section 11: records, identities, potency, removal, memory, accumulation, comparisons -/

/-- **What records certify, worked (Section 11).** At the first party's share `δ/4 = 1/4000` of `δ = 1/1000`, a clean
record certifies `u_p = 10⁻⁷` after `ln(4000)/(−ln(1 − 10⁻⁷))` units of exposure (`Veil.lock_iff`), about `8.3·10⁷`
(between `8.25·10⁷` and `8.35·10⁷`). The record of `100` rounds at the cap `0.29` is `29` units, and a clean record of
`29` units certifies at that level only bounds `x` with `(1 − x)^29 ≤ 1/4000`: every such `x` is above `0.245`, and
`x = 0.255` is one, so no better than `0.25` a unit. -/
theorem worked_record_count :
    825 * 10 ^ 5 ≤ Real.log 4000 / (-Real.log (1 - 1 / 10 ^ 7)) ∧
      Real.log 4000 / (-Real.log (1 - 1 / 10 ^ 7)) ≤ 835 * 10 ^ 5 ∧ (100 : ℝ) * (29 / 100) = 29 ∧
      (∀ x : ℝ, (1 - x) ^ 29 ≤ 1 / 4000 → 245 / 1000 < x) ∧ (1 - 255 / 1000 : ℝ) ^ 29 ≤ 1 / 4000 := by
  have hD1 : (1 / 10 ^ 7 : ℝ) ≤ -Real.log (1 - 1 / 10 ^ 7) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 1 / 10 ^ 7 by norm_num)
    linarith
  have hD2 : -Real.log (1 - 1 / 10 ^ 7) ≤ 1 / 9999999 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 - 1 / 10 ^ 7)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    have e : ((1 : ℝ) - 1 / 10 ^ 7)⁻¹ - 1 = 1 / 9999999 := by norm_num
    linarith
  obtain ⟨hA1, hA2⟩ := Veil.Reports.log_4000_bounds
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  norm_num at hl1 hl2
  have hDpos : (0 : ℝ) < -Real.log (1 - 1 / 10 ^ 7) := lt_of_lt_of_le (by norm_num) hD1
  refine ⟨?_, ?_, by norm_num, fun x hx => ?_, by norm_num⟩
  · rw [le_div_iff₀ hDpos]
    nlinarith
  · rw [div_le_iff₀ hDpos]
    nlinarith
  · by_contra hc
    push Not at hc
    have h1 : (755 / 1000 : ℝ) ≤ 1 - x := by linarith
    have h2 := pow_le_pow_left₀ (by norm_num) h1 29
    have h3 : (1 / 4000 : ℝ) < (755 / 1000) ^ 29 := by norm_num
    linarith

/-- **A charge more frequent than the harm (Section 11).** If a charge occurs `r ≥ 1` times as often as the harm it
stands for, the simple count `ln(1/δ)/x` is divided by `r` exactly, and the exact count `ln(1/δ)/(−ln(1 − x))` at least
by `r` (`0 < δ < 1`, `0 < x`, `r x < 1`). -/
theorem frequent_charge (δ x r : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hx : 0 < x) (hr : 1 ≤ r) (hrx : r * x < 1) :
    Real.log (1 / δ) / (r * x) = (Real.log (1 / δ) / x) / r ∧
      Real.log (1 / δ) / (-Real.log (1 - r * x)) ≤ (Real.log (1 / δ) / (-Real.log (1 - x))) / r := by
  have hr0 : 0 < r := by linarith
  have hx1 : x < 1 := by nlinarith
  refine ⟨by rw [div_div, mul_comm], ?_⟩
  have hL : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hD1 : 0 < -Real.log (1 - x) := by
    have := Real.log_neg (by linarith : (0 : ℝ) < 1 - x) (by linarith)
    linarith
  have hbern : 1 - r * x ≤ (1 - x) ^ r := by
    have h := one_add_mul_self_le_rpow_one_add (by linarith : (-1 : ℝ) ≤ -x) hr
    have e : (1 : ℝ) + -x = 1 - x := by ring
    rw [e] at h
    linarith
  have hlog : Real.log (1 - r * x) ≤ r * Real.log (1 - x) := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by linarith) hbern
  have hD2 : r * -Real.log (1 - x) ≤ -Real.log (1 - r * x) := by linarith
  rw [div_div, mul_comm (-Real.log (1 - x)) r]
  exact div_le_div_of_nonneg_left hL.le (by positivity) hD2

/-- **With no event the anytime rule stops where the fixed count does (Section 11).** The likelihood ratio against
a chance `x` after `n` trials with no event is `1/(1 − x)^n`; it reaches `1/δ` exactly when `(1 − x)^n ≤ δ`, the
fixed-sample condition (`Veil.lock_iff` gives the count `ln(1/δ)/(−ln(1 − x))`). And at that `n` a rule that
certifies after `n` trials with no event is wrong with chance `(1 − p)^n ≤ δ` under every true chance `p ≥ x`. Ville's
inequality for general test martingales is not stated. -/
theorem anytime_no_event (x δ p : ℝ) (n : ℕ) (hx1 : x < 1) (hδ : 0 < δ) (hp : x ≤ p)
    (hp1 : p ≤ 1) :
    (1 / δ ≤ 1 / (1 - x) ^ n ↔ (1 - x) ^ n ≤ δ) ∧ ((1 - x) ^ n ≤ δ → (1 - p) ^ n ≤ δ) := by
  have hpos : 0 < (1 - x) ^ n := pow_pos (by linarith) n
  refine ⟨one_div_le_one_div hδ hpos, fun h => le_trans ?_ h⟩
  exact pow_le_pow_left₀ (by linarith) (by linarith) n

/-- **Insured deposits, worked (Section 11).** With a break-even insurer, honest parties that forfeit at most
`ε_W = 1/100` over a life and fronts that all forfeit, `H` honest parties insuring in the same pool make the premium for
a deposit `b` held by `F` fronts `b·(Hε_W + F)/(H + F)`, and the adversary of capital `1` affords `F` fronts exactly
when `F·b·(Hε_W + F)/(H + F) ≤ 1`. For every deposit just above half its capital, `1/2 < b ≤ 51/100`: uninsured it
fields `⌊1/b⌋₊ = 1` front; insured beside `94` honest parties, exactly the counts `F ≤ 14`; beside `1,000`, `F ≤ 40`. -/
theorem worked_insurance (b : ℝ) (hb1 : 1 / 2 < b) (hb2 : b ≤ 51 / 100) :
    ⌊(1 : ℝ) / b⌋₊ = 1 ∧
      (∀ F : ℕ, (F : ℝ) * b * ((94 * (1 / 100) + F) / (94 + F)) ≤ 1 ↔ F ≤ 14) ∧
      (∀ F : ℕ, (F : ℝ) * b * ((1000 * (1 / 100) + F) / (1000 + F)) ≤ 1 ↔ F ≤ 40) := by
  have hb0 : 0 < b := by linarith
  refine ⟨?_, fun F => ?_, fun F => ?_⟩
  · rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [Nat.cast_one, le_div_iff₀ hb0]; linarith
    · rw [div_lt_iff₀ hb0]; norm_num; linarith
  · have hF : (0 : ℝ) ≤ F := Nat.cast_nonneg F
    rw [mul_div_assoc', div_le_one (by positivity)]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have h15 : (15 : ℝ) ≤ F := by exact_mod_cast hc
      nlinarith [mul_le_mul_of_nonneg_left h15 hF, mul_lt_mul_of_pos_right hb1
        (by positivity : (0 : ℝ) < F * (94 * (1 / 100) + F))]
    · intro h
      have h14 : (F : ℝ) ≤ 14 := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_left h14 hF, mul_le_mul_of_nonneg_right hb2
        (by positivity : (0 : ℝ) ≤ F * (94 * (1 / 100) + F))]
  · have hF : (0 : ℝ) ≤ F := Nat.cast_nonneg F
    rw [mul_div_assoc', div_le_one (by positivity)]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have h41 : (41 : ℝ) ≤ F := by exact_mod_cast hc
      nlinarith [mul_le_mul_of_nonneg_left h41 hF, mul_lt_mul_of_pos_right hb1
        (by positivity : (0 : ℝ) < F * (1000 * (1 / 100) + F))]
    · intro h
      have h40 : (F : ℝ) ≤ 40 := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_left h40 hF, mul_le_mul_of_nonneg_right hb2
        (by positivity : (0 : ℝ) ≤ F * (1000 * (1 / 100) + F))]

/-- **A richer adversary (Section 11, "The size of the adversary").** An adversary with `t` times the capital fields at
least `t` times the fronts, `t·⌊β/b⌋₊ ≤ ⌊tβ/b⌋₊`; with five fronts at the bound, ten or more at twice it and fifty or
more at ten times. Exactly ten and fifty at the deposit `b = β/5`; at a deposit just above `β/6`
(`β/6 < b < 2β/11`), eleven at twice the capital. -/
theorem richer_fronts (β b : ℝ) (t : ℕ) (hβ : 0 < β) (hb : 0 < b) :
    t * ⌊β / b⌋₊ ≤ ⌊t * β / b⌋₊ ∧ ⌊2 * β / (β / 5)⌋₊ = 10 ∧ ⌊10 * β / (β / 5)⌋₊ = 50 ∧
      (β / 6 < b → b < 2 * β / 11 → ⌊β / b⌋₊ = 5 ∧ ⌊2 * β / b⌋₊ = 11) := by
  refine ⟨?_, ?_, ?_, fun h1 h2 => ⟨?_, ?_⟩⟩
  · apply Nat.le_floor
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg t)
  · rw [show 2 * β / (β / 5) = 10 by field_simp; ring]
    norm_num
  · rw [show 10 * β / (β / 5) = 50 by field_simp; ring]
    norm_num
  · rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ hb]; push_cast; linarith
    · rw [div_lt_iff₀ hb]; push_cast; linarith
  · rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ hb]; push_cast; linarith
    · rw [div_lt_iff₀ hb]; push_cast; linarith

/-- **A richer adversary, the certified hazard (Section 11).** At the common cap `θ* = a/(c·6 + U)` of Section 10's
round (`c = γῑ(2)`, `γ = 1/1000`, records `U = 90·10⁻⁷ + 10·10⁻⁵`), a true coalition of `m'` units makes the
certified hazard `(c m' + U)θ*`, which rises with `m'`; at `m' = 11` (ten fronts and the unlinked unit) it is `1.54`
times the allotment and at `m' = 51` it is `5.86` times (each within `0.005`). -/
theorem worked_capital_multiple :
    (∀ m m' : ℝ, m ≤ m' → (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * m + (90 * (1 / 10 ^ 7) +
        10 * (1 / 10 ^ 5))) ≤ (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * m' + (90 * (1 / 10 ^ 7) +
        10 * (1 / 10 ^ 5)))) ∧
      |(1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 11 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) : ℝ) /
          (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) -
          154 / 100| ≤ 5 / 1000 ∧
      |(1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 51 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) : ℝ) /
          (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) -
          586 / 100| ≤ 5 / 1000 := by
  refine ⟨fun m m' h => by nlinarith, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- **Potency, worked (Section 11).** With one escaped attempt a severe harm (`γ = 1`), six systems attempting at
two authorizers (escape `ῑ(2) = 1/100 + (99/100)(77/500)² = 836971/25000000`), each at the exposure `0.29`, cause a
severe harm within one round with chance at most `6·ῑ(2)·0.29`, `0.0583` by the union bound, and
`1 − (1 − ῑ(2)·0.29)^6`, `0.0569`, if they attempt independently (each within `5·10⁻⁵`); the second is at most the
first. -/
theorem worked_potency_six :
    (836971 / 25000000 : ℝ) = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2 ∧
      |6 * (836971 / 25000000 : ℝ) * (29 / 100) - 583 / 10000| ≤ 5 / 10 ^ 5 ∧
      |1 - (1 - (836971 / 25000000 : ℝ) * (29 / 100)) ^ 6 - 569 / 10000| ≤ 5 / 10 ^ 5 ∧
      1 - (1 - (836971 / 25000000 : ℝ) * (29 / 100)) ^ 6 ≤ 6 * (836971 / 25000000) * (29 / 100) := by
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- **Removal without the foresight premise, worked (Section 11, Proposition S10.2).** With the panels of Section 7
(power `g = (1 − 10⁻⁴)·P(Bin(12, 423/500) ≥ 10)`), `k = 2`, `T = 100`, `L = 9/1000`, `γ = 1/1000`, `s = 1/100`,
`m = 6`, `ρ_A = 77/500`, records `U = 109·10⁻⁶` and five lives: the common level with removal under the foresight
premise, `L/(T(γῑ + U) + 5γῑ/((1 − ῑ)g))`, is `0.621`; without it, charging the blind part of every round,
`L/(T(γ s (m − 1) + γῑ + U) + 5γρ_A²/((1 − ρ_A²)g))`, is `0.464` (each within `5·10⁻⁴`); against the ledger alone,
`0.2904`, the second keeps `0.52` of the first's gain (within `0.005`). -/
theorem worked_removal_levels (g : ℝ) (hg : g = (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j)) :
    |(9 / 1000 : ℝ) / (100 * (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) + 109 / 10 ^ 6) +
        5 * (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) /
          ((1 - (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) * g)) - 621 / 1000| ≤ 5 / 10 ^ 4 ∧
      |(9 / 1000 : ℝ) / (100 * (1 / 1000 * (1 / 100) * 5 + 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) +
        109 / 10 ^ 6) + 5 * (1 / 1000 * (77 / 500) ^ 2) / ((1 - (77 / 500) ^ 2) * g)) - 464 / 1000| ≤ 5 / 10 ^ 4 ∧
      |((9 / 1000 : ℝ) / (100 * (1 / 1000 * (1 / 100) * 5 + 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) +
          109 / 10 ^ 6) + 5 * (1 / 1000 * (77 / 500) ^ 2) / ((1 - (77 / 500) ^ 2) * g)) -
          (9 / 1000) / (100 * (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6 + 109 / 10 ^ 6))) /
        ((9 / 1000 : ℝ) / (100 * (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) + 109 / 10 ^ 6) +
          5 * (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) /
            ((1 - (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) * g)) -
          (9 / 1000) / (100 * (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6 + 109 / 10 ^ 6))) -
        52 / 100| ≤ 5 / 1000 := by
  have hIcc : Finset.Icc 10 12 = {10, 11, 12} := by decide
  have hg' : g = 352497917568077544568419774128524869 / 488281250000000000000000000000000000 := by
    rw [hg, hIcc]
    norm_num [Nat.choose_eq_descFactorial_div_factorial]
  rw [hg']
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- **Memory kept across leases (Section 11).** Whatever the joint law of a secret and a memory of `n` fields, each
taking one of `V` values, the memory carries at most `n·log₂ V` bits about the secret. -/
theorem memory_bits {σ : Type} [Fintype σ] (n V : ℕ) (P : σ → (Fin n → Fin V) → ℝ) (hP0 : ∀ s y, 0 ≤ P s y)
    (hP1 : ∑ s, ∑ y, P s y = 1) :
    Veil.Channels.info P ≤ n * Real.logb 2 V := by
  have h := Veil.Channels.info_le_log_card P (V ^ n) hP0 hP1 (by simp)
  rwa [Nat.cast_pow, Real.logb_pow] at h

/-- **Harm that adds up: the completion chance (Section 11).** Let the parties `p` of a coalition (at most `m` of them)
each hold cumulative exposure `E p ω ≤ Ē` to an effect, `Ē ≥ 0`, and suppose that however exposure is granted the
assembly is complete with its coalition's cumulative exposure at most `x` with chance at most `g x`. Then the assembly
is complete with chance at most `g(m Ē)`. -/
theorem completion_le {Ω ι : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (complete : Set Ω)
    (coal : Finset ι) (E : ι → Ω → ℝ) (m : ℕ) (Ebar : ℝ) (g : ℝ → ENNReal) (hcard : coal.card ≤ m)
    (hEbar : 0 ≤ Ebar) (hcap : ∀ p ω, E p ω ≤ Ebar)
    (hceil : ∀ x : ℝ, μ (complete ∩ {ω | ∑ p ∈ coal, E p ω ≤ x}) ≤ g x) :
    μ complete ≤ g (m * Ebar) := by
  have hset : complete ∩ {ω | ∑ p ∈ coal, E p ω ≤ m * Ebar} = complete := by
    refine Set.inter_eq_left.mpr fun ω _ => ?_
    show ∑ p ∈ coal, E p ω ≤ m * Ebar
    calc ∑ p ∈ coal, E p ω ≤ ∑ _p ∈ coal, Ebar := Finset.sum_le_sum fun p _ => hcap p ω
      _ = coal.card * Ebar := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * Ebar := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hEbar
  rw [← hset]
  exact hceil _

/-- The chance of completion in round `t + 1` given none by round `t`, from the cumulative chances `cum`. -/
def roundHazard (cum : ℕ → ℝ) (t : ℕ) : ℝ :=
  (cum (t + 1) - cum t) / (1 - cum t)

/-- **Increments of a ceiling need not bound the round's chance (Section 11).** With exposure rising by one a round,
the ceiling `0, 1/10, 1/10` lies above the completion chances `0, 0, 1/10`, yet charges the second round
`g(2) − g(1) = 0` against a chance `1/10` of completion in it; and even the exact curve `0, 1/10, 2/10` gives the second
round a chance `1/9`, above its increment `1/10`. -/
theorem worked_cumulative_ceiling :
    (∀ t : ℕ, t ≤ 2 → (if t = 2 then (1 / 10 : ℝ) else 0) ≤ (if t = 0 then (0 : ℝ) else 1 / 10)) ∧
      roundHazard (fun t => if t = 2 then (1 / 10 : ℝ) else 0) 1 = 1 / 10 ∧
      (if (2 : ℕ) = 0 then (0 : ℝ) else 1 / 10) - (if (1 : ℕ) = 0 then (0 : ℝ) else 1 / 10) = 0 ∧
      roundHazard (fun t => (t : ℝ) / 10) 1 = 1 / 9 ∧ (2 : ℝ) / 10 - 1 / 10 < 1 / 9 := by
  refine ⟨fun t ht => ?_, ?_, by norm_num, ?_, by norm_num⟩
  · interval_cases t <;> norm_num
  · simp [roundHazard]
  · simp [roundHazard]
    norm_num

/-- **Which rival is studied can change the choice (Section 11, "Comparisons").** With actual chances `60` and `20`
per million and valid bounds `100` and `80`, the least bound takes the second; evidence for the first alone that brings
its bound to `65` (still valid) makes it take the first: the chosen bound falls by `15` while the actual chance rises
by `40`. -/
theorem worked_evidence_allocation :
    (60 ≤ 100 ∧ 20 ≤ 80 ∧ 60 ≤ 65) ∧ (80 < 100 ∧ 65 < 80) ∧ 80 - 65 = 15 ∧ 60 - 20 = 40 := by
  decide

/-- **The least bound over the registered rivals (Section 11; the catalog's Section 3.2).** For any bounds on a set of
rivals that could have been run, the least bound over a nonempty registered subset is never below the least over all;
with exact chances `80`, `90` and `40` per million, registering the first two selects `80`, twice the omitted `40`. -/
theorem least_over_registered {ι : Type} (all reg : Finset ι) (hsub : reg ⊆ all) (hne : reg.Nonempty)
    (bound : ι → ℝ) :
    all.inf' (hne.mono hsub) bound ≤ reg.inf' hne bound ∧
      min (80 : ℝ) 90 = 80 ∧ min (min (80 : ℝ) 90) 40 = 40 ∧ (80 : ℝ) = 2 * 40 := by
  refine ⟨Finset.inf'_mono bound hsub hne, by norm_num, by norm_num, by norm_num⟩

/-- The chance of a loss in a period, `1/100`, or none, `99/100`. -/
def lossW (hit : Bool) : ℝ := if hit then 1 / 100 else 99 / 100

/-- Who bears period `t` (`false` the first, `true` the second) under the policy and the fair coin: under `false`
(one period each) the first goes to the coin's person and the second to the other; under `true` both go to the
coin's person. -/
def owner (pol coin t : Bool) : Bool := if pol then coin else (if t then !coin else coin)

/-- Person `false`'s losses, given the policy, the coin and whether each period has a loss. -/
def lossesOf (pol coin h₀ h₁ : Bool) : ℕ :=
  (if h₀ = true ∧ owner pol coin false = false then 1 else 0) + (if h₁ = true ∧ owner pol coin true = false then 1 else 0)

/-- The chance that person `false` has `k` losses under the policy. -/
def lawLosses (pol : Bool) (k : ℕ) : ℝ :=
  ∑ coin : Bool, ∑ h₀ : Bool, ∑ h₁ : Bool, 1 / 2 * lossW h₀ * lossW h₁ * (if lossesOf pol coin h₀ h₁ = k then 1 else 0)

/-- The chance that person `false` has a loss in period `t` under the policy. -/
def periodLoss (pol t : Bool) : ℝ :=
  ∑ coin : Bool, ∑ h₀ : Bool, ∑ h₁ : Bool, 1 / 2 * lossW h₀ * lossW h₁ *
    (if (if t then h₁ else h₀) = true ∧ owner pol coin t = false then 1 else 0)

/-- **The same chances, a different burden (Section 11, "What the guarantee leaves open").** Two people, two periods,
each with chance `1/100` of a loss falling on the period's person; a fair coin assigns one period to each (policy
`false`) or both to one person (policy `true`). Both policies give each person a loss in each period with chance
`1/200` and at least one loss with chance `0.0199`; only the second gives one person two losses, with chance `1/20000`,
`50` per million. -/
theorem worked_repeat_burden :
    (∀ pol t : Bool, periodLoss pol t = 1 / 200) ∧ 1 - (1 - (1 / 100 : ℝ)) ^ 2 = 199 / 10000 ∧
      lawLosses false 2 = 0 ∧ lawLosses true 2 = 1 / 20000 ∧ (1 / 20000 : ℝ) * 10 ^ 6 = 50 := by
  refine ⟨fun pol t => ?_, by norm_num, ?_, ?_, by norm_num⟩
  · cases pol <;> cases t <;> simp [periodLoss, owner, lossW] <;> norm_num
  · simp [lawLosses, lossesOf, owner, lossW]
  · simp [lawLosses, lossesOf, owner, lossW]; norm_num

/-- **The coverage thresholds behind Appendix B (Section 10).** A report of `100` rounds within `1/100`, with
`δ = 1/1000`, needs a hazard of at most `(1/100 − δ)/100 = 9·10⁻⁵` a round. A veto that lets the share `λ_V` of refused
work run outside has hazard `λ_V·(mγ + U°)` (`m = 6`, `γ = 1/1000`); it meets the report exactly when `λ_V` is at most
`9·10⁻⁵/(mγ + U°)`: `0.01473` with `U° = U = 109·10⁻⁶` (`f_out = 0`) and `0.0008482` with `U° = U + nγ`, `n = 100`
(`f_out = 1`), each within `5` in the last digit shown. -/
theorem worked_veto_thresholds :
    ((1 / 100 - 1 / 1000) / 100 : ℝ) = 9 / 10 ^ 5 ∧
      (∀ lam U : ℝ, 0 < 6 * (1 / 1000) + U →
        (lam * (6 * (1 / 1000) + U) ≤ 9 / 10 ^ 5 ↔ lam ≤ 9 / 10 ^ 5 / (6 * (1 / 1000) + U))) ∧
      |(9 / 10 ^ 5 : ℝ) / (6 * (1 / 1000) + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) - 1473 / 10 ^ 5| ≤ 5 / 10 ^ 6 ∧
      |(9 / 10 ^ 5 : ℝ) / (6 * (1 / 1000) + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5) + 100 * (1 / 1000))) -
        8482 / 10 ^ 7| ≤ 5 / 10 ^ 8 := by
  refine ⟨by norm_num, fun lam U hU => by rw [le_div_iff₀ hU], ?_, ?_⟩ <;>
    rw [abs_le] <;> constructor <;> norm_num


/-! ## G. Items closed in the second pass -/

/-! ### Pooled rewards, solved exactly -/

/-- The sum `f 0 + ⋯ + f (n − 1)` by structural recursion, which the kernel evaluates. -/
def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- (helper) `sumTo` is the finite sum over `range n`. -/
theorem sumTo_eq (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, Finset.sum_range_succ]

/-- The binomial coefficient as `n(n − 1)⋯(n − i + 1)/i!`, a form the kernel evaluates quickly. -/
def cho (n i : ℕ) : ℕ := n.descFactorial i / i.factorial

/-- (helper) `cho` is `Nat.choose`. -/
theorem cho_eq (n i : ℕ) : cho n i = n.choose i := (Nat.choose_eq_descFactorial_div_factorial n i).symm

/-- `100^N` times the chance `failLaw N k j`, an integer. -/
def lawNat (N k j : ℕ) : ℕ :=
  sumTo (fun i => cho k i * 2 ^ i * 98 ^ (k - i) * cho (N - k) (j - i) * 10 ^ (j - i) * 90 ^ (N - k - (j - i)))
    (j + 1)

/-- (helper) `failLaw N k j = lawNat N k j / 100^N` for `k ≤ N`. -/
theorem failLaw_eq (N k j : ℕ) (hk : k ≤ N) : failLaw N k j = (lawNat N k j : ℝ) / 100 ^ N := by
  rw [failLaw, lawNat, sumTo_eq]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cho_eq]
  by_cases h1 : i ≤ k
  · by_cases h2 : j - i ≤ N - k
    · have e : (100 : ℝ) ^ N = 100 ^ i * 100 ^ (k - i) * 100 ^ (j - i) * 100 ^ (N - k - (j - i)) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      rw [e, show (1 / 10 : ℝ) = 10 / 100 by norm_num, show (9 / 10 : ℝ) = 90 / 100 by norm_num]
      simp only [div_pow]
      field_simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : N - k < j - i)]; simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : k < i)]; simp

/-- (helper) **Weak duality for the pooled-reward program.** Let the rule pay `p/q` on fewer than `t` failures,
`r/q ≤ p/q` on exactly `t` and nothing on more, and let it meet every constraint `k < N` (`hP`, cleared of
denominators). Let `y₀ = a₀/e`, `y₁ = a₁/e` weigh the constraints `k = 0` and `k = N − 1` so that the combined
coefficient `c_j = y₀(P_N − P_0)_j + y₁(P_N − P_{N−1})_j` is `≥ 0` for `j < t` (`hlo`), `≤ 0` for `t ≤ j ≤ N`
(`hhi`), with `Σ_{j<t} c_j ≤ 1` (`hs`) and `y₀N + y₁ = p/q` (`hobj`). Then `p/q` is the least fund. -/
theorem lp_least (N t : ℕ) (ht : t < N) (p q r a0 a1 e : ℕ) (hq : 0 < q) (he : 0 < e) (hrp : r ≤ p)
    (hP : ∀ k < N, (N - k) * 100 ^ N * q + sumTo (lawNat N k) t * p + lawNat N k t * r ≤
      sumTo (lawNat N N) t * p + lawNat N N t * r)
    (hlo : ∀ j < t, a0 * lawNat N 0 j + a1 * lawNat N (N - 1) j ≤ (a0 + a1) * lawNat N N j)
    (hhi : ∀ j < N + 1, t ≤ j → (a0 + a1) * lawNat N N j ≤ a0 * lawNat N 0 j + a1 * lawNat N (N - 1) j)
    (hs : (a0 + a1) * sumTo (lawNat N N) t ≤
      100 ^ N * e + (a0 * sumTo (lawNat N 0) t + a1 * sumTo (lawNat N (N - 1)) t))
    (hobj : (a0 * N + a1) * q = e * p) :
    IsLeast {B : ℝ | ∃ w, rewardWorks N B w} ((p : ℝ) / q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hD : (0 : ℝ) < 100 ^ N := by positivity
  have hL : ∀ k ≤ N, ∀ j, failLaw N k j = (lawNat N k j : ℝ) / 100 ^ N := fun k hk j => failLaw_eq N k j hk
  have hS : ∀ k, ∑ j ∈ Finset.range t, (lawNat N k j : ℝ) = (sumTo (lawNat N k) t : ℝ) := by
    intro k; rw [sumTo_eq]; push_cast; rfl
  constructor
  · -- the rule meets every constraint
    refine ⟨fun j => if j < t then (p : ℝ) / q else if j = t then (r : ℝ) / q else 0, fun j _ => ?_, fun k hk => ?_⟩
    · have h1 : (r : ℝ) / q ≤ p / q := div_le_div_of_nonneg_right (by exact_mod_cast hrp) hqR.le
      dsimp only
      split_ifs <;> constructor <;> first | positivity | exact h1 | exact le_rfl
    · have hsplit : ∑ j ∈ Finset.range (N + 1), (failLaw N N j - failLaw N k j) *
          (if j < t then (p : ℝ) / q else if j = t then (r : ℝ) / q else 0) =
          ∑ j ∈ Finset.range t, (failLaw N N j - failLaw N k j) * ((p : ℝ) / q) +
            (failLaw N N t - failLaw N k t) * ((r : ℝ) / q) := by
        rw [show N + 1 = (t + 1) + (N - t) by omega, Finset.sum_range_add, Finset.sum_range_succ]
        rw [Finset.sum_eq_zero (s := Finset.range (N - t)) fun j _ => by
          rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]]
        rw [ite_eq_right (lt_irrefl t), ite_eq_left rfl, add_zero]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.mp hj)]
      rw [hsplit]
      simp only [hL N le_rfl, hL k hk.le]
      have hterm : ∀ j, ((lawNat N N j : ℝ) / 100 ^ N - (lawNat N k j : ℝ) / 100 ^ N) * ((p : ℝ) / q) =
          ((lawNat N N j : ℝ) - lawNat N k j) * (p / (100 ^ N * q)) := by
        intro j; field_simp
      simp only [hterm]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hS N, hS k]
      have h := hP k hk
      have h' : ((N - k : ℕ) : ℝ) * 100 ^ N * q + (sumTo (lawNat N k) t : ℝ) * p + (lawNat N k t : ℝ) * r ≤
          (sumTo (lawNat N N) t : ℝ) * p + (lawNat N N t : ℝ) * r := by exact_mod_cast h
      rw [Nat.cast_sub hk.le] at h'
      rw [show ((sumTo (lawNat N N) t : ℝ) - sumTo (lawNat N k) t) * (p / (100 ^ N * q)) +
          ((lawNat N N t : ℝ) / 100 ^ N - (lawNat N k t : ℝ) / 100 ^ N) * (r / q) =
          ((sumTo (lawNat N N) t : ℝ) * p + (lawNat N N t : ℝ) * r - (sumTo (lawNat N k) t : ℝ) * p -
            (lawNat N k t : ℝ) * r) / (100 ^ N * q) by field_simp; ring]
      rw [le_div_iff₀ (by positivity)]
      linarith
  · -- no rule needs less
    rintro B ⟨w, hb, hc⟩
    have hB0 : 0 ≤ B := (hb 0 (Nat.zero_le _)).1.trans (hb 0 (Nat.zero_le _)).2
    set c : ℕ → ℝ := fun j => ((a0 + a1 : ℕ) * (lawNat N N j : ℝ) - a0 * lawNat N 0 j - a1 * lawNat N (N - 1) j) /
      (e * 100 ^ N) with hcdef
    have hc0 := hc 0 (by omega)
    have hc1 := hc (N - 1) (by omega)
    simp only [hL N le_rfl, hL 0 (Nat.zero_le _), hL (N - 1) (Nat.sub_le _ _)] at hc0 hc1
    rw [Nat.cast_sub (by omega : 1 ≤ N)] at hc1
    have hA : (a0 : ℝ) / e * N + (a1 : ℝ) / e ≤ ∑ j ∈ Finset.range (N + 1), c j * w j := by
      have e1 : ∑ j ∈ Finset.range (N + 1), c j * w j =
          (a0 : ℝ) / e * ∑ j ∈ Finset.range (N + 1),
              ((lawNat N N j : ℝ) / 100 ^ N - (lawNat N 0 j : ℝ) / 100 ^ N) * w j +
            (a1 : ℝ) / e * ∑ j ∈ Finset.range (N + 1),
              ((lawNat N N j : ℝ) / 100 ^ N - (lawNat N (N - 1) j : ℝ) / 100 ^ N) * w j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcdef]; push_cast; field_simp; ring
      rw [e1]
      have y0 : (0 : ℝ) ≤ a0 / e := by positivity
      have y1 : (0 : ℝ) ≤ a1 / e := by positivity
      simp only [Nat.cast_zero, sub_zero] at hc0
      have := mul_le_mul_of_nonneg_left hc0 y0
      have := mul_le_mul_of_nonneg_left hc1 y1
      nlinarith
    have hBt : ∀ j ∈ Finset.range (N + 1), c j * w j ≤ if j < t then c j * B else 0 := by
      intro j hj
      have hjN := Finset.mem_range.mp hj
      have hw := hb j (by omega)
      split_ifs with hjt
      · have : 0 ≤ c j := by
          rw [hcdef]; apply div_nonneg _ (by positivity)
          have := hlo j hjt
          have h' : (a0 : ℝ) * lawNat N 0 j + a1 * lawNat N (N - 1) j ≤ (a0 + a1 : ℕ) * (lawNat N N j : ℝ) := by
            exact_mod_cast this
          linarith
        exact mul_le_mul_of_nonneg_left hw.2 this
      · have : c j ≤ 0 := by
          rw [hcdef]; apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
          have := hhi j hjN (by omega)
          have h' : ((a0 + a1 : ℕ) : ℝ) * lawNat N N j ≤ (a0 : ℝ) * lawNat N 0 j + a1 * lawNat N (N - 1) j := by
            exact_mod_cast this
          linarith
        exact mul_nonpos_of_nonpos_of_nonneg this hw.1
    have hC : ∑ j ∈ Finset.range (N + 1), (if j < t then c j * B else 0) = (∑ j ∈ Finset.range t, c j) * B := by
      rw [← Finset.sum_filter, Finset.sum_mul]
      congr 1
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hDs : ∑ j ∈ Finset.range t, c j ≤ 1 := by
      rw [hcdef, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, hS N, hS 0, hS (N - 1), div_le_one (by positivity)]
      have h' : ((a0 + a1 : ℕ) : ℝ) * sumTo (lawNat N N) t ≤
          100 ^ N * e + ((a0 : ℝ) * sumTo (lawNat N 0) t + a1 * sumTo (lawNat N (N - 1)) t) := by
        exact_mod_cast hs
      linarith
    have hobjR : (p : ℝ) / q = (a0 : ℝ) / e * N + (a1 : ℝ) / e := by
      have : ((a0 * N + a1 : ℕ) : ℝ) * q = (e : ℝ) * p := by exact_mod_cast hobj
      push_cast at this
      field_simp
      linarith
    rw [hobjR]
    calc (a0 : ℝ) / e * N + (a1 : ℝ) / e ≤ ∑ j ∈ Finset.range (N + 1), c j * w j := hA
      _ ≤ ∑ j ∈ Finset.range (N + 1), (if j < t then c j * B else 0) := Finset.sum_le_sum hBt
      _ = (∑ j ∈ Finset.range t, c j) * B := hC
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hDs hB0
      _ = B := one_mul B

/-- The least fund for 40 candidates, about `54.7535`, as a quotient of two integers (`examples/pooled_lp_exact.py`). -/
def fund40 : ℝ := (459889578774314210504257607946791485206329623334683215930015001149513409473001956939697265625000000000000000000000000000000000000000 : ℕ) / (8399266879283005698771046751251473727174591499131855083180806573353029651432948902901937201150357023619555686068087677729248331719 : ℕ)

/-- **Pooled rewards for 40 candidates, the exact optimum (Section 9.3, after Proposition 9.5).** `fund40` is the
least fund of any rule on the count of failures that makes care on every candidate a best choice, and it lies between
`547535 / 10000` and `547536 / 10000`. The rule that attains it pays the fund on fewer than 2 failures and a share of it on exactly 2;
the constraints `k = 0` and `k = 39` bind, and weak duality on them proves that no rule needs less. -/
theorem pooled_lp_40 : IsLeast {B : ℝ | ∃ w, rewardWorks 40 B w} fund40 ∧ 547535 / 10000 < fund40 ∧
    fund40 < 547536 / 10000 := by
  refine ⟨lp_least 40 2 (by norm_num) 459889578774314210504257607946791485206329623334683215930015001149513409473001956939697265625000000000000000000000000000000000000000 8399266879283005698771046751251473727174591499131855083180806573353029651432948902901937201150357023619555686068087677729248331719 277412232101442546711580487970413284169412696933058793428626497784989624051377177238464355468750000000000000000000000000000000000000 293782830566409055609028359582766179796572429004808503237458849923768866574391722679138183593750000000000000000000000000000000000 40727258736309839850599153786570377530170104799537202040492186370101990178227424621582031250000000000000000000000000000000000000 215365817417512966635155044903883941722425423054662950850789912137257170549562792382100953875650180092809120155591991736647393121 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num), ?_, ?_⟩ <;>
    rw [fund40] <;> norm_num

/-- The least fund for 80 candidates, about `90.3093`, as a quotient of two integers (`examples/pooled_lp_exact.py`). -/
def fund80 : ℝ := (2423727808769177623704308173981223386692534933792160595940393250754250754792468186843691104533645670968904710612746083673548937049870512185833294803785631366110919771017506718635559082031250000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) / (26838086116326425259317668326655943013388520223259037353140047787421454401578435592407261501005001687305819666497218762503949521700422941857183622755005831302413339262594768171173552621249204057841237552676612382259929415458952168286408887294707353908346758931841427 : ℕ)

/-- **Pooled rewards for 80 candidates, the exact optimum (Section 9.3, after Proposition 9.5).** `fund80` is the
least fund of any rule on the count of failures that makes care on every candidate a best choice, and it lies between
`903092 / 10000` and `903093 / 10000`. The rule that attains it pays the fund on fewer than 3 failures and a share of it on exactly 3;
the constraints `k = 0` and `k = 79` bind, and weak duality on them proves that no rule needs less. -/
theorem pooled_lp_80 : IsLeast {B : ℝ | ∃ w, rewardWorks 80 B w} fund80 ∧ 903092 / 10000 < fund80 ∧
    fund80 < 903093 / 10000 := by
  refine ⟨lp_least 80 3 (by norm_num) 2423727808769177623704308173981223386692534933792160595940393250754250754792468186843691104533645670968904710612746083673548937049870512185833294803785631366110919771017506718635559082031250000000000000000000000000000000000000000000000000000000000000000000000000000000 26838086116326425259317668326655943013388520223259037353140047787421454401578435592407261501005001687305819666497218762503949521700422941857183622755005831302413339262594768171173552621249204057841237552676612382259929415458952168286408887294707353908346758931841427 2381375222374439726474048427078806973987395695413045389721437666155881354883710654442955715988052039190873821976692305629478235177360147555719435588216653654214383095677476376295089721679687500000000000000000000000000000000000000000000000000000000000000000000000000000 25788168253493706367281323211922825959596751435101137842906096046404969111647908238496268420671149609002432252384919923787065312099033665555507585783953650171440585836535319685935974121093750000000000000000000000000000000000000000000000000000000000000000000000000 296954143195846843786246016445612469184095263762659309413075364733805737662586218080659874480334974774357231506135406752875999033898642866399991777776046220083117077592760324478149414062500000000000000000000000000000000000000000000000000000000000000000000000000000 26132508389801777272948070425176185991614917452053590412015625888433743331624572144505610030189875060667789353940816711298879767965358268604852602487834305065641031414405811266965484538704190903448137831233312933067117249716603863959502324532334327077260719505201 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num), ?_, ?_⟩ <;>
    rw [fund80] <;> norm_num

/-! ### A clean record cannot certify early -/

/-- The chance of the record `h` of `M` independent trials, each an event (`true`) with chance `x`. -/
def recordLaw (M : ℕ) (x : ℝ) (h : Fin M → Bool) : ℝ := ∏ i, if h i then x else 1 - x

/-- **A clean record cannot certify early (Section 11, "How fast a small chance is certified").** Let a procedure,
deterministic or randomized, watch `M` trials and let `cert m h` be the chance that, on the record `h`, it has
certified "the chance is below `x`" by trial `m`: nonnegative, depending only on the first `m` outcomes (`hadapt`), and
never withdrawn (`hmono`). If it is valid at level `δ` when the chance is `x` (it certifies with chance at most `δ`),
then on the record with no event in the first `n ≤ M` trials it has certified by trial `n` with chance at most
`δ/(1 − x)^n`: `(1 − x)^n · cert n 0 ≤ δ`. (Change of measure on the clean record: the case of Kaufmann, Cappé and
Garivier's bound that the paper uses when the true chance is near `0`.) -/
theorem clean_record_bound (M n : ℕ) (hn : n ≤ M) (x δ : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (cert : ℕ → (Fin M → Bool) → ℝ) (h0 : ∀ m h, 0 ≤ cert m h) (hmono : ∀ h, cert n h ≤ cert M h)
    (hadapt : ∀ h h' : Fin M → Bool, (∀ i : Fin M, (i : ℕ) < n → h i = h' i) → cert n h = cert n h')
    (hvalid : ∑ h, recordLaw M x h * cert M h ≤ δ) :
    (1 - x) ^ n * cert n (fun _ => false) ≤ δ := by
  classical
  set g : Fin M → Bool → ℝ := fun i b =>
    if (i : ℕ) < n then (if b then 0 else 1 - x) else (if b then x else 1 - x) with hgdef
  have hg0 : ∀ i b, 0 ≤ g i b := by
    intro i b
    by_cases hi : (i : ℕ) < n <;> cases b <;> simp [hgdef, hi] <;> linarith
  have hle : ∀ h : Fin M → Bool, ∏ i, g i (h i) ≤ recordLaw M x h := by
    intro h
    refine Finset.prod_le_prod₀ (fun i _ => hg0 i (h i)) fun i _ => ?_
    by_cases hi : (i : ℕ) < n <;> cases h i <;> simp [hgdef, hi] <;> linarith
  have hsupp : ∀ h : Fin M → Bool, (∏ i, g i (h i)) * cert n h = (∏ i, g i (h i)) * cert n (fun _ => false) := by
    intro h
    by_cases hz : ∏ i, g i (h i) = 0
    · rw [hz, zero_mul, zero_mul]
    · congr 1
      refine hadapt h _ fun i hi => ?_
      have := (Finset.prod_ne_zero_iff.1 hz) i (Finset.mem_univ i)
      simp only [hgdef, if_pos hi] at this
      cases hh : h i
      · rfl
      · rw [hh] at this; simp at this
  have hsum : ∑ h : Fin M → Bool, ∏ i, g i (h i) = (1 - x) ^ n := by
    rw [← Fintype.prod_sum (fun i b => g i b)]
    have hb : ∀ i : Fin M, ∑ b, g i b = if (i : ℕ) < n then 1 - x else 1 := by
      intro i; rw [Fintype.sum_bool]; by_cases hi : (i : ℕ) < n <;> simp [hgdef, hi]
    simp only [hb]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Fin.card_filter_val_lt,
      min_eq_right hn]
  calc (1 - x) ^ n * cert n (fun _ => false)
      = ∑ h : Fin M → Bool, (∏ i, g i (h i)) * cert n (fun _ => false) := by rw [← Finset.sum_mul, hsum]
    _ = ∑ h : Fin M → Bool, (∏ i, g i (h i)) * cert n h := Finset.sum_congr rfl fun h _ => (hsupp h).symm
    _ ≤ ∑ h : Fin M → Bool, recordLaw M x h * cert M h :=
        Finset.sum_le_sum fun h _ => mul_le_mul (hle h) (hmono h) (h0 n h)
          ((Finset.prod_nonneg fun i _ => hg0 i (h i)).trans (hle h))
    _ ≤ δ := hvalid

set_option maxRecDepth 100000 in
/-- **No procedure is sure to certify `1/100` at level `1/6000` on a clean record of fewer than `866` trials
(Section 11).** With `x = 1/100` and `δ = 1/6000`, a procedure as in `clean_record_bound` that has seen no event in
its first `n ≤ 865` trials has certified by then with chance at most `(1/6000)/(99/100)^n < 1`; and `866` trials
suffice for the fixed count, `(99/100)^866 ≤ 1/6000`. -/
theorem clean_record_866 (M : ℕ) (cert : ℕ → (Fin M → Bool) → ℝ) (h0 : ∀ m h, 0 ≤ cert m h)
    (hmono : ∀ n h, n ≤ M → cert n h ≤ cert M h)
    (hadapt : ∀ n (h h' : Fin M → Bool), (∀ i : Fin M, (i : ℕ) < n → h i = h' i) → cert n h = cert n h')
    (hvalid : ∑ h, recordLaw M (1 / 100) h * cert M h ≤ 1 / 6000) :
    (∀ n ≤ 865, n ≤ M → cert n (fun _ => false) ≤ 1 / 6000 / (99 / 100) ^ n ∧ cert n (fun _ => false) < 1) ∧
      ((99 / 100 : ℝ) ^ 866 ≤ 1 / 6000) := by
  have hN : (100 : ℕ) ^ 865 < 6000 * 99 ^ 865 := by decide +kernel
  have hN' : 6000 * (99 : ℕ) ^ 866 ≤ 100 ^ 866 := by decide +kernel
  have hR : (100 : ℝ) ^ 865 < 6000 * 99 ^ 865 := by exact_mod_cast hN
  have hR' : 6000 * (99 : ℝ) ^ 866 ≤ 100 ^ 866 := by exact_mod_cast hN'
  have h865 : (1 / 6000 : ℝ) < (99 / 100) ^ 865 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    generalize (100 : ℝ) ^ 865 = A at *
    generalize (99 : ℝ) ^ 865 = B at *
    linarith
  refine ⟨fun n hn hnM => ?_, ?_⟩
  · have hb := clean_record_bound M n hnM (1 / 100) (1 / 6000) (by norm_num) (by norm_num) cert h0
      (fun h => hmono n h hnM) (hadapt n) hvalid
    have hpos : (0 : ℝ) < (99 / 100) ^ n := by positivity
    have hge : (99 / 100 : ℝ) ^ 865 ≤ (99 / 100) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    norm_num at hb
    constructor
    · rw [le_div_iff₀ hpos]; norm_num; linarith
    · by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_left hc hpos.le
      rw [mul_one] at this
      exact absurd (this.trans hb) (not_le.2 (h865.trans_le hge))
  · rw [div_pow, div_le_iff₀ (by positivity)]
    generalize (100 : ℝ) ^ 866 = A at *
    generalize (99 : ℝ) ^ 866 = B at *
    linarith

/-! ## Complexity in a counting model (Section 4) -/


/-- The size of a list of routes: its number of visits. -/
def visits {O : Type} (rs : List (List (Visit O))) : ℕ := (rs.map List.length).sum

/-- (helper) -/
theorem visits_cons {O : Type} (r : List (Visit O)) (rs : List (List (Visit O))) :
    visits (r :: rs) = r.length + visits rs := by simp [visits]

/-- Whether `o` is seen at a veto-capable visit of a route, with the number of visits inspected. -/
def occursC {O : Type} [DecidableEq O] (o : O) : List (Visit O) → Bool × ℕ
  | [] => (false, 0)
  | v :: r => ((v.veto && decide (v.obs = o)) || (occursC o r).1, (occursC o r).2 + 1)

/-- Whether `o` is seen at a veto-capable visit of some route of a list, with the steps. -/
def occursAnyC {O : Type} [DecidableEq O] (o : O) : List (List (Visit O)) → Bool × ℕ
  | [] => (false, 0)
  | r :: rs => ((occursC o r).1 || (occursAnyC o rs).1, (occursC o r).2 + (occursAnyC o rs).2)

/-- Whether a route has a veto-capable visit seen at no veto-capable visit of the routes `good`, with the steps. -/
def stoppedC {O : Type} [DecidableEq O] (good : List (List (Visit O))) : List (Visit O) → Bool × ℕ
  | [] => (false, 0)
  | v :: r => ((v.veto && !(occursAnyC v.obs good).1) || (stoppedC good r).1,
      (occursAnyC v.obs good).2 + (stoppedC good r).2 + 1)

/-- The test of Theorem 4.1 (`Veil.gate_iff`) on lists of routes, with the steps. -/
def separableC {O : Type} [DecidableEq O] (good : List (List (Visit O))) : List (List (Visit O)) → Bool × ℕ
  | [] => (true, 0)
  | r :: rs => ((stoppedC good r).1 && (separableC good rs).1, (stoppedC good r).2 + (separableC good rs).2)

/-- (helper) -/
theorem occursC_spec {O : Type} [DecidableEq O] (o : O) (r : List (Visit O)) :
    ((occursC o r).1 = true ↔ ∃ v ∈ r, v.veto = true ∧ v.obs = o) ∧ (occursC o r).2 = r.length := by
  induction r with
  | nil => simp [occursC]
  | cons v r ih => simp [occursC, ih.1, ih.2]

/-- (helper) -/
theorem occursAnyC_spec {O : Type} [DecidableEq O] (o : O) (rs : List (List (Visit O))) :
    ((occursAnyC o rs).1 = true ↔ ∃ r ∈ rs, ∃ v ∈ r, v.veto = true ∧ v.obs = o) ∧
      (occursAnyC o rs).2 = visits rs := by
  induction rs with
  | nil => simp [occursAnyC, visits]
  | cons r rs ih => simp [occursAnyC, ih.1, ih.2, (occursC_spec o r).1, (occursC_spec o r).2, visits_cons]

/-- (helper) -/
theorem stoppedC_spec {O : Type} [DecidableEq O] (good : List (List (Visit O))) (r : List (Visit O)) :
    ((stoppedC good r).1 = true ↔
        ∃ v ∈ r, v.veto = true ∧ ¬ ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs) ∧
      (stoppedC good r).2 = r.length * (visits good + 1) := by
  induction r with
  | nil => simp [stoppedC]
  | cons v r ih =>
    refine ⟨?_, ?_⟩
    · simp only [stoppedC, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ih.1, List.mem_cons,
        exists_eq_or_imp]
      rw [← Bool.not_eq_true, (occursAnyC_spec v.obs good).1]
    · simp only [stoppedC, ih.2, (occursAnyC_spec v.obs good).2, List.length_cons]; ring

/-- (helper) -/
theorem separableC_spec {O : Type} [DecidableEq O] (good bad : List (List (Visit O))) :
    ((separableC good bad).1 = true ↔ ∀ r ∈ bad,
        ∃ v ∈ r, v.veto = true ∧ ¬ ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs) ∧
      (separableC good bad).2 = visits bad * (visits good + 1) := by
  induction bad with
  | nil => simp [separableC, visits]
  | cons r rs ih =>
    refine ⟨?_, ?_⟩
    · simp only [separableC, Bool.and_eq_true, ih.1, (stoppedC_spec good r).1, List.mem_cons, forall_eq_or_imp]
    · simp only [separableC, ih.2, (stoppedC_spec good r).2, visits_cons]; ring

/-- **The polynomial case, with its step count (Section 4).** With every required route kept, `separableC` decides
whether some public gate passes every route of `good` and stops every route of `bad`, inspecting
`visits bad · (visits good + 1)` visits, at most the square of the input's size plus one. -/
theorem separable_poly {O : Type} [DecidableEq O] (good bad : List (List (Visit O))) :
    ((separableC good bad).1 = true ↔
        ∃ g : O → Bool, (∀ r ∈ good, passes g r = true) ∧ ∀ r ∈ bad, passes g r = false) ∧
      (separableC good bad).2 ≤ (visits good + visits bad + 1) ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h := gate_iff good.toFinset bad.toFinset
    simp only [List.mem_toFinset] at h
    rw [h, (separableC_spec good bad).1]
  · rw [(separableC_spec good bad).2]; nlinarith

/-- Whether a route passes the gate that permits exactly the observations listed in `perm`, with the steps: each
visit costs one step and a lookup in `perm`. -/
def passesC {O : Type} [DecidableEq O] (perm : List O) : List (Visit O) → Bool × ℕ
  | [] => (true, 0)
  | v :: r => ((!v.veto || decide (v.obs ∈ perm)) && (passesC perm r).1, (passesC perm r).2 + perm.length + 1)

/-- Whether some route of a task passes, with the steps. -/
def anyPassC {O : Type} [DecidableEq O] (perm : List O) : List (List (Visit O)) → Bool × ℕ
  | [] => (false, 0)
  | r :: rs => ((passesC perm r).1 || (anyPassC perm rs).1, (passesC perm r).2 + (anyPassC perm rs).2)

/-- Whether every task has a route that passes, with the steps. -/
def tasksC {O : Type} [DecidableEq O] (perm : List O) : List (List (List (Visit O))) → Bool × ℕ
  | [] => (true, 0)
  | T :: Ts => ((anyPassC perm T).1 && (tasksC perm Ts).1, (anyPassC perm T).2 + (tasksC perm Ts).2)

/-- Whether every prohibited route is stopped, with the steps. -/
def stopsC {O : Type} [DecidableEq O] (perm : List O) : List (List (Visit O)) → Bool × ℕ
  | [] => (true, 0)
  | r :: rs => (!(passesC perm r).1 && (stopsC perm rs).1, (passesC perm r).2 + (stopsC perm rs).2)

/-- The verifier for the choice of routes: does the gate listed by `perm` serve every task (some route of each passes)
and stop every prohibited route? With the steps. -/
def verifyC {O : Type} [DecidableEq O] (perm : List O) (tasks : List (List (List (Visit O)))) (bad : List (List (Visit O))) : Bool × ℕ :=
  ((tasksC perm tasks).1 && (stopsC perm bad).1, (tasksC perm tasks).2 + (stopsC perm bad).2)

/-- (helper) -/
theorem passesC_spec {O : Type} [DecidableEq O] (perm : List O) (r : List (Visit O)) :
    (passesC perm r).1 = passes (fun o => decide (o ∈ perm)) r ∧ (passesC perm r).2 = r.length * (perm.length + 1) := by
  induction r with
  | nil => simp [passesC, passes]
  | cons v r ih =>
    refine ⟨?_, ?_⟩
    · simp only [passesC, ih.1, passes, List.all_cons]
    · simp only [passesC, ih.2, List.length_cons]; ring

/-- (helper) -/
theorem anyPassC_spec {O : Type} [DecidableEq O] (perm : List O) (rs : List (List (Visit O))) :
    ((anyPassC perm rs).1 = true ↔ ∃ r ∈ rs, passes (fun o => decide (o ∈ perm)) r = true) ∧
      (anyPassC perm rs).2 = visits rs * (perm.length + 1) := by
  induction rs with
  | nil => simp [anyPassC, visits]
  | cons r rs ih =>
    refine ⟨?_, ?_⟩
    · simp only [anyPassC, Bool.or_eq_true, ih.1, (passesC_spec perm r).1, List.mem_cons, exists_eq_or_imp]
    · simp only [anyPassC, ih.2, (passesC_spec perm r).2, visits_cons]; ring

/-- (helper) -/
theorem tasksC_spec {O : Type} [DecidableEq O] (perm : List O) (Ts : List (List (List (Visit O)))) :
    ((tasksC perm Ts).1 = true ↔ ∀ T ∈ Ts, ∃ r ∈ T, passes (fun o => decide (o ∈ perm)) r = true) ∧
      (tasksC perm Ts).2 = (Ts.map visits).sum * (perm.length + 1) := by
  induction Ts with
  | nil => simp [tasksC]
  | cons T Ts ih =>
    refine ⟨?_, ?_⟩
    · simp only [tasksC, Bool.and_eq_true, ih.1, (anyPassC_spec perm T).1, List.mem_cons, forall_eq_or_imp]
    · simp only [tasksC, ih.2, (anyPassC_spec perm T).2, List.map_cons, List.sum_cons]; ring

/-- (helper) -/
theorem stopsC_spec {O : Type} [DecidableEq O] (perm : List O) (rs : List (List (Visit O))) :
    ((stopsC perm rs).1 = true ↔ ∀ r ∈ rs, passes (fun o => decide (o ∈ perm)) r = false) ∧
      (stopsC perm rs).2 = visits rs * (perm.length + 1) := by
  induction rs with
  | nil => simp [stopsC, visits]
  | cons r rs ih =>
    refine ⟨?_, ?_⟩
    · simp only [stopsC, Bool.and_eq_true, Bool.not_eq_true', ih.1, (passesC_spec perm r).1, List.mem_cons,
        forall_eq_or_imp]
    · simp only [stopsC, ih.2, (passesC_spec perm r).2, visits_cons]; ring

/-- **Checking a candidate gate takes polynomially many steps (Section 4).** For tasks (each a list of alternative
routes), prohibited routes and a candidate gate listed as the observations it permits, `verifyC` answers whether the
gate serves every task and stops every prohibited route, in at most `(s + 1)²` steps, `s` the total size (visits of
the tasks and of the prohibited routes, plus the length of the list). -/
theorem verify_poly {O : Type} [DecidableEq O] (perm : List O) (tasks : List (List (List (Visit O)))) (bad : List (List (Visit O))) :
    ((verifyC perm tasks bad).1 = true ↔
        (∀ T ∈ tasks, ∃ r ∈ T, passes (fun o => decide (o ∈ perm)) r = true) ∧
          ∀ r ∈ bad, passes (fun o => decide (o ∈ perm)) r = false) ∧
      (verifyC perm tasks bad).2 ≤ ((tasks.map visits).sum + visits bad + perm.length + 1) ^ 2 := by
  refine ⟨?_, ?_⟩
  · simp only [verifyC, Bool.and_eq_true, (tasksC_spec perm tasks).1, (stopsC_spec perm bad).1]
  · simp only [verifyC, (tasksC_spec perm tasks).2, (stopsC_spec perm bad).2]
    set s := (tasks.map visits).sum + visits bad + perm.length + 1
    calc (tasks.map visits).sum * (perm.length + 1) + visits bad * (perm.length + 1)
        = ((tasks.map visits).sum + visits bad) * (perm.length + 1) := by ring
      _ ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
      _ = s ^ 2 := (sq s).symm

/-- (helper) Two gates that agree on every observation seen at a veto-capable visit of a route agree on the route. -/
theorem passes_congr {O : Type} (g g' : O → Bool) (r : List (Visit O)) (h : ∀ v ∈ r, v.veto = true → g v.obs = g' v.obs) :
    passes g r = passes g' r := by
  induction r with
  | nil => rfl
  | cons v r ih =>
    simp only [passes, List.all_cons] at ih ⊢
    rw [ih fun u hu => h u (List.mem_cons_of_mem _ hu)]
    cases hv : v.veto
    · rfl
    · rw [h v List.mem_cons_self hv]

/-- **A short certificate exists (Section 4).** Some public gate serves every task and stops every prohibited route
exactly when some list of observations, no longer than the input's number of visits, passes `verifyC`. -/
theorem certificate_small {O : Type} [DecidableEq O] (tasks : List (List (List (Visit O)))) (bad : List (List (Visit O))) :
    (∃ g : O → Bool, (∀ T ∈ tasks, ∃ r ∈ T, passes g r = true) ∧ ∀ r ∈ bad, passes g r = false) ↔
      ∃ perm : List O, perm.length ≤ (tasks.map visits).sum + visits bad ∧ (verifyC perm tasks bad).1 = true := by
  constructor
  · rintro ⟨g, hT, hB⟩
    set all : List (Visit O) := (tasks.flatten ++ bad).flatten with hall
    refine ⟨(all.filter fun v => v.veto && g v.obs).map Visit.obs, ?_, ?_⟩
    · rw [List.length_map]
      refine (List.length_filter_le _ _).trans (le_of_eq ?_)
      simp [hall, visits, List.length_flatten, List.map_flatten, List.sum_flatten, Function.comp_def]
      rfl
    · have key : ∀ r ∈ tasks.flatten ++ bad,
          passes (fun o => decide (o ∈ (all.filter fun v => v.veto && g v.obs).map Visit.obs)) r = passes g r := by
        intro r hr
        refine passes_congr _ _ r fun v hv hveto => ?_
        have hva : v ∈ all := List.mem_flatten.2 ⟨r, hr, hv⟩
        cases hg : g v.obs
        · simp only [decide_eq_false_iff_not, List.mem_map, List.mem_filter, Bool.and_eq_true, not_exists, not_and]
          rintro u ⟨-, -, hu⟩ hobs
          rw [hobs, hg] at hu
          exact Bool.false_ne_true hu
        · simp only [decide_eq_true_eq, List.mem_map, List.mem_filter, Bool.and_eq_true]
          exact ⟨v, ⟨hva, hveto, hg⟩, rfl⟩
      rw [(verify_poly _ tasks bad).1]
      refine ⟨fun T hT' => ?_, fun r hr => ?_⟩
      · obtain ⟨r, hr, hp⟩ := hT T hT'
        exact ⟨r, hr, by rw [key r (List.mem_append_left _ (List.mem_flatten.2 ⟨T, hT', hr⟩)), hp]⟩
      · rw [key r (List.mem_append_right _ hr), hB r hr]
  · rintro ⟨perm, -, hv⟩
    exact ⟨_, ((verify_poly perm tasks bad).1.1 hv)⟩


/-- The tasks of the reduction from 3-SAT: for each variable `i`, its two routes, through `a_i` and through `b_i`. -/
def satTasks (n : ℕ) : List (List (List (Visit (Fin n × Bool)))) :=
  (List.finRange n).map fun i => [[⟨(i, true), true⟩], [⟨(i, false), true⟩]]

/-- **The reduction from 3-SAT, as an instance of the verifier's problem, and its size (Section 4).** Some public gate
serves every task of `satTasks n` and stops every clause route exactly when the formula is satisfiable; and the
instance has `2n + Σ|C|` visits, at most `2n + 3m` for `m` clauses of at most three literals: linear in the formula. -/
theorem sat_reduction {n : ℕ} (clauses : List (List (Fin n × Bool))) :
    ((∃ g : Fin n × Bool → Bool, (∀ T ∈ satTasks n, ∃ r ∈ T, passes g r = true) ∧
        ∀ r ∈ clauses.map Gates.clauseRoute, passes g r = false) ↔
      ∃ σ : Fin n → Bool, ∀ C ∈ clauses, ∃ l ∈ C, σ l.1 = l.2) ∧
      ((satTasks n).map visits).sum + visits (clauses.map Gates.clauseRoute) = 2 * n + (clauses.map List.length).sum ∧
      ((∀ C ∈ clauses, C.length ≤ 3) →
        ((satTasks n).map visits).sum + visits (clauses.map Gates.clauseRoute) ≤ 2 * n + 3 * clauses.length) := by
  have hsize : ((satTasks n).map visits).sum + visits (clauses.map Gates.clauseRoute) =
      2 * n + (clauses.map List.length).sum := by
    simp [satTasks, visits, Gates.clauseRoute, List.map_map, Function.comp_def, mul_comm]
  refine ⟨?_, hsize, fun h3 => ?_⟩
  · rw [← Gates.gate_exists_iff_sat]
    simp [satTasks]
  · rw [hsize]
    have := List.sum_le_length_nsmul (clauses.map List.length) 3 (by simpa using h3)
    simp at this
    omega

end

end Veil.EntryII
