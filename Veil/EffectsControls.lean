/-
veil: negative controls for `Veil.Effects`. PROOFS, 4 December 2026.
The statements are those of statements/EffectsControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Effects

open scoped BigOperators ENNReal NNReal

noncomputable section

open Classical

namespace Veil.EffectsControls

open Veil.Effects Veil.Viability

/-- **Control for `ledger_observed`: cover is needed.** One outcome, always a harm, no allotment and no allowance:
spend holds and the certificates never fail, yet a harm comes in the first round with chance `1`. -/
theorem ledger_observed_needs_cover :
    ¬ ∀ (P : Process Unit) (obs : Unit → Unit) (L₀ : ℝ) (a : List Unit → ℝ),
      (∀ hy, 0 < fiberSum obs (pathWeight P) hy → a hy ≤ remaining L₀ a hy) →
      harmWithin P (fun h x => (fun (_ : List Unit) (_ : Unit) => true) (h.map obs) (obs x)) 1 [] ≤
        failWithin P (fun h => (fun (_ : List Unit) => true) (h.map obs)) 1 [] + L₀ := by
  intro h
  have hrem : ∀ hy : List Unit, remaining 0 (fun _ => (0 : ℝ)) hy = 0 := by
    intro hy
    induction hy with
    | nil => rfl
    | cons y hy ih =>
      show remaining 0 (fun _ => (0 : ℝ)) hy - 0 = 0
      rw [ih, sub_zero]
  have h1 := h ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩ id 0 (fun _ => 0)
    (fun hy _ => by rw [hrem hy])
  norm_num [harmWithin, failWithin] at h1

/-- **Control for `cover_averaged`: the weights must be nonnegative.** One state of weight `−1`, harm `−1`, escape
chance and own hazards `0`, exposures `0`: premise (H) holds in the state, and the weighted harm `1` exceeds the bound
`0`. -/
theorem cover_averaged_needs_weights :
    ¬ ∀ (w harm esc : Unit → ℝ) (u : Unit → Fin 1 → ℝ),
      (∀ k, harm k ≤ 1 / 1000 * topSum 1 (fun _ : Fin 1 => (0 : ℝ)) * esc k + ∑ p, u k p * 0) →
      ∑ k, w k * harm k ≤ 1 / 1000 * topSum 1 (fun _ : Fin 1 => (0 : ℝ)) * (∑ k, w k * esc k) +
        ∑ p, (∑ k, w k * u k p) * 0 := by
  intro h
  have h1 := h (fun _ => -1) (fun _ => -1) (fun _ => 0) (fun _ _ => 0) (fun k => by norm_num)
  norm_num at h1

/-- **Control for `lifeCharge_mono`: the lives must be counted nonnegative.** With `−1` lives and a bound rising from
`0` to `1`, the charge falls from `0` to `−1`. -/
theorem lifeCharge_needs_nonneg :
    ¬ Monotone (lifeCharge (fun _ => -1) (fun t => if t = 0 then 0 else 1)) := by
  intro h
  have h1 := h (Nat.zero_le 1)
  norm_num [lifeCharge, runMax] at h1

/-- **Control for `plan_allowance_worst`: the plan's action must admit a next state.** One state whose only action
admits none: no path exists, so `V_f = 0`, while every `V_n` with `n ≥ 1` is `⊤`. -/
theorem plan_eq_needs_outcome :
    ¬ ∀ (G : LedgerGame Unit Unit) (af : Unit → Unit) (w : Unit),
      planAllowance G af w = ⨆ n, need (planGame G af) n w := by
  intro h
  have h1 := h ⟨fun _ => {()}, fun _ _ => ∅, fun _ _ => 0⟩ (fun _ => ()) ()
  have hV : planAllowance (⟨fun _ => {()}, fun _ _ => ∅, fun _ _ => 0⟩ : LedgerGame Unit Unit) (fun _ => ()) () =
      0 := by
    unfold planAllowance
    simp [PlanPath]
  have hN : (⊤ : ℝ≥0∞) ≤
      ⨆ n, need (planGame (⟨fun _ => {()}, fun _ _ => ∅, fun _ _ => 0⟩ : LedgerGame Unit Unit) (fun _ => ())) n () :=
    le_iSup_of_le 1 (by simp [need, planGame])
  rw [hV] at h1
  rw [← h1] at hN
  simp at hN

/-- **Control for `plan_allowance_worst`: the plan's action must be eligible.** One state, an empty menu, the plan's
action admitting the state again at hazard `0`: `V_f = 0` is finite, but no eligible action exists. -/
theorem plan_worst_needs_eligible :
    ¬ ∀ (G : LedgerGame Unit Unit) (af : Unit → Unit), (∀ w, (G.next w (af w)).Nonempty) →
      IsWorstAllowance G (planAllowance G af) := by
  intro h
  have h1 := h ⟨fun _ => ∅, fun _ _ => {()}, fun _ _ => 0⟩ (fun _ => ())
    (fun _ => ⟨(), Finset.mem_singleton_self _⟩) () (by unfold planAllowance; simp)
  obtain ⟨a, ha, -⟩ := h1
  simp at ha

/-- **Control for `omitted_reservation`: something must be omitted.** With `o' = o = L = 0`, no reach fits the record
and not the ledger. -/
theorem omitted_needs_gap :
    ¬ ∀ L o o' : ℝ, o' ≤ o → o' ≤ L → ∃ y : ℝ, 0 ≤ y ∧ o' + y ≤ L ∧ L < o + y := by
  intro h
  obtain ⟨y, h1, h2, h3⟩ := h 0 0 0 (le_refl _) (le_refl _)
  linarith

/-- **Control for `qualifications_in_window`: the count is the floor, not the ceiling.** One round, from `0`, with
qualifications at the odd rounds: `⌈1/2⌉ = 1`, and the window holds none. -/
theorem qualifications_not_ceil :
    ¬ ∀ P W o φ : ℕ, 0 < P → (W + P - 1) / P ≤ ((Finset.Ico o (o + W)).filter (fun t => t % P = φ % P)).card := by
  intro h
  have h1 := h 2 1 0 1 (by norm_num)
  exact absurd h1 (by decide)

/-- **Control for `no_least_reservation`: the budget must be positive.** With `B = 0` no action reserves a positive
amount within it, so no total `X = 1` is reached. -/
theorem no_least_needs_budget :
    ¬ ∀ B c X : ℝ, 0 < c → ∃ (n : ℕ) (r : Fin n → ℝ), (∀ i, 0 < r i) ∧ ∑ i, r i ≤ B ∧ X ≤ n * c := by
  intro h
  obtain ⟨n, r, hr, hs, hn⟩ := h 0 1 1 (by norm_num)
  have hn' : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      norm_num at hn
    · exact h0
  have hpos : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) ⟨⟨0, hn'⟩, Finset.mem_univ _⟩
  linarith

/-- **Control for `delegation_bounded`: every step must be valid.** One holder with budget `1` passes on a budget of
`2`: its own budget becomes `−1`. -/
theorem delegation_needs_valid :
    ¬ ∀ (d₀ : Desk Unit) (ss : List (DeskStep Unit)), (∀ i < d₀.count, 0 ≤ (d₀.holder i).budget) →
      ∀ j < (runDesk d₀ ss).count, 0 ≤ ((runDesk d₀ ss).holder j).budget := by
  intro h
  have h1 := h ⟨1, fun _ => ⟨∅, 1, 0⟩, 0⟩ [DeskStep.delegate 0 ∅ 2 0] (fun _ _ => zero_le_one) 0
    (by show 0 < 1 + 1; norm_num)
  norm_num [runDesk, DeskStep.apply] at h1

/-- **Control for `routes_pass_endorsement`: a protected node must not be marked.** One node, marked and protected:
the empty route from it to itself passes no endorsement. -/
theorem routes_need_unmarked_stores :
    ¬ ∀ (marked prot : Unit → Prop) (flow endorsed : Unit → Unit → Prop),
      (∀ u v, flow u v → marked u → ¬ endorsed u v → marked v) →
      ∀ (p : ℕ → Unit) (k : ℕ), marked (p 0) → (∀ i < k, flow (p i) (p (i + 1))) → prot (p k) →
        ∃ i < k, endorsed (p i) (p (i + 1)) := by
  intro h
  obtain ⟨i, hi, -⟩ := h (fun _ => True) (fun _ => True) (fun _ _ => False) (fun _ _ => False)
    (fun _ _ _ _ _ => trivial) (fun _ => ()) 0 trivial (fun i hi => absurd hi (Nat.not_lt_zero i)) trivial
  exact Nat.not_lt_zero i hi

/-- **Control for `captured_layer`: the captured layer itself need not have passed.** One layer that refuses, captured
and passing: the request is admitted though the layer, uncaptured, refuses it. -/
theorem captured_layer_not_itself :
    ¬ ∀ (pass : Unit → Unit → Bool) (j : Unit) (pj : Unit → Bool) (r : Unit),
      (∀ i, Function.update pass j pj i r = true) → pass j r = true := by
  intro h
  have h1 := h (fun _ _ => false) () (fun _ => true) () (fun i => by simp)
  exact Bool.noConfusion h1

/-- **Control for `merge_carries`: the made party must be new.** A merge of no parties into the live party `true`,
which owns an obligation: the made party then owns `1` where the ended parties owned `0`. -/
theorem merge_needs_new_party :
    ¬ ∀ (R : Registry Bool Unit Unit) (E : Finset Bool) (n : Bool) (f : Unit → ℝ),
      (∀ i, R.owner i ∈ R.live) → E ⊆ R.live →
      ∑ i ∈ Finset.univ.filter (fun i => ((Change.merge E n : Change Bool Unit).apply R).owner i = n), f i =
        ∑ i ∈ Finset.univ.filter (fun i => R.owner i ∈ E), f i := by
  intro h
  have h1 := h ⟨fun _ => true, fun _ => 0, {true}, fun _ => none⟩ ∅ true (fun _ => 1)
    (fun _ => Finset.mem_singleton_self _) (Finset.empty_subset _)
  simp [Change.apply] at h1

/-- **Control for `coalition_keeps_obligations`: the quantity must be nonnegative.** The honest party `false`, owning
an obligation of value `−1`, merges into the adversary's name `true`: the adversary's total falls from `0` to `−1`. -/
theorem coalition_needs_nonneg :
    ¬ ∀ (R₀ : Registry Bool Unit Unit) (cs : List (Change Bool Unit)) (A S₀ : Finset Bool) (f : Unit → ℝ),
      ∑ i ∈ Finset.univ.filter (fun i => R₀.owner i ∈ S₀), f i ≤
        ∑ i ∈ Finset.univ.filter (fun i => (applyAll R₀ cs).owner i ∈ followAll A S₀ cs), f i := by
  intro h
  have h1 := h ⟨fun _ => false, fun _ => 0, {false}, fun _ => none⟩ [Change.merge {false} true] ∅ {true}
    (fun _ => -1)
  norm_num [applyAll, followAll, Change.apply, Change.follow] at h1

/-- **Control for `units_only_by_entry`: entries do add units.** One entry with a fresh deposit raises the parties
backed from `0` to `1`; the units are not frozen, they rise only through the room. -/
theorem forks_add_units :
    ¬ ∀ (R₀ : Registry Bool Unit Unit) (cs : List (Change Bool Unit)),
      (backed (applyAll R₀ cs)).card ≤ (backed R₀).card := by
  intro h
  have h1 := h ⟨fun _ => true, fun _ => 0, ∅, fun _ => none⟩ [Change.enter true ()]
  simp [applyAll, Change.apply, backed] at h1

/-- **Control for `rebuilt_seat_le`: the chance must be at most `1`.** At `p = q = 3`, one round, `W = 2`: the left
side is `3` and the right `−3`. -/
theorem rebuilt_needs_p_le_one :
    ¬ ∀ (p : ℝ) (q : ℕ → ℝ) (W w : ℕ), (∀ i, q i ≤ p) → w ≤ W →
      1 - ∏ i ∈ Finset.range w, (1 - q i) ≤ 1 - (1 - p) ^ W := by
  intro h
  have h1 := h 3 (fun _ => 3) 2 1 (fun _ => le_refl _) (by norm_num)
  norm_num [Finset.prod_range_succ] at h1

/-- **Control for `rebuilt_seat_le`: the seat must be rebuilt within the window.** At `p = q = 1/2`, two rounds since
the rebuild against `W = 1`: `3/4 > 1/2`. -/
theorem rebuilt_needs_window :
    ¬ ∀ (p : ℝ) (q : ℕ → ℝ) (W w : ℕ), (∀ i, q i ≤ p) → p ≤ 1 →
      1 - ∏ i ∈ Finset.range w, (1 - q i) ≤ 1 - (1 - p) ^ W := by
  intro h
  have h1 := h (1 / 2) (fun _ => 1 / 2) 1 2 (fun _ => le_refl _) (by norm_num)
  norm_num [Finset.prod_range_succ] at h1

/-- **Control for `combined_rate`: the rates do not add.** At `λ = r = 1/2` the combined rate is `3/4`, not `1`. -/
theorem rates_do_not_add :
    ¬ ∀ lam r : ℝ, 1 - (1 - lam) * (1 - r) = lam + r := by
  intro h
  have h1 := h (1 / 2) (1 / 2)
  norm_num at h1

/-- **Control for `check_then_change`: the required route must show the observation at a veto-capable visit.** A
required route with no veto-capable visit passes every gate, and the gate that permits nothing stops the changed
route. -/
theorem check_needs_required_check :
    ¬ ∀ (s : Bool) (R C : List (Visit Bool)), (∀ v ∈ C, v.veto = true → v.obs = s) →
      ¬ ∃ g : Bool → Bool, passes g R = true ∧ passes g C = false := by
  intro h
  refine h true [] [⟨true, true⟩] (fun v hv _ => ?_) ⟨fun _ => false, by decide, by decide⟩
  simp at hv
  rw [hv]

/-- **Control for `check_then_change`: the check must be the changed route's only veto-capable visit.** If the changed
route also shows `false` at a second veto-capable visit, the gate `id` passes the required route, which shows only
`true`, and stops the changed one. -/
theorem check_needs_only_check :
    ¬ ∀ (s : Bool) (R C : List (Visit Bool)), (∃ v ∈ R, v.veto = true ∧ v.obs = s) →
      ¬ ∃ g : Bool → Bool, passes g R = true ∧ passes g C = false := by
  intro h
  exact h true [⟨true, true⟩] [⟨false, true⟩] ⟨⟨true, true⟩, by simp, rfl, rfl⟩ ⟨id, by decide, by decide⟩

/-- **Control for `one_step_enforces`: there must be a check.** A route with no visit passes every gate, and its
effect may be harmful. -/
theorem one_step_needs_check :
    ¬ ∀ (harm : Bool → Bool) (r : EffectRoute Bool), (∀ v ∈ r.visits, v.veto = true → v.obs = r.acts) →
      passes (fun o => !harm o) r.visits = !harm r.acts := by
  intro h
  have h1 := h (fun _ => true) ⟨[], true⟩ (fun v hv => by simp at hv)
  exact absurd h1 (by decide)

/-- **Control for `one_step_enforces`: the check must see the state the effect acts on.** A check that saw the
harmless state `false`, followed by an effect on the harmful state `true`, passes the gate that permits exactly the
harmless states. -/
theorem one_step_needs_same_state :
    ¬ ∀ (harm : Bool → Bool) (r : EffectRoute Bool), (∃ v ∈ r.visits, v.veto = true) →
      passes (fun o => !harm o) r.visits = !harm r.acts := by
  intro h
  have h1 := h id ⟨[⟨false, true⟩], true⟩ ⟨⟨false, true⟩, by simp, rfl⟩
  exact absurd h1 (by decide)

/-- **Control for `rebuilt_seat_le`: the chance must be nonnegative (added by the blind reader).** At `p = q = −1`, no
round since the rebuild and `W = 1`, every other premise holds (`q ≤ p`, `p ≤ 1`, `w ≤ W`), the left side is `0` and
the right `1 − 2 = −1`. -/
theorem rebuilt_needs_p_nonneg :
    ¬ ∀ (p : ℝ) (q : ℕ → ℝ) (W w : ℕ), (∀ i, q i ≤ p) → p ≤ 1 → w ≤ W →
      1 - ∏ i ∈ Finset.range w, (1 - q i) ≤ 1 - (1 - p) ^ W := by
  intro h
  have h1 := h (-1) (fun _ => -1) 1 0 (fun _ => le_refl _) (by norm_num) (by norm_num)
  norm_num at h1

end Veil.EffectsControls
