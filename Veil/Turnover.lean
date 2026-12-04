/-
veil: thresholds under correlated entries and under turnover (Proposition 10.15 (c) and (e)). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Turnover_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
The chance of an entry in each round, taken alone, does not decide whether a threshold is ever crossed. Parts (c) and
(e) of Proposition 10.15 are stated here in the package's conventions: rounds are a process of `Veil.Ledger` (a law on
the next outcome at each history), "given every history free of capture" is "at every reachable history along which no
capture has occurred", and the chance of a capture within `T` rounds is `Veil.harmWithin`.
A. A floor given the past (the step from histories to a survival bound, which the paper's proofs of Propositions 10.8,
10.13, 10.14 and 10.15 use). B. Part (c): a batch of `m*` units with chance at least `β t` given every history free of
capture. Control: a cause drawn once gives the same chance in every round, taken alone, and captures with chance `1/10`.
C. Part (e): the finite-seat replacement kernel. Each seat's term ends with chance `τ`; a seat whose term ends is
refilled by a unit that is harmful with chance `ε t`; seats move independently. Controls: replacements that are each
harmful with chance `1/2` given the past and never two at once; a threshold above the number of seats is never reached.
-/
import Mathlib
import Veil.Ledger
import Veil.Removal

open scoped BigOperators
open Filter Topology Finset

namespace Veil.Turnover

/-! ## A. A floor given the past -/

/-- (definition) The event `ev` has not occurred along the history `h` (newest outcome first): `ev h' x` is false at
every step. With captures as the events, `h` is a history free of capture. -/
def Free {α : Type} (ev : List α → α → Bool) : List α → Prop
  | [] => True
  | x :: h => Free ev h ∧ ev h x = false

/-- **A floor given the past bounds survival (Propositions 10.8(a), 10.14 and 10.15, the step from histories).** Let
the chance of the event in the next round be at least `q t ∈ [0, 1]` at every reachable history of length `t` along
which the event has not yet occurred. Then the chance that it does not occur within `T` rounds is at most
`∏_{t<T} (1 − q t)`. The floor is asked only on histories free of the event, and given the whole past: a floor on each
round's chance taken alone does not give the bound (`marginal_chance_not_enough`). -/
theorem floor_survival {α : Type} [Fintype α] (P : Veil.Process α) (ev : List α → α → Bool) (q : ℕ → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∀ t, q t ≤ 1)
    (hfloor : ∀ h, Veil.Reach P h → Free ev h → q h.length ≤ Veil.harmNext P ev h) (T : ℕ) :
    1 - Veil.harmWithin P ev T [] ≤ ∏ t ∈ range T, (1 - q t) := by
  have key : ∀ n h, Veil.Reach P h → Free ev h →
      1 - Veil.harmWithin P ev n h ≤ ∏ t ∈ range n, (1 - q (h.length + t)) := by
    intro n
    induction n with
    | zero => intro h _ _; simp [Veil.harmWithin]
    | succ n ih =>
      intro h hr hc
      set Pi := ∏ t ∈ range n, (1 - q (h.length + 1 + t)) with hPi
      have hPi0 : 0 ≤ Pi := Finset.prod_nonneg fun t _ => by linarith [hq1 (h.length + 1 + t)]
      have e0 : Veil.harmWithin P ev (n + 1) h =
          ∑ x, P.law h x * (if ev h x then 1 else Veil.harmWithin P ev n (x :: h)) := rfl
      have e2 : ∑ x, P.law h x * (if ev h x then 0 else 1 - Veil.harmWithin P ev n (x :: h)) =
          ∑ x, P.law h x - ∑ x, P.law h x * (if ev h x then 1 else Veil.harmWithin P ev n (x :: h)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> ring
      have e1 : 1 - Veil.harmWithin P ev (n + 1) h =
          ∑ x, P.law h x * (if ev h x then 0 else 1 - Veil.harmWithin P ev n (x :: h)) := by
        rw [e2, P.total h, e0]
      have step : ∀ x, P.law h x * (if ev h x then 0 else 1 - Veil.harmWithin P ev n (x :: h)) ≤
          Pi * P.law h x - Pi * (P.law h x * (if ev h x then 1 else 0)) := by
        intro x
        rcases (P.nonneg h x).lt_or_eq with hpos | hzero
        · by_cases hx : ev h x = true
          · simp [hx]
          · have hx' : ev h x = false := by simpa using hx
            have := ih (x :: h) ⟨hr, hpos⟩ ⟨hc, hx'⟩
            simp only [List.length_cons] at this
            simp only [hx', Bool.false_eq_true, ite_false, mul_zero, sub_zero]
            nlinarith [P.nonneg h x]
        · rw [← hzero]; simp
      calc 1 - Veil.harmWithin P ev (n + 1) h
          = ∑ x, P.law h x * (if ev h x then 0 else 1 - Veil.harmWithin P ev n (x :: h)) := e1
        _ ≤ ∑ x, (Pi * P.law h x - Pi * (P.law h x * (if ev h x then 1 else 0))) :=
            Finset.sum_le_sum fun x _ => step x
        _ = Pi * (1 - Veil.harmNext P ev h) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.total]
            unfold Veil.harmNext
            ring
        _ ≤ Pi * (1 - q h.length) := mul_le_mul_of_nonneg_left (by linarith [hfloor h hr hc]) hPi0
        _ = ∏ t ∈ range (n + 1), (1 - q (h.length + t)) := by
            rw [Finset.prod_range_succ', add_zero, hPi]
            congr 1
            apply Finset.prod_congr rfl
            intro t _
            rw [show h.length + (t + 1) = h.length + 1 + t by omega]
  have := key T [] trivial trivial
  simpa using this

/-- **A floor whose sum diverges makes the event certain.** Under the premises of `floor_survival`, if `∑ q t`
diverges, the chance of the event within `T` rounds tends to one. -/
theorem floor_certain {α : Type} [Fintype α] (P : Veil.Process α) (ev : List α → α → Bool) (q : ℕ → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∀ t, q t ≤ 1)
    (hfloor : ∀ h, Veil.Reach P h → Free ev h → q h.length ≤ Veil.harmNext P ev h)
    (hdiv : ¬ Summable q) :
    Tendsto (fun T => Veil.harmWithin P ev T []) atTop (𝓝 1) := by
  have hsum : Tendsto (fun T => ∑ t ∈ range T, q t) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hq0).mp hdiv
  have hlow : Tendsto (fun T => 1 - Real.exp (-(∑ t ∈ range T, q t))) atTop (𝓝 1) := by
    have := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun T => ?_)
    (fun T => Veil.harmWithin_le_one P ev T [])
  have h1 := floor_survival P ev q hq0 hq1 hfloor T
  have h2 : ∏ t ∈ range T, (1 - q t) ≤ Real.exp (-(∑ t ∈ range T, q t)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun t _ => by linarith [hq1 t]) (fun t _ => by
      have := Real.add_one_le_exp (-q t); linarith)
  show 1 - Real.exp (-(∑ t ∈ range T, q t)) ≤ Veil.harmWithin P ev T []
  linarith

/-! ## B. Proposition 10.15(c): correlated entries -/

/-- **Proposition 10.15(c), correlated entries (repaired).** Let `batch h x` say that in the round extending `h` by `x`
one cause makes `m*` harmful units at once, which captures the function whatever the state and whatever the rate at
which terms end. If, given every history free of capture, a batch arrives in round `t` with chance at least
`β t ∈ [0, 1]`, the chance of no capture within `T` rounds is at most `∏_{t<T} (1 − β t)`; and if `∑ β t` diverges, a
capture is certain. With `β t = b_t / m*` this is the paper's claim, under the premise it needs. -/
theorem correlated_entries {α : Type} [Fintype α] (P : Veil.Process α) (batch : List α → α → Bool) (β : ℕ → ℝ)
    (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    (hfloor : ∀ h, Veil.Reach P h → Free batch h → β h.length ≤ Veil.harmNext P batch h) :
    (∀ T, 1 - Veil.harmWithin P batch T [] ≤ ∏ t ∈ range T, (1 - β t)) ∧
      (¬ Summable β → Tendsto (fun T => Veil.harmWithin P batch T []) atTop (𝓝 1)) := by
  exact ⟨fun T => floor_survival P batch β hβ0 hβ1 hfloor T,
    fun hdiv => floor_certain P batch β hβ0 hβ1 hfloor hdiv⟩

/-- (helper) The law of a cause drawn once: the first outcome is `true` with chance `s`, and every later outcome
repeats the first. -/
noncomputable def drawnOnceLaw (s : ℝ) : List Bool → Bool → ℝ
  | [], x => if x = true then s else 1 - s
  | y :: _, x => if x = y then 1 else 0

/-- (helper) The cause drawn once as a process, for `s ∈ [0, 1]`. -/
noncomputable def drawnOnce (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Veil.Process Bool where
  law := drawnOnceLaw s
  nonneg := by
    intro h x
    cases h with
    | nil => cases x <;> simp [drawnOnceLaw] <;> linarith
    | cons y h => cases x <;> cases y <;> simp [drawnOnceLaw]
  total := by
    intro h
    cases h with
    | nil => simp [drawnOnceLaw]
    | cons y h => cases y <;> simp [drawnOnceLaw]

/-- (helper) After the first outcome `y`, the expected number of `true` outcomes over `n` rounds is `n` if `y` is
`true` and `0` otherwise. -/
theorem drawnOnce_expTotal (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ n (y : Bool) (h : List Bool), Veil.expTotal (drawnOnce s hs0 hs1).law
      (fun _ x => if x = true then (1 : ℝ) else 0) n (y :: h) = n * (if y = true then 1 else 0) := by
  intro n
  induction n with
  | zero => intro y h; simp [Veil.expTotal]
  | succ n ih =>
    intro y h
    rw [Veil.expTotal, Fintype.sum_bool, ih, ih]
    cases y <;> simp [drawnOnce, drawnOnceLaw] <;> ring

/-- (helper) After a first outcome `false`, nothing more happens. -/
theorem drawnOnce_harm_false (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ n (h : List Bool), Veil.harmWithin (drawnOnce s hs0 hs1) (fun _ x => x) n (false :: h) = 0 := by
  intro n
  induction n with
  | zero => intro h; simp [Veil.harmWithin]
  | succ n ih =>
    intro h
    rw [Veil.harmWithin, Fintype.sum_bool, ih]
    simp [drawnOnce, drawnOnceLaw]

/-- **Control for Proposition 10.15(c): each round's chance, taken alone, is not enough.** There is a process on
`Bool` (`true`: a batch of `m*` units enters) in which a batch enters in every round with chance exactly `1/10`
(the expected number of batches in the first `t + 1` rounds exceeds that in the first `t` by `1/10`, so the expected
entries `∑ b_t` diverge), and the chance of a capture within `T` rounds is `1/10` for every `T ≥ 1`: the cause is
drawn once. So "`Pr(B_t = m*) = b_t/m*` and `∑ b_t = ∞`" does not make a capture certain. -/
theorem marginal_chance_not_enough :
    ∃ P : Veil.Process Bool,
      (∀ t : ℕ, Veil.expTotal P.law (fun _ x => if x = true then (1 : ℝ) else 0) (t + 1) [] -
          Veil.expTotal P.law (fun _ x => if x = true then (1 : ℝ) else 0) t [] = 1 / 10) ∧
        ∀ T : ℕ, 1 ≤ T → Veil.harmWithin P (fun _ x => x) T [] = 1 / 10 := by
  have hs0 : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hs1 : (1 / 10 : ℝ) ≤ 1 := by norm_num
  refine ⟨drawnOnce (1 / 10) hs0 hs1, ?_, ?_⟩
  · have hT : ∀ t : ℕ, Veil.expTotal (drawnOnce (1 / 10) hs0 hs1).law
        (fun _ x => if x = true then (1 : ℝ) else 0) t [] = 1 / 10 * t := by
      intro t
      cases t with
      | zero => simp [Veil.expTotal]
      | succ t =>
        rw [Veil.expTotal, Fintype.sum_bool, drawnOnce_expTotal, drawnOnce_expTotal]
        simp only [drawnOnce, drawnOnceLaw, eq_self_iff_true, Bool.false_eq_true, ↓reduceIte, Nat.cast_add,
          Nat.cast_one]
        ring
    intro t
    rw [hT, hT]
    push_cast
    ring
  · intro T hT
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    rw [Veil.harmWithin, Fintype.sum_bool, drawnOnce_harm_false]
    simp [drawnOnce, drawnOnceLaw]

/-! ## C. Proposition 10.15(e): turnover refills, on finitely many seats -/

/-- (definition) One seat. `cur` says whether a harmful unit holds it now and `nxt` whether one holds it after the
round. The term ends with chance `τ`; a seat whose term ends is refilled by a unit that is harmful with chance `ε`. So
a seat held by a harmful unit is held by one next round with chance `1 − τ + τ ε`, and any other seat with chance
`τ ε`. -/
noncomputable def seatNext (τ ε : ℝ) (cur nxt : Bool) : ℝ :=
  if nxt = true then (if cur = true then 1 - τ + τ * ε else τ * ε)
  else (if cur = true then τ * (1 - ε) else 1 - τ * ε)

/-- (definition) The replacement kernel on `n` seats: seats move independently, each by `seatNext`. A state
`σ : Fin n → Bool` says which seats harmful units hold. -/
noncomputable def seatsNext {n : ℕ} (τ ε : ℝ) (σ σ' : Fin n → Bool) : ℝ :=
  ∏ i, seatNext τ ε (σ i) (σ' i)

/-- (definition) The number of seats that harmful units hold. -/
def harmfulCount {n : ℕ} (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => σ i = true).card

/-- (definition) The seats' state after the history `h` (newest outcome first), from the state `σ₀` at the start. -/
def cur {n : ℕ} (σ₀ : Fin n → Bool) : List (Fin n → Bool) → (Fin n → Bool)
  | [] => σ₀
  | x :: _ => x

/-- (definition) The chance that a given seat is held by a harmful unit after `t` rounds, from no harmful unit:
`p 0 = 0`, `p (t + 1) = (1 − τ) p t + τ ε t`. -/
noncomputable def seatChance (τ : ℝ) (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - τ) * seatChance τ ε t + τ * ε t

/-- (helper) One seat's chances are nonnegative for `τ, ε ∈ [0, 1]`. -/
theorem seatNext_nonneg (τ ε : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (a b : Bool) :
    0 ≤ seatNext τ ε a b := by
  have h1 : τ * ε ≤ 1 := mul_le_one₀ hτ1 hε0 hε1
  have h2 : 0 ≤ τ * (1 - ε) := mul_nonneg hτ0 (by linarith)
  have h3 : 0 ≤ τ * ε := mul_nonneg hτ0 hε0
  unfold seatNext
  cases a <;> cases b <;> simp <;> nlinarith

/-- (helper) One seat's two chances add up to one. -/
theorem seatNext_sum (τ ε : ℝ) (a : Bool) : seatNext τ ε a true + seatNext τ ε a false = 1 := by
  unfold seatNext
  cases a <;> simp <;> ring

/-- (helper) A sum over the states of `n` seats of a product of one function per seat. -/
theorem sum_prod_bool {n : ℕ} (g : Fin n → Bool → ℝ) :
    ∑ σ : Fin n → Bool, ∏ i, g i (σ i) = ∏ i, (g i true + g i false) := by
  have h := Finset.sum_prod_piFinset (Finset.univ : Finset Bool) g
  rw [Fintype.piFinset_univ] at h
  rw [h]
  exact Finset.prod_congr rfl fun i _ => Fintype.sum_bool (g i)

/-- **The replacement kernel is a law.** For `τ, ε ∈ [0, 1]` and every state, the chances of the next states are
nonnegative and sum to one. -/
theorem seatsNext_law {n : ℕ} (τ ε : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (σ : Fin n → Bool) :
    (∀ σ', 0 ≤ seatsNext τ ε σ σ') ∧ ∑ σ', seatsNext τ ε σ σ' = 1 := by
  refine ⟨fun σ' => Finset.prod_nonneg fun i _ => seatNext_nonneg τ ε hτ0 hτ1 hε0 hε1 _ _, ?_⟩
  unfold seatsNext
  rw [sum_prod_bool (fun i b => seatNext τ ε (σ i) b)]
  exact Finset.prod_eq_one fun i _ => seatNext_sum τ ε (σ i)

/-- **A process with the replacement kernel exists.** For `τ ∈ [0, 1]`, chances `ε t ∈ [0, 1]` and any state at the
start, some process on the states of `n` seats has the kernel as its law at every history. So the premise `hlaw` of the
theorems below can hold. -/
theorem turnover_process_exists {n : ℕ} (σ₀ : Fin n → Bool) (τ : ℝ) (ε : ℕ → ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hε0 : ∀ t, 0 ≤ ε t) (hε1 : ∀ t, ε t ≤ 1) :
    ∃ P : Veil.Process (Fin n → Bool), ∀ h x, P.law h x = seatsNext τ (ε h.length) (cur σ₀ h) x := by
  refine ⟨⟨fun h x => seatsNext τ (ε h.length) (cur σ₀ h) x,
    fun h x => (seatsNext_law τ (ε h.length) hτ0 hτ1 (hε0 _) (hε1 _) (cur σ₀ h)).1 x,
    fun h => (seatsNext_law τ (ε h.length) hτ0 hτ1 (hε0 _) (hε1 _) (cur σ₀ h)).2⟩, fun h x => rfl⟩

/-- (helper) Fixing a set `S` of seats: the chance, under the kernel, that every seat of `S` is held by a harmful unit
after the round is the product over `S` of each seat's chance. -/
theorem sum_prod_indicator {n : ℕ} (τ ε : ℝ) (σ : Fin n → Bool) (S : Finset (Fin n)) :
    ∑ σ' : Fin n → Bool, ∏ i, ((if i ∈ S then (if σ' i = true then (1 : ℝ) else 0) else 1) *
        seatNext τ ε (σ i) (σ' i)) =
      ∏ i, (if i ∈ S then seatNext τ ε (σ i) true else 1) := by
  rw [sum_prod_bool (fun i b => (if i ∈ S then (if b = true then (1 : ℝ) else 0) else 1) * seatNext τ ε (σ i) b)]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp [hi]
  · simp only [hi, ite_false, one_mul]
    exact seatNext_sum τ ε (σ i)

/-- **Proposition 10.15(e), the floor of one round.** For `τ, ε ∈ [0, 1]`, a threshold `m ≤ n` and every state `σ` of
the `n` seats, the chance that at least `m` seats are held by harmful units after the round is at least `(τ ε)^m`:
whatever the state, `m` given seats all turn over to harmful units with at least that chance. -/
theorem capture_floor {n : ℕ} (τ ε : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (m : ℕ)
    (hm : m ≤ n) (σ : Fin n → Bool) :
    (τ * ε) ^ m ≤ ∑ σ' : Fin n → Bool, if m ≤ harmfulCount σ' then seatsNext τ ε σ σ' else 0 := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := m)
    (by simpa using hm)
  have hτε : 0 ≤ τ * ε := mul_nonneg hτ0 hε0
  have hfl : ∀ i, τ * ε ≤ seatNext τ ε (σ i) true := by
    intro i
    unfold seatNext
    cases σ i <;> simp <;> nlinarith
  calc (τ * ε) ^ m = ∏ i, (if i ∈ S then τ * ε else 1) := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hS]
    _ ≤ ∏ i, (if i ∈ S then seatNext τ ε (σ i) true else 1) := by
        apply Finset.prod_le_prod₀
        · intro i _; split_ifs <;> linarith
        · intro i _; split_ifs; exacts [hfl i, le_rfl]
    _ = ∑ σ' : Fin n → Bool, ∏ i, ((if i ∈ S then (if σ' i = true then (1 : ℝ) else 0) else 1) *
          seatNext τ ε (σ i) (σ' i)) := (sum_prod_indicator τ ε σ S).symm
    _ ≤ ∑ σ' : Fin n → Bool, if m ≤ harmfulCount σ' then seatsNext τ ε σ σ' else 0 := by
        apply Finset.sum_le_sum
        intro σ' _
        rw [Finset.prod_mul_distrib]
        have hK : 0 ≤ seatsNext τ ε σ σ' :=
          Finset.prod_nonneg fun i _ => seatNext_nonneg τ ε hτ0 hτ1 hε0 hε1 _ _
        by_cases hall : ∀ i ∈ S, σ' i = true
        · have h1 : ∏ i, (if i ∈ S then (if σ' i = true then (1 : ℝ) else 0) else 1) = 1 :=
            Finset.prod_eq_one fun i _ => by
              by_cases hi : i ∈ S
              · simp [hi, hall i hi]
              · simp [hi]
          have h2 : m ≤ harmfulCount σ' := by
            unfold harmfulCount
            rw [← hS]
            apply Finset.card_le_card
            intro i hi
            simp [hall i hi]
          rw [h1, one_mul, if_pos h2]
          rfl
        · push_neg at hall
          obtain ⟨i, hi, hσi⟩ := hall
          have h1 : ∏ i, (if i ∈ S then (if σ' i = true then (1 : ℝ) else 0) else 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hσi])
          rw [h1, zero_mul]
          split_ifs
          · exact hK
          · exact le_rfl

/-- **Proposition 10.15(e), turnover refills (repaired).** Let `n` seats follow the replacement kernel with ending
chance `τ ∈ (0, 1]` and replacements harmful with chance `ε t ∈ [0, 1]` in round `t`, from any state, and let the
function be captured once `m ≤ n` seats are held by harmful units at once. Then the chance of no capture within `T`
rounds is at most `∏_{t<T} (1 − (τ ε t)^m)`, and if `∑ (ε t)^m` diverges, as it does for a constant `ε > 0`, a capture
is certain. -/
theorem turnover_capture_certain {n : ℕ} (P : Veil.Process (Fin n → Bool)) (σ₀ : Fin n → Bool) (τ : ℝ)
    (ε : ℕ → ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hε0 : ∀ t, 0 ≤ ε t) (hε1 : ∀ t, ε t ≤ 1)
    (hlaw : ∀ h x, P.law h x = seatsNext τ (ε h.length) (cur σ₀ h) x) (m : ℕ) (hm : m ≤ n) :
    (∀ T, 1 - Veil.harmWithin P (fun _ x => decide (m ≤ harmfulCount x)) T [] ≤
        ∏ t ∈ range T, (1 - (τ * ε t) ^ m)) ∧
      (¬ Summable (fun t => ε t ^ m) →
        Tendsto (fun T => Veil.harmWithin P (fun _ x => decide (m ≤ harmfulCount x)) T []) atTop (𝓝 1)) := by
  have hnext : ∀ h, (τ * ε h.length) ^ m ≤
      Veil.harmNext P (fun _ x => decide (m ≤ harmfulCount x)) h := by
    intro h
    have e : Veil.harmNext P (fun _ x => decide (m ≤ harmfulCount x)) h =
        ∑ σ', if m ≤ harmfulCount σ' then seatsNext τ (ε h.length) (cur σ₀ h) σ' else 0 := by
      unfold Veil.harmNext
      apply Finset.sum_congr rfl
      intro x _
      rw [hlaw]
      by_cases hx : m ≤ harmfulCount x <;> simp [hx]
    rw [e]
    exact capture_floor τ (ε h.length) hτ0.le hτ1 (hε0 _) (hε1 _) m hm (cur σ₀ h)
  have hq0 : ∀ t, 0 ≤ (τ * ε t) ^ m := fun t => pow_nonneg (mul_nonneg hτ0.le (hε0 t)) m
  have hq1 : ∀ t, (τ * ε t) ^ m ≤ 1 := fun t =>
    pow_le_one₀ (mul_nonneg hτ0.le (hε0 t)) (mul_le_one₀ hτ1 (hε0 t) (hε1 t))
  have hfloor : ∀ h, Veil.Reach P h → Free (fun _ x => decide (m ≤ harmfulCount x)) h →
      (fun t => (τ * ε t) ^ m) h.length ≤ Veil.harmNext P (fun _ x => decide (m ≤ harmfulCount x)) h :=
    fun h _ _ => hnext h
  refine ⟨fun T => floor_survival P _ (fun t => (τ * ε t) ^ m) hq0 hq1 hfloor T, fun hdiv => ?_⟩
  apply floor_certain P _ (fun t => (τ * ε t) ^ m) hq0 hq1 hfloor
  intro hs
  apply hdiv
  have hτm : τ ^ m ≠ 0 := pow_ne_zero _ hτ0.ne'
  have := hs.mul_left ((τ ^ m)⁻¹)
  convert this using 1
  funext t
  rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ hτm, one_mul]

/-- (helper) The law on the states of the seats under which each seat is held by a harmful unit with chance `p`,
independently. -/
noncomputable def prodLaw {n : ℕ} (p : ℝ) (σ : Fin n → Bool) : ℝ :=
  ∏ i, (if σ i = true then p else 1 - p)

/-- (helper) One round of the kernel moves the independent law with chance `p` to the one with chance
`(1 − τ) p + τ e`. -/
theorem prodLaw_push {n : ℕ} (τ e p : ℝ) (σ' : Fin n → Bool) :
    ∑ σ : Fin n → Bool, prodLaw p σ * seatsNext τ e σ σ' = prodLaw ((1 - τ) * p + τ * e) σ' := by
  unfold prodLaw seatsNext
  have h1 : ∀ σ : Fin n → Bool, (∏ i, (if σ i = true then p else 1 - p)) * ∏ i, seatNext τ e (σ i) (σ' i) =
      ∏ i, ((if σ i = true then p else 1 - p) * seatNext τ e (σ i) (σ' i)) :=
    fun σ => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  rw [sum_prod_bool (fun i b => (if b = true then p else 1 - p) * seatNext τ e b (σ' i))]
  apply Finset.prod_congr rfl
  intro i _
  unfold seatNext
  cases σ' i <;> simp <;> ring

/-- (helper) The independent law with chance `0` sits on the state with no harmful unit. -/
theorem prodLaw_zero_sum {n : ℕ} (F : (Fin n → Bool) → ℝ) :
    ∑ σ : Fin n → Bool, prodLaw 0 σ * F σ = F (fun _ => false) := by
  rw [Finset.sum_eq_single (fun _ => false)]
  · have : prodLaw (n := n) 0 (fun _ => false) = 1 := by
      unfold prodLaw
      simp
    rw [this, one_mul]
  · intro σ _ hσ
    have : ∃ i, σ i = true := by
      by_contra hno
      push_neg at hno
      exact hσ (funext fun i => by simpa using hno i)
    obtain ⟨i, hi⟩ := this
    have : prodLaw 0 σ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- (helper) Under the independent law with chance `p ∈ [0, 1]`, at least `m` of the `n` seats are held by harmful
units with chance at most `C(n, m) p^m` (the union bound over the sets of `m` seats). -/
theorem prodLaw_tail_le {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    ∑ σ : Fin n → Bool, prodLaw p σ * (if m ≤ harmfulCount σ then (1 : ℝ) else 0) ≤ (n.choose m : ℝ) * p ^ m := by
  set Ss := (Finset.univ : Finset (Fin n)).powersetCard m with hSs
  have hfac : ∀ (σ : Fin n → Bool) (i : Fin n), 0 ≤ (if σ i = true then p else 1 - p) := by
    intro σ i; split_ifs <;> linarith
  have hind : ∀ σ : Fin n → Bool, (if m ≤ harmfulCount σ then (1 : ℝ) else 0) ≤
      ∑ S ∈ Ss, ∏ i, (if i ∈ S then (if σ i = true then (1 : ℝ) else 0) else 1) := by
    intro σ
    have hnn : ∀ S ∈ Ss, 0 ≤ ∏ i, (if i ∈ S then (if σ i = true then (1 : ℝ) else 0) else 1) :=
      fun S _ => Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
    split_ifs with hm
    · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hm
      have hSmem : S ∈ Ss := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
      have hone : ∏ i, (if i ∈ S then (if σ i = true then (1 : ℝ) else 0) else 1) = 1 :=
        Finset.prod_eq_one fun i _ => by
          by_cases hi : i ∈ S
          · have := hSsub hi
            simp only [Finset.mem_filter] at this
            simp [hi, this.2]
          · simp [hi]
      linarith [Finset.single_le_sum hnn hSmem, hone]
    · exact Finset.sum_nonneg hnn
  calc ∑ σ : Fin n → Bool, prodLaw p σ * (if m ≤ harmfulCount σ then (1 : ℝ) else 0)
      ≤ ∑ σ : Fin n → Bool, prodLaw p σ *
          ∑ S ∈ Ss, ∏ i, (if i ∈ S then (if σ i = true then (1 : ℝ) else 0) else 1) :=
        Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hind σ)
          (Finset.prod_nonneg fun i _ => hfac σ i)
    _ = ∑ S ∈ Ss, ∑ σ : Fin n → Bool,
          ∏ i, ((if σ i = true then p else 1 - p) * (if i ∈ S then (if σ i = true then (1 : ℝ) else 0) else 1)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro S _
        apply Finset.sum_congr rfl
        intro σ _
        unfold prodLaw
        rw [Finset.prod_mul_distrib]
    _ = ∑ S ∈ Ss, p ^ m := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [sum_prod_bool (fun i b => (if b = true then p else 1 - p) *
          (if i ∈ S then (if b = true then (1 : ℝ) else 0) else 1))]
        rw [← (show ∏ i, (if i ∈ S then p else 1) = p ^ m by
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2])]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> simp [hi]
    _ = (n.choose m : ℝ) * p ^ m := by
        rw [Finset.sum_const, hSs, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- (helper) The expected number of rounds with a capture, over `k` rounds from round `t` and state `σ`, for the
replacement kernel (not stopped at a capture). -/
noncomputable def mkTot {n : ℕ} (τ : ℝ) (ε : ℕ → ℝ) (m : ℕ) : ℕ → ℕ → (Fin n → Bool) → ℝ
  | 0, _, _ => 0
  | k + 1, t, σ => ∑ σ', seatsNext τ (ε t) σ σ' *
      ((if m ≤ harmfulCount σ' then 1 else 0) + mkTot τ ε m k (t + 1) σ')

/-- (helper) Averaged over the independent law at round `t`, the expected count is the sum over rounds of the chance
of a capture under the independent law of each later round. -/
theorem mkTot_avg {n : ℕ} (τ : ℝ) (ε : ℕ → ℝ) (m : ℕ) : ∀ k t,
    ∑ σ : Fin n → Bool, prodLaw (seatChance τ ε t) σ * mkTot τ ε m k t σ =
      ∑ j ∈ range k, ∑ σ : Fin n → Bool,
        prodLaw (seatChance τ ε (t + j + 1)) σ * (if m ≤ harmfulCount σ then (1 : ℝ) else 0) := by
  intro k
  induction k with
  | zero => intro t; simp [mkTot]
  | succ k ih =>
    intro t
    have hpush : ∀ σ' : Fin n → Bool, ∑ σ : Fin n → Bool, prodLaw (seatChance τ ε t) σ * seatsNext τ (ε t) σ σ' =
        prodLaw (seatChance τ ε (t + 1)) σ' := fun σ' => prodLaw_push τ (ε t) _ σ'
    calc ∑ σ : Fin n → Bool, prodLaw (seatChance τ ε t) σ * mkTot τ ε m (k + 1) t σ
        = ∑ σ : Fin n → Bool, ∑ σ' : Fin n → Bool, prodLaw (seatChance τ ε t) σ * (seatsNext τ (ε t) σ σ' *
            ((if m ≤ harmfulCount σ' then 1 else 0) + mkTot τ ε m k (t + 1) σ')) := by
          simp only [mkTot, Finset.mul_sum]
      _ = ∑ σ' : Fin n → Bool, (∑ σ : Fin n → Bool, prodLaw (seatChance τ ε t) σ * seatsNext τ (ε t) σ σ') *
            ((if m ≤ harmfulCount σ' then 1 else 0) + mkTot τ ε m k (t + 1) σ') := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro σ' _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro σ _
          ring
      _ = ∑ σ' : Fin n → Bool, (prodLaw (seatChance τ ε (t + 1)) σ' * (if m ≤ harmfulCount σ' then 1 else 0) +
            prodLaw (seatChance τ ε (t + 1)) σ' * mkTot τ ε m k (t + 1) σ') := by
          apply Finset.sum_congr rfl
          intro σ' _
          rw [hpush]
          ring
      _ = ∑ σ' : Fin n → Bool, prodLaw (seatChance τ ε (t + 1)) σ' * (if m ≤ harmfulCount σ' then 1 else 0) +
            ∑ j ∈ range k, ∑ σ : Fin n → Bool,
              prodLaw (seatChance τ ε (t + 1 + j + 1)) σ * (if m ≤ harmfulCount σ then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, ih (t + 1)]
      _ = ∑ j ∈ range (k + 1), ∑ σ : Fin n → Bool,
            prodLaw (seatChance τ ε (t + j + 1)) σ * (if m ≤ harmfulCount σ then (1 : ℝ) else 0) := by
          rw [Finset.sum_range_succ', add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [show t + 1 + j + 1 = t + (j + 1) + 1 by omega]

/-- (helper) A chance of an event is at most the expected number of rounds in which it occurs. -/
theorem harmWithin_le_expTotal' {α : Type} [Fintype α] (P : Veil.Process α) (ev : List α → α → Bool)
    (f : List α → α → ℝ) (hf0 : ∀ h x, 0 ≤ f h x) (hf1 : ∀ h x, ev h x = true → 1 ≤ f h x) :
    ∀ n h, Veil.harmWithin P ev n h ≤ Veil.expTotal P.law f n h := by
  intro n
  induction n with
  | zero => intro h; simp [Veil.harmWithin, Veil.expTotal]
  | succ n ih =>
    intro h
    rw [Veil.harmWithin, Veil.expTotal]
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (P.nonneg h x)
    have hE := Veil.expTotal_nonneg P.law f P.nonneg hf0 n (x :: h)
    split_ifs with hx
    · linarith [hf1 h x hx]
    · linarith [ih (x :: h), hf0 h x]

/-- (helper) The chance that a given seat is held by a harmful unit lies in `[0, 1]`. -/
theorem seatChance_mem (τ : ℝ) (ε : ℕ → ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hε0 : ∀ t, 0 ≤ ε t)
    (hε1 : ∀ t, ε t ≤ 1) : ∀ t, 0 ≤ seatChance τ ε t ∧ seatChance τ ε t ≤ 1 := by
  intro t
  induction t with
  | zero => simp [seatChance]
  | succ t ih =>
    simp only [seatChance]
    constructor
    · nlinarith [hε0 t, ih.1]
    · nlinarith [hε1 t, ih.2]

/-- **Proposition 10.15(e), the bound from no harmful unit.** Under the replacement kernel from the state with no
harmful unit, with `τ ∈ [0, 1]` and `ε t ∈ [0, 1]`, the chance of a capture at threshold `m` within `T` rounds is at
most `C(n, m) ∑_{t<T} p_{t+1}^m`, with `p` the chance `seatChance` that a given seat is held by a harmful unit: each of
the `C(n, m)` sets of `m` seats is all harmful after round `t` with chance `p_{t+1}^m`, since seats move
independently. -/
theorem turnover_capture_le {n : ℕ} (P : Veil.Process (Fin n → Bool)) (τ : ℝ) (ε : ℕ → ℝ) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hε0 : ∀ t, 0 ≤ ε t) (hε1 : ∀ t, ε t ≤ 1)
    (hlaw : ∀ h x, P.law h x = seatsNext τ (ε h.length) (cur (fun _ => false) h) x) (m T : ℕ) :
    Veil.harmWithin P (fun _ x => decide (m ≤ harmfulCount x)) T [] ≤
      (n.choose m : ℝ) * ∑ t ∈ range T, seatChance τ ε (t + 1) ^ m := by
  set F : List (Fin n → Bool) → (Fin n → Bool) → ℝ := fun _ x => if m ≤ harmfulCount x then 1 else 0 with hF
  have hA : ∀ k h, Veil.expTotal P.law F k h = mkTot τ ε m k h.length (cur (fun _ => false) h) := by
    intro k
    induction k with
    | zero => intro h; simp [Veil.expTotal, mkTot]
    | succ k ih =>
      intro h
      rw [Veil.expTotal, mkTot]
      apply Finset.sum_congr rfl
      intro x _
      rw [hlaw, ih (x :: h)]
      simp [cur, hF]
  have h1 := harmWithin_le_expTotal' P (fun _ x => decide (m ≤ harmfulCount x)) F
    (fun h x => by simp only [hF]; split_ifs <;> norm_num)
    (fun h x hx => by simp only [hF]; simp at hx; simp [hx]) T []
  rw [hA] at h1
  have h2 : mkTot τ ε m T 0 (fun _ : Fin n => false) =
      ∑ j ∈ range T, ∑ σ : Fin n → Bool,
        prodLaw (seatChance τ ε (0 + j + 1)) σ * (if m ≤ harmfulCount σ then (1 : ℝ) else 0) := by
    rw [← mkTot_avg τ ε m T 0]
    exact (prodLaw_zero_sum (fun σ : Fin n → Bool => mkTot τ ε m T 0 σ)).symm
  simp only [List.length_nil, cur] at h1
  rw [h2] at h1
  refine le_trans h1 ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hm := seatChance_mem τ ε hτ0 hτ1 hε0 hε1 (j + 1)
  rw [zero_add]
  exact prodLaw_tail_le _ hm.1 hm.2 m

/-- **Proposition 10.15(e), the closed form.** For `τ ∈ [0, 1]` and `ε t ≥ 0`,
`∑_{t<T} p_{t+1}^m ≤ ∑_{t<T} (ε t)^m`. With `turnover_capture_le`, the chance of a capture ever is at most
`C(n, m) ∑_t (ε t)^m`: finite, and small after enough rounds, exactly when the chance that a replacement is harmful
falls fast enough that `∑ (ε t)^m` converges. -/
theorem seatChance_pow_sum_le (τ : ℝ) (ε : ℕ → ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hε0 : ∀ t, 0 ≤ ε t) (m T : ℕ) :
    ∑ t ∈ range T, seatChance τ ε (t + 1) ^ m ≤ ∑ t ∈ range T, ε t ^ m := by
  have hp0 : ∀ t, 0 ≤ seatChance τ ε t := by
    intro t
    induction t with
    | zero => simp [seatChance]
    | succ t ih => simp only [seatChance]; nlinarith [hε0 t]
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0; simp
  have hconv : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ((1 - τ) * x + τ * y) ^ m ≤ (1 - τ) * x ^ m + τ * y ^ m := by
    intro x y hx hy
    have := (convexOn_pow m).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) (by linarith : (0 : ℝ) ≤ 1 - τ) hτ0
      (by ring)
    simpa [smul_eq_mul] using this
  have hinv : ∀ T, τ * ∑ t ∈ range T, seatChance τ ε (t + 1) ^ m + (1 - τ) * seatChance τ ε T ^ m ≤
      τ * ∑ t ∈ range T, ε t ^ m := by
    intro T
    induction T with
    | zero => simp [seatChance, zero_pow hm0.ne']
    | succ T ih =>
      have hstep : seatChance τ ε (T + 1) ^ m ≤ (1 - τ) * seatChance τ ε T ^ m + τ * ε T ^ m :=
        hconv _ _ (hp0 T) (hε0 T)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      nlinarith
  rcases hτ0.lt_or_eq with hτ | hτ
  · have h := hinv T
    have h2 : 0 ≤ (1 - τ) * seatChance τ ε T ^ m := mul_nonneg (by linarith) (pow_nonneg (hp0 T) m)
    have h3 : τ * ∑ t ∈ range T, seatChance τ ε (t + 1) ^ m ≤ τ * ∑ t ∈ range T, ε t ^ m := by linarith
    exact le_of_mul_le_mul_left h3 hτ
  · subst hτ
    have hz : ∀ t, seatChance 0 ε t = 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => simp [seatChance, ih]
    simp only [hz, zero_pow hm0.ne', Finset.sum_const_zero]
    exact Finset.sum_nonneg fun t _ => pow_nonneg (hε0 t) m

/-- (helper) A sum over the states of two seats, written out. -/
theorem sum_fin2 (F : (Fin 2 → Bool) → ℝ) :
    ∑ x, F x = F ![true, true] + F ![true, false] + (F ![false, true] + F ![false, false]) := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  rfl

/-- (helper) The fair coin that makes exactly one of the two replacements harmful. -/
noncomputable def coinLaw (_h : List (Fin 2 → Bool)) (x : Fin 2 → Bool) : ℝ :=
  if x 0 = x 1 then 0 else 1 / 2

/-- (helper) The coin as a process. -/
noncomputable def coinProc : Veil.Process (Fin 2 → Bool) where
  law := coinLaw
  nonneg := by intro h x; unfold coinLaw; split_ifs <;> norm_num
  total := by intro h; rw [sum_fin2]; simp [coinLaw]; norm_num

/-- **Control for Proposition 10.15(e): the chance of each replacement is not enough.** There is a process on two seats
in which, given every history, each seat's new holder is harmful with chance `1/2` and the expected number of harmful
holders is `1` in every round (so `b = τ n_L ε₀ = 1` with `τ = 1`, `n_L = 2`, `ε₀ = 1/2`), and two harmful units never
hold seats at once: the chance of a capture at threshold `2` within `T` rounds is `0` for every `T`. A part (e) that
asks only for the chance of each replacement fails; the kernel above also asks that seats move independently. -/
theorem replacement_chance_not_enough :
    ∃ P : Veil.Process (Fin 2 → Bool),
      (∀ (h : List (Fin 2 → Bool)) (i : Fin 2), ∑ x, P.law h x * (if x i = true then (1 : ℝ) else 0) = 1 / 2) ∧
        (∀ h : List (Fin 2 → Bool), ∑ x, P.law h x * (harmfulCount x : ℝ) = 1) ∧
        ∀ T : ℕ, Veil.harmWithin P (fun _ x => decide (2 ≤ harmfulCount x)) T [] = 0 := by
  have hc : ∀ a b : Bool, harmfulCount ![a, b] = (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
    intro a b; cases a <;> cases b <;> decide
  refine ⟨coinProc, fun h i => ?_, fun h => ?_, fun T => ?_⟩
  · rw [sum_fin2]
    fin_cases i <;> simp [coinProc, coinLaw] <;> norm_num
  · rw [sum_fin2]
    simp [coinProc, coinLaw, hc]
    norm_num
  · have key : ∀ T h, Veil.harmWithin coinProc (fun _ x => decide (2 ≤ harmfulCount x)) T h = 0 := by
      intro T
      induction T with
      | zero => intro h; simp [Veil.harmWithin]
      | succ T ih =>
        intro h
        rw [Veil.harmWithin, sum_fin2]
        simp only [ih]
        simp [coinProc, coinLaw, hc]
    exact key T []

/-- **Control for Proposition 10.15(e): a threshold above the number of seats.** If `m > n`, no process on the states
of `n` seats ever has `m` of them held by harmful units: the chance of a capture is `0` from every history. So part
(e) needs `m* ≤ n_L`. -/
theorem no_capture_above_seats {n : ℕ} (P : Veil.Process (Fin n → Bool)) (m : ℕ) (hm : n < m) (T : ℕ)
    (h : List (Fin n → Bool)) :
    Veil.harmWithin P (fun _ x => decide (m ≤ harmfulCount x)) T h = 0 := by
  have hc : ∀ x : Fin n → Bool, decide (m ≤ harmfulCount x) = false := by
    intro x
    have : harmfulCount x ≤ n := by
      unfold harmfulCount
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    exact decide_eq_false (by omega)
  induction T generalizing h with
  | zero => simp [Veil.harmWithin]
  | succ T ih =>
    rw [Veil.harmWithin]
    simp only [ih]
    simp [hc]

/-- **The worked turnover (Section 10, "What the lines cost the honest").** With `20` seats, terms that end with
chance `1/100` a round and replacements harmful with chance `1/10000`, the count of harmful holders moves from `0` to
`0` with chance `P00`, from `0` to `1` with `P01`, from `1` to `0` with `P10` and from `1` to `1` with `P11` below, and
otherwise two or more hold seats at once. The mean numbers of rounds `T0` (from none) and `T1` (from one) until two
harmful units hold seats at once solve `T0 = 1 + P00 T0 + P01 T1` and `T1 = 1 + P10 T0 + P11 T1`, and `T0` is
`2.65 × 10⁷` to three figures. -/
theorem worked_turnover (T0 T1 : ℝ)
    (h0 : T0 = 1 + (1 - 1 / 10 ^ 6 : ℝ) ^ 20 * T0 + 20 * (1 / 10 ^ 6) * (1 - 1 / 10 ^ 6 : ℝ) ^ 19 * T1)
    (h1 : T1 = 1 + (1 / 100 * (1 - 1 / 10 ^ 4)) * (1 - 1 / 10 ^ 6 : ℝ) ^ 19 * T0 +
      ((1 - 1 / 100 * (1 - 1 / 10 ^ 4)) * (1 - 1 / 10 ^ 6 : ℝ) ^ 19 +
        (1 / 100 * (1 - 1 / 10 ^ 4)) * (19 * (1 / 10 ^ 6) * (1 - 1 / 10 ^ 6 : ℝ) ^ 18)) * T1) :
    |T0 - 26548000| ≤ 50000 := by
  norm_num at h0 h1
  rw [abs_le]
  constructor <;> linarith

end Veil.Turnover
