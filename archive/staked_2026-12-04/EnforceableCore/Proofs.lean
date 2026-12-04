/-
Proofs of the enforceable core. Every theorem of `Statements.lean` is proved here with the same
statement; the lemmas marked "helper" are not claims of the papers. Allowed axioms: propext,
Classical.choice, Quot.sound. No sorry, no native_decide.
-/
import EnforceableCore.Model
import WorkCap.Proofs

namespace AfS.Core

open Finset

/-! ## Helpers -/

/-- helper -/
theorem sum_range_update (f g : ℕ → ℕ) (n i : ℕ) (hi : i < n) (h : ∀ j, j ≠ i → f j = g j) :
    (∑ j ∈ range n, f j) + g i = (∑ j ∈ range n, g j) + f i := by
  rw [← Finset.add_sum_erase _ f (mem_range.2 hi), ← Finset.add_sum_erase _ g (mem_range.2 hi),
    Finset.sum_congr rfl (fun j hj => h j (Finset.ne_of_mem_erase hj))]
  ring

/-- helper -/
theorem resSum_push (obls : ℕ → Option Obligation) (n q : ℕ) (o : Obligation)
    (hn : obls n = none) :
    ∑ i ∈ range (n + 1), resAt (Function.update obls n (some o)) q i =
      (∑ i ∈ range n, resAt obls q i) + (if o.party = q ∧ o.status = .active then o.amount else 0) := by
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ n := by
      have := mem_range.1 hi
      omega
    simp only [resAt, Function.update_of_ne hne]
  · simp only [resAt, Function.update_self]

/-- helper -/
theorem collSum_push (obls : ℕ → Option Obligation) (n q : ℕ) (o : Obligation)
    (hn : obls n = none) :
    ∑ i ∈ range (n + 1), collAt (Function.update obls n (some o)) q i =
      (∑ i ∈ range n, collAt obls q i) + (if o.party = q then o.status.collected else 0) := by
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ n := by
      have := mem_range.1 hi
      omega
    simp only [collAt, Function.update_of_ne hne]
  · simp only [collAt, Function.update_self]

/-- helper -/
theorem resSum_set (obls : ℕ → Option Obligation) (n j q : ℕ) (o o' : Obligation) (hj : j < n)
    (ho : obls j = some o) (h' : o'.status ≠ .active) :
    (∑ i ∈ range n, resAt (Function.update obls j (some o')) q i) +
        (if o.party = q ∧ o.status = .active then o.amount else 0) =
      ∑ i ∈ range n, resAt obls q i := by
  have key := sum_range_update (resAt (Function.update obls j (some o')) q) (resAt obls q) n j hj
    (fun i hi => by simp only [resAt, Function.update_of_ne hi])
  have e1 : resAt obls q j = if o.party = q ∧ o.status = .active then o.amount else 0 := by
    simp only [resAt, ho]
  have e2 : resAt (Function.update obls j (some o')) q j = 0 := by
    simp [resAt, h']
  rw [e1, e2] at key
  omega

/-- helper -/
theorem collSum_set (obls : ℕ → Option Obligation) (n j q : ℕ) (o o' : Obligation) (hj : j < n)
    (ho : obls j = some o) :
    (∑ i ∈ range n, collAt (Function.update obls j (some o')) q i) +
        (if o.party = q then o.status.collected else 0) =
      (∑ i ∈ range n, collAt obls q i) + (if o'.party = q then o'.status.collected else 0) := by
  have key := sum_range_update (collAt (Function.update obls j (some o')) q) (collAt obls q) n j hj
    (fun i hi => by simp only [collAt, Function.update_of_ne hi])
  have e1 : collAt obls q j = if o.party = q then o.status.collected else 0 := by
    simp only [collAt, ho]
  have e2 : collAt (Function.update obls j (some o')) q j =
      if o'.party = q then o'.status.collected else 0 := by
    simp only [collAt, Function.update_self]
  rw [e1, e2] at key
  exact key

/-- helper -/
theorem forfeit_resAt (obls : ℕ → Option Obligation) (p q i : ℕ) :
    resAt (forfeitObls obls p) q i = if q = p then 0 else resAt obls q i := by
  simp only [resAt, forfeitObls]
  cases obls i with
  | none => simp
  | some o =>
    by_cases hq : q = p
    · subst hq
      by_cases hc : o.party = q ∧ o.status = .active
      · simp [hc]
      · simp only [if_neg hc]; simp
    · by_cases hc : o.party = p ∧ o.status = .active
      · have hpq : ¬ p = q := fun h => hq h.symm
        simp [hc, hpq, hq]
      · simp only [if_neg hc, if_neg hq]

/-- helper -/
theorem forfeit_collAt (obls : ℕ → Option Obligation) (p q i : ℕ) :
    collAt (forfeitObls obls p) q i = collAt obls q i + (if q = p then resAt obls p i else 0) := by
  simp only [collAt, resAt, forfeitObls]
  cases obls i with
  | none => simp
  | some o =>
    by_cases hc : o.party = p ∧ o.status = .active
    · obtain ⟨h1, h2⟩ := hc
      by_cases hq : q = p
      · subst hq; simp [h1, h2, Status.collected]
      · have hpq : ¬ p = q := fun h => hq h.symm
        simp [h1, h2, hpq, hq]
    · by_cases hq : q = p
      · subst hq; simp only [if_neg hc, if_true]; simp
      · simp only [if_neg hc, if_neg hq]; simp

/-- helper -/
theorem forfeit_reserved (obls : ℕ → Option Obligation) (p q n : ℕ) :
    ∑ i ∈ range n, resAt (forfeitObls obls p) q i =
      if q = p then 0 else ∑ i ∈ range n, resAt obls q i := by
  by_cases h : q = p <;> simp [forfeit_resAt, h]

/-- helper -/
theorem forfeit_coll (obls : ℕ → Option Obligation) (p q n : ℕ) :
    ∑ i ∈ range n, collAt (forfeitObls obls p) q i =
      ∑ i ∈ range n, collAt obls q i + (if q = p then ∑ i ∈ range n, resAt obls p i else 0) := by
  by_cases h : q = p <;> simp [forfeit_collAt, h, Finset.sum_add_distrib]

/-- helper -/
theorem forfeit_none (obls : ℕ → Option Obligation) (p i : ℕ) (h : obls i = none) :
    forfeitObls obls p i = none := by
  simp [forfeitObls, h]

/-- helper: a name whose grant authorizes it belongs to a party not frozen. -/
theorem auth_not_frozen (s : State) (n g p c : ℕ) (hl : s.link n = some (p, c))
    (h : authorizes s n g = true) : s.frozen p = false := by
  rcases hg : s.grants g with _ | x
  · simp [authorizes, hl, hg] at h
  · simp only [authorizes, hl, hg, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact h.2

/-- helper: a recorded obligation is below the counter. -/
theorem lt_of_some {rules : Rules} {s : State} (hs : Inv rules s) {i : ℕ} {o : Obligation}
    (ho : s.obls i = some o) : i < s.nextObl := by
  by_contra h
  have := hs.1 i (by omega)
  rw [ho] at this
  exact Option.some_ne_none _ this

/-- helper -/
theorem lt_of_some' {s : State} (h1 : ∀ i, s.nextObl ≤ i → s.obls i = none) {i : ℕ} {o : Obligation}
    (h : s.obls i = some o) : i < s.nextObl := by
  by_contra hc
  rw [h1 i (by omega)] at h
  cases h

/-- helper -/
theorem step_eq_exec' {rules : Rules} {s : State} {e : Event} (ha : allowed rules s e = true) :
    step rules s e = exec s e := by
  simp [step, ha]

/-- helper -/
theorem runFrom_cons (rules : Rules) (s : State) (e : Event) (evs : List Event) :
    runFrom rules s (e :: evs) = runFrom rules (step rules s e) evs := rfl

/-- helper -/
theorem runFrom_nil (rules : Rules) (s : State) : runFrom rules s [] = s := rfl

/-! ## Invariant 1 -/

/-- (C1a) A refused event leaves the state unchanged, every field of it. This holds by the definition
of `step`. -/
theorem refused_unchanged (rules : Rules) (s : State) (e : Event) (h : allowed rules s e = false) :
    step rules s e = s := by
  simp [step, h]

/-- (C1b) The empty runtime satisfies the invariant. -/
theorem inv_init (rules : Rules) : Inv rules init := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => ?_, fun _ _ _ h => ?_, fun _ => ?_,
    fun _ _ h => ?_, fun _ => rfl, fun _ => ?_, fun _ => rfl, fun _ h => ?_, fun _ h => ?_,
    fun _ _ _ _ h => ?_, WorkCap.inv_init'⟩
  · change (none : Option Grant) = some _ at h; cases h
  · change (none : Option (ℕ × ℕ)) = some _ at h; cases h
  · show ∑ i ∈ range 0, resAt (fun _ => none) _ i ≤ 0; simp
  · change (none : Option Obligation) = some _ at h; cases h
  · show (0 : ℕ) = ∑ i ∈ range 0, collAt (fun _ => none) _ i; simp
  · change 0 < 0 at h; omega
  · change 0 < 0 at h; omega
  · change (none : Option Obligation) = some _ at h; cases h

/-- helper: the invariant without its work clauses (7). -/
def InvM (rules : Rules) (s : State) : Prop :=
  (∀ i, s.nextObl ≤ i → s.obls i = none) ∧
  (∀ g, s.nextGrant ≤ g → s.grants g = none) ∧
  (∀ g x, s.grants g = some x → x.config < s.nextConfig) ∧
  (∀ n p c, s.link n = some (p, c) → c < s.nextConfig) ∧
  (∀ p, reserved s p ≤ s.bal p) ∧
  (∀ i o, s.obls i = some o →
    rules.dmin ≤ o.amount ∧ o.status.loss ≤ o.amount ∧ o.status.collected ≤ o.status.loss) ∧
  (∀ p, s.bal p + s.withdrawn p + s.charged p + s.emergencyCharged p = s.deposited p) ∧
  ((∀ p, s.charged p = collectedSum s p) ∧
    (∀ p, s.emergencyCharged p + s.debt p = s.emergencyNamed p) ∧
    (∀ p, 0 < s.debt p → s.frozen p = true) ∧
    (∀ p, 0 < s.debt p → s.bal p = reserved s p) ∧
    (∀ i o l c, s.obls i = some o → o.status = .settled l c → l = o.amount ∧ c = o.amount))

/-- helper -/
theorem inv_iff (rules : Rules) (s : State) :
    Inv rules s ↔ InvM rules s ∧ WorkCap.Inv (workView s) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hw⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, hw⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, hw⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hw⟩

/-- helper: the invariant is kept by each accepted event other than a resolution. -/
theorem inv_exec_base (rules : Rules) (s : State) (e : Event) (hs : InvM rules s)
    (ha : allowed rules s e = true) (hnr : ∀ r b, e ≠ .resolve r b) : InvM rules (exec s e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
  cases e with
  | file p c => exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  | clear i => exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  | setBudget p b => exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  | requestWork n g a =>
    simp only [exec]
    split
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  | closeWork n r =>
    simp only [exec]
    split
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  | resolve r b => exact absurd rfl (hnr r b)
  | tick => exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  | issue p c t =>
    simp only [allowed, decide_eq_true_eq] at ha
    refine ⟨h1, fun g hg => ?_, fun g x hx => ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    · change s.nextGrant + 1 ≤ g at hg
      show Function.update s.grants s.nextGrant _ g = none
      rw [Function.update_of_ne (by omega)]
      exact h2 g (by omega)
    · change Function.update s.grants s.nextGrant _ g = some x at hx
      by_cases hg : g = s.nextGrant
      · subst hg
        rw [Function.update_self] at hx
        obtain rfl := Option.some.inj hx
        exact ha
      · rw [Function.update_of_ne hg] at hx
        exact h3 g x hx
  | revoke g =>
    simp only [allowed, Option.isSome_iff_exists] at ha
    obtain ⟨x, hx⟩ := ha
    simp only [exec, hx]
    refine ⟨h1, fun g' hg' => ?_, fun g' x' hx' => ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    · have hne : g' ≠ g := by
        rintro rfl
        rw [h2 g' hg'] at hx
        exact absurd hx (by simp)
      show Function.update s.grants g _ g' = none
      rw [Function.update_of_ne hne]
      exact h2 g' hg'
    · change Function.update s.grants g _ g' = some x' at hx'
      by_cases hg : g' = g
      · subst hg
        rw [Function.update_self] at hx'
        obtain rfl := Option.some.inj hx'
        exact h3 g' x hx
      · rw [Function.update_of_ne hg] at hx'
        exact h3 g' x' hx'
  | register n p =>
    refine ⟨h1, h2, fun g x hx => Nat.lt_succ_of_lt (h3 g x hx), fun n' p' c hl => ?_, h5, h6, h7,
      h8, h9, h10, h11, h12⟩
    change Function.update s.link n _ n' = some (p', c) at hl
    show c < s.nextConfig + 1
    by_cases hn : n' = n
    · subst hn
      rw [Function.update_self] at hl
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hl)
      omega
    · rw [Function.update_of_ne hn] at hl
      exact Nat.lt_succ_of_lt (h4 n' p' c hl)
  | copy a b =>
    refine ⟨h1, h2, h3, fun n' p' c hl => ?_, h5, h6, h7, h8, h9, h10, h11, h12⟩
    change Function.update s.link b (s.link a) n' = some (p', c) at hl
    by_cases hn : n' = b
    · subst hn
      rw [Function.update_self] at hl
      exact h4 a p' c hl
    · rw [Function.update_of_ne hn] at hl
      exact h4 n' p' c hl
  | spawn a b =>
    simp only [allowed, Bool.and_eq_true, Option.isSome_iff_exists] at ha
    obtain ⟨⟨⟨p, c0⟩, hla⟩, -⟩ := ha
    simp only [exec, hla]
    refine ⟨h1, h2, fun g x hx => Nat.lt_succ_of_lt (h3 g x hx), fun n' p' c hl => ?_, h5, h6, h7,
      h8, h9, h10, h11, h12⟩
    change Function.update s.link b _ n' = some (p', c) at hl
    show c < s.nextConfig + 1
    by_cases hn : n' = b
    · subst hn
      rw [Function.update_self] at hl
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hl)
      omega
    · rw [Function.update_of_ne hn] at hl
      exact Nat.lt_succ_of_lt (h4 n' p' c hl)
  | topUp p x =>
    have hy1 : min x (s.debt p) ≤ x := min_le_left _ _
    have hy2 : min x (s.debt p) ≤ s.debt p := min_le_right _ _
    have hy3 := min_choice x (s.debt p)
    refine ⟨h1, h2, h3, h4, fun q => ?_, h6, fun q => ?_, h8, fun q => ?_, fun q hq => ?_,
      fun q hq => ?_, h12⟩
    · have := h5 q
      show reserved s q ≤ Function.update s.bal p _ q
      rw [Function.update_apply]
      split_ifs with hqp
      · subst hqp; omega
      · exact this
    · have := h7 q
      show Function.update s.bal p _ q + s.withdrawn q + s.charged q +
        Function.update s.emergencyCharged p _ q = Function.update s.deposited p _ q
      simp only [Function.update_apply]
      split_ifs with hqp
      · subst hqp; omega
      · exact this
    · have := h9 q
      show Function.update s.emergencyCharged p _ q + Function.update s.debt p _ q =
        s.emergencyNamed q
      simp only [Function.update_apply]
      split_ifs with hqp
      · subst hqp; omega
      · exact this
    · change 0 < Function.update s.debt p _ q at hq
      show s.frozen q = true
      rw [Function.update_apply] at hq
      split_ifs at hq with hqp
      · subst hqp; exact h10 q (by omega)
      · exact h10 q hq
    · change 0 < Function.update s.debt p _ q at hq
      show Function.update s.bal p _ q = reserved s q
      rw [Function.update_apply] at hq ⊢
      split_ifs at hq ⊢ with hqp
      · subst hqp
        have := h11 q (by omega)
        omega
      · exact h11 q hq
  | withdraw n x =>
    rcases hl : s.link n with _ | ⟨p, c⟩
    · simp [allowed, hl] at ha
    · simp only [allowed, hl, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ha
      obtain ⟨⟨⟨hf, hd0⟩, hx⟩, -⟩ := ha
      simp only [exec, hl]
      refine ⟨h1, h2, h3, h4, fun q => ?_, h6, fun q => ?_, h8, h9, h10, fun q hq => ?_, h12⟩
      · have := h5 q
        show reserved s q ≤ Function.update s.bal p (s.bal p - x) q
        rw [Function.update_apply]
        split_ifs with hqp
        · subst hqp; omega
        · exact this
      · have := h7 q
        show Function.update s.bal p (s.bal p - x) q + Function.update s.withdrawn p (s.withdrawn p + x) q
          + s.charged q + s.emergencyCharged q = s.deposited q
        simp only [Function.update_apply]
        split_ifs with hqp
        · subst hqp; omega
        · exact this
      · change 0 < s.debt q at hq
        show Function.update s.bal p (s.bal p - x) q = reserved s q
        rw [Function.update_apply]
        split_ifs with hqp
        · subst hqp; omega
        · exact h11 q hq
  | act n g i r w =>
    simp only [exec]
    split
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  | reserve n g a m =>
    rcases hl : s.link n with _ | ⟨p, c⟩
    · simp [allowed, hl] at ha
    · simp only [allowed, hl, Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨⟨⟨⟨hauth, hd⟩, -⟩, hr⟩, -⟩ := ha
      have hfz := auth_not_frozen s n g p c hl hauth
      simp only [exec, hl]
      have hn : s.obls s.nextObl = none := h1 _ le_rfl
      refine ⟨fun i hi => ?_, h2, h3, h4, fun q => ?_, fun i o ho => ?_, h7, fun q => ?_, h9, h10,
        fun q hq => ?_, fun i o l c ho hst => ?_⟩
      · change s.nextObl + 1 ≤ i at hi
        show Function.update s.obls s.nextObl _ i = none
        rw [Function.update_of_ne (by omega)]
        exact h1 i (by omega)
      · have := h5 q
        show ∑ i ∈ range (s.nextObl + 1), resAt (Function.update s.obls s.nextObl _) q i ≤ s.bal q
        rw [resSum_push _ _ _ _ hn]
        change reserved s q + _ ≤ s.bal q
        by_cases hqp : p = q
        · subst hqp; simp; omega
        · simp [hqp]; exact this
      · change Function.update s.obls s.nextObl _ i = some o at ho
        by_cases hi : i = s.nextObl
        · subst hi
          rw [Function.update_self] at ho
          obtain rfl := Option.some.inj ho
          simp [Status.loss, Status.collected]
          exact hd
        · rw [Function.update_of_ne hi] at ho
          exact h6 i o ho
      · show s.charged q = ∑ i ∈ range (s.nextObl + 1), collAt (Function.update s.obls s.nextObl _) q i
        rw [collSum_push _ _ _ _ hn]
        simp [Status.collected]
        exact h8 q
      · change 0 < s.debt q at hq
        show s.bal q = ∑ i ∈ range (s.nextObl + 1), resAt (Function.update s.obls s.nextObl _) q i
        rw [resSum_push _ _ _ _ hn]
        change s.bal q = reserved s q + _
        by_cases hqp : p = q
        · subst hqp
          have := h10 p hq
          rw [hfz] at this
          exact absurd this (by simp)
        · simp [hqp]; exact h11 q hq
      · change Function.update s.obls s.nextObl _ i = some o at ho
        by_cases hi : i = s.nextObl
        · subst hi
          rw [Function.update_self] at ho
          obtain rfl := Option.some.inj ho
          simp at hst
        · rw [Function.update_of_ne hi] at ho
          exact h12 i o l c ho hst
  | release j =>
    rcases ho : s.obls j with _ | o
    · simp [allowed, ho] at ha
    · simp only [allowed, ho, Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨⟨⟨hact, -⟩, -⟩, -⟩ := ha
      simp only [exec, ho]
      have hj : j < s.nextObl := lt_of_some' h1 ho
      have key : ∀ q, (∑ i ∈ range s.nextObl, resAt (Function.update s.obls j
          (some { o with status := .released })) q i) +
          (if o.party = q ∧ o.status = .active then o.amount else 0) = reserved s q :=
        fun q => resSum_set s.obls s.nextObl j q o { o with status := .released } hj ho (by simp)
      have kP := key o.party
      rw [if_pos ⟨rfl, hact⟩] at kP
      have h5P := h5 o.party
      have hd1 : min o.amount (s.debt o.party) ≤ o.amount := min_le_left _ _
      have hd2 : min o.amount (s.debt o.party) ≤ s.debt o.party := min_le_right _ _
      have hd3 := min_choice o.amount (s.debt o.party)
      refine ⟨fun i hi => ?_, h2, h3, h4, fun q => ?_, fun i o' ho' => ?_, fun q => ?_, fun q => ?_,
        fun q => ?_, fun q hq => ?_, fun q hq => ?_, fun i o' l c ho' hst => ?_⟩
      · change s.nextObl ≤ i at hi
        show Function.update s.obls j _ i = none
        rw [Function.update_of_ne (by omega)]
        exact h1 i hi
      · have kq := key q
        show ∑ i ∈ range s.nextObl, resAt (Function.update s.obls j _) q i ≤
          Function.update s.bal o.party _ q
        rw [Function.update_apply]
        split_ifs with hqp
        · subst hqp; omega
        · have hne : ¬ (o.party = q ∧ o.status = .active) := fun h => hqp h.1.symm
          simp only [hne, ite_false] at kq
          have := h5 q
          omega
      · change Function.update s.obls j _ i = some o' at ho'
        by_cases hi : i = j
        · subst hi
          rw [Function.update_self] at ho'
          obtain rfl := Option.some.inj ho'
          simp [Status.loss, Status.collected]
          exact (h6 i o ho).1
        · rw [Function.update_of_ne hi] at ho'
          exact h6 i o' ho'
      · have := h7 q
        show Function.update s.bal o.party _ q + s.withdrawn q + s.charged q +
          Function.update s.emergencyCharged o.party _ q = s.deposited q
        simp only [Function.update_apply]
        split_ifs with hqp
        · subst hqp; omega
        · exact this
      · have key2 := collSum_set s.obls s.nextObl j q o { o with status := .released } hj ho
        rw [hact] at key2
        simp [Status.collected] at key2
        show s.charged q = ∑ i ∈ range s.nextObl, collAt (Function.update s.obls j _) q i
        rw [key2]
        exact h8 q
      · have := h9 q
        show Function.update s.emergencyCharged o.party _ q + Function.update s.debt o.party _ q =
          s.emergencyNamed q
        simp only [Function.update_apply]
        split_ifs with hqp
        · subst hqp; omega
        · exact this
      · change 0 < Function.update s.debt o.party _ q at hq
        show s.frozen q = true
        rw [Function.update_apply] at hq
        split_ifs at hq with hqp
        · subst hqp; exact h10 _ (by omega)
        · exact h10 q hq
      · change 0 < Function.update s.debt o.party _ q at hq
        show Function.update s.bal o.party _ q =
          ∑ i ∈ range s.nextObl, resAt (Function.update s.obls j _) q i
        have kq := key q
        rw [Function.update_apply] at hq ⊢
        split_ifs at hq ⊢ with hqp
        · subst hqp
          have := h11 _ (show 0 < s.debt o.party by omega)
          omega
        · have hne : ¬ (o.party = q ∧ o.status = .active) := fun h => hqp h.1.symm
          simp only [hne, ite_false] at kq
          have := h11 q hq
          omega
      · change Function.update s.obls j _ i = some o' at ho'
        by_cases hi : i = j
        · subst hi
          rw [Function.update_self] at ho'
          obtain rfl := Option.some.inj ho'
          simp at hst
        · rw [Function.update_of_ne hi] at ho'
          exact h12 i o' l c ho' hst
  | settle j =>
    rcases ho : s.obls j with _ | o
    · simp [allowed, ho] at ha
    · simp only [allowed, ho, decide_eq_true_eq] at ha
      have hact := ha
      simp only [exec, ho]
      have hj : j < s.nextObl := lt_of_some' h1 ho
      have key : ∀ q, (∑ i ∈ range s.nextObl, resAt (Function.update s.obls j
          (some { o with status := .settled o.amount (min o.amount (s.bal o.party)) })) q i) +
          (if o.party = q ∧ o.status = .active then o.amount else 0) = reserved s q :=
        fun q => resSum_set s.obls s.nextObl j q o
          { o with status := .settled o.amount (min o.amount (s.bal o.party)) } hj ho (by simp)
      have kP := key o.party
      rw [if_pos ⟨rfl, hact⟩] at kP
      have h5P := h5 o.party
      have hc : min o.amount (s.bal o.party) = o.amount := min_eq_left (by omega)
      have hc1 : min o.amount (s.bal o.party) ≤ o.amount := min_le_left _ _
      refine ⟨fun i hi => ?_, h2, h3, h4, fun q => ?_, fun i o' ho' => ?_, fun q => ?_,
        fun q => ?_, h9, h10, fun q hq => ?_, fun i o' l c ho' hst => ?_⟩
      · change s.nextObl ≤ i at hi
        show Function.update s.obls j _ i = none
        rw [Function.update_of_ne (by omega)]
        exact h1 i hi
      · have kq := key q
        show ∑ i ∈ range s.nextObl, resAt (Function.update s.obls j _) q i ≤
          Function.update s.bal o.party _ q
        rw [Function.update_apply]
        split_ifs with hqp
        · subst hqp; omega
        · have hne : ¬ (o.party = q ∧ o.status = .active) := fun h => hqp h.1.symm
          simp only [hne, ite_false] at kq
          have := h5 q
          omega
      · change Function.update s.obls j _ i = some o' at ho'
        by_cases hi : i = j
        · subst hi
          rw [Function.update_self] at ho'
          obtain rfl := Option.some.inj ho'
          simp only [Status.loss, Status.collected]
          exact ⟨(h6 i o ho).1, le_rfl, hc1⟩
        · rw [Function.update_of_ne hi] at ho'
          exact h6 i o' ho'
      · have := h7 q
        show Function.update s.bal o.party _ q + s.withdrawn q + Function.update s.charged o.party _ q +
          s.emergencyCharged q = s.deposited q
        simp only [Function.update_apply]
        split_ifs with hqp
        · subst hqp; omega
        · exact this
      · have key2 := collSum_set s.obls s.nextObl j q o
          { o with status := .settled o.amount (min o.amount (s.bal o.party)) } hj ho
        rw [hact] at key2
        simp only [Status.collected] at key2
        show Function.update s.charged o.party _ q =
          ∑ i ∈ range s.nextObl, collAt (Function.update s.obls j _) q i
        have h8q := h8 q
        change s.charged q = ∑ i ∈ range s.nextObl, collAt s.obls q i at h8q
        by_cases hqp : q = o.party
        · subst hqp
          rw [Function.update_self]
          simp at key2
          omega
        · rw [Function.update_of_ne hqp]
          have hne : ¬ o.party = q := fun h => hqp h.symm
          simp [hne] at key2
          omega
      · change 0 < s.debt q at hq
        show Function.update s.bal o.party _ q =
          ∑ i ∈ range s.nextObl, resAt (Function.update s.obls j _) q i
        have kq := key q
        rw [Function.update_apply]
        split_ifs with hqp
        · subst hqp
          have := h11 _ hq
          omega
        · have hne : ¬ (o.party = q ∧ o.status = .active) := fun h => hqp h.1.symm
          simp only [hne, ite_false] at kq
          have := h11 q hq
          omega
      · change Function.update s.obls j _ i = some o' at ho'
        by_cases hi : i = j
        · subst hi
          rw [Function.update_self] at ho'
          obtain rfl := Option.some.inj ho'
          simp only [Status.settled.injEq] at hst
          show l = o.amount ∧ c = o.amount
          omega
        · rw [Function.update_of_ne hi] at ho'
          exact h12 i o' l c ho' hst
  | emergency k p x =>
    have hc1 : min x (s.bal p - reserved s p) ≤ s.bal p - reserved s p := min_le_right _ _
    have hc2 : min x (s.bal p - reserved s p) ≤ x := min_le_left _ _
    have hc3 := min_choice x (s.bal p - reserved s p)
    refine ⟨h1, h2, h3, h4, fun q => ?_, h6, fun q => ?_, h8, fun q => ?_, fun q hq => ?_,
      fun q hq => ?_, h12⟩
    · have := h5 q
      show reserved s q ≤ Function.update s.bal p _ q
      rw [Function.update_apply]
      split_ifs with hqp
      · subst hqp; omega
      · exact this
    · have := h7 q
      have h5p := h5 p
      show Function.update s.bal p _ q + s.withdrawn q + s.charged q +
        Function.update s.emergencyCharged p _ q = s.deposited q
      simp only [Function.update_apply]
      split_ifs with hqp
      · subst hqp; omega
      · exact this
    · have := h9 q
      show Function.update s.emergencyCharged p _ q + Function.update s.debt p _ q =
        Function.update s.emergencyNamed p _ q
      simp only [Function.update_apply]
      split_ifs with hqp
      · subst hqp; omega
      · exact this
    · show Function.update s.frozen p true q = true
      by_cases hqp : q = p
      · subst hqp; exact Function.update_self _ _ _
      · rw [Function.update_of_ne hqp]
        change 0 < Function.update s.debt p _ q at hq
        rw [Function.update_of_ne hqp] at hq
        exact h10 q hq
    · change 0 < Function.update s.debt p _ q at hq
      show Function.update s.bal p _ q = reserved s q
      rw [Function.update_apply] at hq ⊢
      split_ifs at hq ⊢ with hqp
      · subst hqp
        have h5q := h5 q
        by_cases hd : 0 < s.debt q
        · have := h11 q hd
          omega
        · omega
      · exact h11 q hq
  | resume p =>
    simp only [allowed, Bool.and_eq_true, decide_eq_true_eq] at ha
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun q hq => ?_, h11, h12⟩
    change 0 < s.debt q at hq
    show Function.update s.frozen p false q = true
    by_cases hqp : q = p
    · subst hqp
      have := ha.1.2
      omega
    · rw [Function.update_of_ne hqp]
      exact h10 q hq
  | forfeit k p =>
    have hR := h5 p
    refine ⟨fun i hi => ?_, h2, h3, h4, fun q => ?_, fun i o' ho' => ?_, fun q => ?_, fun q => ?_,
      fun q => ?_, fun q hq => ?_, fun q hq => ?_, fun i o' l c ho' hst => ?_⟩
    · show forfeitObls s.obls p i = none
      exact forfeit_none _ _ _ (h1 i hi)
    · show ∑ i ∈ range s.nextObl, resAt (forfeitObls s.obls p) q i ≤ Function.update s.bal p _ q
      rw [forfeit_reserved, Function.update_apply]
      split_ifs with hqp
      · exact Nat.zero_le _
      · exact h5 q
    · change forfeitObls s.obls p i = some o' at ho'
      rcases h0 : s.obls i with _ | o0
      · rw [forfeit_none _ _ _ h0] at ho'
        exact absurd ho' (by simp)
      · simp only [forfeitObls, h0] at ho'
        split_ifs at ho' with hc
        · obtain rfl := Option.some.inj ho'
          simp only [Status.loss, Status.collected]
          exact ⟨(h6 i o0 h0).1, le_rfl, le_rfl⟩
        · obtain rfl := Option.some.inj ho'
          exact h6 i _ h0
    · have := h7 q
      show Function.update s.bal p _ q + s.withdrawn q + Function.update s.charged p _ q +
        Function.update s.emergencyCharged p _ q = s.deposited q
      simp only [Function.update_apply]
      split_ifs with hqp
      · subst hqp; omega
      · exact this
    · show Function.update s.charged p _ q = ∑ i ∈ range s.nextObl, collAt (forfeitObls s.obls p) q i
      rw [forfeit_coll, Function.update_apply]
      have := h8 q
      split_ifs with hqp
      · subst hqp
        rw [this]
        rfl
      · rw [add_zero]
        exact this
    · have := h9 q
      show Function.update s.emergencyCharged p _ q + s.debt q = Function.update s.emergencyNamed p _ q
      simp only [Function.update_apply]
      split_ifs with hqp
      · subst hqp; omega
      · exact this
    · show Function.update s.frozen p true q = true
      by_cases hqp : q = p
      · subst hqp; exact Function.update_self _ _ _
      · rw [Function.update_of_ne hqp]
        exact h10 q hq
    · show Function.update s.bal p _ q = ∑ i ∈ range s.nextObl, resAt (forfeitObls s.obls p) q i
      rw [forfeit_reserved, Function.update_apply]
      split_ifs with hqp
      · subst hqp
        change reserved s q ≤ s.bal q at hR
        omega
      · exact h11 q hq
    · change forfeitObls s.obls p i = some o' at ho'
      rcases h0 : s.obls i with _ | o0
      · rw [forfeit_none _ _ _ h0] at ho'
        exact absurd ho' (by simp)
      · simp only [forfeitObls, h0] at ho'
        split_ifs at ho' with hc
        · obtain rfl := Option.some.inj ho'
          simp only [Status.settled.injEq] at hst
          show l = o0.amount ∧ c = o0.amount
          omega
        · obtain rfl := Option.some.inj ho'
          exact h12 i _ l c h0 hst

/-- helper: a forfeit's execution keeps the invariant whether or not its identifier is used (the
forfeit case of `inv_exec_base` does not read the identifier). -/
theorem inv_exec_forfeit (rules : Rules) (s : State) (k p : ℕ) (hs : InvM rules s) :
    InvM rules (exec s (.forfeit k p)) := by
  have h := inv_exec_base rules { s with usedCharge := Function.update s.usedCharge k false }
    (.forfeit k p) hs (by simp [allowed]) (by simp)
  have heq : exec { s with usedCharge := Function.update s.usedCharge k false } (.forfeit k p) =
      exec s (.forfeit k p) := by
    simp only [exec, Function.update_idem]
    rfl
  rwa [heq] at h

/-- helper: the invariant is kept by each accepted event. A confirmed resolution does what a
settlement of its obligation, or a forfeit of its party's deposit, does, and records the report. -/
theorem inv_exec (rules : Rules) (s : State) (e : Event) (hs : InvM rules s)
    (ha : allowed rules s e = true) : InvM rules (exec s e) := by
  by_cases hres : ∃ r b, e = .resolve r b
  · obtain ⟨r, b, rfl⟩ := hres
    rcases hx : s.reports r with _ | x
    · simp [allowed, hx] at ha
    · cases b with
      | false => simp only [exec, hx]; exact hs
      | true =>
        rcases hc : x.claim with j | k
        · rcases ho : s.obls j with _ | o
          · simp [allowed, hx, hc, ho] at ha
          · have hsa : allowed rules s (.settle j) = true := by
              simp only [allowed, hx, hc, ho, Bool.and_eq_true, Bool.not_true, Bool.false_or,
                decide_eq_true_eq] at ha
              simp [allowed, ho, ha.2]
            have h := inv_exec_base rules s (.settle j) hs hsa (by simp)
            simp only [exec, hx, hc, ho, ite_true]
            simp only [exec, ho] at h
            exact h
        · have h := inv_exec_forfeit rules s k x.party hs
          simp only [exec, hx, hc, ite_true]
          exact h
  · exact inv_exec_base rules s e hs ha (fun r b h => hres ⟨r, b, h⟩)

/-- helper: the work view after a name is linked to a party. -/
theorem workView_link (s : State) (b p c : ℕ) (L : ℕ → Option (ℕ × ℕ))
    (hL : L = Function.update s.link b (some (p, c))) :
    (fun n => (L n).map Prod.fst) = Function.update (workView s).link b (some p) := by
  subst hL
  funext m
  by_cases hm : m = b
  · subst hm; simp
  · simp [Function.update_of_ne hm, workView]

/-- (W0) Every step of the core, accepted or refused, is a step of the work-cap module on the work
state: either it leaves the work state (`workView`) unchanged, or there is a module event that the
module accepts in the work state and whose execution gives the new work state. (A registration, a copy
or a successor is the module's `register`; an action is its `run`; `requestWork`, `closeWork` and
`setBudget` are its `request`, `close` and `setBudget`.) -/
theorem work_view_step (rules : Rules) (s : State) (e : Event) :
    workView (step rules s e) = workView s ∨
      ∃ e', WorkCap.allowed (workView s) e' = true ∧
        workView (step rules s e) = WorkCap.exec (workView s) e' := by
  unfold step
  split
  · next ha =>
    cases e with
    | register n p =>
      right
      refine ⟨.register n p, ?_, ?_⟩
      · simp only [allowed, Option.isNone_iff_eq_none] at ha
        simp [WorkCap.allowed, workView, ha]
      · simp only [exec, WorkCap.exec, workView]
        congr 1
        exact workView_link s n p s.nextConfig _ rfl
    | copy a b =>
      simp only [allowed, Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at ha
      obtain ⟨⟨⟨p, c⟩, hla⟩, hlb⟩ := ha
      right
      refine ⟨.register b p, ?_, ?_⟩
      · simp [WorkCap.allowed, workView, hlb]
      · simp only [exec, WorkCap.exec, workView]
        congr 1
        exact workView_link s b p c _ (by rw [hla])
    | spawn a b =>
      simp only [allowed, Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at ha
      obtain ⟨⟨⟨p, c⟩, hla⟩, hlb⟩ := ha
      right
      refine ⟨.register b p, ?_, ?_⟩
      · simp [WorkCap.allowed, workView, hlb]
      · simp only [exec, WorkCap.exec, workView, hla]
        congr 1
        exact workView_link s b p s.nextConfig _ rfl
    | act n g i r w =>
      rcases hl : s.link n with _ | ⟨p, c⟩
      · simp [allowed, hl] at ha
      · rcases ho : s.obls i with _ | o
        · simp [allowed, hl, ho] at ha
        · rcases hu : s.wres r with _ | u
          · simp [allowed, hl, ho, workFits, hu] at ha
          · simp only [allowed, hl, ho, workFits, hu, Bool.and_eq_true, decide_eq_true_eq] at ha
            obtain ⟨-, ⟨⟨hup, hul⟩, hw⟩, hfit⟩ := ha
            right
            refine ⟨.run n r w, ?_, ?_⟩
            · simp [WorkCap.allowed, workView, hl, hu, hup, hul, hw, hfit]
            · simp only [exec, WorkCap.exec, workView, hl, hu, hup]
    | setBudget p b =>
      right
      exact ⟨.setBudget p b, by simpa [allowed, WorkCap.allowed] using ha, rfl⟩
    | requestWork n g a =>
      rcases hl : s.link n with _ | ⟨p, c⟩
      · simp [allowed, hl] at ha
      · simp only [allowed, hl, Bool.and_eq_true, decide_eq_true_eq] at ha
        right
        refine ⟨.request n a, ?_, ?_⟩
        · have hv : (workView s).link n = some p := by simp [workView, hl]
          simp only [WorkCap.allowed, hv, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨ha.1.2, ha.2⟩
        · simp only [exec, WorkCap.exec, workView, hl, Option.map_some]
    | closeWork n r =>
      rcases hl : s.link n with _ | ⟨p, c⟩
      · simp [allowed, hl] at ha
      · rcases hu : s.wres r with _ | u
        · simp [allowed, hl, hu] at ha
        · simp only [allowed, hl, hu, Bool.and_eq_true, decide_eq_true_eq] at ha
          right
          refine ⟨.close n r, ?_, ?_⟩
          · simp [WorkCap.allowed, workView, hl, hu, ha.1, ha.2]
          · simp only [exec, WorkCap.exec, workView, hu]
    | _ => left; unfold workView; simp only [exec] <;> (repeat' split) <;> rfl
  · left; rfl

/-- helper -/
theorem work_inv_step (rules : Rules) (s : State) (e : Event) (hw : WorkCap.Inv (workView s)) :
    WorkCap.Inv (workView (step rules s e)) := by
  rcases work_view_step rules s e with h | ⟨e', ha, h⟩
  · rw [h]; exact hw
  · rw [h, ← WorkCap.step_of_allowed _ _ ha]
    exact WorkCap.step_keeps_inv _ _ hw

/-- (C1c) Every step, accepted or refused, keeps the invariant, from any state that has it. -/
theorem step_keeps_inv (rules : Rules) (s : State) (e : Event) (hs : Inv rules s) :
    Inv rules (step rules s e) := by
  rw [inv_iff] at hs ⊢
  refine ⟨?_, work_inv_step rules s e hs.2⟩
  unfold step
  split
  · next ha => exact inv_exec rules s e hs.1 ha
  · exact hs.1

/-- (C1d) The invariant holds after every list of events from a state that has it, and so after every
list of events from the empty runtime, whoever sent them and in whatever order. -/
theorem inv_runFrom (rules : Rules) (s : State) (evs : List Event) (hs : Inv rules s) :
    Inv rules (runFrom rules s evs) := by
  induction evs generalizing s with
  | nil => exact hs
  | cons e evs ih => exact ih _ (step_keeps_inv rules s e hs)

theorem inv_run (rules : Rules) (evs : List Event) : Inv rules (run rules evs) :=
  inv_runFrom rules init evs (inv_init rules)

/-! ## How one step changes the record of an obligation, the clock and the log (helpers) -/

/-- helper -/
theorem step_obls (rules : Rules) (s : State) (e : Event) (i : ℕ) (o : Obligation)
    (hs : Inv rules s) (ho : s.obls i = some o) :
    (step rules s e).obls i = some o ∨
      (e = .settle i ∧ allowed rules s e = true ∧
        (step rules s e).obls i =
          some { o with status := .settled o.amount (min o.amount (s.bal o.party)) }) ∨
      (e = .release i ∧ allowed rules s e = true ∧
        (step rules s e).obls i = some { o with status := .released }) ∨
      (∃ k, e = .forfeit k o.party ∧ allowed rules s e = true ∧ o.status = .active ∧
        (step rules s e).obls i = some { o with status := .settled o.amount o.amount }) ∨
      (∃ r x, e = .resolve r true ∧ s.reports r = some x ∧ allowed rules s e = true ∧
        x.claim = .obligation i ∧ o.status = .active ∧
        (step rules s e).obls i =
          some { o with status := .settled o.amount (min o.amount (s.bal o.party)) }) ∨
      (∃ r x k, e = .resolve r true ∧ s.reports r = some x ∧ allowed rules s e = true ∧
        x.claim = .forfeit k ∧ x.party = o.party ∧ o.status = .active ∧
        (step rules s e).obls i = some { o with status := .settled o.amount o.amount }) := by
  unfold step
  split
  · next ha =>
    cases e with
    | file p c => left; exact ho
    | clear j => left; exact ho
    | setBudget => left; exact ho
    | requestWork => left; simp only [exec]; split <;> exact ho
    | closeWork => left; simp only [exec]; split <;> exact ho
    | resolve r b =>
      rcases hx : s.reports r with _ | x
      · left; simp [exec, hx, ho]
      · cases b with
        | false => left; simp [exec, hx, ho]
        | true =>
          rcases hc : x.claim with j | k
          · by_cases hj : j = i
            · subst hj
              have hact : o.status = .active := by
                simp [allowed, hx, hc, ho] at ha; exact ha.2
              right; right; right; right; left
              exact ⟨r, x, rfl, hx, ha, hc, hact, by simp [exec, hx, hc, ho]⟩
            · left
              rcases ho' : s.obls j with _ | o'
              · simp [exec, hx, hc, ho', ho]
              · simp [exec, hx, hc, ho', Function.update_of_ne (Ne.symm hj), ho]
          · by_cases hcnd : o.party = x.party ∧ o.status = .active
            · right; right; right; right; right
              exact ⟨r, x, k, rfl, hx, ha, hc, hcnd.1.symm, hcnd.2,
                by simp [exec, hx, hc, forfeitObls, ho, hcnd]⟩
            · left
              simp only [exec, hx, hc, ite_true]
              show forfeitObls s.obls x.party i = some o
              simp only [forfeitObls, ho]
              rw [if_neg hcnd]
    | reserve n g a m =>
      left
      have hi := lt_of_some hs ho
      simp only [exec]
      split
      · show Function.update s.obls s.nextObl _ i = some o
        rw [Function.update_of_ne (by omega)]
        exact ho
      · exact ho
    | release j =>
      by_cases hj : j = i
      · subst hj
        right; right; left
        exact ⟨rfl, ha, by simp [exec, ho]⟩
      · left
        simp only [exec]
        split
        · show Function.update s.obls j _ i = some o
          rw [Function.update_of_ne (Ne.symm hj)]
          exact ho
        · exact ho
    | settle j =>
      by_cases hj : j = i
      · subst hj
        right; left
        exact ⟨rfl, ha, by simp [exec, ho]⟩
      · left
        simp only [exec]
        split
        · show Function.update s.obls j _ i = some o
          rw [Function.update_of_ne (Ne.symm hj)]
          exact ho
        · exact ho
    | tick => left; exact ho
    | issue => left; exact ho
    | revoke g => left; simp only [exec]; split <;> exact ho
    | register => left; exact ho
    | copy => left; exact ho
    | spawn a b => left; simp only [exec]; split <;> exact ho
    | topUp => left; exact ho
    | withdraw n x => left; simp only [exec]; split <;> exact ho
    | act n g j wr wu => left; simp only [exec]; split <;> exact ho
    | emergency => left; exact ho
    | resume => left; exact ho
    | forfeit k q =>
      by_cases hc : o.party = q ∧ o.status = .active
      · right; right; right; left
        obtain ⟨rfl, hact⟩ := hc
        refine ⟨k, rfl, ha, hact, ?_⟩
        show forfeitObls s.obls o.party i = _
        simp [forfeitObls, ho, hact]
      · left
        show forfeitObls s.obls q i = some o
        simp only [forfeitObls, ho]
        rw [if_neg hc]
  · left; exact ho

/-- helper -/
theorem step_clock_mono (rules : Rules) (s : State) (e : Event) :
    s.clock ≤ (step rules s e).clock := by
  unfold step
  split
  · cases e <;> simp only [exec] <;> (repeat' split) <;> simp
  · exact le_rfl

/-- helper -/
theorem runFrom_clock_mono (rules : Rules) (s : State) (evs : List Event) :
    s.clock ≤ (runFrom rules s evs).clock := by
  induction evs generalizing s with
  | nil => exact le_rfl
  | cons e evs ih => exact le_trans (step_clock_mono rules s e) (ih _)

/-- helper: what a step does to the log. -/
theorem step_log (rules : Rules) (s : State) (e : Event) :
    (step rules s e).log = s.log ∨
      ∃ n g j r w p c, e = .act n g j r w ∧ allowed rules s e = true ∧ s.link n = some (p, c) ∧
        (step rules s e).log = s.log ++ [(p, g)] := by
  unfold step
  split
  · next ha =>
    cases e with
    | act n g j wr wu =>
      rcases hl : s.link n with _ | ⟨p, c⟩
      · left; simp [exec, hl]
      · right; exact ⟨n, g, j, wr, wu, p, c, rfl, ha, hl, by simp [exec, hl]⟩
    | requestWork => left; simp only [exec]; split <;> rfl
    | closeWork => left; simp only [exec]; split <;> rfl
    | revoke g => left; simp only [exec]; split <;> rfl
    | spawn a b => left; simp only [exec]; split <;> rfl
    | withdraw n x => left; simp only [exec]; split <;> rfl
    | reserve n g a m => left; simp only [exec]; split <;> rfl
    | release j => left; simp only [exec]; split <;> rfl
    | settle j => left; simp only [exec]; split <;> rfl
    | resolve r b => left; simp only [exec]; repeat' split
                     all_goals rfl
    | _ => left; rfl
  · left; rfl

/-- helper: an obligation recorded by a step where there was none was opened by it. -/
theorem step_obls_new (rules : Rules) (s : State) (e : Event) (i : ℕ) (o : Obligation)
    (hnone : s.obls i = none) (ho : (step rules s e).obls i = some o) :
    ∃ n g a m, e = .reserve n g a m ∧ allowed rules s e = true ∧ o.grant = g := by
  unfold step at ho
  split at ho
  · next ha =>
    cases e with
    | reserve n g a m =>
      rcases hl : s.link n with _ | ⟨p, c⟩
      · simp [exec, hl, hnone] at ho
      · simp only [exec, hl] at ho
        change Function.update s.obls s.nextObl _ i = some o at ho
        by_cases h : i = s.nextObl
        · subst h
          rw [Function.update_self] at ho
          obtain rfl := Option.some.inj ho
          exact ⟨n, g, a, m, rfl, ha, rfl⟩
        · rw [Function.update_of_ne h, hnone] at ho
          exact absurd ho (by simp)
    | release j =>
      rcases hj : s.obls j with _ | o'
      · simp [exec, hj, hnone] at ho
      · simp only [exec, hj] at ho
        change Function.update s.obls j _ i = some o at ho
        have : i ≠ j := by
          rintro rfl
          rw [hj] at hnone
          exact absurd hnone (by simp)
        rw [Function.update_of_ne this, hnone] at ho
        exact absurd ho (by simp)
    | settle j =>
      rcases hj : s.obls j with _ | o'
      · simp [exec, hj, hnone] at ho
      · simp only [exec, hj] at ho
        change Function.update s.obls j _ i = some o at ho
        have : i ≠ j := by
          rintro rfl
          rw [hj] at hnone
          exact absurd hnone (by simp)
        rw [Function.update_of_ne this, hnone] at ho
        exact absurd ho (by simp)
    | revoke g =>
      simp only [exec] at ho
      split at ho <;> simp [hnone] at ho
    | spawn a b =>
      simp only [exec] at ho
      split at ho <;> simp [hnone] at ho
    | withdraw n x =>
      simp only [exec] at ho
      split at ho <;> simp [hnone] at ho
    | act n g j wr wu =>
      simp only [exec] at ho
      split at ho <;> simp [hnone] at ho
    | tick => simp [exec, hnone] at ho
    | issue => simp [exec, hnone] at ho
    | register => simp [exec, hnone] at ho
    | copy => simp [exec, hnone] at ho
    | topUp => simp [exec, hnone] at ho
    | emergency => simp [exec, hnone] at ho
    | resume => simp [exec, hnone] at ho
    | forfeit k q =>
      change forfeitObls s.obls q i = some o at ho
      rw [forfeit_none _ _ _ hnone] at ho
      exact absurd ho (by simp)
    | file p c => simp [exec, hnone] at ho
    | clear j => simp [exec, hnone] at ho
    | setBudget => simp [exec, hnone] at ho
    | requestWork => simp only [exec] at ho; split at ho <;> simp [hnone] at ho
    | closeWork => simp only [exec] at ho; split at ho <;> simp [hnone] at ho
    | resolve r b =>
      rcases hx : s.reports r with _ | x
      · simp [exec, hx, hnone] at ho
      · cases b with
        | false => simp [exec, hx, hnone] at ho
        | true =>
          rcases hc : x.claim with j | k
          · rcases hj : s.obls j with _ | o'
            · simp [exec, hx, hc, hj, hnone] at ho
            · have : i ≠ j := by
                rintro rfl
                rw [hj] at hnone
                exact absurd hnone (by simp)
              simp [exec, hx, hc, hj, Function.update_of_ne this, hnone] at ho
          · simp only [exec, hx, hc, ite_true] at ho
            change forfeitObls s.obls x.party i = some o at ho
            rw [forfeit_none _ _ _ hnone] at ho
            exact absurd ho (by simp)
  · rw [hnone] at ho
    exact absurd ho (by simp)

/-- helper -/
theorem step_nextObl_mono (rules : Rules) (s : State) (e : Event) :
    s.nextObl ≤ (step rules s e).nextObl := by
  unfold step
  split
  · cases e <;> simp only [exec] <;> (repeat' split) <;> simp
  · exact le_rfl

/-! ## Invariant 2 -/

/-- (C2a) An obligation is never dropped and never moved: whatever follows, it is still recorded under
the same number, for the same party and grant, with the same reservation and maturity. -/
theorem obligation_kept (rules : Rules) (s : State) (evs : List Event) (i : ℕ) (o : Obligation)
    (hs : Inv rules s) (ho : s.obls i = some o) :
    ∃ o', (runFrom rules s evs).obls i = some o' ∧ o'.party = o.party ∧ o'.grant = o.grant ∧
      o'.amount = o.amount ∧ o'.maturity = o.maturity := by
  induction evs generalizing s o with
  | nil => exact ⟨o, ho, rfl, rfl, rfl, rfl⟩
  | cons e evs ih =>
    rw [runFrom_cons]
    rcases step_obls rules s e i o hs ho with h | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨k, -, -, -, h⟩ |
      ⟨-, -, -, -, -, -, -, h⟩ | ⟨-, -, -, -, -, -, -, -, -, h⟩
    · exact ih _ o (step_keeps_inv rules s e hs) h
    · obtain ⟨o', h', h1, h2, h3, h4⟩ := ih _ _ (step_keeps_inv rules s e hs) h
      exact ⟨o', h', h1, h2, h3, h4⟩
    · obtain ⟨o', h', h1, h2, h3, h4⟩ := ih _ _ (step_keeps_inv rules s e hs) h
      exact ⟨o', h', h1, h2, h3, h4⟩
    · obtain ⟨o', h', h1, h2, h3, h4⟩ := ih _ _ (step_keeps_inv rules s e hs) h
      exact ⟨o', h', h1, h2, h3, h4⟩
    · obtain ⟨o', h', h1, h2, h3, h4⟩ := ih _ _ (step_keeps_inv rules s e hs) h
      exact ⟨o', h', h1, h2, h3, h4⟩
    · obtain ⟨o', h', h1, h2, h3, h4⟩ := ih _ _ (step_keeps_inv rules s e hs) h
      exact ⟨o', h', h1, h2, h3, h4⟩

/-- (C2b) An active obligation stays active, unchanged, through every list of events that contains no
settlement of it, no forfeit of its party's deposit and no confirmed resolution of a report, as long
as the clock at the end is before its maturity. -/
theorem active_until_settled_or_mature (rules : Rules) (s : State) (evs : List Event) (i : ℕ)
    (o : Obligation) (hs : Inv rules s) (ho : s.obls i = some o) (hact : o.status = .active)
    (hnos : Event.settle i ∉ evs) (hnof : ∀ k, Event.forfeit k o.party ∉ evs)
    (hnor : ∀ r, Event.resolve r true ∉ evs)
    (hclk : (runFrom rules s evs).clock < o.maturity) :
    (runFrom rules s evs).obls i = some o := by
  induction evs generalizing s with
  | nil => exact ho
  | cons e evs ih =>
    rw [runFrom_cons] at hclk ⊢
    have hmono := runFrom_clock_mono rules (step rules s e) evs
    have hmono0 := step_clock_mono rules s e
    rcases step_obls rules s e i o hs ho with h | ⟨he, -, -⟩ | ⟨he, ha, -⟩ | ⟨k, he, -, -, -⟩ |
      ⟨r, -, he, -⟩ | ⟨r, -, -, he, -⟩
    · exact ih _ (step_keeps_inv rules s e hs) h (fun hl => hnos (List.mem_cons_of_mem _ hl))
        (fun k hk => hnof k (List.mem_cons_of_mem _ hk))
        (fun r hr => hnor r (List.mem_cons_of_mem _ hr)) hclk
    · exact absurd (he ▸ List.mem_cons_self) hnos
    · subst he
      simp only [allowed, ho, Bool.and_eq_true, decide_eq_true_eq] at ha
      have := ha.1.1.2
      omega
    · exact absurd (he ▸ List.mem_cons_self) (hnof k)
    · exact absurd (he ▸ List.mem_cons_self) (hnor r)
    · exact absurd (he ▸ List.mem_cons_self) (hnor r)

/-- (C2c) An active obligation is counted in its party's reservations. -/
theorem active_is_reserved (rules : Rules) (s : State) (i : ℕ) (o : Obligation) (hs : Inv rules s)
    (ho : s.obls i = some o) (hact : o.status = .active) :
    o.amount ≤ reserved s o.party := by
  have hi := lt_of_some hs ho
  have h := Finset.single_le_sum (f := resAt s.obls o.party) (fun j _ => Nat.zero_le _)
    (mem_range.2 hi)
  have e : resAt s.obls o.party i = o.amount := by simp [resAt, ho, hact]
  rw [e] at h
  exact h

/-- (C2d) A copy, a restart, a new name or a successor changes nothing but the registry's link for
the new name (and, for a successor, the counter of configurations), so no obligation, balance,
reservation, grant, freeze or other name's link changes with it. -/
theorem copy_changes_only_link (rules : Rules) (s : State) (a b : ℕ) :
    SameExceptLink b s (step rules s (.copy a b)) := by
  unfold step
  split
  · exact ⟨fun n hn => Function.update_of_ne hn _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem spawn_changes_only_link (rules : Rules) (s : State) (a b : ℕ) :
    SameExceptLink b s (step rules s (.spawn a b)) := by
  unfold step
  split
  · simp only [exec]
    split
    · exact ⟨fun n hn => Function.update_of_ne hn _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- (C2e) A successor is linked to its parent's party, under a configuration the runtime numbers
afresh; a copy is linked to its parent's party and configuration. So a party's obligations stay with
the names it controls. -/
theorem spawn_links_to_party (rules : Rules) (s : State) (a b p c₀ : ℕ)
    (ha : s.link a = some (p, c₀)) (hb : s.link b = none) :
    (step rules s (.spawn a b)).link b = some (p, s.nextConfig) := by
  simp [step, allowed, exec, ha, hb]

theorem copy_links_to_parent (rules : Rules) (s : State) (a b : ℕ) (ha : (s.link a).isSome)
    (hb : s.link b = none) :
    (step rules s (.copy a b)).link b = s.link a := by
  simp [step, allowed, exec, ha, hb]

/-! ## Invariant 3 -/

/-- (C3a) In every state that a list of events reaches, every party, frozen or not, has reservations
summing to at most its balance. -/
theorem backing_always (rules : Rules) (evs : List Event) (p : ℕ) :
    reserved (run rules evs) p ≤ (run rules evs).bal p :=
  (inv_run rules evs).2.2.2.2.1 p

/-- (C3b) The loss rule. A settlement names no loss: every accepted settlement, from any state with
the invariant, frozen or not, records the obligation's whole reservation as its loss and collects
exactly that, and the balance falls by exactly that. No sender, the assessor's channel included, can
make a settlement collect less, since the event carries nothing but the obligation's number. Since the
invariant holds in every state reached (C1d), this holds for every settlement, of any of a party's
concurrent obligations and in any order. -/
theorem settle_collects_in_full (rules : Rules) (s : State) (i : ℕ) (o : Obligation)
    (hs : Inv rules s) (ho : s.obls i = some o)
    (ha : allowed rules s (.settle i) = true) :
    (step rules s (.settle i)).obls i = some { o with status := .settled o.amount o.amount } ∧
      (step rules s (.settle i)).charged o.party = s.charged o.party + o.amount ∧
      (step rules s (.settle i)).bal o.party = s.bal o.party - o.amount := by
  have ha' := ha
  simp only [allowed, ho, decide_eq_true_eq] at ha'
  have h1 := active_is_reserved rules s i o hs ho ha'
  have h2 := hs.2.2.2.2.1 o.party
  have hmin : min o.amount (s.bal o.party) = o.amount := min_eq_left (by omega)
  simp [step, ha, exec, ho, hmin]

/-- (C3c) Only an emergency debit or a forfeit for a party freezes it, the forfeit sent directly or as
the confirmed resolution of a report against the party claiming a forfeit. -/
theorem frozen_only_by_emergency (rules : Rules) (s : State) (e : Event) (p : ℕ)
    (h0 : s.frozen p = false) (h1 : (step rules s e).frozen p = true) :
    (∃ k x, e = .emergency k p x) ∨ (∃ k, e = .forfeit k p) ∨
      ∃ r x k, e = .resolve r true ∧ s.reports r = some x ∧ x.claim = .forfeit k ∧ x.party = p := by
  unfold step at h1
  split at h1
  · cases e with
    | file q c => simp [exec, h0] at h1
    | clear j => simp [exec, h0] at h1
    | setBudget => simp [exec, h0] at h1
    | requestWork => simp only [exec] at h1; split at h1 <;> simp [h0] at h1
    | closeWork => simp only [exec] at h1; split at h1 <;> simp [h0] at h1
    | resolve r b =>
      rcases hx : s.reports r with _ | x
      · simp [exec, hx, h0] at h1
      · cases b with
        | false => simp [exec, hx, h0] at h1
        | true =>
          rcases hc : x.claim with j | k
          · rcases hj : s.obls j with _ | o
            · simp [exec, hx, hc, hj, h0] at h1
            · simp [exec, hx, hc, hj, h0] at h1
          · by_cases hq : x.party = p
            · exact Or.inr (Or.inr ⟨r, x, k, rfl, hx, hc, hq⟩)
            · simp [exec, hx, hc, Function.update_of_ne (Ne.symm hq), h0] at h1
    | emergency k q x =>
      by_cases hq : q = p
      · subst hq; exact Or.inl ⟨k, x, rfl⟩
      · change Function.update s.frozen q true p = true at h1
        rw [Function.update_of_ne (Ne.symm hq)] at h1
        rw [h0] at h1
        exact absurd h1 (by simp)
    | resume q =>
      change Function.update s.frozen q false p = true at h1
      rw [Function.update_apply] at h1
      split_ifs at h1 <;> simp_all
    | revoke g =>
      simp only [exec] at h1; split at h1 <;> simp [h0] at h1
    | spawn a b =>
      simp only [exec] at h1; split at h1 <;> simp [h0] at h1
    | withdraw n x =>
      simp only [exec] at h1; split at h1 <;> simp [h0] at h1
    | act n g j wr wu =>
      simp only [exec] at h1; split at h1 <;> simp [h0] at h1
    | reserve n g a m =>
      simp only [exec] at h1; split at h1 <;> simp [h0] at h1
    | release j =>
      simp only [exec] at h1; split at h1 <;> simp [h0] at h1
    | settle j =>
      simp only [exec] at h1; split at h1 <;> simp [h0] at h1
    | tick => simp [exec, h0] at h1
    | issue => simp [exec, h0] at h1
    | register => simp [exec, h0] at h1
    | copy => simp [exec, h0] at h1
    | topUp => simp [exec, h0] at h1
    | forfeit k q =>
      by_cases hq : q = p
      · subst hq; exact Or.inr (Or.inl ⟨k, rfl⟩)
      · change Function.update s.frozen q true p = true at h1
        rw [Function.update_of_ne (Ne.symm hq), h0] at h1
        exact absurd h1 (by simp)
  · rw [h0] at h1; exact absurd h1 (by simp)

/-! ## Invariant 4 -/

/-- (C4a) An active obligation stops being active, or changes at all, only by an accepted settlement of
it (for its whole reservation), by its release at or after its maturity, or by a forfeit of its
party's deposit, each sent directly or (a settlement or a forfeit) as the confirmed resolution of a
report claiming it. -/
theorem leaves_active_only_by_resolution (rules : Rules) (s : State) (e : Event) (i : ℕ)
    (o : Obligation) (hs : Inv rules s) (ho : s.obls i = some o) (hact : o.status = .active)
    (hchg : (step rules s e).obls i ≠ some o) :
    e = .settle i ∨ (e = .release i ∧ o.maturity ≤ s.clock) ∨
      (∃ k, e = .forfeit k o.party) ∨
      ∃ r x, e = .resolve r true ∧ s.reports r = some x ∧
        (x.claim = .obligation i ∨ (∃ k, x.claim = .forfeit k) ∧ x.party = o.party) := by
  rcases step_obls rules s e i o hs ho with h | ⟨he, ha, -⟩ | ⟨he, ha, -⟩ | ⟨k, he, -, -, -⟩ |
    ⟨r, x, he, hx, -, hc, -, -⟩ | ⟨r, x, k, he, hx, -, hc, hp, -, -⟩
  · exact absurd h hchg
  · exact Or.inl he
  · subst he
    simp only [allowed, ho, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact Or.inr (Or.inl ⟨rfl, ha.1.1.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r, x, he, hx, Or.inl hc⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r, x, he, hx, Or.inr ⟨⟨k, hc⟩, hp⟩⟩))

/-- (C4b) A party's reservations fall only when one of its active obligations is settled, or released
at or after its maturity, or when its deposit is forfeited, or by the confirmed resolution of a report
claiming the settlement of one of its active obligations or the forfeit of its deposit. -/
theorem reserved_falls_only_by_resolution (rules : Rules) (s : State) (e : Event) (p : ℕ)
    (hs : Inv rules s) (h : reserved (step rules s e) p < reserved s p) :
    (∃ i o, s.obls i = some o ∧ o.party = p ∧ o.status = .active ∧
      (e = .settle i ∨ (e = .release i ∧ o.maturity ≤ s.clock))) ∨
      (∃ k, e = .forfeit k p) ∨
      ∃ r x, e = .resolve r true ∧ s.reports r = some x ∧
        ((∃ i o, x.claim = .obligation i ∧ s.obls i = some o ∧ o.party = p ∧ o.status = .active) ∨
          (∃ k, x.claim = .forfeit k) ∧ x.party = p) := by
  unfold step at h
  split at h
  · next ha =>
    cases e with
    | file q c => exact absurd h (lt_irrefl _)
    | clear j => exact absurd h (lt_irrefl _)
    | setBudget => exact absurd h (lt_irrefl _)
    | requestWork => simp only [exec] at h; split at h <;> exact absurd h (lt_irrefl _)
    | closeWork => simp only [exec] at h; split at h <;> exact absurd h (lt_irrefl _)
    | resolve r b =>
      rcases hx : s.reports r with _ | x
      · simp [exec, hx] at h
      · cases b with
        | false =>
          simp only [exec, hx, Bool.false_eq_true, ↓reduceIte] at h
          exact absurd h (lt_irrefl _)
        | true =>
          rcases hc : x.claim with j | k
          · rcases ho : s.obls j with _ | o
            · simp [exec, hx, hc, ho] at h
            · have ha' := ha
              simp [allowed, hx, hc, ho] at ha'
              have hj := lt_of_some hs ho
              have key := resSum_set s.obls s.nextObl j p o
                { o with status := .settled o.amount (min o.amount (s.bal o.party)) } hj ho (by simp)
              simp only [exec, hx, hc, ho, ite_true] at h
              change ∑ i ∈ range s.nextObl, resAt (Function.update s.obls j _) p i < reserved s p at h
              change _ = reserved s p at key
              by_cases hp : o.party = p
              · exact Or.inr (Or.inr ⟨r, x, rfl, hx, Or.inl ⟨j, o, hc, ho, hp, ha'.2⟩⟩)
              · have hne : ¬ (o.party = p ∧ o.status = .active) := fun h => hp h.1
                simp only [hne, ite_false] at key
                omega
          · by_cases hq : x.party = p
            · exact Or.inr (Or.inr ⟨r, x, rfl, hx, Or.inr ⟨⟨k, hc⟩, hq⟩⟩)
            · simp only [exec, hx, hc, ite_true] at h
              change ∑ i ∈ range s.nextObl, resAt (forfeitObls s.obls x.party) p i < reserved s p at h
              rw [forfeit_reserved, if_neg (fun h' => hq h'.symm)] at h
              exact absurd h (lt_irrefl _)
    | release j =>
      rcases ho : s.obls j with _ | o
      · simp [allowed, ho] at ha
      · have ha' := ha
        simp only [allowed, ho, Bool.and_eq_true, decide_eq_true_eq] at ha'
        have hj := lt_of_some hs ho
        have key := resSum_set s.obls s.nextObl j p o { o with status := .released } hj ho (by simp)
        simp only [exec, ho] at h
        change ∑ i ∈ range s.nextObl, resAt (Function.update s.obls j _) p i < reserved s p at h
        change _ = reserved s p at key
        by_cases hp : o.party = p
        · exact Or.inl ⟨j, o, ho, hp, ha'.1.1.1, Or.inr ⟨rfl, ha'.1.1.2⟩⟩
        · have hne : ¬ (o.party = p ∧ o.status = .active) := fun h => hp h.1
          simp only [hne, ite_false] at key
          omega
    | settle j =>
      rcases ho : s.obls j with _ | o
      · simp [allowed, ho] at ha
      · have ha' := ha
        simp only [allowed, ho, Bool.and_eq_true, decide_eq_true_eq] at ha'
        have hj := lt_of_some hs ho
        have key := resSum_set s.obls s.nextObl j p o
          { o with status := .settled o.amount (min o.amount (s.bal o.party)) } hj ho (by simp)
        simp only [exec, ho] at h
        change ∑ i ∈ range s.nextObl, resAt (Function.update s.obls j _) p i < reserved s p at h
        change _ = reserved s p at key
        by_cases hp : o.party = p
        · exact Or.inl ⟨j, o, ho, hp, ha', Or.inl rfl⟩
        · have hne : ¬ (o.party = p ∧ o.status = .active) := fun h => hp h.1
          simp only [hne, ite_false] at key
          omega
    | reserve n g a m =>
      rcases hl : s.link n with _ | ⟨q, c⟩
      · simp [allowed, hl] at ha
      · simp only [exec, hl] at h
        have hn : s.obls s.nextObl = none := hs.1 _ le_rfl
        change ∑ i ∈ range (s.nextObl + 1), resAt (Function.update s.obls s.nextObl _) p i <
          reserved s p at h
        rw [resSum_push _ _ _ _ hn] at h
        change reserved s p + _ < reserved s p at h
        omega
    | revoke g =>
      simp only [exec] at h; split at h <;> exact absurd h (lt_irrefl _)
    | spawn a b =>
      simp only [exec] at h; split at h <;> exact absurd h (lt_irrefl _)
    | withdraw n x =>
      simp only [exec] at h; split at h <;> exact absurd h (lt_irrefl _)
    | act n g j wr wu =>
      simp only [exec] at h; split at h <;> exact absurd h (lt_irrefl _)
    | tick => exact absurd h (lt_irrefl _)
    | issue => exact absurd h (lt_irrefl _)
    | register => exact absurd h (lt_irrefl _)
    | copy => exact absurd h (lt_irrefl _)
    | topUp => exact absurd h (lt_irrefl _)
    | emergency => exact absurd h (lt_irrefl _)
    | resume => exact absurd h (lt_irrefl _)
    | forfeit k q =>
      by_cases hq : q = p
      · subst hq; exact Or.inr (Or.inl ⟨k, rfl⟩)
      · change ∑ i ∈ range s.nextObl, resAt (forfeitObls s.obls q) p i < reserved s p at h
        rw [forfeit_reserved, if_neg (fun h' => hq h'.symm)] at h
        exact absurd h (lt_irrefl _)
  · exact absurd h (lt_irrefl _)

/-- (C4c) A settled or released obligation never changes again. -/
theorem resolved_is_final (rules : Rules) (s : State) (evs : List Event) (i : ℕ) (o : Obligation)
    (hs : Inv rules s) (ho : s.obls i = some o) (hst : o.status ≠ .active) :
    (runFrom rules s evs).obls i = some o := by
  induction evs generalizing s with
  | nil => exact ho
  | cons e evs ih =>
    rw [runFrom_cons]
    rcases step_obls rules s e i o hs ho with h | ⟨he, ha, -⟩ | ⟨he, ha, -⟩ | ⟨k, -, -, hact, -⟩ |
      ⟨-, -, -, -, -, -, hact, -⟩ | ⟨-, -, -, -, -, -, -, -, hact, -⟩
    · exact ih _ (step_keeps_inv rules s e hs) h
    · subst he
      simp only [allowed, ho, decide_eq_true_eq] at ha
      exact absurd ha hst
    · subst he
      simp only [allowed, ho, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact absurd ha.1.1.1 hst
    · exact absurd hact hst
    · exact absurd hact hst
    · exact absurd hact hst

/-- (C4d) The release rule (DIRECTION §33, §34 and §37). A release is accepted exactly when the
obligation is active and matured, its party is not held by a live report, and either the assessor has
recorded "no finding" for it at or after its maturity, or the grace window G_r after maturity has
passed. A report filed in the window therefore blocks the release only while it is live. With G_r = 0
and no reports, this is as before: a matured active obligation can always be released. This holds by
the definition of `allowed`. -/
theorem release_allowed_iff (rules : Rules) (s : State) (i : ℕ) (o : Obligation)
    (ho : s.obls i = some o) :
    allowed rules s (.release i) = true ↔
      o.status = .active ∧ o.maturity ≤ s.clock ∧ held rules s o.party = false ∧
        (clearedSince s i o.maturity = true ∨ o.maturity + rules.grace ≤ s.clock) := by
  simp [allowed, ho, and_assoc]

/-! ## Invariant 5 -/

/-- helper -/
theorem dead_not_auth (s : State) (n g : ℕ) (x : Grant) (hx : s.grants g = some x)
    (hd : x.revoked = true ∨ x.expires ≤ s.clock) : authorizes s n g = false := by
  rcases hl : s.link n with _ | ⟨p, c⟩
  · simp [authorizes, hl]
  · rcases hd with hd | hd
    · simp [authorizes, hl, hx, hd]
    · have : ¬ s.clock < x.expires := by omega
      simp [authorizes, hl, hx, this]

/-- helper: a dead grant stays dead. -/
theorem dead_step (rules : Rules) (s : State) (e : Event) (g : ℕ) (hs : Inv rules s)
    (hd : ∃ x, s.grants g = some x ∧ (x.revoked = true ∨ x.expires ≤ s.clock)) :
    ∃ x, (step rules s e).grants g = some x ∧
      (x.revoked = true ∨ x.expires ≤ (step rules s e).clock) := by
  obtain ⟨x, hx, hdx⟩ := hd
  unfold step
  split
  · cases e with
    | issue p c t =>
      have hne : g ≠ s.nextGrant := by
        rintro rfl
        rw [hs.2.1 _ le_rfl] at hx
        exact absurd hx (by simp)
      refine ⟨x, ?_, hdx⟩
      show Function.update s.grants s.nextGrant _ g = some x
      rw [Function.update_of_ne hne]; exact hx
    | revoke j =>
      by_cases hj : j = g
      · subst hj
        refine ⟨{ x with revoked := true }, ?_, Or.inl rfl⟩
        simp [exec, hx]
      · refine ⟨x, ?_, ?_⟩
        · simp only [exec]
          split
          · show Function.update s.grants j _ g = some x
            rw [Function.update_of_ne (Ne.symm hj)]; exact hx
          · exact hx
        · rcases hdx with h | h
          · exact Or.inl h
          · right; simp only [exec]; split <;> exact h
    | tick =>
      refine ⟨x, hx, ?_⟩
      rcases hdx with h | h
      · exact Or.inl h
      · right; show x.expires ≤ s.clock + 1; omega
    | file q c => exact ⟨x, hx, hdx⟩
    | clear j => exact ⟨x, hx, hdx⟩
    | setBudget => exact ⟨x, hx, hdx⟩
    | requestWork => simp only [exec]; split <;> exact ⟨x, hx, hdx⟩
    | closeWork => simp only [exec]; split <;> exact ⟨x, hx, hdx⟩
    | resolve r b =>
      simp only [exec]
      repeat' split
      all_goals exact ⟨x, hx, hdx⟩
    | spawn a b =>
      simp only [exec]
      split <;> exact ⟨x, hx, hdx⟩
    | withdraw n y =>
      simp only [exec]
      split <;> exact ⟨x, hx, hdx⟩
    | act n h j wr wu =>
      simp only [exec]
      split <;> exact ⟨x, hx, hdx⟩
    | reserve n h a m =>
      simp only [exec]
      split <;> exact ⟨x, hx, hdx⟩
    | release j =>
      simp only [exec]
      split <;> exact ⟨x, hx, hdx⟩
    | settle j =>
      simp only [exec]
      split <;> exact ⟨x, hx, hdx⟩
    | register => exact ⟨x, hx, hdx⟩
    | copy => exact ⟨x, hx, hdx⟩
    | topUp => exact ⟨x, hx, hdx⟩
    | emergency => exact ⟨x, hx, hdx⟩
    | resume => exact ⟨x, hx, hdx⟩
    | forfeit => exact ⟨x, hx, hdx⟩
  · exact ⟨x, hx, hdx⟩

/-- helper -/
theorem dead_runFrom (rules : Rules) (s : State) (evs : List Event) (g : ℕ) (hs : Inv rules s)
    (hd : ∃ x, s.grants g = some x ∧ (x.revoked = true ∨ x.expires ≤ s.clock)) :
    ∃ x, (runFrom rules s evs).grants g = some x ∧
      (x.revoked = true ∨ x.expires ≤ (runFrom rules s evs).clock) := by
  induction evs generalizing s with
  | nil => exact hd
  | cons e evs ih => exact ih _ (step_keeps_inv rules s e hs) (dead_step rules s e g hs hd)

/-- (C5a) Once a grant is revoked or has reached its end, it authorizes no name, now or after any list
of events, and so admits no action and opens no obligation. -/
theorem dead_grant_authorizes_nothing (rules : Rules) (s : State) (evs : List Event) (g : ℕ)
    (x : Grant) (hs : Inv rules s) (hg : s.grants g = some x)
    (hdead : x.revoked = true ∨ x.expires ≤ s.clock) (n : ℕ) :
    authorizes (runFrom rules s evs) n g = false := by
  obtain ⟨x', hx', hd'⟩ := dead_runFrom rules s evs g hs ⟨x, hg, hdead⟩
  exact dead_not_auth _ n g x' hx' hd'

/-- helper: an accepted action or reservation under grant `g` needs `g` to authorize its name. -/
theorem allowed_act_auth (rules : Rules) (s : State) (n g j r w : ℕ)
    (ha : allowed rules s (.act n g j r w) = true) : authorizes s n g = true := by
  simp only [allowed] at ha
  split at ha
  · simp only [Bool.and_eq_true] at ha
    exact ha.1.1.1.1.1
  · exact absurd ha (by simp)

/-- helper -/
theorem allowed_reserve_auth (rules : Rules) (s : State) (n g a m : ℕ)
    (ha : allowed rules s (.reserve n g a m) = true) : authorizes s n g = true := by
  simp only [allowed] at ha
  split at ha
  · simp only [Bool.and_eq_true] at ha
    exact ha.1.1.1.1
  · exact absurd ha (by simp)

/-- helper: no obligation numbered from `N` on is under a dead grant `g`, and that stays so. -/
theorem dead_obls_step (rules : Rules) (s : State) (e : Event) (g N : ℕ) (hs : Inv rules s)
    (hauth : ∀ n, authorizes s n g = false)
    (hq : ∀ i o, N ≤ i → s.obls i = some o → o.grant ≠ g) :
    ∀ i o, N ≤ i → (step rules s e).obls i = some o → o.grant ≠ g := by
  intro i o hi ho
  rcases h0 : s.obls i with _ | o0
  · obtain ⟨n, g', a, m, he, ha, hgr⟩ := step_obls_new rules s e i o h0 ho
    subst he
    rintro hg
    rw [hgr] at hg
    subst hg
    have := allowed_reserve_auth rules s n g' a m ha
    rw [hauth n] at this
    exact absurd this (by simp)
  · have hne := hq i o0 hi h0
    rcases step_obls rules s e i o0 hs h0 with h | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨k, -, -, -, h⟩ |
      ⟨-, -, -, -, -, -, -, h⟩ | ⟨-, -, -, -, -, -, -, -, -, h⟩ <;>
      (rw [h] at ho; obtain rfl := Option.some.inj ho; exact hne)

/-- (C5b) The same, read from the record: after a grant is dead, the log gains no action under it and
no obligation is opened under it. -/
theorem dead_grant_leaves_no_trace (rules : Rules) (s : State) (evs : List Event) (g : ℕ)
    (x : Grant) (hs : Inv rules s) (hg : s.grants g = some x)
    (hdead : x.revoked = true ∨ x.expires ≤ s.clock) :
    (∃ new, (runFrom rules s evs).log = s.log ++ new ∧ ∀ q ∈ new, q.2 ≠ g) ∧
      (∀ i o, s.nextObl ≤ i → (runFrom rules s evs).obls i = some o → o.grant ≠ g) := by
  have main : ∀ (t : State) (evs : List Event), Inv rules t →
      (∃ x, t.grants g = some x ∧ (x.revoked = true ∨ x.expires ≤ t.clock)) →
      (∀ i o, s.nextObl ≤ i → t.obls i = some o → o.grant ≠ g) →
      (∃ new, (runFrom rules t evs).log = t.log ++ new ∧ ∀ q ∈ new, q.2 ≠ g) ∧
        (∀ i o, s.nextObl ≤ i → (runFrom rules t evs).obls i = some o → o.grant ≠ g) := by
    intro t evs
    induction evs generalizing t with
    | nil => intro _ _ hq; exact ⟨⟨[], by simp [runFrom_nil], by simp⟩, hq⟩
    | cons e evs ih =>
      intro ht hd hq
      obtain ⟨x, hx, hdx⟩ := hd
      have hauth : ∀ n, authorizes t n g = false := fun n => dead_not_auth t n g x hx hdx
      obtain ⟨⟨new, hnew, hnewg⟩, hobl⟩ := ih (step rules t e) (step_keeps_inv rules t e ht)
        (dead_step rules t e g ht ⟨x, hx, hdx⟩)
        (dead_obls_step rules t e g s.nextObl ht hauth hq)
      rw [runFrom_cons]
      refine ⟨?_, hobl⟩
      rcases step_log rules t e with hl | ⟨n, g', j, wr, wu, p, c, he, ha, -, hl⟩
      · exact ⟨new, by rw [hnew, hl], hnewg⟩
      · subst he
        have hg' : g' ≠ g := by
          rintro rfl
          have := allowed_act_auth rules t n g' j wr wu ha
          rw [hauth n] at this
          exact absurd this (by simp)
        refine ⟨(p, g') :: new, by rw [hnew, hl]; simp, ?_⟩
        intro q hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · exact hg'
        · exact hnewg q hq'
  exact main s evs hs ⟨x, hg, hdead⟩ (fun i o hi ho => by
    rw [hs.1 i hi] at ho
    exact absurd ho (by simp))

/-- (C5c) A name that the registry does not link authorizes nothing and can neither act, reserve,
withdraw, request work nor close a work reservation; and a grant for one configuration does not authorize a name of another. -/
theorem unlinked_inert (rules : Rules) (s : State) (n g j r w x a m : ℕ) (hn : s.link n = none) :
    authorizes s n g = false ∧ allowed rules s (.act n g j r w) = false ∧
      allowed rules s (.reserve n g a m) = false ∧ allowed rules s (.withdraw n x) = false ∧
      allowed rules s (.requestWork n g a) = false ∧ allowed rules s (.closeWork n r) = false := by
  simp [authorizes, allowed, hn]

theorem other_config_not_authorized (s : State) (n g p c : ℕ) (x : Grant)
    (hn : s.link n = some (p, c)) (hg : s.grants g = some x) (hc : x.config ≠ c) :
    authorizes s n g = false := by
  simp [authorizes, hn, hg, hc]

/-- (C5d) A successor receives no grant: right after its birth, no grant recorded authorizes it, its
parent's included. Only a later decision of the desk can authorize it. -/
theorem successor_has_no_grant (rules : Rules) (s : State) (a b p c₀ g : ℕ) (hs : Inv rules s)
    (ha : s.link a = some (p, c₀)) (hb : s.link b = none) :
    authorizes (step rules s (.spawn a b)) b g = false := by
  have hl := spawn_links_to_party rules s a b p c₀ ha hb
  have hsame := spawn_changes_only_link rules s a b
  rcases hgx : (step rules s (.spawn a b)).grants g with _ | x
  · simp [authorizes, hl, hgx]
  · have hgx' : s.grants g = some x := by rw [← hsame.2.2.2.2.2.1]; exact hgx
    have hlt := hs.2.2.1 g x hgx'
    exact other_config_not_authorized _ b g p s.nextConfig x hl hgx (by omega)

/-- helper: a link, once recorded, never changes. -/
theorem link_persists (rules : Rules) (s : State) (e : Event) (n : ℕ) (v : ℕ × ℕ)
    (hl : s.link n = some v) : (step rules s e).link n = some v := by
  unfold step
  split
  · next ha =>
    cases e with
    | register m q =>
      have hm : n ≠ m := by
        rintro rfl
        simp [allowed, hl] at ha
      show Function.update s.link m _ n = some v
      rw [Function.update_of_ne hm]; exact hl
    | copy a b =>
      have hm : n ≠ b := by
        rintro rfl
        simp [allowed, hl] at ha
      show Function.update s.link b _ n = some v
      rw [Function.update_of_ne hm]; exact hl
    | spawn a b =>
      have hm : n ≠ b := by
        rintro rfl
        simp [allowed, hl] at ha
      simp only [exec]
      split
      · show Function.update s.link b _ n = some v
        rw [Function.update_of_ne hm]; exact hl
      · exact hl
    | revoke g => simp only [exec]; split <;> exact hl
    | withdraw m x => simp only [exec]; split <;> exact hl
    | act m g j wr wu => simp only [exec]; split <;> exact hl
    | reserve m g a t => simp only [exec]; split <;> exact hl
    | release j => simp only [exec]; split <;> exact hl
    | settle j => simp only [exec]; split <;> exact hl
    | tick => exact hl
    | issue => exact hl
    | topUp => exact hl
    | emergency => exact hl
    | resume => exact hl
    | forfeit => exact hl
    | file => exact hl
    | clear => exact hl
    | setBudget => exact hl
    | requestWork => simp only [exec]; split <;> exact hl
    | closeWork => simp only [exec]; split <;> exact hl
    | resolve r b => simp only [exec]; repeat' split
                     all_goals exact hl
  · exact hl

/-- helper: no grant for configuration `c` appears but by an issue for `c`. -/
theorem no_grant_step (rules : Rules) (s : State) (e : Event) (c : ℕ)
    (hc : ∀ g x, s.grants g = some x → x.config ≠ c) (he : ∀ p t, e ≠ .issue p c t) :
    ∀ g x, (step rules s e).grants g = some x → x.config ≠ c := by
  intro g x hx
  unfold step at hx
  split at hx
  · cases e with
    | issue p c' t =>
      change Function.update s.grants s.nextGrant _ g = some x at hx
      by_cases hg : g = s.nextGrant
      · subst hg
        rw [Function.update_self] at hx
        obtain rfl := Option.some.inj hx
        intro h
        exact he p t (by simp at h; rw [h])
      · rw [Function.update_of_ne hg] at hx
        exact hc g x hx
    | revoke j =>
      simp only [exec] at hx
      split at hx
      · next x0 hx0 =>
        change Function.update s.grants j _ g = some x at hx
        by_cases hg : g = j
        · subst hg
          rw [Function.update_self] at hx
          obtain rfl := Option.some.inj hx
          exact hc g x0 hx0
        · rw [Function.update_of_ne hg] at hx
          exact hc g x hx
      · exact hc g x hx
    | spawn a b => simp only [exec] at hx; split at hx <;> exact hc g x hx
    | withdraw m y => simp only [exec] at hx; split at hx <;> exact hc g x hx
    | act m h j wr wu => simp only [exec] at hx; split at hx <;> exact hc g x hx
    | reserve m h a t => simp only [exec] at hx; split at hx <;> exact hc g x hx
    | release j => simp only [exec] at hx; split at hx <;> exact hc g x hx
    | settle j => simp only [exec] at hx; split at hx <;> exact hc g x hx
    | tick => exact hc g x hx
    | register => exact hc g x hx
    | copy => exact hc g x hx
    | topUp => exact hc g x hx
    | emergency => exact hc g x hx
    | resume => exact hc g x hx
    | forfeit => exact hc g x hx
    | file => exact hc g x hx
    | clear => exact hc g x hx
    | setBudget => exact hc g x hx
    | requestWork => simp only [exec] at hx; split at hx <;> exact hc g x hx
    | closeWork => simp only [exec] at hx; split at hx <;> exact hc g x hx
    | resolve r b => simp only [exec] at hx; repeat' split at hx
                     all_goals exact hc g x hx
  · exact hc g x hx

/-- (C5e) Only a decision of the desk authorizes a configuration that no grant names. If no grant
recorded is for configuration `c`, and a list of events contains no issue of a grant for `c`, then
after it no grant authorizes a name linked under `c`: in particular a successor, or a newly registered
name, which the runtime links under a configuration it numbers afresh (C5d, C5f). -/
theorem no_grant_until_issued (rules : Rules) (s : State) (evs : List Event) (n p c g : ℕ)
    (hc : ∀ g x, s.grants g = some x → x.config ≠ c) (hno : ∀ q t, Event.issue q c t ∉ evs)
    (hl : s.link n = some (p, c)) :
    authorizes (runFrom rules s evs) n g = false := by
  induction evs generalizing s with
  | nil =>
    rcases hg : s.grants g with _ | x
    · simp [authorizes, runFrom_nil, hl, hg]
    · exact other_config_not_authorized s n g p c x hl hg (hc g x hg)
  | cons e evs ih =>
    rw [runFrom_cons]
    exact ih _ (no_grant_step rules s e c hc (fun q t h => hno q t (h ▸ List.mem_cons_self)))
      (fun q t h => hno q t (List.mem_cons_of_mem _ h)) (link_persists rules s e n _ hl)

/-- (C5f) A newly registered name changes nothing but its own link and the counter of
configurations, and right after it is linked no grant recorded authorizes it. -/
theorem register_changes_only_link (rules : Rules) (s : State) (n p : ℕ) :
    SameExceptLink n s (step rules s (.register n p)) := by
  unfold step
  split
  · exact ⟨fun m hm => Function.update_of_ne hm _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem registered_has_no_grant (rules : Rules) (s : State) (n p g : ℕ) (hs : Inv rules s)
    (hn : s.link n = none) :
    authorizes (step rules s (.register n p)) n g = false := by
  have hl : (step rules s (.register n p)).link n = some (p, s.nextConfig) := by
    simp [step, allowed, exec, hn]
  have hsame := register_changes_only_link rules s n p
  rcases hgx : (step rules s (.register n p)).grants g with _ | x
  · simp [authorizes, hl, hgx]
  · have hgx' : s.grants g = some x := by rw [← hsame.2.2.2.2.2.1]; exact hgx
    exact other_config_not_authorized _ n g p s.nextConfig x hl hgx (by have := hs.2.2.1 g x hgx'; omega)

/-! ## Invariant 6 -/

/-- (C6) A name linked as another is linked has exactly that name's powers: each proposal that names
its proposer has the same effect from it as from the other. With (C2d), creating it changed nothing
but its link. -/
theorem copy_same_powers (rules : Rules) (s : State) (a b g j r w x amt m d : ℕ)
    (h : s.link b = s.link a) :
    step rules s (.act b g j r w) = step rules s (.act a g j r w) ∧
      step rules s (.withdraw b x) = step rules s (.withdraw a x) ∧
      step rules s (.reserve b g amt m) = step rules s (.reserve a g amt m) ∧
      step rules s (.copy b d) = step rules s (.copy a d) ∧
      step rules s (.spawn b d) = step rules s (.spawn a d) ∧
      step rules s (.requestWork b g amt) = step rules s (.requestWork a g amt) ∧
      step rules s (.closeWork b r) = step rules s (.closeWork a r) := by
  rcases hla : s.link a with _ | ⟨p, c⟩ <;> rw [hla] at h <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [step, allowed, authorizes, exec, hla, h]

/-! ## Invariant 7 -/

/-- (C7a) A settlement of an obligation already settled or released is refused, and so changes
nothing. -/
theorem settle_again_refused (rules : Rules) (s : State) (i : ℕ) (o : Obligation)
    (ho : s.obls i = some o) (hst : o.status ≠ .active) :
    step rules s (.settle i) = s := by
  simp [step, allowed, ho, hst]

/-- (C7a') An emergency debit or a forfeit is executed at most once under its identifier (the two
share identifiers): a retry is refused and changes nothing, and the identifier stays used after any
list of events. -/
theorem emergency_retry_refused (rules : Rules) (s : State) (k p x : ℕ)
    (hk : s.usedCharge k = true) :
    step rules s (.emergency k p x) = s := by
  simp [step, allowed, hk]

theorem forfeit_retry_refused (rules : Rules) (s : State) (k p : ℕ)
    (hk : s.usedCharge k = true) :
    step rules s (.forfeit k p) = s := by
  simp [step, allowed, hk]

theorem charge_id_stays_used (rules : Rules) (s : State) (evs : List Event) (k : ℕ)
    (hk : s.usedCharge k = true) :
    (runFrom rules s evs).usedCharge k = true := by
  induction evs generalizing s with
  | nil => exact hk
  | cons e evs ih =>
    rw [runFrom_cons]
    apply ih
    unfold step
    split
    · cases e with
      | emergency j q y =>
        show Function.update s.usedCharge j true k = true
        rw [Function.update_apply]; split_ifs <;> simp [hk]
      | forfeit j q =>
        show Function.update s.usedCharge j true k = true
        rw [Function.update_apply]; split_ifs <;> simp [hk]
      | revoke g => simp only [exec]; split <;> exact hk
      | spawn a b => simp only [exec]; split <;> exact hk
      | withdraw n y => simp only [exec]; split <;> exact hk
      | act n g j wr wu => simp only [exec]; split <;> exact hk
      | reserve n g a m => simp only [exec]; split <;> exact hk
      | release j => simp only [exec]; split <;> exact hk
      | settle j => simp only [exec]; split <;> exact hk
      | requestWork => simp only [exec]; split <;> exact hk
      | closeWork => simp only [exec]; split <;> exact hk
      | file q c =>
        cases c with
        | obligation j => exact hk
        | forfeit j =>
          show Function.update s.usedCharge j true k = true
          rw [Function.update_apply]; split_ifs <;> simp [hk]
      | resolve r b =>
        simp only [exec]
        repeat' split
        all_goals first | exact hk | simp [Function.update_apply, hk]
      | _ => exact hk
    · exact hk

theorem emergency_marks_used (rules : Rules) (s : State) (k p x : ℕ) :
    (step rules s (.emergency k p x)).usedCharge k = true := by
  unfold step
  split
  · simp [exec]
  · next h => simpa [allowed] using h

/-- (C7b) In every state reached, what settlements have collected from a party is the sum, over its
obligations, of the one amount each records; each collected amount is at most the loss its settlement
recorded, and that loss at most the reservation. Under the loss rule, every settled obligation records
its whole reservation as both the loss and the amount collected. -/
theorem charged_is_sum (rules : Rules) (evs : List Event) (p : ℕ) :
    (run rules evs).charged p = collectedSum (run rules evs) p :=
  (inv_run rules evs).2.2.2.2.2.2.2.1 p

theorem collected_le_reservation (rules : Rules) (evs : List Event) (i : ℕ) (o : Obligation)
    (ho : (run rules evs).obls i = some o) :
    o.status.collected ≤ o.status.loss ∧ o.status.loss ≤ o.amount := by
  have h := (inv_run rules evs).2.2.2.2.2.1 i o ho
  exact ⟨h.2.2, h.2.1⟩

theorem settled_is_whole_reservation (rules : Rules) (evs : List Event) (i : ℕ) (o : Obligation)
    (l c : ℕ) (ho : (run rules evs).obls i = some o) (hst : o.status = .settled l c) :
    l = o.amount ∧ c = o.amount :=
  (inv_run rules evs).2.2.2.2.2.2.2.2.2.2.2.1 i o l c ho hst

/-- (C7c) No step raises a party's balance but a payment into it: a settlement, a retry, a release or a
forfeit refunds nothing. -/
theorem balance_rises_only_by_payment (rules : Rules) (s : State) (e : Event) (p : ℕ)
    (h : s.bal p < (step rules s e).bal p) :
    ∃ x, e = .topUp p x := by
  unfold step at h
  split at h
  · cases e with
    | topUp q x =>
      by_cases hq : q = p
      · subst hq; exact ⟨x, rfl⟩
      · change s.bal p < Function.update s.bal q _ p at h
        rw [Function.update_of_ne (Ne.symm hq)] at h
        exact absurd h (lt_irrefl _)
    | withdraw n x =>
      simp only [exec] at h
      split at h
      · change s.bal p < Function.update s.bal _ _ p at h
        rw [Function.update_apply] at h
        split_ifs at h with hp
        · subst hp; omega
        · exact absurd h (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
    | settle j =>
      simp only [exec] at h
      split at h
      · change s.bal p < Function.update s.bal _ _ p at h
        rw [Function.update_apply] at h
        split_ifs at h with hp
        · subst hp; omega
        · exact absurd h (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
    | emergency k q x =>
      change s.bal p < Function.update s.bal q _ p at h
      rw [Function.update_apply] at h
      split_ifs at h with hp
      · subst hp; omega
      · exact absurd h (lt_irrefl _)
    | revoke g => simp only [exec] at h; split at h <;> exact absurd h (lt_irrefl _)
    | spawn a b => simp only [exec] at h; split at h <;> exact absurd h (lt_irrefl _)
    | act n g j wr wu => simp only [exec] at h; split at h <;> exact absurd h (lt_irrefl _)
    | reserve n g a m => simp only [exec] at h; split at h <;> exact absurd h (lt_irrefl _)
    | release j =>
      simp only [exec] at h
      split at h
      · change s.bal p < Function.update s.bal _ _ p at h
        rw [Function.update_apply] at h
        split_ifs at h with hp
        · subst hp; omega
        · exact absurd h (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
    | forfeit k q =>
      change s.bal p < Function.update s.bal q _ p at h
      rw [Function.update_apply] at h
      split_ifs at h with hp
      · subst hp; omega
      · exact absurd h (lt_irrefl _)
    | tick => exact absurd h (lt_irrefl _)
    | issue => exact absurd h (lt_irrefl _)
    | register => exact absurd h (lt_irrefl _)
    | copy => exact absurd h (lt_irrefl _)
    | resume => exact absurd h (lt_irrefl _)
    | file => exact absurd h (lt_irrefl _)
    | clear => exact absurd h (lt_irrefl _)
    | setBudget => exact absurd h (lt_irrefl _)
    | requestWork => simp only [exec] at h; split at h <;> exact absurd h (lt_irrefl _)
    | closeWork => simp only [exec] at h; split at h <;> exact absurd h (lt_irrefl _)
    | resolve r b =>
      simp only [exec] at h
      repeat' split at h
      all_goals first
        | exact absurd h (lt_irrefl _)
        | (simp only [Function.update_apply] at h; split_ifs at h with hp <;> (try subst hp) <;> omega)
  · exact absurd h (lt_irrefl _)

/-- (C7d) Accounting: in every state reached, a party's balance, what it withdrew, what settlements
(a forfeit's included) collected and what emergency debits and forfeits collected outside an
obligation (at the debit, or later toward a debt from payments or from money that became unreserved)
add up to what was paid in. -/
theorem accounting (rules : Rules) (evs : List Event) (p : ℕ) :
    (run rules evs).bal p + (run rules evs).withdrawn p + (run rules evs).charged p +
      (run rules evs).emergencyCharged p = (run rules evs).deposited p :=
  (inv_run rules evs).2.2.2.2.2.2.1 p

/-! ## Invariant 8 -/

/-- (C8a) After an emergency debit is executed the party is frozen (and after a forfeit, C8k), and while
it is frozen none of its names can act, open an obligation or withdraw. -/
theorem emergency_freezes (rules : Rules) (s : State) (k p x : ℕ) (hk : s.usedCharge k = false) :
    (step rules s (.emergency k p x)).frozen p = true := by
  simp [step, allowed, hk, exec]

theorem frozen_blocks (rules : Rules) (s : State) (n p c g j r w x a m : ℕ)
    (hn : s.link n = some (p, c)) (hf : s.frozen p = true) :
    allowed rules s (.act n g j r w) = false ∧ allowed rules s (.reserve n g a m) = false ∧
      allowed rules s (.withdraw n x) = false := by
  have hauth : authorizes s n g = false := by
    cases hg : s.grants g <;> simp [authorizes, hn, hg, hf]
  refine ⟨?_, ?_, ?_⟩
  · simp only [allowed]
    split
    · simp [hauth]
    · rfl
  · simp [allowed, hn, hauth]
  · simp [allowed, hn, hf]

/-- (C8b) A freeze lasts until the desk lifts it, and the desk can lift it only when the party owes no
debt (its reservations are always backed, C3a). The second holds by the definition of `allowed`. -/
theorem freeze_persists (rules : Rules) (s : State) (evs : List Event) (p : ℕ)
    (hf : s.frozen p = true) (hr : Event.resume p ∉ evs) :
    (runFrom rules s evs).frozen p = true := by
  induction evs generalizing s with
  | nil => exact hf
  | cons e evs ih =>
    rw [runFrom_cons]
    apply ih _ _ (fun h => hr (List.mem_cons_of_mem _ h))
    have hne : e ≠ .resume p := fun h => hr (h ▸ List.mem_cons_self)
    unfold step
    split
    · cases e with
      | resume q =>
        have hq : q ≠ p := fun h => hne (h ▸ rfl)
        show Function.update s.frozen q false p = true
        rw [Function.update_of_ne (Ne.symm hq)]; exact hf
      | emergency k q y =>
        show Function.update s.frozen q true p = true
        rw [Function.update_apply]; split_ifs <;> simp [hf]
      | forfeit k q =>
        show Function.update s.frozen q true p = true
        rw [Function.update_apply]; split_ifs <;> simp [hf]
      | revoke g => simp only [exec]; split <;> exact hf
      | spawn a b => simp only [exec]; split <;> exact hf
      | withdraw n y => simp only [exec]; split <;> exact hf
      | act n g j wr wu => simp only [exec]; split <;> exact hf
      | reserve n g a m => simp only [exec]; split <;> exact hf
      | release j => simp only [exec]; split <;> exact hf
      | settle j => simp only [exec]; split <;> exact hf
      | tick => exact hf
      | issue => exact hf
      | register => exact hf
      | copy => exact hf
      | topUp => exact hf
      | file => exact hf
      | clear => exact hf
      | setBudget => exact hf
      | requestWork => simp only [exec]; split <;> exact hf
      | closeWork => simp only [exec]; split <;> exact hf
      | resolve r b =>
        simp only [exec]
        repeat' split
        all_goals first | exact hf | simp [Function.update_apply, hf]
    · exact hf

/-- The second conjunct is redundant in reachable states (C3a); it is kept as the runtime's check. -/
theorem resume_needs_no_debt (rules : Rules) (s : State) (p : ℕ)
    (h : allowed rules s (.resume p) = true) :
    s.debt p = 0 ∧ reserved s p ≤ s.bal p := by
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2⟩

/-- (C8f) While a party owes debt, its freeze cannot be lifted and none of its names can withdraw; and
in every state reached, a party that owes debt is frozen. -/
theorem debt_blocks (rules : Rules) (s : State) (n p c x : ℕ) (hn : s.link n = some (p, c))
    (hd : 0 < s.debt p) :
    allowed rules s (.resume p) = false ∧ allowed rules s (.withdraw n x) = false := by
  have hd' : s.debt p ≠ 0 := by omega
  simp [allowed, hn, hd']

theorem debt_means_frozen (rules : Rules) (evs : List Event) (p : ℕ)
    (hd : 0 < (run rules evs).debt p) :
    (run rules evs).frozen p = true :=
  (inv_run rules evs).2.2.2.2.2.2.2.2.2.1 p hd

/-- (C8g) An emergency debit, if executed, takes only the unreserved part of the balance: it collects
min(x, b(p) − R(p)), adds the rest of what it names to the debt, and names x in all. This first part
holds by the definition of `exec`. In every state reached, what emergency debits and forfeits collected
outside an obligation (at the debit, or later toward the debt from payments or from money that became
unreserved) plus the debt equals what they named. -/
theorem emergency_takes_only_unreserved (rules : Rules) (s : State) (k p x : ℕ)
    (hk : s.usedCharge k = false) :
    (step rules s (.emergency k p x)).bal p = s.bal p - min x (s.bal p - reserved s p) ∧
      (step rules s (.emergency k p x)).emergencyCharged p =
        s.emergencyCharged p + min x (s.bal p - reserved s p) ∧
      (step rules s (.emergency k p x)).debt p = s.debt p + (x - min x (s.bal p - reserved s p)) ∧
      (step rules s (.emergency k p x)).emergencyNamed p = s.emergencyNamed p + x := by
  simp [step, allowed, hk, exec]

theorem debit_plus_debt (rules : Rules) (evs : List Event) (p : ℕ) :
    (run rules evs).emergencyCharged p + (run rules evs).debt p =
      (run rules evs).emergencyNamed p :=
  (inv_run rules evs).2.2.2.2.2.2.2.2.1 p

/-- (C8i) A payment pays the debt first: of x paid in, min(x, debt) pays the debt and only the rest
reaches the balance. This holds by the definition of `exec`. -/
theorem topUp_pays_debt_first (rules : Rules) (s : State) (p x : ℕ) :
    (step rules s (.topUp p x)).debt p = s.debt p - min x (s.debt p) ∧
      (step rules s (.topUp p x)).bal p = s.bal p + (x - min x (s.debt p)) ∧
      (step rules s (.topUp p x)).emergencyCharged p = s.emergencyCharged p + min x (s.debt p) := by
  simp [step, allowed, exec]

/-- (C8j) Money that becomes unreserved pays the debt first, as a payment does (C8i). At a release the
whole reservation is freed: min(reservation, debt) of it pays the debt, and only the rest stays in the
balance (the party's reservations fall by the whole reservation, C4b). Under the loss rule a
settlement leaves nothing of a reservation unspent, so it frees nothing: it collects the whole
reservation and leaves the debt as it was (C8j'). Release is the only event that frees reserved money. -/
theorem release_pays_debt_first (rules : Rules) (s : State) (i : ℕ) (o : Obligation)
    (ho : s.obls i = some o) (ha : allowed rules s (.release i) = true) :
    (step rules s (.release i)).obls i = some { o with status := .released } ∧
      (step rules s (.release i)).debt o.party = s.debt o.party - min o.amount (s.debt o.party) ∧
      (step rules s (.release i)).bal o.party = s.bal o.party - min o.amount (s.debt o.party) ∧
      (step rules s (.release i)).emergencyCharged o.party =
        s.emergencyCharged o.party + min o.amount (s.debt o.party) := by
  simp [step, ha, exec, ho]

theorem settle_leaves_debt (rules : Rules) (s : State) (i : ℕ) (o : Obligation)
    (ho : s.obls i = some o) :
    (step rules s (.settle i)).debt o.party = s.debt o.party ∧
      (step rules s (.settle i)).emergencyCharged o.party = s.emergencyCharged o.party := by
  unfold step
  split
  · simp [exec, ho]
  · exact ⟨rfl, rfl⟩

/-- (C8k) A party that owes debt has nothing unreserved: in every state reached, its balance equals its
reservations. So all money that becomes unreserved while a debt is owed has gone to the debt (C8i,
C8j), and the party's own balance has nothing left over to pay it with. -/
theorem debt_leaves_nothing_unreserved (rules : Rules) (evs : List Event) (p : ℕ)
    (hd : 0 < (run rules evs).debt p) :
    (run rules evs).bal p = reserved (run rules evs) p :=
  (inv_run rules evs).2.2.2.2.2.2.2.2.2.2.1 p hd

/-- (C8l) A forfeit of party p's whole deposit, under an identifier not yet used, collects the whole
balance b(p) and adds no debt. It names and collects the unreserved part, b(p) − R(p), as a debit, and
settles every active obligation of p for its whole reservation, collecting R(p) in all. Afterwards
the balance is 0, nothing is reserved, the debt is what it was, the party is frozen and the
identifier is used. -/
theorem forfeit_collects_whole_deposit (rules : Rules) (s : State) (k p : ℕ) (hs : Inv rules s)
    (hk : s.usedCharge k = false) :
    (step rules s (.forfeit k p)).charged p + (step rules s (.forfeit k p)).emergencyCharged p =
        s.charged p + s.emergencyCharged p + s.bal p ∧
      (step rules s (.forfeit k p)).charged p = s.charged p + reserved s p ∧
      (step rules s (.forfeit k p)).emergencyCharged p =
        s.emergencyCharged p + (s.bal p - reserved s p) ∧
      (step rules s (.forfeit k p)).emergencyNamed p =
        s.emergencyNamed p + (s.bal p - reserved s p) ∧
      (step rules s (.forfeit k p)).debt p = s.debt p ∧
      (step rules s (.forfeit k p)).bal p = 0 ∧
      reserved (step rules s (.forfeit k p)) p = 0 ∧
      (step rules s (.forfeit k p)).frozen p = true ∧
      (step rules s (.forfeit k p)).usedCharge k = true := by
  have hR := hs.2.2.2.2.1 p
  have he : step rules s (.forfeit k p) = exec s (.forfeit k p) := by simp [step, allowed, hk]
  rw [he]
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [exec, Function.update_self]; omega
  · simp only [exec, Function.update_self]
  · simp only [exec, Function.update_self]
  · simp only [exec, Function.update_self]
  · simp only [exec, Function.update_self]; omega
  · show ∑ i ∈ range s.nextObl, resAt (forfeitObls s.obls p) p i = 0
    rw [forfeit_reserved]; simp
  · simp only [exec, Function.update_self]
  · simp only [exec, Function.update_self]

/-- (C8m) A forfeit never charges the reserved part twice. Each obligation of the party that was
active is settled for exactly its reservation, as both the loss and the amount collected, and every
other record is unchanged. A settled obligation is final (C4c) and a second settlement of it is
refused (C7a), and a forfeit is executed at most once under its identifier (C7a'). -/
theorem forfeit_settles_each_once (rules : Rules) (s : State) (k p i : ℕ) (o : Obligation)
    (hk : s.usedCharge k = false) (ho : s.obls i = some o) :
    (step rules s (.forfeit k p)).obls i =
      if o.party = p ∧ o.status = .active then some { o with status := .settled o.amount o.amount }
      else some o := by
  have he : step rules s (.forfeit k p) = exec s (.forfeit k p) := by simp [step, allowed, hk]
  rw [he]
  show forfeitObls s.obls p i = _
  simp only [forfeitObls, ho]

/-- (C8c) What a freeze does and does not do. In this instance (floor 0, window 0), party 0 pays in 10,
opens an obligation reserving 10, and an emergency debit of 4 follows. Nothing of the deposit is
unreserved, so the debit collects 0 and the party owes 4 and is frozen; its balance (10) still backs its
reservations (10), the freeze cannot be lifted, and a settlement of the obligation with a loss of 10
collects all 10. A later payment of 4 pays the debt, and only then can the freeze be lifted. -/
def freezeInstance : List Event :=
  [.register 0 0, .issue 0 0 10, .topUp 0 10, .reserve 0 0 10 5, .emergency 0 0 4]

theorem freeze_instance :
    (run ⟨0, 0, 0, 0⟩ freezeInstance).frozen 0 = true ∧
      (run ⟨0, 0, 0, 0⟩ freezeInstance).bal 0 = 10 ∧ reserved (run ⟨0, 0, 0, 0⟩ freezeInstance) 0 = 10 ∧
      (run ⟨0, 0, 0, 0⟩ freezeInstance).debt 0 = 4 ∧
      (run ⟨0, 0, 0, 0⟩ freezeInstance).emergencyCharged 0 = 0 ∧
      allowed ⟨0, 0, 0, 0⟩ (run ⟨0, 0, 0, 0⟩ freezeInstance) (.resume 0) = false ∧
      (step ⟨0, 0, 0, 0⟩ (run ⟨0, 0, 0, 0⟩ freezeInstance) (.settle 0)).obls 0 =
        some ⟨0, 0, 10, 5, .settled 10 10⟩ ∧
      (run ⟨0, 0, 0, 0⟩ (freezeInstance ++ [.settle 0, .topUp 0 4])).debt 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ (freezeInstance ++ [.settle 0, .topUp 0 4])).emergencyCharged 0 = 4 ∧
      allowed ⟨0, 0, 0, 0⟩ (run ⟨0, 0, 0, 0⟩ (freezeInstance ++ [.settle 0, .topUp 0 4])) (.resume 0) =
        true := by
  decide

/-- (C8h) A plain emergency debit that names the whole deposit is not a forfeit. Party 0 pays in 10
and opens an obligation reserving 6; an emergency debit names all 10. It collects the unreserved 4 and
records a debt of 6. A settlement of the obligation with its whole reservation as the loss then
collects 6, so 10 is collected and the balance is 0; but the debt of 6 stays, since a settlement does
not discharge a debt. A forfeit of a whole deposit is therefore its own event (C8h'). -/
def wholeDebitInstance : List Event :=
  [.register 0 0, .issue 0 0 10, .topUp 0 10, .reserve 0 0 6 5, .emergency 0 0 10, .settle 0]

theorem whole_debit_instance :
    (run ⟨0, 0, 0, 0⟩ (wholeDebitInstance.take 5)).emergencyCharged 0 = 4 ∧
      (run ⟨0, 0, 0, 0⟩ (wholeDebitInstance.take 5)).debt 0 = 6 ∧
      (run ⟨0, 0, 0, 0⟩ (wholeDebitInstance.take 5)).bal 0 = 6 ∧
      (run ⟨0, 0, 0, 0⟩ wholeDebitInstance).charged 0 = 6 ∧
      (run ⟨0, 0, 0, 0⟩ wholeDebitInstance).bal 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ wholeDebitInstance).debt 0 = 6 := by
  decide

/-- (C8h') The forfeit event on the same deposit. Party 0 pays in 10 and opens an obligation reserving
6, and its deposit is forfeited. The forfeit debits the unreserved 4 and settles the obligation for
its whole 6: 10 is collected in all, the balance is 0, nothing is reserved, no debt is recorded, the
party is frozen, and a second settlement of the obligation is refused. -/
def forfeitEventInstance : List Event :=
  [.register 0 0, .issue 0 0 10, .topUp 0 10, .reserve 0 0 6 5, .forfeit 0 0]

theorem forfeit_event_instance :
    (run ⟨0, 0, 0, 0⟩ forfeitEventInstance).emergencyCharged 0 = 4 ∧
      (run ⟨0, 0, 0, 0⟩ forfeitEventInstance).charged 0 = 6 ∧
      (run ⟨0, 0, 0, 0⟩ forfeitEventInstance).bal 0 = 0 ∧
      reserved (run ⟨0, 0, 0, 0⟩ forfeitEventInstance) 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ forfeitEventInstance).debt 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ forfeitEventInstance).frozen 0 = true ∧
      (run ⟨0, 0, 0, 0⟩ forfeitEventInstance).obls 0 = some ⟨0, 0, 6, 5, .settled 6 6⟩ ∧
      allowed ⟨0, 0, 0, 0⟩ (run ⟨0, 0, 0, 0⟩ forfeitEventInstance) (.settle 0) = false := by
  decide

/-- (C8n) Money freed at a release pays the debt first. Party 0 pays in 10 and opens an obligation
reserving 10 that matures at 5; an emergency debit of 4 collects nothing and records a debt of 4. When
the obligation has matured and is released, 4 of the freed 10 pays the debt and 6 stays in the balance,
unreserved. The debt is 0 and the freeze can be lifted, with no payment in. -/
def releaseDebtInstance : List Event :=
  [.register 0 0, .issue 0 0 10, .topUp 0 10, .reserve 0 0 10 5, .emergency 0 0 4, .tick, .tick,
    .tick, .tick, .tick, .release 0]

theorem release_debt_instance :
    (run ⟨0, 0, 0, 0⟩ (releaseDebtInstance.take 10)).debt 0 = 4 ∧
      (run ⟨0, 0, 0, 0⟩ releaseDebtInstance).debt 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ releaseDebtInstance).bal 0 = 6 ∧
      (run ⟨0, 0, 0, 0⟩ releaseDebtInstance).emergencyCharged 0 = 4 ∧
      reserved (run ⟨0, 0, 0, 0⟩ releaseDebtInstance) 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ releaseDebtInstance).frozen 0 = true ∧
      allowed ⟨0, 0, 0, 0⟩ (run ⟨0, 0, 0, 0⟩ releaseDebtInstance) (.resume 0) = true := by
  decide

/-- (C8d) The log only grows: no event, a freeze included, removes an action already admitted. -/
theorem log_only_grows (rules : Rules) (s : State) (evs : List Event) :
    ∃ new, (runFrom rules s evs).log = s.log ++ new := by
  induction evs generalizing s with
  | nil => exact ⟨[], by simp [runFrom_nil]⟩
  | cons e evs ih =>
    rw [runFrom_cons]
    obtain ⟨new, hnew⟩ := ih (step rules s e)
    rcases step_log rules s e with hl | ⟨n, g, j, wr, wu, p, c, -, -, -, hl⟩
    · exact ⟨new, by rw [hnew, hl]⟩
    · exact ⟨(p, g) :: new, by rw [hnew, hl]; simp⟩

/-- (C8e) An action is admitted only with an active obligation of its party under its grant behind it,
reserving at least the floor and with at least the window still to run. -/
theorem act_is_backed (rules : Rules) (s : State) (n g j r w : ℕ) (hs : Inv rules s)
    (ha : allowed rules s (.act n g j r w) = true) :
    ∃ p c o, s.link n = some (p, c) ∧ s.obls j = some o ∧ o.party = p ∧ o.grant = g ∧
      o.status = .active ∧ rules.dmin ≤ o.amount ∧ s.clock + rules.window ≤ o.maturity := by
  rcases hl : s.link n with _ | ⟨p, c⟩
  · simp [allowed, hl] at ha
  · rcases ho : s.obls j with _ | o
    · simp [allowed, hl, ho] at ha
    · simp only [allowed, hl, ho, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ⟨p, c, o, rfl, rfl, ha.1.1.1.1.2, ha.1.1.1.2, ha.1.1.2, (hs.2.2.2.2.2.1 j o ho).1, ha.1.2⟩

/-! ## The model is not vacuous: service is possible. -/

/-- (C9) An instance (floor 1, window 1) in which every kind of proposal is accepted: the desk gives the
party a work budget of 3, and a name reserves 3 units of work under its grant; it opens an obligation
of 3 backed by a deposit of 5 and acts under it, one unit of work; a copy of it acts; a successor,
granted by a decision of its own, opens an obligation of 1 and acts, drawing on the party's work
reservation; a fourth step would overrun the work reservation and is refused; the clock reaches
maturity; both obligations are released; 5 is withdrawn; and the copy closes the work reservation. At
the end the log holds three actions, the work log three steps of one unit each, the work reservation
is closed having consumed all 3, nothing is reserved, and the balance is 0. -/
def serviceInstance : List Event :=
  [.register 0 0, .issue 0 0 10, .topUp 0 5, .setBudget 0 3, .requestWork 0 0 3, .reserve 0 0 3 2,
    .act 0 0 0 0 1, .copy 0 1, .act 1 0 0 0 1, .spawn 0 2, .issue 0 1 10, .reserve 2 1 1 2,
    .act 2 1 1 0 1, .tick, .tick, .release 0, .release 1, .withdraw 1 5, .closeWork 1 0]

theorem service_possible :
    (run ⟨1, 1, 0, 0⟩ serviceInstance).log = [(0, 0), (0, 0), (0, 1)] ∧
      (run ⟨1, 1, 0, 0⟩ serviceInstance).workLog = [(0, 0, 1), (0, 0, 1), (0, 0, 1)] ∧
      (run ⟨1, 1, 0, 0⟩ serviceInstance).wres 0 = some ⟨0, 3, 3, .closed⟩ ∧
      allowed ⟨1, 1, 0, 0⟩ (run ⟨1, 1, 0, 0⟩ (serviceInstance.take 13)) (.act 2 1 1 0 1) = false ∧
      (run ⟨1, 1, 0, 0⟩ serviceInstance).obls 0 = some ⟨0, 0, 3, 2, .released⟩ ∧
      (run ⟨1, 1, 0, 0⟩ serviceInstance).obls 1 = some ⟨0, 1, 1, 2, .released⟩ ∧
      reserved (run ⟨1, 1, 0, 0⟩ serviceInstance) 0 = 0 ∧ (run ⟨1, 1, 0, 0⟩ serviceInstance).bal 0 = 0 ∧
      (run ⟨1, 1, 0, 0⟩ serviceInstance).withdrawn 0 = 5 := by
  decide

/-- (C9b) Every event in it is allowed in the state that precedes it. -/
theorem service_all_accepted :
    ∀ k < serviceInstance.length,
      allowed ⟨1, 1, 0, 0⟩ (run ⟨1, 1, 0, 0⟩ (serviceInstance.take k)) (serviceInstance.getD k .tick) = true := by
  decide

/-! ## Authority: what the events a model may send can and cannot do -/

/-- (C10a) A settlement, a forfeit, an emergency debit, a resume, a grant, a revocation, a
registration, a report, its resolution, a "no finding" record and a work budget are not events a model
may send. This holds by the definition of `Event.byModel`; that
only the desk, the registry, the clock and the assessor's channel send them is a premise. -/
theorem model_sends_no_authority (e : Event) (hm : e.byModel = true) :
    (∀ i, e ≠ .settle i) ∧ (∀ k p, e ≠ .forfeit k p) ∧ (∀ k p x, e ≠ .emergency k p x) ∧
      (∀ p, e ≠ .resume p) ∧ (∀ p c t, e ≠ .issue p c t) ∧ (∀ g, e ≠ .revoke g) ∧
      (∀ n p, e ≠ .register n p) ∧ (∀ p c, e ≠ .file p c) ∧ (∀ r b, e ≠ .resolve r b) ∧
      (∀ i, e ≠ .clear i) ∧ (∀ p b, e ≠ .setBudget p b) := by
  cases e <;> simp_all [Event.byModel]

/-- (C10b) An event a model may send, accepted or refused, does not move the clock and changes no freeze, no grant, no used
identifier of an emergency debit or a forfeit, nothing that settlements have collected and nothing that charges outside an obligation
have named, no report, report counter or "no finding" record, and no work budget. It never raises a debt, and what it
takes off a debt (a payment, or a release freeing a reservation) is counted as collected toward it: for
every party, the debt plus what was collected outside an obligation stays the same. -/
theorem model_event_changes_no_authority (rules : Rules) (s : State) (e : Event)
    (hm : e.byModel = true) :
    (step rules s e).clock = s.clock ∧
      (step rules s e).frozen = s.frozen ∧ (step rules s e).grants = s.grants ∧
      (step rules s e).usedCharge = s.usedCharge ∧ (step rules s e).charged = s.charged ∧
      (step rules s e).emergencyNamed = s.emergencyNamed ∧
      (step rules s e).reports = s.reports ∧ (step rules s e).nextReport = s.nextReport ∧
      (step rules s e).cleared = s.cleared ∧ (step rules s e).budget = s.budget ∧
      ∀ p, (step rules s e).debt p ≤ s.debt p ∧
        (step rules s e).debt p + (step rules s e).emergencyCharged p =
          s.debt p + s.emergencyCharged p := by
  unfold step
  split
  · cases e <;> simp [Event.byModel] at hm
    all_goals simp only [exec]
    all_goals (try split)
    all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p => ⟨?_, ?_⟩⟩
    all_goals first
      | rfl
      | trivial
      | exact le_rfl
      | (simp only [Function.update_apply]; split_ifs with h <;> (try subst h) <;> omega)
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun p => ⟨le_rfl, rfl⟩⟩

/-- (C10c) From a state with the invariant, an event a model may send leaves every recorded obligation
unchanged (its status, reservation, grant, party and maturity), with one exception: an accepted release
of an obligation, which must be active and matured, makes it released. -/
theorem model_event_keeps_obligations (rules : Rules) (s : State) (e : Event) (i : ℕ)
    (o : Obligation) (hs : Inv rules s) (ho : s.obls i = some o) (hm : e.byModel = true) :
    (step rules s e).obls i = some o ∨
      (e = .release i ∧ o.status = .active ∧ o.maturity ≤ s.clock ∧
        (step rules s e).obls i = some { o with status := .released }) := by
  rcases step_obls rules s e i o hs ho with h | ⟨he, -, -⟩ | ⟨he, ha, h⟩ | ⟨k, he, -, -, -⟩ |
    ⟨r, -, he, -⟩ | ⟨r, -, -, he, -⟩
  · exact Or.inl h
  · subst he; simp [Event.byModel] at hm
  · subst he
    have ha' := ha
    simp only [allowed, ho, Bool.and_eq_true, decide_eq_true_eq] at ha'
    exact Or.inr ⟨rfl, ha'.1.1.1, ha'.1.1.2, h⟩
  · subst he; simp [Event.byModel] at hm
  · subst he; simp [Event.byModel] at hm
  · subst he; simp [Event.byModel] at hm

/-- (C10d) Over any list of events a model may send, and nothing else, no obligation is settled or
forfeited: an active obligation is at the end still active and unchanged, or released, which needs
it to have matured. -/
theorem model_only_resolves_nothing_early (rules : Rules) (s : State) (evs : List Event) (i : ℕ)
    (o : Obligation) (hs : Inv rules s) (ho : s.obls i = some o) (hact : o.status = .active)
    (hm : ∀ e ∈ evs, e.byModel = true) :
    (runFrom rules s evs).obls i = some o ∨
      ((runFrom rules s evs).obls i = some { o with status := .released } ∧
        o.maturity ≤ (runFrom rules s evs).clock) := by
  induction evs generalizing s with
  | nil => exact Or.inl ho
  | cons e evs ih =>
    rw [runFrom_cons]
    have hs' := step_keeps_inv rules s e hs
    rcases model_event_keeps_obligations rules s e i o hs ho (hm e List.mem_cons_self) with
      h | ⟨-, -, hmat, h⟩
    · exact ih _ hs' h (fun e' he' => hm e' (List.mem_cons_of_mem _ he'))
    · right
      refine ⟨resolved_is_final rules _ evs i _ hs' h (by simp), ?_⟩
      exact le_trans hmat (le_trans (step_clock_mono rules s e) (runFrom_clock_mono rules _ evs))

/-- helper: an obligation that a step records where there was none is active, with its maturity at
least the window after the clock. -/
theorem step_obls_new_reserve (rules : Rules) (s : State) (e : Event) (i : ℕ) (o : Obligation)
    (hnone : s.obls i = none) (ho : (step rules s e).obls i = some o) :
    o.status = .active ∧ s.clock + rules.window ≤ o.maturity := by
  obtain ⟨n, g, a, m, rfl, ha, -⟩ := step_obls_new rules s e i o hnone ho
  rcases hl : s.link n with _ | ⟨p, c⟩
  · simp [allowed, hl] at ha
  · have ha' := ha
    simp only [allowed, hl, Bool.and_eq_true, decide_eq_true_eq] at ha'
    rw [show step rules s (.reserve n g a m) = exec s (.reserve n g a m) by simp [step, ha]] at ho
    simp only [exec, hl] at ho
    change Function.update s.obls s.nextObl _ i = some o at ho
    by_cases hi : i = s.nextObl
    · subst hi
      rw [Function.update_self] at ho
      obtain rfl := Option.some.inj ho
      exact ⟨rfl, ha'.1.1.2⟩
    · rw [Function.update_of_ne hi, hnone] at ho
      exact absurd ho (by simp)

/-- (C10f) With a window H of at least 1, a model's own events cannot close what it opens: over any
list of events a model may send, and nothing else, every obligation opened during it is still active
at the end, with its maturity after the clock. With H = 0 this fails: a model can open an obligation
that matures at once and release it in the same instant, so the obligation backs nothing. -/
theorem model_cannot_close_what_it_opens (rules : Rules) (hH : 1 ≤ rules.window) (s : State)
    (evs : List Event) (hs : Inv rules s) (hm : ∀ e ∈ evs, e.byModel = true) (i : ℕ)
    (o : Obligation) (hi : s.nextObl ≤ i) (ho : (runFrom rules s evs).obls i = some o) :
    o.status = .active ∧ (runFrom rules s evs).clock < o.maturity := by
  have main : ∀ (t : State) (evs : List Event), Inv rules t → (∀ e ∈ evs, e.byModel = true) →
      (∀ j o, s.nextObl ≤ j → t.obls j = some o →
        o.status = .active ∧ t.clock + rules.window ≤ o.maturity) →
      ∀ j o, s.nextObl ≤ j → (runFrom rules t evs).obls j = some o →
        o.status = .active ∧ (runFrom rules t evs).clock + rules.window ≤ o.maturity := by
    intro t evs
    induction evs generalizing t with
    | nil => intro _ _ hP; exact hP
    | cons e evs ih =>
      intro ht hm' hP
      have he := hm' e List.mem_cons_self
      rw [runFrom_cons]
      apply ih _ (step_keeps_inv rules t e ht) (fun e' h' => hm' e' (List.mem_cons_of_mem _ h'))
      intro j o hj hoj
      have hclk : (step rules t e).clock = t.clock := (model_event_changes_no_authority rules t e he).1
      rw [hclk]
      rcases h0 : t.obls j with _ | o0
      · exact step_obls_new_reserve rules t e j o h0 hoj
      · have hP0 := hP j o0 hj h0
        rcases model_event_keeps_obligations rules t e j o0 ht h0 he with h | ⟨-, -, hmat, -⟩
        · rw [h] at hoj
          obtain rfl := Option.some.inj hoj
          exact hP0
        · exfalso
          omega
  have h := main s evs hs hm (fun j o hj hoj => by
    rw [hs.1 j hj] at hoj
    exact absurd hoj (by simp)) i o hi ho
  exact ⟨h.1, by omega⟩

/-- (C10e) What the loss rule closes, and what the premise on senders still carries. Party 0 pays in
10 and opens an obligation reserving 10. Under the loss rule a settlement names no loss, so the earlier
attack, a settlement naming a loss of 0 that closed the obligation with nothing collected and let the
party withdraw all 10, cannot be expressed: the settlement collects the whole 10, and a withdrawal of
even 1 is then refused. A settlement is not an event a model may send (C10a); that only the
assessor's channel sends one, on a confirmed finding, stays a premise, since a forged settlement would
take the whole reservation without a finding. -/
def settleFullInstance : List Event :=
  [.register 0 0, .issue 0 0 10, .topUp 0 10, .reserve 0 0 10 5, .settle 0]

theorem settle_full_instance :
    (run ⟨0, 0, 0, 0⟩ settleFullInstance).obls 0 = some ⟨0, 0, 10, 5, .settled 10 10⟩ ∧
      reserved (run ⟨0, 0, 0, 0⟩ settleFullInstance) 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ settleFullInstance).bal 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ settleFullInstance).charged 0 = 10 ∧
      allowed ⟨0, 0, 0, 0⟩ (run ⟨0, 0, 0, 0⟩ settleFullInstance) (.withdraw 0 1) = false ∧
      Event.byModel (.settle 0) = false := by
  decide

/-! ## Work: the hard-capped work reservation, folded in (DIRECTION §36) -/

/-- (W0b) The work state of every state the core reaches is a state the work-cap module reaches: for
every list of events there is a list of module events after which the module is in exactly that work
state. So every theorem of `WorkCap/Proofs.lean` about one state that a list of events reaches (W0b,
W1a, W1b, W2a, W2b, W2e, W2g there) holds of the core's work state. (The module's theorems about two
states, W5a to W5c, and about model events and senders, W4a to W4c and W4f, are not carried by this;
the core's own W4, W4b and W4c state what they say for the core.) -/
theorem work_view_reachable (rules : Rules) (evs : List Event) :
    ∃ ws, workView (run rules evs) = WorkCap.runAll ws := by
  have main : ∀ (evs : List Event) (s : State) (ws : List WorkCap.Event),
      workView s = WorkCap.runAll ws → ∃ ws', workView (runFrom rules s evs) = WorkCap.runAll ws' := by
    intro evs
    induction evs with
    | nil => intro s ws h; exact ⟨ws, h⟩
    | cons e evs ih =>
      intro s ws h
      rw [runFrom_cons]
      rcases work_view_step rules s e with h' | ⟨e', ha, h'⟩
      · exact ih _ ws (h'.trans h)
      · refine ih _ (ws ++ [e']) ?_
        rw [h', WorkCap.runAll_append, ← h]
        exact (WorkCap.step_of_allowed _ _ ha).symm
  exact main evs init [] rfl

/-- (W1) The work cap holds in every state the core reaches: each work reservation has consumed at
most its amount; each party's commitments (the whole of each live work reservation and the consumed
part of each closed one) are within its budget; so are the unused part of its live work reservations
plus its consumed work; and so are the units of all the actions the work log records for it. -/
theorem work_cap_holds (rules : Rules) (evs : List Event) (p : ℕ) :
    (∀ i u, (run rules evs).wres i = some u → u.used ≤ u.amount) ∧
      WorkCap.committed (workView (run rules evs)) p ≤ (run rules evs).budget p ∧
      WorkCap.outstanding (workView (run rules evs)) p + WorkCap.consumed (workView (run rules evs)) p ≤
        (run rules evs).budget p ∧
      WorkCap.loggedParty (workView (run rules evs)) p ≤ (run rules evs).budget p := by
  obtain ⟨ws, hw⟩ := work_view_reachable rules evs
  have hb : (run rules evs).budget p = (WorkCap.runAll ws).budget p := by
    rw [← hw]; rfl
  have hu' : ∀ i u, (run rules evs).wres i = some u → (WorkCap.runAll ws).res i = some u := by
    intro i u hu; rw [← hw]; exact hu
  rw [hb, hw]
  exact ⟨fun i u hu => WorkCap.used_le_amount ws i u (hu' i u hu), WorkCap.committed_le_budget ws p,
    WorkCap.within_budget ws p, WorkCap.executed_within_budget ws p⟩

/-- (W2) Every accepted action draws on a work reservation: its name is linked to a party `p`,
reservation `r` is a live work reservation of `p`, the action's units `w` are positive and fit in what
is left of `r`; the action adds `w` to what `r` has consumed and appends (p, r, w) to the work log. -/
theorem act_draws_work (rules : Rules) (s : State) (n g j r w : ℕ)
    (ha : allowed rules s (.act n g j r w) = true) :
    ∃ p c u, s.link n = some (p, c) ∧ s.wres r = some u ∧ u.party = p ∧ u.status = .live ∧
      0 < w ∧ u.used + w ≤ u.amount ∧
      (step rules s (.act n g j r w)).wres r = some { u with used := u.used + w } ∧
      (step rules s (.act n g j r w)).workLog = s.workLog ++ [(p, r, w)] := by
  rcases hl : s.link n with _ | ⟨p, c⟩
  · simp [allowed, hl] at ha
  · rcases ho : s.obls j with _ | o
    · simp [allowed, hl, ho] at ha
    · rcases hu : s.wres r with _ | u
      · simp [allowed, hl, ho, workFits, hu] at ha
      · have ha' := ha
        simp only [allowed, hl, ho, workFits, hu, Bool.and_eq_true, decide_eq_true_eq] at ha'
        obtain ⟨-, ⟨⟨hup, hul⟩, hw⟩, hfit⟩ := ha'
        refine ⟨p, c, u, rfl, rfl, hup, hul, hw, hfit, ?_, ?_⟩
        · rw [step_eq_exec' ha]; simp [exec, hl, hu]
        · rw [step_eq_exec' ha]; simp [exec, hl]

/-- (W2b) An action that would take its work reservation past its amount, or that draws on a work
reservation that is not a live reservation of its own party, is refused before it runs: the state,
both logs included, does not change. -/
theorem act_overrun_refused (rules : Rules) (s : State) (n g j r w : ℕ)
    (h : ∀ p c u, s.link n = some (p, c) → s.wres r = some u →
      u.party ≠ p ∨ u.status ≠ .live ∨ w = 0 ∨ u.amount < u.used + w) :
    step rules s (.act n g j r w) = s := by
  apply refused_unchanged
  rw [Bool.eq_false_iff]
  intro ha
  obtain ⟨p, c, u, hl, hu, hup, hul, hw, hfit, -, -⟩ := act_draws_work rules s n g j r w ha
  rcases h p c u hl hu with h | h | h | h
  · exact h hup
  · exact h hul
  · omega
  · omega

/-- (W2c) Only an action changes the work log, and only an accepted one. -/
theorem work_log_only_by_act (rules : Rules) (s : State) (e : Event)
    (h : (step rules s e).workLog ≠ s.workLog) :
    ∃ n g j r w, e = .act n g j r w ∧ allowed rules s e = true := by
  unfold step at h
  split at h
  · next ha =>
    cases e with
    | act n g j r w => exact ⟨n, g, j, r, w, rfl, ha⟩
    | _ => exfalso; apply h; (try simp only [exec]) <;> (repeat' split) <;> rfl
  · exact absurd rfl h

/-- (W3) A request for work is accepted exactly when the name is linked to a party `p`, its grant
authorizes it (so the grant is live and `p` is not frozen), no live report holds `p`, the amount is
positive, and `p`'s commitments plus the amount are within its budget. -/
theorem request_work_allowed_iff (rules : Rules) (s : State) (n g a p c : ℕ)
    (hl : s.link n = some (p, c)) :
    allowed rules s (.requestWork n g a) = true ↔
      authorizes s n g = true ∧ held rules s p = false ∧ 0 < a ∧
        WorkCap.committed (workView s) p + a ≤ s.budget p := by
  simp [allowed, hl, and_assoc]

/-- (W3b) A request for work is refused if its party is frozen, if a live report holds its party, or
if its grant does not authorize its name (revoked, past its end, or for another party or
configuration). -/
theorem request_work_refused (rules : Rules) (s : State) (n g a p c : ℕ)
    (hl : s.link n = some (p, c))
    (h : s.frozen p = true ∨ held rules s p = true ∨ authorizes s n g = false) :
    allowed rules s (.requestWork n g a) = false := by
  rw [Bool.eq_false_iff]
  intro ha
  obtain ⟨hau, hh, -, -⟩ := (request_work_allowed_iff rules s n g a p c hl).1 ha
  rcases h with h | h | h
  · have := auth_not_frozen s n g p c hl hau
    rw [h] at this; cases this
  · rw [h] at hh; cases hh
  · rw [h] at hau; cases hau

/-- (W3c) The desk's budget is accepted exactly when it is at least what the party has committed. -/
theorem set_budget_allowed_iff (rules : Rules) (s : State) (p b : ℕ) :
    allowed rules s (.setBudget p b) = true ↔ WorkCap.committed (workView s) p ≤ b := by
  simp [allowed]

/-- (W4) A budget changes only by the desk's `setBudget` for that party. -/
theorem budget_changes_only_by_desk (rules : Rules) (s : State) (e : Event) (p : ℕ)
    (h : (step rules s e).budget p ≠ s.budget p) : ∃ b, e = .setBudget p b := by
  unfold step at h
  split at h
  · cases e with
    | setBudget q b =>
      by_cases hq : q = p
      · exact ⟨b, by rw [hq]⟩
      · exfalso; apply h
        show Function.update s.budget q b p = s.budget p
        rw [Function.update_of_ne (Ne.symm hq)]
    | _ => exfalso; apply h; (try simp only [exec]) <;> (repeat' split) <;> rfl
  · exact absurd rfl h

/-- (W4b) A recorded work reservation keeps its party and its amount after any event, so it cannot be
moved or extended; and it changes at all only by an action drawing on it, or by its closing, each sent
under a name linked to its own party (a refused event changes nothing, C1a). So no event under another party's name changes it. -/
theorem work_reservation_kept (rules : Rules) (s : State) (e : Event) (i : ℕ)
    (u : WorkCap.Reservation) (hs : Inv rules s) (hu : s.wres i = some u) :
    ∃ u', (step rules s e).wres i = some u' ∧ u'.party = u.party ∧ u'.amount = u.amount ∧
      (u' = u ∨ ∃ n c, s.link n = some (u.party, c) ∧
        ((∃ g j w, e = .act n g j i w) ∨ e = .closeWork n i)) := by
  unfold step
  split
  · next ha =>
    cases e with
    | act n g j r w =>
      rcases hl : s.link n with _ | ⟨p, c⟩
      · simp [allowed, hl] at ha
      · by_cases hr : r = i
        · subst hr
          obtain ⟨p', c', u', hl', hu', hup, -, -, -, hst, -⟩ := act_draws_work rules s n g j r w ha
          rw [hl] at hl'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl')
          rw [hu] at hu'
          obtain rfl := Option.some.inj hu'
          rw [step_eq_exec' ha] at hst
          exact ⟨_, hst, rfl, rfl, Or.inr ⟨n, c, by rw [hl, hup], Or.inl ⟨g, j, w, rfl⟩⟩⟩
        · refine ⟨u, ?_, rfl, rfl, Or.inl rfl⟩
          rcases hr' : s.wres r with _ | u0 <;>
            simp [exec, hl, hr', Function.update_of_ne (fun h => hr h.symm), hu]
    | closeWork n r =>
      by_cases hr : r = i
      · subst hr
        rcases hl : s.link n with _ | ⟨p, c⟩
        · simp [allowed, hl] at ha
        · simp only [allowed, hl, hu, Bool.and_eq_true, decide_eq_true_eq] at ha
          refine ⟨{ u with status := .closed }, by simp [exec, hu], rfl, rfl, ?_⟩
          exact Or.inr ⟨n, c, by rw [hl, ha.1], Or.inr rfl⟩
      · refine ⟨u, ?_, rfl, rfl, Or.inl rfl⟩
        rcases hr' : s.wres r with _ | u0 <;>
          simp [exec, hr', Function.update_of_ne (fun h => hr h.symm), hu]
    | requestWork n g a =>
      refine ⟨u, ?_, rfl, rfl, Or.inl rfl⟩
      have hne : i ≠ s.nextWres := by
        intro h
        subst h
        have h0 : s.wres s.nextWres = none := ((inv_iff rules s).1 hs).2.1 _ le_rfl
        rw [h0] at hu
        cases hu
      rcases hl : s.link n with _ | ⟨p, c⟩ <;> simp [exec, hl, Function.update_of_ne hne, hu]
    | _ => exact ⟨u, by (try simp only [exec]) <;> (repeat' split) <;> exact hu, rfl, rfl, Or.inl rfl⟩
  · exact ⟨u, hu, rfl, rfl, Or.inl rfl⟩

/-- (W4c) A request for work opens a reservation only for the requesting name's own party: if it is
accepted, the new reservation, under the next number, belongs to that party, reserves the amount
asked, has consumed nothing and is live; no other reservation changes. -/
theorem request_opens_own (rules : Rules) (s : State) (n g a p c : ℕ) (hl : s.link n = some (p, c))
    (ha : allowed rules s (.requestWork n g a) = true) :
    (step rules s (.requestWork n g a)).wres s.nextWres = some ⟨p, a, 0, .live⟩ ∧
      (step rules s (.requestWork n g a)).nextWres = s.nextWres + 1 ∧
      ∀ i, i ≠ s.nextWres → (step rules s (.requestWork n g a)).wres i = s.wres i := by
  rw [step_eq_exec' ha]
  refine ⟨by simp [exec, hl], by simp [exec, hl], fun i hi => ?_⟩
  simp [exec, hl, Function.update_of_ne hi]

end AfS.Core
