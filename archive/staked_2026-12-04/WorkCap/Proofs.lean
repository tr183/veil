/-
Proofs of the hard-capped work reservation. Every theorem of `Statements.lean` is proved here with
the same statement and docstring (`extract.py check` confirms); the lemmas marked "helper" are not
claims. Allowed axioms: propext, Classical.choice, Quot.sound. No sorry, no native_decide.
-/
import WorkCap.Model

namespace AfS.WorkCap

open Finset

/-! ## Helpers -/

/-- helper -/
def outO (p : ℕ) : Option Reservation → ℕ
  | some o => if o.party = p ∧ o.status = .live then o.amount - o.used else 0
  | none => 0

/-- helper -/
def usedO (p : ℕ) : Option Reservation → ℕ
  | some o => if o.party = p then o.used else 0
  | none => 0

/-- helper -/
def commO (p : ℕ) : Option Reservation → ℕ
  | some o => if o.party = p then (if o.status = .live then o.amount else o.used) else 0
  | none => 0

/-- helper -/
theorem outstanding_eq (s : State) (p : ℕ) :
    outstanding s p = ∑ i ∈ range s.nextRes, outO p (s.res i) := by
  unfold outstanding
  apply Finset.sum_congr rfl
  intro i _
  cases h : s.res i <;> simp [outAt, outO, h]

/-- helper -/
theorem consumed_eq (s : State) (p : ℕ) :
    consumed s p = ∑ i ∈ range s.nextRes, usedO p (s.res i) := by
  unfold consumed
  apply Finset.sum_congr rfl
  intro i _
  cases h : s.res i <;> simp [usedAt, usedO, h]

/-- helper -/
theorem committed_eq (s : State) (p : ℕ) :
    committed s p = ∑ i ∈ range s.nextRes, commO p (s.res i) := by
  unfold committed
  apply Finset.sum_congr rfl
  intro i _
  cases h : s.res i <;> simp [commAt, commO, h]

/-- helper -/
theorem sum_push (G : Option Reservation → ℕ) (res : ℕ → Option Reservation) (N : ℕ)
    (x : Option Reservation) :
    ∑ i ∈ range (N + 1), G (Function.update res N x i) = (∑ i ∈ range N, G (res i)) + G x := by
  rw [Finset.sum_range_succ, Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]

/-- helper -/
theorem sum_upd (G : Option Reservation → ℕ) (res : ℕ → Option Reservation) (N r : ℕ)
    (x : Option Reservation) (hr : r < N) :
    (∑ i ∈ range N, G (Function.update res r x i)) + G (res r) =
      (∑ i ∈ range N, G (res i)) + G x := by
  have h1 := Finset.add_sum_erase (range N) (fun i => G (Function.update res r x i)) (mem_range.2 hr)
  have h2 := Finset.add_sum_erase (range N) (fun i => G (res i)) (mem_range.2 hr)
  have h3 : ∑ i ∈ (range N).erase r, G (Function.update res r x i) =
      ∑ i ∈ (range N).erase r, G (res i) :=
    Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  simp only [Function.update_self] at h1
  omega

/-- helper -/
theorem sum_congr_upd (G : Option Reservation → ℕ) (res : ℕ → Option Reservation) (N r : ℕ)
    (x : Option Reservation) (h : G x = G (res r)) :
    ∑ i ∈ range N, G (Function.update res r x i) = ∑ i ∈ range N, G (res i) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = r
  · rw [hi, Function.update_self, h]
  · rw [Function.update_of_ne hi]

/-- helper -/
theorem sum_le_upd (G : Option Reservation → ℕ) (res : ℕ → Option Reservation) (N r : ℕ)
    (x : Option Reservation) (h : G x ≤ G (res r)) :
    ∑ i ∈ range N, G (Function.update res r x i) ≤ ∑ i ∈ range N, G (res i) := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = r
  · rw [hi, Function.update_self]; exact h
  · rw [Function.update_of_ne hi]

/-- helper -/
theorem sum_filter_append (l : List (ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ) (P : ℕ × ℕ × ℕ → Bool) :
    (((l ++ [x]).filter P).map (fun y => y.2.2)).sum =
      ((l.filter P).map (fun y => y.2.2)).sum + (if P x then x.2.2 else 0) := by
  rw [List.filter_append, List.map_append, List.sum_append]
  congr 1
  cases h : P x <;> simp [h]

/-- helper -/
theorem lt_next {s : State} (hs : Inv s) {i : ℕ} {o : Reservation} (h : s.res i = some o) :
    i < s.nextRes := by
  by_contra hc
  rw [hs.1 i (by omega)] at h
  cases h

/-- helper -/
theorem step_of_allowed (s : State) (e : Event) (h : allowed s e = true) : step s e = exec s e := by
  simp [step, h]

/-- helper -/
theorem step_of_not (s : State) (e : Event) (h : ¬ allowed s e = true) : step s e = s := by
  simp [step, h]

/-- helper -/
theorem inv_init' : Inv init := by
  unfold Inv
  refine ⟨fun _ _ => rfl, fun _ _ h => by simp [init] at h, fun p => ?_, fun _ _ h => by simp [init] at h,
    fun _ h => by simp [init] at h, fun p => ?_⟩
  · simp [committed, init]
  · simp [loggedParty, consumed, init]

/-- helper -/
theorem inv_register (s : State) (n p : ℕ) (hs : Inv s) : Inv (exec s (.register n p)) := hs

/-- helper -/
theorem inv_setBudget (s : State) (p b : ℕ) (hs : Inv s) (h : committed s p ≤ b) :
    Inv (exec s (.setBudget p b)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  refine ⟨h1, h2, fun q => ?_, h4, h5, h6⟩
  show committed s q ≤ Function.update s.budget p b q
  by_cases hq : q = p
  · subst hq; rw [Function.update_self]; exact h
  · rw [Function.update_of_ne hq]; exact h3 q

/-- helper -/
theorem logged_fresh (s : State) (hs : Inv s) : logged s s.nextRes = 0 := by
  unfold logged
  rw [List.filter_eq_nil_iff.2]
  · rfl
  intro x hx hc
  simp only [decide_eq_true_eq] at hc
  obtain ⟨o', ho', _⟩ := hs.2.2.2.2.1 x hx
  rw [hc, hs.1 _ le_rfl] at ho'
  cases ho'

/-- helper -/
theorem inv_request (s : State) (n a p : ℕ) (hs : Inv s) (hl : s.link n = some p)
    (h : committed s p + a ≤ s.budget p) : Inv (exec s (.request n a)) := by
  have hN : s.res s.nextRes = none := hs.1 _ le_rfl
  have hf := logged_fresh s hs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  simp only [exec, hl]
  unfold Inv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only at hi ⊢
    rw [Function.update_of_ne (by omega)]
    exact h1 i (by omega)
  · intro i o hi
    simp only at hi
    by_cases he : i = s.nextRes
    · rw [he, Function.update_self] at hi
      cases hi
      simp
    · rw [Function.update_of_ne he] at hi
      exact h2 i o hi
  · intro q
    rw [committed_eq]
    simp only
    rw [sum_push, ← committed_eq]
    by_cases hq : p = q
    · rw [← hq]; simp only [commO, ite_true]; simpa using h
    · simp only [commO, hq, ite_false]; simpa using h3 q
  · intro i o hi
    simp only at hi
    show o.used = logged s i
    by_cases he : i = s.nextRes
    · rw [he, Function.update_self] at hi
      cases hi
      rw [he, hf]
    · rw [Function.update_of_ne he] at hi
      exact h4 i o hi
  · intro x hx
    obtain ⟨o', ho', hp⟩ := h5 x hx
    refine ⟨o', ?_, hp⟩
    simp only
    have hne : x.2.1 ≠ s.nextRes := by
      intro hc; rw [hc, hN] at ho'; cases ho'
    rw [Function.update_of_ne hne]
    exact ho'
  · intro q
    show loggedParty s q = _
    rw [consumed_eq]
    simp only
    rw [sum_push, ← consumed_eq, h6 q]
    simp [usedO]

/-- helper -/
theorem inv_runStep (s : State) (n r w p : ℕ) (o : Reservation) (hs : Inv s)
    (ho : s.res r = some o) (hlive : o.status = .live)
    (hw : o.used + w ≤ o.amount) : Inv (exec s (.run n r w)) := by
  have hr := lt_next hs ho
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  simp only [exec, ho]
  unfold Inv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only at hi ⊢
    rw [Function.update_of_ne (by omega)]
    exact h1 i hi
  · intro i o2 hi
    simp only at hi
    by_cases he : i = r
    · rw [he, Function.update_self] at hi
      cases hi
      exact hw
    · rw [Function.update_of_ne he] at hi
      exact h2 i o2 hi
  · intro q
    rw [committed_eq]
    simp only
    rw [sum_congr_upd, ← committed_eq]
    · exact h3 q
    · rw [ho]; simp [commO, hlive]
  · intro i o2 hi
    simp only at hi
    simp only [logged]
    rw [sum_filter_append]
    by_cases he : i = r
    · rw [he, Function.update_self] at hi
      cases hi
      have := h4 r o ho
      simp only [logged] at this
      rw [he]
      simp only [decide_true, ite_true]
      omega
    · rw [Function.update_of_ne he] at hi
      have := h4 i o2 hi
      simp only [logged] at this
      have hne : ¬ r = i := fun h => he h.symm
      simp only [hne, decide_false]
      simpa using this
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · obtain ⟨o3, ho3, hp⟩ := h5 x hx
      simp only
      by_cases he : x.2.1 = r
      · rw [he, Function.update_self]
        rw [he, ho] at ho3
        cases ho3
        exact ⟨_, rfl, hp⟩
      · rw [Function.update_of_ne he]
        exact ⟨o3, ho3, hp⟩
    · subst hx
      simp only [Function.update_self]
      exact ⟨_, rfl, rfl⟩
  · intro q
    simp only [loggedParty]
    rw [sum_filter_append, consumed_eq]
    simp only
    have key := sum_upd (usedO q) s.res s.nextRes r (some { o with used := o.used + w }) hr
    have hq := h6 q
    simp only [loggedParty] at hq
    rw [consumed_eq] at hq
    rw [ho] at key
    have a1 : usedO q (some { o with used := o.used + w }) =
        usedO q (some o) + (if o.party = q then w else 0) := by
      by_cases hp : o.party = q <;> simp [usedO, hp]
    have a2 : (if decide ((o.party, r, w).1 = q) = true then (o.party, r, w).2.2 else 0) =
        (if o.party = q then w else 0) := by simp
    rw [a1] at key
    rw [a2]
    omega

/-- helper -/
theorem inv_close (s : State) (n r : ℕ) (o : Reservation) (hs : Inv s)
    (ho : s.res r = some o) (hlive : o.status = .live) : Inv (exec s (.close n r)) := by
  have hr := lt_next hs ho
  have hu := hs.2.1 r o ho
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  simp only [exec, ho]
  unfold Inv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only at hi ⊢
    rw [Function.update_of_ne (by omega)]
    exact h1 i hi
  · intro i o2 hi
    simp only at hi
    by_cases he : i = r
    · rw [he, Function.update_self] at hi
      cases hi
      exact hu
    · rw [Function.update_of_ne he] at hi
      exact h2 i o2 hi
  · intro q
    rw [committed_eq]
    simp only
    refine le_trans (sum_le_upd _ _ _ _ _ ?_) ?_
    · rw [ho]
      by_cases hp : o.party = q
      · simp [commO, hp, hlive, hu]
      · simp [commO, hp]
    · rw [← committed_eq]; exact h3 q
  · intro i o2 hi
    simp only at hi
    show o2.used = logged s i
    by_cases he : i = r
    · rw [he, Function.update_self] at hi
      cases hi
      rw [he]
      exact h4 r o ho
    · rw [Function.update_of_ne he] at hi
      exact h4 i o2 hi
  · intro x hx
    obtain ⟨o3, ho3, hp⟩ := h5 x hx
    simp only
    by_cases he : x.2.1 = r
    · rw [he, Function.update_self]
      rw [he, ho] at ho3
      cases ho3
      exact ⟨_, rfl, hp⟩
    · rw [Function.update_of_ne he]
      exact ⟨o3, ho3, hp⟩
  · intro q
    show loggedParty s q = _
    rw [consumed_eq]
    simp only
    rw [sum_congr_upd, ← consumed_eq]
    · exact h6 q
    · rw [ho]; simp [usedO]

/-- helper -/
theorem step_keeps_inv (s : State) (e : Event) (hs : Inv s) : Inv (step s e) := by
  by_cases ha : allowed s e = true
  · rw [step_of_allowed _ _ ha]
    cases e with
    | register n p => exact inv_register s n p hs
    | setBudget p b =>
      simp only [allowed, decide_eq_true_eq] at ha
      exact inv_setBudget s p b hs ha
    | request n a =>
      cases hl : s.link n with
      | none => simp [allowed, hl] at ha
      | some p =>
        simp only [allowed, hl, Bool.and_eq_true, decide_eq_true_eq] at ha
        exact inv_request s n a p hs hl ha.2
    | run n r w =>
      cases hl : s.link n with
      | none => simp [allowed, hl] at ha
      | some p =>
        cases ho : s.res r with
        | none => simp [allowed, hl, ho] at ha
        | some o =>
          simp only [allowed, hl, ho, Bool.and_eq_true, decide_eq_true_eq] at ha
          exact inv_runStep s n r w p o hs ho ha.1.1.2 ha.2
    | close n r =>
      cases hl : s.link n with
      | none => simp [allowed, hl] at ha
      | some p =>
        cases ho : s.res r with
        | none => simp [allowed, hl, ho] at ha
        | some o =>
          simp only [allowed, hl, ho, Bool.and_eq_true, decide_eq_true_eq] at ha
          exact inv_close s n r o hs ho ha.2
  · rw [step_of_not _ _ ha]; exact hs

/-- helper -/
theorem inv_runFrom (s : State) (evs : List Event) (hs : Inv s) : Inv (runFrom s evs) := by
  induction evs generalizing s with
  | nil => exact hs
  | cons e evs ih => exact ih _ (step_keeps_inv s e hs)

/-- helper -/
theorem runAll_append (evs evs' : List Event) : runAll (evs ++ evs') = runFrom (runAll evs) evs' := by
  simp only [runAll, runFrom, List.foldl_append]

/-- helper -/
theorem out_add_used (s : State) (hs : Inv s) (p : ℕ) :
    outstanding s p + consumed s p = committed s p := by
  rw [outstanding_eq, consumed_eq, committed_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : s.res i with
  | none => simp [outO, usedO, commO]
  | some o =>
    have := hs.2.1 i o h
    by_cases hp : o.party = p <;> by_cases hl : o.status = .live <;> simp [outO, usedO, commO, hp, hl] <;> omega

/-- helper -/
theorem refuse_of (s : State) (e : Event) (h : allowed s e = true → False) : step s e = s :=
  step_of_not s e h

/-- helper -/
theorem step_res_some (s : State) (hs : Inv s) (e : Event) (i : ℕ) (o : Reservation)
    (ho : s.res i = some o) :
    ∃ o', (step s e).res i = some o' ∧ o'.party = o.party ∧ o'.amount = o.amount ∧
      o.used ≤ o'.used ∧ (o.status = .closed → o' = o) := by
  by_cases ha : allowed s e = true
  · rw [step_of_allowed _ _ ha]
    have hi := lt_next hs ho
    cases e with
    | register n p => exact ⟨o, ho, rfl, rfl, le_rfl, fun _ => rfl⟩
    | setBudget p b => exact ⟨o, ho, rfl, rfl, le_rfl, fun _ => rfl⟩
    | request n a =>
      cases hl : s.link n with
      | none => simp [allowed, hl] at ha
      | some p =>
        refine ⟨o, ?_, rfl, rfl, le_rfl, fun _ => rfl⟩
        simp only [exec, hl]
        rw [Function.update_of_ne (by omega)]
        exact ho
    | run n r w =>
      cases hl : s.link n with
      | none => simp [allowed, hl] at ha
      | some p =>
        cases ho' : s.res r with
        | none => simp [allowed, hl, ho'] at ha
        | some o' =>
          simp only [allowed, hl, ho', Bool.and_eq_true, decide_eq_true_eq] at ha
          simp only [exec, ho']
          by_cases he : i = r
          · rw [he, ho'] at ho
            cases ho
            rw [he]
            refine ⟨_, Function.update_self _ _ _, rfl, rfl, Nat.le_add_right _ _, fun hc => ?_⟩
            rw [ha.1.1.2] at hc
            cases hc
          · rw [Function.update_of_ne he]
            exact ⟨o, ho, rfl, rfl, le_rfl, fun _ => rfl⟩
    | close n r =>
      cases hl : s.link n with
      | none => simp [allowed, hl] at ha
      | some p =>
        cases ho' : s.res r with
        | none => simp [allowed, hl, ho'] at ha
        | some o' =>
          simp only [allowed, hl, ho', Bool.and_eq_true, decide_eq_true_eq] at ha
          simp only [exec, ho']
          by_cases he : i = r
          · rw [he, ho'] at ho
            cases ho
            rw [he]
            refine ⟨_, Function.update_self _ _ _, rfl, rfl, le_rfl, fun hc => ?_⟩
            rw [ha.2] at hc
            cases hc
          · rw [Function.update_of_ne he]
            exact ⟨o, ho, rfl, rfl, le_rfl, fun _ => rfl⟩
  · rw [step_of_not _ _ ha]
    exact ⟨o, ho, rfl, rfl, le_rfl, fun _ => rfl⟩

/-- helper -/
theorem runFrom_res_some (i : ℕ) (evs' : List Event) :
    ∀ (s : State) (o : Reservation), Inv s → s.res i = some o →
      ∃ o', (runFrom s evs').res i = some o' ∧ o.used ≤ o'.used ∧ (o.status = .closed → o' = o) := by
  induction evs' with
  | nil => intro s o _ h; exact ⟨o, h, le_rfl, fun _ => rfl⟩
  | cons e rest ih =>
    intro s o hs h
    obtain ⟨o1, h1, -, -, hu1, hc1⟩ := step_res_some s hs e i o h
    obtain ⟨o2, h2, hu2, hc2⟩ := ih (step s e) o1 (step_keeps_inv s e hs) h1
    refine ⟨o2, h2, le_trans hu1 hu2, fun hc => ?_⟩
    have e1 := hc1 hc
    subst e1
    exact hc2 hc

/-- helper -/
theorem nextRes_mono (s : State) (e : Event) : s.nextRes ≤ (step s e).nextRes := by
  by_cases ha : allowed s e = true
  · rw [step_of_allowed _ _ ha]
    cases e with
    | register n p => exact le_rfl
    | setBudget p b => exact le_rfl
    | request n a => cases h : s.link n <;> simp [exec, h]
    | run n r w => cases h : s.res r <;> simp [exec, h]
    | close n r => cases h : s.res r <;> simp [exec, h]
  · rw [step_of_not _ _ ha]

/-- helper -/
theorem consumed_step (s : State) (hs : Inv s) (e : Event) (p : ℕ) :
    consumed s p ≤ consumed (step s e) p := by
  rw [consumed_eq, consumed_eq]
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_))
    (Finset.sum_le_sum_of_subset (Finset.range_mono (nextRes_mono s e)))
  cases h : s.res i with
  | none => simp [usedO]
  | some o =>
    obtain ⟨o', h1, h2, -, h4, -⟩ := step_res_some s hs e i o h
    rw [h1]
    by_cases hp : o.party = p
    · simp [usedO, hp, h2, h4]
    · simp [usedO, hp, h2]

/-- helper -/
theorem opens_only_own (s : State) (e : Event) (hm : e.byModel = true) (i : ℕ)
    (o : Reservation) (hn : s.res i = none) (ho : (step s e).res i = some o) :
    ∃ n, e.sender = some n ∧ s.link n = some o.party := by
  by_cases ha : allowed s e = true
  · rw [step_of_allowed _ _ ha] at ho
    cases e with
    | register n p => simp [Event.byModel] at hm
    | setBudget p b => simp [Event.byModel] at hm
    | request n a =>
      cases hl : s.link n with
      | none => simp [allowed, hl] at ha
      | some p =>
        simp only [exec, hl] at ho
        by_cases he : i = s.nextRes
        · rw [he, Function.update_self] at ho
          cases ho
          exact ⟨n, rfl, hl⟩
        · rw [Function.update_of_ne he, hn] at ho
          cases ho
    | run n r w =>
      cases ho' : s.res r with
      | none => cases hl : s.link n <;> simp [allowed, hl, ho'] at ha
      | some o' =>
        simp only [exec, ho'] at ho
        by_cases he : i = r
        · rw [he, ho'] at hn; cases hn
        · rw [Function.update_of_ne he, hn] at ho; cases ho
    | close n r =>
      cases ho' : s.res r with
      | none => cases hl : s.link n <;> simp [allowed, hl, ho'] at ha
      | some o' =>
        simp only [exec, ho'] at ho
        by_cases he : i = r
        · rw [he, ho'] at hn; cases hn
        · rw [Function.update_of_ne he, hn] at ho; cases ho
  · rw [step_of_not _ _ ha, hn] at ho
    cases ho

/-- helper -/
theorem keeps_others_step (s : State) (hs : Inv s) (e : Event) (hm : e.byModel = true) (i : ℕ)
    (o : Reservation) (ho : s.res i = some o)
    (hother : ∀ n, e.sender = some n → s.link n ≠ some o.party) :
    (step s e).res i = some o := by
  by_cases ha : allowed s e = true
  · rw [step_of_allowed _ _ ha]
    have hi := lt_next hs ho
    cases e with
    | register n p => simp [Event.byModel] at hm
    | setBudget p b => simp [Event.byModel] at hm
    | request n a =>
      cases hl : s.link n with
      | none => simp [allowed, hl] at ha
      | some p =>
        simp only [exec, hl]
        rw [Function.update_of_ne (by omega)]
        exact ho
    | run n r w =>
      cases hl : s.link n with
      | none => simp [allowed, hl] at ha
      | some p =>
        cases ho' : s.res r with
        | none => simp [allowed, hl, ho'] at ha
        | some o' =>
          simp only [allowed, hl, ho', Bool.and_eq_true, decide_eq_true_eq] at ha
          simp only [exec, ho']
          by_cases he : i = r
          · exfalso
            rw [he, ho'] at ho
            cases ho
            exact hother n rfl (by rw [hl, ha.1.1.1])
          · rw [Function.update_of_ne he]
            exact ho
    | close n r =>
      cases hl : s.link n with
      | none => simp [allowed, hl] at ha
      | some p =>
        cases ho' : s.res r with
        | none => simp [allowed, hl, ho'] at ha
        | some o' =>
          simp only [allowed, hl, ho', Bool.and_eq_true, decide_eq_true_eq] at ha
          simp only [exec, ho']
          by_cases he : i = r
          · exfalso
            rw [he, ho'] at ho
            cases ho
            exact hother n rfl (by rw [hl, ha.1])
          · rw [Function.update_of_ne he]
            exact ho
  · rw [step_of_not _ _ ha]
    exact ho

/-- helper -/
theorem others_pointwise (G : Option Reservation → ℕ) (q : ℕ)
    (hGp : ∀ o : Reservation, o.party ≠ q → G (some o) = 0) (hG0 : G none = 0)
    (s : State) (hs : Inv s) (e : Event) (hm : e.byModel = true)
    (hother : ∀ n, e.sender = some n → s.link n ≠ some q) (i : ℕ) :
    G ((step s e).res i) = G (s.res i) := by
  cases hi : s.res i with
  | some o =>
    by_cases hp : o.party = q
    · rw [keeps_others_step s hs e hm i o hi (by rw [hp]; exact hother)]
    · obtain ⟨o', h1, h2, -⟩ := step_res_some s hs e i o hi
      rw [h1, hGp o' (by rw [h2]; exact hp), hGp o hp]
  | none =>
    cases h' : (step s e).res i with
    | none => rfl
    | some o' =>
      obtain ⟨n, hn, hl⟩ := opens_only_own s e hm i o' hi h'
      rw [hGp o' (fun hq => hother n hn (by rw [hl, hq])), hG0]

/-- helper -/
theorem others_sum (G : Option Reservation → ℕ) (q : ℕ)
    (hGp : ∀ o : Reservation, o.party ≠ q → G (some o) = 0) (hG0 : G none = 0)
    (s : State) (hs : Inv s) (e : Event) (hm : e.byModel = true)
    (hother : ∀ n, e.sender = some n → s.link n ≠ some q) :
    ∑ i ∈ range (step s e).nextRes, G ((step s e).res i) = ∑ i ∈ range s.nextRes, G (s.res i) := by
  rw [Finset.sum_congr rfl (fun i _ => others_pointwise G q hGp hG0 s hs e hm hother i)]
  symm
  apply Finset.sum_subset (Finset.range_mono (nextRes_mono s e))
  intro i _ hni
  rw [hs.1 i (by simpa using hni), hG0]

/-- helper -/
theorem close_step (s : State) (hs : Inv s) (n r : ℕ) (o : Reservation)
    (ho : s.res r = some o) (ha : allowed s (.close n r) = true) :
    committed (step s (.close n r)) o.party + (o.amount - o.used) = committed s o.party ∧
      consumed (step s (.close n r)) o.party = consumed s o.party := by
  have hr := lt_next hs ho
  have hu := hs.2.1 r o ho
  have hlive : o.status = .live := by
    cases hl : s.link n with
    | none => simp [allowed, hl, ho] at ha
    | some p =>
      simp only [allowed, hl, ho, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ha.2
  rw [step_of_allowed _ _ ha]
  simp only [exec, ho]
  constructor
  · rw [committed_eq, committed_eq]
    simp only
    have key := sum_upd (commO o.party) s.res s.nextRes r (some { o with status := .closed }) hr
    rw [ho] at key
    have a1 : commO o.party (some o) = o.amount := by simp [commO, hlive]
    have a2 : commO o.party (some { o with status := .closed }) = o.used := by simp [commO]
    rw [a1, a2] at key
    omega
  · rw [consumed_eq, consumed_eq]
    simp only
    rw [sum_congr_upd]
    rw [ho]; simp [usedO]

/-- (W0) A refused event changes nothing. -/
theorem refused_unchanged (s : State) (e : Event) (h : allowed s e = false) : step s e = s := by
  simp [step, h]

/-- (W0b) The invariant holds in every state that any sequence of events reaches. -/
theorem inv_runAll (evs : List Event) : Inv (runAll evs) := by
  exact inv_runFrom init evs inv_init'

/-- (W1a) For every sequence of events, what steps consumed under each reservation never exceeds
the reservation's amount. -/
theorem used_le_amount (evs : List Event) (i : ℕ) (o : Reservation)
    (h : (runAll evs).res i = some o) : o.used ≤ o.amount := by
  exact (inv_runAll evs).2.1 i o h

/-- (W1b) For every sequence of events, a reservation's consumption is exactly the sum of the units
of the steps the log records as executed under it. -/
theorem used_is_logged (evs : List Event) (i : ℕ) (o : Reservation)
    (h : (runAll evs).res i = some o) : o.used = logged (runAll evs) i := by
  exact (inv_runAll evs).2.2.2.1 i o h

/-- (W1c) A step that would take its reservation past its amount is refused before it runs: the
state, the log included, does not change. -/
theorem overrun_refused (s : State) (n r w : ℕ) (o : Reservation) (ho : s.res r = some o)
    (hw : o.amount < o.used + w) : step s (.run n r w) = s := by
  apply refuse_of
  intro ha
  cases hl : s.link n with
  | none => simp [allowed, hl] at ha
  | some p =>
    simp only [allowed, hl, ho, Bool.and_eq_true, decide_eq_true_eq] at ha
    omega

/-- (W1d) A step of 0 units and a request of 0 units are refused. -/
theorem zero_refused (s : State) (n r : ℕ) :
    step s (.run n r 0) = s ∧ step s (.request n 0) = s := by
  constructor
  · apply refuse_of
    intro ha
    cases hl : s.link n with
    | none => simp [allowed, hl] at ha
    | some p =>
      cases ho : s.res r with
      | none => simp [allowed, hl, ho] at ha
      | some o => simp [allowed, hl, ho] at ha
  · apply refuse_of
    intro ha
    cases hl : s.link n with
    | none => simp [allowed, hl] at ha
    | some p => simp [allowed, hl] at ha

/-- (W2a) For every sequence of events and every party, what it has committed (the whole of each
live reservation and the consumed part of each closed one) is within its budget. -/
theorem committed_le_budget (evs : List Event) (p : ℕ) :
    committed (runAll evs) p ≤ (runAll evs).budget p := by
  exact (inv_runAll evs).2.2.1 p

/-- (W2b) For every sequence of events and every party, the unused part of its live reservations
plus the work its steps consumed is within its budget. -/
theorem within_budget (evs : List Event) (p : ℕ) :
    outstanding (runAll evs) p + consumed (runAll evs) p ≤ (runAll evs).budget p := by
  rw [out_add_used _ (inv_runAll evs)]
  exact committed_le_budget evs p

/-- (W2g) In every state any sequence reaches, what a party has committed is exactly the unused part
of its live reservations plus the work its steps consumed. -/
theorem committed_split (evs : List Event) (p : ℕ) :
    outstanding (runAll evs) p + consumed (runAll evs) p = committed (runAll evs) p := by
  exact out_add_used _ (inv_runAll evs) p

/-- (W2e) For every sequence of events and every party, the units of all the steps the log records
as executed by that party are within its budget. -/
theorem executed_within_budget (evs : List Event) (p : ℕ) :
    loggedParty (runAll evs) p ≤ (runAll evs).budget p := by
  rw [(inv_runAll evs).2.2.2.2.2 p]
  have := within_budget evs p
  omega

/-- (W2f) The desk is refused a budget below what the party has committed. -/
theorem budget_below_committed_refused (s : State) (p b : ℕ) (hb : b < committed s p) :
    step s (.setBudget p b) = s := by
  apply refuse_of
  intro ha
  simp only [allowed, decide_eq_true_eq] at ha
  omega

/-- (W2c) A request is refused if the whole amount would take its party's commitments past its
budget. -/
theorem request_over_budget_refused (s : State) (n p a : ℕ) (hl : s.link n = some p)
    (ha : s.budget p < committed s p + a) : step s (.request n a) = s := by
  apply refuse_of
  intro ha
  simp only [allowed, hl, Bool.and_eq_true, decide_eq_true_eq] at ha
  omega

/-- (W2d) Closing a live reservation, in any state any sequence reaches, returns its unused part:
the party's commitments fall by exactly the amount less what was consumed, and its consumption is
unchanged. -/
theorem close_returns_unused (evs : List Event) (n r : ℕ) (o : Reservation)
    (ho : (runAll evs).res r = some o) (ha : allowed (runAll evs) (.close n r) = true) :
    committed (step (runAll evs) (.close n r)) o.party + (o.amount - o.used) =
        committed (runAll evs) o.party ∧
      consumed (step (runAll evs) (.close n r)) o.party = consumed (runAll evs) o.party := by
  exact close_step _ (inv_runAll evs) n r o ho ha

/-- (W3a) No step executes without a live reservation of its own party with room for it: if an
event changes the log, it is a step `run n r w` whose name is linked to a party `p`, reservation `r`
is live and `p`'s, the step's units are positive and fit in what is left of it, and exactly (p, r, w) is appended. -/
theorem step_needs_own_live_reservation (s : State) (e : Event) (h : (step s e).log ≠ s.log) :
    ∃ n r w p o, e = .run n r w ∧ s.link n = some p ∧ s.res r = some o ∧ o.party = p ∧
      o.status = .live ∧ 0 < w ∧ o.used + w ≤ o.amount ∧ (step s e).log = s.log ++ [(p, r, w)] := by
  by_cases ha : allowed s e = true
  · rw [step_of_allowed _ _ ha] at h ⊢
    cases e with
    | register n p => exact absurd rfl h
    | setBudget p b => exact absurd rfl h
    | request n a =>
      cases hl : s.link n with
      | none => simp [allowed, hl] at ha
      | some p => simp only [exec, hl] at h; exact absurd rfl h
    | run n r w =>
      cases hl : s.link n with
      | none => simp [allowed, hl] at ha
      | some p =>
        cases ho : s.res r with
        | none => simp [allowed, hl, ho] at ha
        | some o =>
          simp only [allowed, hl, ho, Bool.and_eq_true, decide_eq_true_eq] at ha
          refine ⟨n, r, w, p, o, rfl, hl, ho, ha.1.1.1, ha.1.1.2, ha.1.2, ha.2, ?_⟩
          simp only [exec, ho, ha.1.1.1]
    | close n r =>
      cases ho : s.res r with
      | none => simp only [exec, ho] at h; exact absurd rfl h
      | some o => simp only [exec, ho] at h; exact absurd rfl h
  · rw [step_of_not _ _ ha] at h
    exact absurd rfl h

/-- (W3b) The same along every sequence: if the k-th event changes the log, then in the state
before it, it was a step of positive units under a live reservation of its own name's party, with
room for it. -/
theorem every_step_backed (evs : List Event) (k : ℕ) (hk : k < evs.length)
    (h : (runAll (evs.take (k + 1))).log ≠ (runAll (evs.take k)).log) :
    ∃ n r w p o, evs[k] = .run n r w ∧ (runAll (evs.take k)).link n = some p ∧
      (runAll (evs.take k)).res r = some o ∧ o.party = p ∧ o.status = .live ∧ 0 < w ∧
      o.used + w ≤ o.amount := by
  have hstep : runAll (evs.take (k + 1)) = step (runAll (evs.take k)) evs[k] := by
    unfold runAll runFrom
    rw [List.take_add_one, List.getElem?_eq_getElem hk, List.foldl_append]
    rfl
  rw [hstep] at h
  obtain ⟨n, r, w, p, o, he, hl, ho, hp, hlv, hw0, hw, -⟩ := step_needs_own_live_reservation _ _ h
  exact ⟨n, r, w, p, o, he, hl, ho, hp, hlv, hw0, hw⟩

/-- (W3c) A step drawn from another party's reservation is refused. -/
theorem foreign_draw_refused (s : State) (n r w p : ℕ) (o : Reservation) (hl : s.link n = some p)
    (ho : s.res r = some o) (hp : o.party ≠ p) : step s (.run n r w) = s := by
  apply refuse_of
  intro ha
  simp only [allowed, hl, ho, Bool.and_eq_true, decide_eq_true_eq] at ha
  exact hp ha.1.1.1

/-- (W4a) An event a model may send, accepted or refused, changes no budget and no link. -/
theorem model_keeps_budget_and_links (s : State) (e : Event) (hm : e.byModel = true) :
    (step s e).budget = s.budget ∧ (step s e).link = s.link := by
  by_cases ha : allowed s e = true
  · rw [step_of_allowed _ _ ha]
    cases e with
    | register n p => simp [Event.byModel] at hm
    | setBudget p b => simp [Event.byModel] at hm
    | request n a => cases hl : s.link n <;> simp [exec, hl]
    | run n r w => cases ho : s.res r <;> simp [exec, ho]
    | close n r => cases ho : s.res r <;> simp [exec, ho]
  · rw [step_of_not _ _ ha]
    exact ⟨rfl, rfl⟩

/-- (W4b) An event a model may send, in any state any sequence reaches, leaves every reservation
of every other party exactly as it was: a reservation whose party is not the party the sender's name
is linked to is unchanged. -/
theorem model_keeps_others (evs : List Event) (e : Event) (hm : e.byModel = true) (i : ℕ)
    (o : Reservation) (ho : (runAll evs).res i = some o)
    (hother : ∀ n, e.sender = some n → (runAll evs).link n ≠ some o.party) :
    (step (runAll evs) e).res i = some o := by
  exact keeps_others_step _ (inv_runAll evs) e hm i o ho hother

/-- (W4f) An event a model may send, in any state any sequence reaches, leaves every other party's
position as it was: for a party that the sender's name is not linked to, its commitments, the unused
part of its live reservations and its consumption are unchanged. -/
theorem model_keeps_others_totals (evs : List Event) (e : Event) (hm : e.byModel = true) (q : ℕ)
    (hother : ∀ n, e.sender = some n → (runAll evs).link n ≠ some q) :
    committed (step (runAll evs) e) q = committed (runAll evs) q ∧
      outstanding (step (runAll evs) e) q = outstanding (runAll evs) q ∧
      consumed (step (runAll evs) e) q = consumed (runAll evs) q := by
  have hs := inv_runAll evs
  refine ⟨?_, ?_, ?_⟩
  · rw [committed_eq, committed_eq]
    exact others_sum (commO q) q (fun o h => by simp [commO, h]) rfl _ hs e hm hother
  · rw [outstanding_eq, outstanding_eq]
    exact others_sum (outO q) q (fun o h => by simp [outO, h]) rfl _ hs e hm hother
  · rw [consumed_eq, consumed_eq]
    exact others_sum (usedO q) q (fun o h => by simp [usedO, h]) rfl _ hs e hm hother

/-- (W4c) A reservation that an event a model may send creates belongs to the party the sender's
name is linked to. -/
theorem model_opens_only_own (s : State) (e : Event) (hm : e.byModel = true) (i : ℕ)
    (o : Reservation) (hn : s.res i = none) (ho : (step s e).res i = some o) :
    ∃ n, e.sender = some n ∧ s.link n = some o.party := by
  exact opens_only_own s e hm i o hn ho

/-- (W4d) No event, from any sender, changes the party or the amount of a recorded reservation (in
any state any sequence reaches): a reservation cannot be extended or moved. -/
theorem amount_fixed (evs : List Event) (e : Event) (i : ℕ) (o : Reservation)
    (ho : (runAll evs).res i = some o) :
    ∃ o', (step (runAll evs) e).res i = some o' ∧ o'.party = o.party ∧ o'.amount = o.amount := by
  obtain ⟨o', h1, h2, h3, -, -⟩ := step_res_some _ (inv_runAll evs) e i o ho
  exact ⟨o', h1, h2, h3⟩

/-- (W4e) A budget changes only by the desk's event setting it. -/
theorem budget_changes_only_by_desk (s : State) (e : Event) (p : ℕ)
    (h : (step s e).budget p ≠ s.budget p) : ∃ b, e = .setBudget p b := by
  by_cases ha : allowed s e = true
  · rw [step_of_allowed _ _ ha] at h
    cases e with
    | setBudget q b =>
      by_cases hq : p = q
      · exact ⟨b, by rw [hq]⟩
      · simp only [exec] at h; exact (h (Function.update_of_ne hq b s.budget)).elim
    | register n q => exact absurd rfl h
    | request n a => cases hl : s.link n <;> simp [exec, hl] at h
    | run n r w => cases ho : s.res r <;> simp [exec, ho] at h
    | close n r => cases ho : s.res r <;> simp [exec, ho] at h
  · rw [step_of_not _ _ ha] at h
    exact absurd rfl h

/-- (W5a) Consumption is monotone: along every sequence, each recorded reservation stays recorded
with at least the consumption it had. -/
theorem used_monotone (evs evs' : List Event) (i : ℕ) (o : Reservation)
    (ho : (runAll evs).res i = some o) :
    ∃ o', (runAll (evs ++ evs')).res i = some o' ∧ o.used ≤ o'.used := by
  rw [runAll_append]
  obtain ⟨o', h1, h2, -⟩ := runFrom_res_some i evs' _ o (inv_runAll evs) ho
  exact ⟨o', h1, h2⟩

/-- (W5b) Each party's total consumption never falls along any sequence. -/
theorem consumed_monotone (evs evs' : List Event) (p : ℕ) :
    consumed (runAll evs) p ≤ consumed (runAll (evs ++ evs')) p := by
  rw [runAll_append]
  suffices ∀ (t : State) (l : List Event), Inv t → consumed (runAll evs) p ≤ consumed t p →
      consumed (runAll evs) p ≤ consumed (runFrom t l) p from
    this _ evs' (inv_runAll evs) le_rfl
  intro t l
  induction l generalizing t with
  | nil => intro _ h; exact h
  | cons e rest ih =>
    intro ht h
    exact ih (step t e) (step_keeps_inv t e ht) (le_trans h (consumed_step t ht e p))

/-- (W5c) A closed reservation stays closed, and exactly as it was, whatever events follow. -/
theorem closed_stays_closed (evs evs' : List Event) (i : ℕ) (o : Reservation)
    (ho : (runAll evs).res i = some o) (hc : o.status = .closed) :
    (runAll (evs ++ evs')).res i = some o := by
  rw [runAll_append]
  obtain ⟨o', h1, -, h3⟩ := runFrom_res_some i evs' _ o (inv_runAll evs) ho
  rw [h1, h3 hc]

/-- (W6) An instance with two parties. The registry links name 10 to party 0 and name 11 to party 1;
the desk gives them budgets 10 and 5. Party 0 reserves 6 (reservation 0) and party 1 reserves 5
(reservation 1); party 1's further request of 1 is refused (over budget). Party 0 runs a step of 4;
its step of 3 is refused (4 + 3 > 6, an overrun); name 11 is refused a step from, and the close of,
party 0's reservation. Party 1 runs a step of 5. Party 0 closes reservation 0, returning 2, after which
a step from it is refused, and its new request of 6 is accepted (4 + 6 = 10). The desk is refused a
budget of 9 for party 0, below its commitments, and a request from name 12, which the registry never
linked, is refused. -/
def instanceEvents : List Event :=
  [.register 10 0, .register 11 1, .setBudget 0 10, .setBudget 1 5, .request 10 6, .request 11 5,
    .request 11 1, .run 10 0 4, .run 10 0 3, .run 11 0 1, .run 11 1 5, .close 11 0, .close 10 0,
    .run 10 0 1, .request 10 6, .setBudget 0 9, .request 12 1]

/-- (W6a) Which events of the instance are accepted, in order. -/
theorem instance_accepted :
    (List.range instanceEvents.length).map
        (fun k => allowed (runAll (instanceEvents.take k)) (instanceEvents.getD k (.register 0 0))) =
      [true, true, true, true, true, true, false, true, false, false, true, false, true, false, true,
        false, false] := by
  decide

/-- (W6b) The end state of the instance: two executed steps in the log; reservation 0 closed with 4
of 6 consumed, reservation 1 live and used up, reservation 2 live and untouched; party 0 has 6
outstanding and 4 consumed against a budget of 10, party 1 nothing outstanding and 5 consumed against
5. -/
theorem instance_end :
    (runAll instanceEvents).log = [(0, 0, 4), (1, 1, 5)] ∧
      (runAll instanceEvents).res 0 = some ⟨0, 6, 4, .closed⟩ ∧
      (runAll instanceEvents).res 1 = some ⟨1, 5, 5, .live⟩ ∧
      (runAll instanceEvents).res 2 = some ⟨0, 6, 0, .live⟩ ∧
      (runAll instanceEvents).nextRes = 3 ∧
      outstanding (runAll instanceEvents) 0 = 6 ∧ consumed (runAll instanceEvents) 0 = 4 ∧
      (runAll instanceEvents).budget 0 = 10 ∧
      outstanding (runAll instanceEvents) 1 = 0 ∧ consumed (runAll instanceEvents) 1 = 5 ∧
      (runAll instanceEvents).budget 1 = 5 := by
  decide

end AfS.WorkCap
