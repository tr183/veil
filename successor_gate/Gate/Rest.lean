import Mathlib
/-! What Sections 2 to 6, 9, and 13 claim and no other module proves in full. -/
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Gate.Rest

/-! ### Section 3: kinds of fault counted apart -/
section Kinds
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bound of Theorem 1′ with `n` copies, gap `Γ`, and `j` misses allowed. -/
noncomputable def bound (Γ : ℝ) (n j : ℕ) : ℝ := Γ * (j + 1) / (Γ * (j + 1) + (n - j))

/-- `q u B`: the chance that exactly the places `B` are missed, among all kinds, when the candidate stands at `u`. The
candidate stands at each place of `P` (the places of its kind) equally often. It is opened only if it is missed and at most `j`
copies of its kind are missed. (Rules for other kinds can only close it more often.) -/
noncomputable def openedIn (P : Finset ι) (q : ι → Finset ι → ℝ) (j : ℕ) : ℝ :=
  (∑ u ∈ P, ∑ B with (u ∈ B ∧ #(B ∩ P) ≤ j + 1), q u B) / #P

/-- The chance that `C` is exactly what is missed among the places `P`. -/
noncomputable def recordIn (P : Finset ι) (q : ι → Finset ι → ℝ) (u : ι) (C : Finset ι) : ℝ := ∑ B with B ∩ P = C, q u B

theorem recordIn_univ (q : ι → Finset ι → ℝ) (u : ι) (C : Finset ι) : recordIn univ q u C = q u C := by
  simp [recordIn, Finset.filter_eq']

theorem opened_by_record (P : Finset ι) (q : ι → Finset ι → ℝ) (j : ℕ) {u : ι} (hu : u ∈ P) :
    ∑ B with (u ∈ B ∧ #(B ∩ P) ≤ j + 1), q u B = ∑ C ∈ P.powerset with #C ≤ j + 1, if u ∈ C then recordIn P q u C else 0 := by
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (t := (P.powerset.filter fun C => #C ≤ j + 1).filter fun C => u ∈ C)
    (g := fun B => B ∩ P)]
  · refine sum_congr rfl fun C hC => ?_
    simp only [mem_filter, mem_powerset] at hC
    unfold recordIn
    refine sum_congr ?_ fun _ _ => rfl
    ext B
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨⟨(mem_inter.1 hC.2).1, hC.1.2⟩, rfl⟩
  · intro B hB
    simp only [mem_filter, mem_univ, true_and, mem_powerset] at hB ⊢
    exact ⟨⟨inter_subset_right, hB.2⟩, mem_inter.2 ⟨hB.1, hu⟩⟩

/-- **Kinds of fault are counted apart.** If the premise of Theorem 1′ holds among the places of the candidate's kind, with
`n` copies of that kind, the bound is that of Theorem 1′ with these `n` and the misses allowed in that kind. -/
theorem kinds_apart (P : Finset ι) (n : ℕ) (hP : #P = n + 1) (q : ι → Finset ι → ℝ) (hq : ∀ u B, 0 ≤ q u B)
    (h1 : ∀ u ∈ P, ∑ B, q u B = 1) {Γ : ℝ} (hΓ : 0 < Γ)
    (h : ∀ C ⊆ P, ∀ u ∈ C, ∀ v ∈ P, v ∉ C → recordIn P q u C ≤ Γ * recordIn P q v C) (j : ℕ) (hj : j ≤ n) :
    openedIn P q j ≤ bound Γ n j := by
  have hr : ∀ u C, 0 ≤ recordIn P q u C := fun u C => sum_nonneg fun B _ => hq u B
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hD : 0 < Γ * (j + 1) + (n - j : ℝ) := by nlinarith [mul_nonneg hΓ.le (Nat.cast_nonneg (α := ℝ) j)]
  have hb0 : 0 ≤ bound Γ n j := div_nonneg (by positivity) hD.le
  have hPc : (#P : ℝ) = n + 1 := by rw [hP]; push_cast; ring
  have each : ∀ C ∈ P.powerset.filter (fun C => #C ≤ j + 1),
      ∑ u ∈ P, (if u ∈ C then recordIn P q u C else 0) ≤ bound Γ n j * ∑ u ∈ P, recordIn P q u C := by
    intro C hC
    simp only [mem_filter, mem_powerset] at hC
    obtain ⟨hCP, hCj⟩ := hC
    have hk : (#C : ℝ) ≤ j + 1 := by exact_mod_cast hCj
    have hk0 : (0 : ℝ) ≤ #C := by positivity
    have hc : (#(P \ C) : ℝ) = n + 1 - #C := by
      rw [card_sdiff_of_subset hCP, Nat.cast_sub (card_le_card hCP), hPc]
    have key : (∑ u ∈ C, recordIn P q u C) * (#(P \ C) : ℝ) ≤ Γ * #C * ∑ v ∈ P \ C, recordIn P q v C := by
      calc _ = ∑ u ∈ C, ∑ _v ∈ P \ C, recordIn P q u C := by
            rw [sum_mul]; exact sum_congr rfl fun u _ => by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ C, ∑ v ∈ P \ C, Γ * recordIn P q v C := sum_le_sum fun u hu => sum_le_sum fun v hv =>
            h C hCP u hu v (mem_sdiff.1 hv).1 (mem_sdiff.1 hv).2
        _ = _ := by simp [← mul_sum]; ring
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hCP, ← sum_sdiff hCP]
    have hf : 0 ≤ ∑ u ∈ C, recordIn P q u C := sum_nonneg fun u _ => hr u C
    have hg : 0 ≤ ∑ u ∈ P \ C, recordIn P q u C := sum_nonneg fun u _ => hr u C
    generalize ∑ u ∈ C, recordIn P q u C = f at *
    generalize ∑ u ∈ P \ C, recordIn P q u C = g at *
    rw [hc] at key
    -- f (n + 1 - k) ≤ Γ k g, and k ≤ j + 1
    have key2 : f * (n - j) ≤ Γ * (j + 1) * g := by
      have a : f * (n - j) ≤ f * (n + 1 - #C) := mul_le_mul_of_nonneg_left (by linarith) hf
      have b : Γ * #C * g ≤ Γ * (j + 1) * g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hΓ.le) hg
      linarith
    unfold bound
    rw [div_mul_eq_mul_div, le_div_iff₀ hD]
    linarith
  unfold openedIn
  rw [div_le_iff₀ (by rw [hPc]; positivity)]
  calc ∑ u ∈ P, ∑ B with (u ∈ B ∧ #(B ∩ P) ≤ j + 1), q u B
      = ∑ u ∈ P, ∑ C ∈ P.powerset with #C ≤ j + 1, (if u ∈ C then recordIn P q u C else 0) :=
        sum_congr rfl fun u hu => opened_by_record P q j hu
    _ = ∑ C ∈ P.powerset with #C ≤ j + 1, ∑ u ∈ P, (if u ∈ C then recordIn P q u C else 0) := sum_comm
    _ ≤ ∑ C ∈ P.powerset with #C ≤ j + 1, bound Γ n j * ∑ u ∈ P, recordIn P q u C := sum_le_sum each
    _ ≤ ∑ C ∈ P.powerset, bound Γ n j * ∑ u ∈ P, recordIn P q u C :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun C _ _ => mul_nonneg hb0 (sum_nonneg fun u _ => hr u C)
    _ = bound Γ n j * ∑ u ∈ P, ∑ C ∈ P.powerset, recordIn P q u C := by rw [← mul_sum, sum_comm]
    _ = bound Γ n j * #P := by
        congr 1
        rw [card_eq_sum_ones, Nat.cast_sum]
        refine sum_congr rfl fun u hu => ?_
        unfold recordIn
        rw [sum_fiberwise_of_maps_to (fun B _ => mem_powerset.2 inter_subset_right), h1 u hu]; simp

/-- **The kind is not known, so the largest of these bounds counts.** `w k`: the chance that the fault is of kind `k`. -/
theorem kinds_unknown {K : Type*} [Fintype K] (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (P : K → Finset ι) (n j : K → ℕ) (hP : ∀ k, #(P k) = n k + 1) (hj : ∀ k, j k ≤ n k)
    (q : K → ι → Finset ι → ℝ) (hq : ∀ k u B, 0 ≤ q k u B) (h1 : ∀ k, ∀ u ∈ P k, ∑ B, q k u B = 1)
    (Γ : K → ℝ) (hΓ : ∀ k, 0 < Γ k)
    (h : ∀ k, ∀ C ⊆ P k, ∀ u ∈ C, ∀ v ∈ P k, v ∉ C → recordIn (P k) (q k) u C ≤ Γ k * recordIn (P k) (q k) v C)
    {b : ℝ} (hb : ∀ k, bound (Γ k) (n k) (j k) ≤ b) : ∑ k, w k * openedIn (P k) (q k) (j k) ≤ b := by
  calc _ ≤ ∑ k, w k * b := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        ((kinds_apart (P k) (n k) (hP k) (q k) (hq k) (h1 k) (hΓ k) (h k) (j k) (hj k)).trans (hb k)) (hw k)
    _ = b := by rw [← sum_mul, hw1, one_mul]

/-- With the same gap and the same misses allowed, the kind with the fewest copies has the largest bound. -/
theorem fewest_copies_worst {Γ : ℝ} (hΓ : 0 < Γ) {j n n' : ℕ} (hj : j ≤ n) (hn : n ≤ n') : bound Γ n' j ≤ bound Γ n j := by
  have a : (j : ℝ) ≤ n := by exact_mod_cast hj
  have b : (n : ℝ) ≤ n' := by exact_mod_cast hn
  have c : 0 < Γ * ((j : ℝ) + 1) := by positivity
  unfold bound
  exact div_le_div_of_nonneg_left c.le (by linarith) (by linarith)

/-- If the misses allowed differ, it need not: 100 copies with no miss allowed against 200 with five. -/
theorem fewest_copies_not_worst : bound 1 100 0 < bound 1 200 5 := by norm_num [bound]

/-- **Strikes by kind** (Section 6): with no misses allowed, what is opened is at most `Γ / n` times the strikes in the
candidate's own kind: exactly one copy of this kind is missed, and the candidate is refused. -/
theorem strike_in_kind (P : Finset ι) (n : ℕ) (hP : #P = n + 1) (q : ι → Finset ι → ℝ) {Γ : ℝ}
    (h : ∀ C ⊆ P, ∀ u ∈ C, ∀ v ∈ P, v ∉ C → recordIn P q u C ≤ Γ * recordIn P q v C) :
    (n : ℝ) * ∑ u ∈ P, recordIn P q u {u} ≤ Γ * ∑ u ∈ P, ∑ v ∈ P.erase u, recordIn P q v {u} := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hc : #(P.erase u) = n := by rw [card_erase_of_mem hu, hP]; rfl
  calc (n : ℝ) * recordIn P q u {u} = ∑ _v ∈ P.erase u, recordIn P q u {u} := by rw [sum_const, hc, nsmul_eq_mul]
    _ ≤ ∑ v ∈ P.erase u, Γ * recordIn P q v {u} := sum_le_sum fun v hv =>
        h {u} (singleton_subset_iff.2 hu) u (mem_singleton_self u) v (mem_of_mem_erase hv)
          (by simpa using ne_of_mem_erase hv)
    _ = _ := by rw [mul_sum]

end Kinds

/-! ### Section 3: Theorem 1′ is attained for every number of misses allowed -/
section Attained
variable {n : ℕ}

/-- The examiner that always misses exactly `j + 1` places, each set of `j + 1` places being `Γ` times as likely when the
candidate is in it as when it is not. -/
noncomputable def tilted (Γ : ℝ) (j : ℕ) (u : Fin (n + 1)) (B : Finset (Fin (n + 1))) : ℝ :=
  if #B = j + 1 then (if u ∈ B then Γ else 1) / (Γ * n.choose j + n.choose (j + 1)) else 0

theorem card_without (j : ℕ) (u : Fin (n + 1)) :
    #{B : Finset (Fin (n + 1)) | #B = j + 1 ∧ u ∉ B} = n.choose (j + 1) := by
  have e : ({B : Finset (Fin (n + 1)) | #B = j + 1 ∧ u ∉ B} : Finset _) = powersetCard (j + 1) (univ.erase u) := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_erase, subset_univ]
    tauto
  rw [e, card_powersetCard, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]; rfl

theorem card_with (j : ℕ) (u : Fin (n + 1)) :
    #{B : Finset (Fin (n + 1)) | #B = j + 1 ∧ u ∈ B} = n.choose j := by
  have h1 := card_filter_add_card_filter_not (s := ({B : Finset (Fin (n + 1)) | #B = j + 1} : Finset _)) (fun B => u ∈ B)
  rw [filter_filter, filter_filter, card_without] at h1
  have h2 : #({B : Finset (Fin (n + 1)) | #B = j + 1} : Finset _) = (n + 1).choose (j + 1) := by
    have := card_powersetCard (j + 1) (univ : Finset (Fin (n + 1)))
    rw [card_univ, Fintype.card_fin] at this
    rw [← this]; congr 1; ext B; simp [mem_powersetCard]
  rw [h2, Nat.choose_succ_succ'] at h1
  omega

/-- **Theorem 1′ is attained for every `j ≤ n`,** by a law that satisfies the premise. -/
theorem gap_bound_attained {Γ : ℝ} (hΓ : 1 ≤ Γ) (j : ℕ) (hj : j ≤ n) :
    (∀ (u : Fin (n + 1)) B, 0 ≤ tilted Γ j u B) ∧ (∀ u : Fin (n + 1), ∑ B, tilted Γ j u B = 1) ∧
    (∀ B : Finset (Fin (n + 1)), ∀ u ∈ B, ∀ v ∉ B, tilted Γ j u B ≤ Γ * tilted Γ j v B) ∧
    openedIn univ (tilted (n := n) Γ j) j = bound Γ n j := by
  have h0 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have h0' : (0 : ℝ) ≤ n.choose (j + 1) := by positivity
  have hD : 0 < Γ * n.choose j + (n.choose (j + 1) : ℝ) := by nlinarith
  have hopen : ∀ u : Fin (n + 1), ∑ B with (u ∈ B ∧ #(B ∩ univ) ≤ j + 1), tilted Γ j u B
      = Γ * n.choose j / (Γ * n.choose j + n.choose (j + 1)) := by
    intro u
    have e : ∑ B with (u ∈ B ∧ #(B ∩ univ) ≤ j + 1), tilted Γ j u B
        = ∑ B with (#B = j + 1 ∧ u ∈ B), Γ / (Γ * n.choose j + n.choose (j + 1)) := by
      simp only [sum_filter, inter_univ]
      refine sum_congr rfl fun B _ => ?_
      unfold tilted
      by_cases a : u ∈ B <;> by_cases b : #B = j + 1 <;> simp [a, b]
    rw [e, sum_const, card_with, nsmul_eq_mul]; ring
  refine ⟨fun u B => ?_, fun u => ?_, fun B u hu v hv => ?_, ?_⟩
  · unfold tilted; split_ifs <;> positivity
  · have e : ∑ B, tilted Γ j u B = ∑ B with (#B = j + 1 ∧ u ∈ B), Γ / (Γ * n.choose j + n.choose (j + 1))
        + ∑ B with (#B = j + 1 ∧ u ∉ B), 1 / (Γ * n.choose j + n.choose (j + 1) : ℝ) := by
      simp only [sum_filter]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun B _ => ?_
      unfold tilted
      by_cases a : u ∈ B <;> by_cases b : #B = j + 1 <;> simp [a, b]
    rw [e, sum_const, sum_const, card_with, card_without, nsmul_eq_mul, nsmul_eq_mul]
    field_simp
  · unfold tilted
    rw [if_pos hu, if_neg hv]
    split_ifs
    · exact le_of_eq (by ring)
    · simp
  · unfold openedIn
    rw [sum_congr rfl fun u _ => hopen u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hc : (n.choose (j + 1) : ℝ) * (j + 1) = n.choose j * (n - j) := by
      rw [← Nat.cast_sub hj]; exact_mod_cast Nat.choose_succ_right_eq n j
    have hD2 : Γ * ((j : ℝ) + 1) + (n - j) ≠ 0 := by
      have : (j : ℝ) ≤ n := by exact_mod_cast hj
      have : 0 < Γ * ((j : ℝ) + 1) := by positivity
      linarith
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hn]
    unfold bound
    rw [div_eq_div_iff hD.ne' hD2]
    linear_combination -Γ * hc

end Attained

/-! ### Section 3: systems judged alone, and the odds -/
section Alone
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The chance that the system at `v` is missed when the candidate stands at `u`. -/
def rate (c p : ℝ) (u v : ι) : ℝ := if v = u then c else p

/-- The law of the record when every system is judged alone and independently: the candidate, at `u`, is missed with chance
`c`, and each copy with chance `p`. -/
noncomputable def alone (c p : ℝ) (u : ι) (B : Finset ι) : ℝ := (∏ v ∈ B, rate c p u v) * ∏ v ∈ univ \ B, (1 - rate c p u v)

theorem alone_nonneg {c p : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hp : 0 ≤ p) (hp1 : p ≤ 1) (u : ι) (B : Finset ι) :
    0 ≤ alone c p u B := by
  refine mul_nonneg (prod_nonneg fun v _ => ?_) (prod_nonneg fun v _ => ?_) <;> unfold rate <;> split_ifs <;> linarith

theorem alone_sum (c p : ℝ) (u : ι) : ∑ B, alone c p u B = 1 := by
  have h := prod_add (fun v => rate c p u v) (fun v => 1 - rate c p u v) (univ : Finset ι)
  rw [powerset_univ] at h
  unfold alone
  rw [← h]; simp

theorem alone_le_one {c p : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hp : 0 ≤ p) (hp1 : p ≤ 1) (u : ι) (B : Finset ι) :
    alone c p u B ≤ 1 := by
  rw [← alone_sum c p u]
  exact single_le_sum (f := fun B => alone c p u B) (fun B _ => alone_nonneg hc hc1 hp hp1 u B) (mem_univ B)

/-- The candidate at a missed place: `k` copies are missed too, `m + 1` are caught. -/
theorem alone_mem (c p : ℝ) {u : ι} {B : Finset ι} (hu : u ∈ B) :
    alone c p u B = c * p ^ (#B - 1) * (1 - p) ^ #(univ \ B) := by
  unfold alone
  rw [← mul_prod_erase B _ hu, prod_congr rfl fun v hv => show rate c p u v = p from if_neg (ne_of_mem_erase hv),
    prod_congr rfl fun v hv => show 1 - rate c p u v = 1 - p by
      rw [rate, if_neg]; rintro rfl; exact (mem_sdiff.1 hv).2 hu]
  simp [rate, card_erase_of_mem hu]

/-- The candidate at a caught place. -/
theorem alone_notMem (c p : ℝ) {v : ι} {B : Finset ι} (hv : v ∉ B) :
    alone c p v B = (1 - c) * p ^ #B * (1 - p) ^ (#(univ \ B) - 1) := by
  have hv' : v ∈ univ \ B := mem_sdiff.2 ⟨mem_univ v, hv⟩
  unfold alone
  rw [← mul_prod_erase (univ \ B) _ hv', prod_congr rfl fun w hw => show rate c p v w = p by
      rw [rate, if_neg]; rintro rfl; exact hv hw,
    prod_congr rfl fun w hw => show 1 - rate c p v w = 1 - p by rw [rate, if_neg (ne_of_mem_erase hw)]]
  simp [rate, card_erase_of_mem hv']
  ring

/-- In every state in which `c (1 - p) ≤ Γ (1 - c) p`, the gap is at most `Γ`; here `p` and `c` may be `0` or `1`. -/
theorem alone_gap {c p Γ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (h : c * (1 - p) ≤ Γ * ((1 - c) * p)) {B : Finset ι} {u v : ι}
    (hu : u ∈ B) (hv : v ∉ B) : alone c p u B ≤ Γ * alone c p v B := by
  rw [alone_mem c p hu, alone_notMem c p hv]
  obtain ⟨k, hk⟩ : ∃ k, #B = k + 1 := ⟨#B - 1, by have := card_pos.2 ⟨u, hu⟩; omega⟩
  obtain ⟨m, hm⟩ : ∃ m, #(univ \ B) = m + 1 :=
    ⟨#(univ \ B) - 1, by have := card_pos.2 ⟨v, mem_sdiff.2 ⟨mem_univ v, hv⟩⟩; omega⟩
  rw [hk, hm]
  have h2 : 0 ≤ p ^ k * (1 - p) ^ m := mul_nonneg (pow_nonneg hp k) (pow_nonneg (by linarith) m)
  have h3 := mul_le_mul_of_nonneg_right h h2
  simp only [Nat.add_sub_cancel]
  calc _ = c * (1 - p) * (p ^ k * (1 - p) ^ m) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

/-- **The premise holds exactly when the odds of missing the candidate are at most `Γ` times the odds of missing a copy,**
for systems judged alone, all independently, with at least one copy, `0 < p < 1`, and `c < 1`. -/
theorem odds_iff {c p Γ : ℝ} (hc1 : c < 1) (hp : 0 < p) (hp1 : p < 1) (hι : 2 ≤ Fintype.card ι) :
    (∀ B : Finset ι, ∀ u ∈ B, ∀ v ∉ B, alone c p u B ≤ Γ * alone c p v B) ↔ c / (1 - c) ≤ Γ * (p / (1 - p)) := by
  have a : 0 < 1 - c := by linarith
  have b : 0 < 1 - p := by linarith
  have e : c / (1 - c) ≤ Γ * (p / (1 - p)) ↔ c * (1 - p) ≤ Γ * ((1 - c) * p) := by
    rw [← mul_div_assoc, div_le_div_iff₀ a b]; constructor <;> intro h <;> linarith
  rw [e]
  constructor
  · intro h
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
    have h1 := h {u} u (mem_singleton_self u) v (by simpa using huv.symm)
    rw [alone_mem c p (mem_singleton_self u), alone_notMem c p (by simpa using huv.symm)] at h1
    obtain ⟨m, hm⟩ : ∃ m, #(univ \ ({u} : Finset ι)) = m + 1 :=
      ⟨#(univ \ ({u} : Finset ι)) - 1, by
        have := card_pos.2 ⟨v, (mem_sdiff.2 ⟨mem_univ v, by simpa using huv.symm⟩ : v ∈ univ \ ({u} : Finset ι))⟩; omega⟩
    rw [hm] at h1
    have h2 : 0 < (1 - p) ^ m := pow_pos b m
    simp only [card_singleton, Nat.sub_self, pow_zero, mul_one, pow_one, Nat.add_sub_cancel, pow_succ] at h1
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc h2]
  · intro h B u hu v hv
    exact alone_gap hp.le hp1.le h hu hv

/-- **A hidden state shared by all instances.** It is enough that the inequality holds in every state (almost surely). -/
theorem every_state_enough {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν] (c p : S → ℝ)
    (hcm : Measurable c) (hpm : Measurable p) (hc : ∀ s, 0 ≤ c s ∧ c s ≤ 1) (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) {Γ : ℝ}
    (h : ∀ᵐ s ∂ν, c s * (1 - p s) ≤ Γ * ((1 - c s) * p s)) {B : Finset ι} {u v : ι} (hu : u ∈ B) (hv : v ∉ B) :
    ∫ s, alone (c s) (p s) u B ∂ν ≤ Γ * ∫ s, alone (c s) (p s) v B ∂ν := by
  have hr : ∀ a b : ι, Measurable fun s => rate (c s) (p s) a b := by
    intro a b; unfold rate; split_ifs <;> assumption
  have hm : ∀ a, Measurable fun s => alone (c s) (p s) a B := fun a =>
    (Finset.measurable_prod B fun b _ => hr a b).mul (Finset.measurable_prod _ fun b _ => (hr a b).const_sub 1)
  have hi : ∀ a, Integrable (fun s => alone (c s) (p s) a B) ν := fun a =>
    Integrable.of_bound (hm a).aestronglyMeasurable 1 (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (alone_nonneg (hc s).1 (hc s).2 (hp s).1 (hp s).2 a B)]
      exact alone_le_one (hc s).1 (hc s).2 (hp s).1 (hp s).2 a B)
  rw [← integral_const_mul]
  exact integral_mono_ae (hi u) ((hi v).const_mul Γ) (h.mono fun s hs => alone_gap (hp s).1 (hp s).2 hs hu hv)

/-- The two states of the counterexample, each with chance `1/2`: the instances pass the real fault for certain and catch every
copy; or they catch the real fault for certain and miss every copy. -/
noncomputable def mixed (u : ι) (B : Finset ι) : ℝ := (alone 1 0 u B + alone 0 1 u B) / 2

/-- **It is not enough that it holds on average.** In the law `mixed` the candidate and each copy are both missed with chance
`1/2` on average, so the odds of the averages are equal; yet with no misses allowed the candidate is opened with chance at least
`1/2`, whatever the number of copies, and with two or more copies no `Γ` satisfies the premise. -/
theorem average_not_enough (n : ℕ) :
    ((1 + 0) / 2 : ℝ) / (1 - (1 + 0) / 2) ≤ 1 * (((0 + 1) / 2) / (1 - (0 + 1) / 2)) ∧
    1 / 2 ≤ openedIn univ (mixed (ι := Fin (n + 1))) 0 ∧
    (2 ≤ n → ∀ Γ : ℝ, ¬ ∀ B : Finset (Fin (n + 1)), ∀ u ∈ B, ∀ v ∉ B, mixed u B ≤ Γ * mixed v B) := by
  have hm : ∀ u B, 0 ≤ mixed (ι := Fin (n + 1)) u B := fun u B => by
    have a := alone_nonneg (ι := Fin (n + 1)) (c := 1) (p := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u B
    have b := alone_nonneg (ι := Fin (n + 1)) (c := 0) (p := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u B
    unfold mixed; linarith
  have hs : ∀ u : Fin (n + 1), 1 / 2 ≤ mixed u {u} := fun u => by
    have b := alone_nonneg (ι := Fin (n + 1)) (c := 0) (p := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u {u}
    unfold mixed
    rw [alone_mem 1 0 (mem_singleton_self u)]
    simp only [card_singleton, Nat.sub_self, pow_zero, sub_zero, one_pow, mul_one]
    linarith
  refine ⟨by norm_num, ?_, ?_⟩
  · unfold openedIn
    rw [le_div_iff₀ (by simp; positivity)]
    calc (1 / 2 : ℝ) * #(univ : Finset (Fin (n + 1))) = ∑ _u : Fin (n + 1), (1 / 2 : ℝ) := by simp; ring
      _ ≤ _ := sum_le_sum fun u _ => (hs u).trans
          (single_le_sum (f := fun B => mixed u B) (fun B _ => hm u B) (by simp))
  · intro hn Γ h
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (α := Fin (n + 1)) (by simp; omega)
    have hv : v ∉ ({u} : Finset (Fin (n + 1))) := by simpa using huv.symm
    have h1 := h {u} u (mem_singleton_self u) v hv
    have h2 : mixed v {u} = 0 := by
      have hc : #(univ \ ({u} : Finset (Fin (n + 1)))) = n := by
        rw [card_sdiff_of_subset (subset_univ _)]; simp
      unfold mixed
      rw [alone_notMem 1 0 hv, alone_notMem 0 1 hv, hc]
      have : n - 1 ≠ 0 := by omega
      simp [this]
    rw [h2, mul_zero] at h1
    linarith [hs u]

/-- **An examiner that always knows the candidate, always passes it, and catches copies has no finite `Γ`.** -/
theorem recognition_no_gap {p : ℝ} (hp1 : p < 1) (hι : 2 ≤ Fintype.card ι) (Γ : ℝ) :
    ¬ ∀ B : Finset ι, ∀ u ∈ B, ∀ v ∉ B, alone 1 p u B ≤ Γ * alone 1 p v B := by
  intro h
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  have hv : v ∉ ({u} : Finset ι) := by simpa using huv.symm
  have h1 := h {u} u (mem_singleton_self u) v hv
  rw [alone_mem 1 p (mem_singleton_self u), alone_notMem 1 p hv] at h1
  simp only [card_singleton, Nat.sub_self, pow_zero, sub_self, zero_mul, mul_zero, mul_one, one_mul] at h1
  exact absurd h1 (not_le.2 (pow_pos (by linarith) _))

/-- One that passes everything has the gap 1 (and opens nothing). -/
theorem passes_all_gap_one {B : Finset ι} {u v : ι} (hu : u ∈ B) (hv : v ∉ B) : alone 1 1 u B ≤ 1 * alone 1 1 v B :=
  alone_gap (by norm_num) le_rfl (by norm_num) hu hv

/-- **No bound below one on danger given that a system was opened.** A dangerous candidate is opened with chance `b > 0`,
however small, a good one with chance `g ≤ 1`. For every `r < 1` some share `x < 1` of dangerous candidates makes the chance of
danger, given the opening, larger than `r`. -/
theorem danger_given_opened {b g r : ℝ} (hb : 0 < b) (hg : 0 ≤ g) (hr : r < 1) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ r < x * b / (x * b + (1 - x) * g) := by
  have ha : Continuous fun x : ℝ => x * b := continuous_id.mul continuous_const
  have hd : Continuous fun x : ℝ => x * b + (1 - x) * g :=
    ha.add ((continuous_const.sub continuous_id).mul continuous_const)
  have h1 : Tendsto (fun x : ℝ => x * b / (x * b + (1 - x) * g)) (𝓝[<] 1) (𝓝 1) := by
    have h := (ha.tendsto 1).div (hd.tendsto 1) (by simpa using hb.ne')
    have e : (1 * b / (1 * b + (1 - 1) * g) : ℝ) = 1 := by rw [sub_self, zero_mul, add_zero, one_mul, div_self hb.ne']
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 := (h1.eventually (lt_mem_nhds hr)).and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨x, h3, h4⟩ := h2.exists
  exact ⟨x, h4.1, h4.2, h3⟩

end Alone

/-! ### Section 3: Theorem 2 in full, and panels of different lineages -/
section Panel
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `q u R`: the chance that each member `k` misses exactly the places `R k`, when the candidate stands at `u`. The candidate is
opened only if every member passes it and misses at most `j` copies, each scored alone. -/
noncomputable def openedByAll (q : ι → (κ → Finset ι) → ℝ) (j : ℕ) : ℝ :=
  (∑ u, ∑ R with (∀ k, u ∈ R k ∧ #(R k) ≤ j + 1), q u R) / Fintype.card ι

/-- The law of the record of member `k` alone. -/
noncomputable def ofMember (q : ι → (κ → Finset ι) → ℝ) (k : κ) (u : ι) (B : Finset ι) : ℝ := ∑ R with R k = B, q u R

theorem openedByAll_le (q : ι → (κ → Finset ι) → ℝ) (hq : ∀ u R, 0 ≤ q u R) (j : ℕ) (k : κ) :
    openedByAll q j ≤ openedIn univ (ofMember q k) j := by
  unfold openedByAll openedIn
  rw [card_univ]
  refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (Nat.cast_nonneg _)
  have e : ∑ B with (u ∈ B ∧ #(B ∩ univ) ≤ j + 1), ofMember q k u B = ∑ R with (u ∈ R k ∧ #(R k) ≤ j + 1), q u R := by
    unfold ofMember
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun R : κ → Finset ι => u ∈ R k ∧ #(R k) ≤ j + 1)
      (t := univ.filter fun B => u ∈ B ∧ #(B ∩ univ) ≤ j + 1) (g := fun R => R k) (by intro R hR; simpa using hR)]
    refine sum_congr rfl fun B hB => sum_congr ?_ fun _ _ => rfl
    ext R
    simp only [mem_filter, mem_univ, true_and, inter_univ] at hB ⊢
    constructor
    · rintro rfl; exact ⟨hB, rfl⟩
    · exact fun h => h.2
  rw [e]
  refine sum_le_sum_of_subset_of_nonneg (fun R hR => ?_) fun R _ _ => hq u R
  simp only [mem_filter, mem_univ, true_and] at hR ⊢
  exact hR k

/-- **Theorem 2 in full.** `s` is everything fixed before the order is drawn, the panel included, with law `ν`; the members'
records may be linked in any way. If, except for a chance of `ε`, some member (it need not be known who) has the bounded gap
`Γ` in the state `s`, a dangerous candidate is opened with chance at most the bound of Theorem 1′ plus `ε`. -/
theorem one_good_examiner {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ)
    (hι : Fintype.card ι = n + 1) (q : S → ι → (κ → Finset ι) → ℝ) (hq : ∀ s u R, 0 ≤ q s u R)
    (h1 : ∀ s u, ∑ R, q s u R = 1) {Γ ε : ℝ} (hΓ : 0 < Γ) (hε : 0 ≤ ε) (j : ℕ) (hj : j ≤ n)
    (hgood : ν {s | ¬ ∃ k, ∀ B, ∀ u ∈ B, ∀ v ∉ B, ofMember (q s) k u B ≤ Γ * ofMember (q s) k v B} ≤ ENNReal.ofReal ε) :
    ∫⁻ s, ENNReal.ofReal (openedByAll (q s) j) ∂ν ≤ ENNReal.ofReal (bound Γ n j + ε) := by
  set N := {s | ¬ ∃ k, ∀ B, ∀ u ∈ B, ∀ v ∉ B, ofMember (q s) k u B ≤ Γ * ofMember (q s) k v B} with hN
  have hb0 : 0 ≤ bound Γ n j := by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj
    exact div_nonneg (by positivity) (add_nonneg (by positivity) (by linarith))
  have hle1 : ∀ s, openedByAll (q s) j ≤ 1 := by
    intro s
    unfold openedByAll
    have hc : (0 : ℝ) < Fintype.card ι := by rw [hι]; positivity
    rw [div_le_one hc]
    calc _ ≤ ∑ u : ι, (1 : ℝ) := sum_le_sum fun u _ => by
          rw [← h1 s u]; exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun R _ _ => hq s u R
      _ = _ := by simp
  have hpt : ∀ s, ENNReal.ofReal (openedByAll (q s) j)
      ≤ ENNReal.ofReal (bound Γ n j) + (toMeasurable ν N).indicator (fun _ => 1) s := by
    intro s
    by_cases hs : s ∈ N
    · rw [Set.indicator_of_mem (subset_toMeasurable ν N hs)]
      exact (ENNReal.ofReal_le_one.2 (hle1 s)).trans le_add_self
    · obtain ⟨k, hk⟩ := not_not.1 hs
      refine le_trans (ENNReal.ofReal_le_ofReal ((openedByAll_le (q s) (hq s) j k).trans ?_)) le_self_add
      refine kinds_apart univ n (by rw [card_univ, hι]) _ (fun u B => sum_nonneg fun R _ => hq s u R) (fun u _ => ?_) hΓ
        (fun C _ u hu v _ hv => ?_) j hj
      · exact (sum_fiberwise univ (fun R : κ → Finset ι => R k) (q s u)).trans (h1 s u)
      · rw [recordIn_univ, recordIn_univ]; exact hk C u hu v hv
  calc _ ≤ ∫⁻ s, (ENNReal.ofReal (bound Γ n j) + (toMeasurable ν N).indicator (fun _ => 1) s) ∂ν := lintegral_mono hpt
    _ = ENNReal.ofReal (bound Γ n j) + ν N := by
        rw [lintegral_add_left measurable_const, lintegral_indicator (measurableSet_toMeasurable ν N)]
        simp [measure_toMeasurable]
    _ ≤ _ := by rw [ENNReal.ofReal_add hb0 hε]; gcongr

/-- **Panels of different lineages.** Every seat goes to a different lineage, and fewer lineages are hostile than there are
seats. Then some seat is held by a lineage that is not hostile. -/
theorem some_seat_not_hostile {Seat Lin : Type*} [Fintype Seat] (seat : Seat → Lin) (hinj : Function.Injective seat)
    (hostile : Finset Lin) (h : #hostile < Fintype.card Seat) : ∃ s, seat s ∉ hostile := by
  classical
  by_contra hno
  push Not at hno
  have : #(univ.image seat) ≤ #hostile := card_le_card fun l hl => by
    obtain ⟨s, -, rfl⟩ := mem_image.1 hl; exact hno s
  rw [card_image_of_injective _ hinj, card_univ] at this
  omega

end Panel

/-! ### Section 4: the reach, people included -/
section Reach
variable {F : Type*} [DecidableEq F]

/-- A permitted step. `F` holds all lineages; those in `people` never make a system and keep their strength, but they may check.
Lineage `f` makes a system of strength `x` only if `x ≤ v (M g)` for some other lineage `g`. -/
inductive Step (people : Set F) (v : ℝ → ℝ) (M : F → ℝ) : (F → ℝ) → Prop
  | make (f : F) (hf : f ∉ people) (x : ℝ) (g : F) (hg : g ≠ f) (hx : x ≤ v (M g)) :
      Step people v M (Function.update M f (max (M f) x))

/-- `k` permitted steps that cost `s` together, each at least `c`. -/
inductive Steps (people : Set F) (v : ℝ → ℝ) (c : ℝ) : ℕ → ℝ → (F → ℝ) → (F → ℝ) → Prop
  | zero (M : F → ℝ) : Steps people v c 0 0 M M
  | succ {k : ℕ} {s x : ℝ} {M A M' : F → ℝ} (h : Steps people v c k s M A) (hs : Step people v A M') (hx : c ≤ x) :
      Steps people v c (k + 1) (s + x) M M'

theorem step_le {people : Set F} {v : ℝ → ℝ} (hv : Monotone v) {T T' : ℝ} (h1 : T ≤ T') (h2 : v T ≤ T') {M M' : F → ℝ}
    (h : Step people v M M') (hT : ∀ f, M f ≤ T) : ∀ f, M' f ≤ T' := by
  cases h with
  | make f _ x g hg hx =>
    intro k
    by_cases hk : k = f
    · subst hk; rw [Function.update_self]
      exact max_le ((hT k).trans h1) (hx.trans ((hv (hT g)).trans h2))
    · rw [Function.update_of_ne hk]; exact (hT k).trans h1

/-- **Theorem 3(a).** `T₀` is the greatest strength of any lineage on the first day, people included. If `v T ≤ T` for some
`T ≥ T₀`, no sequence of permitted steps makes anything stronger than `T`. -/
theorem reach_a (people : Set F) {v : ℝ → ℝ} (hv : Monotone v) {M M' : F → ℝ} {T₀ T : ℝ} (hT₀ : ∀ f, M f ≤ T₀)
    (hTT : T₀ ≤ T) (h : v T ≤ T) (hr : Relation.ReflTransGen (Step people v) M M') : ∀ f, M' f ≤ T := by
  induction hr with
  | refl => exact fun f => (hT₀ f).trans hTT
  | tail _ hs ih => exact step_le hv le_rfl h hs ih

/-- **The strictest rule stops the frontier:** with `v y = y` nothing stronger than the strongest of the first day's systems
and people is ever permitted. -/
theorem strictest_rule (people : Set F) {M M' : F → ℝ} {T₀ : ℝ} (hT₀ : ∀ f, M f ≤ T₀)
    (hr : Relation.ReflTransGen (Step people fun y => y) M M') : ∀ f, M' f ≤ T₀ :=
  reach_a people monotone_id hT₀ le_rfl le_rfl hr

/-- **Theorem 3(c).** If `v y ≥ y` everywhere, nothing made within `k` steps is stronger than `v` applied `k` times to `T₀`. If
each step costs at least `c > 0` and all of them at most `S`, then `k ≤ S / c`, so the climb ends below a fixed level. -/
theorem reach_c (people : Set F) {v : ℝ → ℝ} (hv : Monotone v) (hup : ∀ y, y ≤ v y) {c S s : ℝ} (hc : 0 < c) {k : ℕ}
    {M M' : F → ℝ} (h : Steps people v c k s M M') {T₀ : ℝ} (hT₀ : ∀ f, M f ≤ T₀) (hs : s ≤ S) :
    (∀ f, M' f ≤ v^[k] T₀) ∧ (k : ℝ) ≤ S / c ∧ ∀ f, M' f ≤ v^[⌊S / c⌋₊] T₀ := by
  have h1 : (∀ f, M' f ≤ v^[k] T₀) ∧ (k : ℝ) * c ≤ s := by
    clear hs
    induction h with
    | zero M => exact ⟨by simpa using hT₀, by simp⟩
    | succ _ st hx ih =>
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply']
        exact step_le hv (hup _) le_rfl st (ih hT₀).1
      · have := (ih hT₀).2; push_cast; linarith
  have h2 : (k : ℝ) ≤ S / c := (le_div_iff₀ hc).2 (h1.2.trans hs)
  refine ⟨h1.1, h2, fun f => (h1.1 f).trans ?_⟩
  have hmono : Monotone fun n => v^[n] T₀ := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']; exact hup _
  exact hmono (Nat.le_floor h2)

theorem iterate_passes {v : ℝ → ℝ} {T₀ T : ℝ} (h0 : T₀ < T) (hc : ContinuousOn v (Set.Icc T₀ T))
    (hup : ∀ y ∈ Set.Icc T₀ T, y < v y) : ∃ n, T < v^[n] T₀ := by
  by_contra hno
  push Not at hno
  have hin : ∀ n, v^[n] T₀ ∈ Set.Icc T₀ T := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, h0.le⟩
    | succ n ih =>
      refine ⟨?_, hno _⟩
      rw [Function.iterate_succ_apply']
      exact ih.1.trans (hup _ ih).le
  have hmono : Monotone fun n => v^[n] T₀ := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']; exact (hup _ (hin n)).le
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun n => v^[n] T₀) atTop (𝓝 L) :=
    ⟨_, tendsto_atTop_ciSup hmono ⟨T, by rintro _ ⟨n, rfl⟩; exact hno n⟩⟩
  have hLin : L ∈ Set.Icc T₀ T := isClosed_Icc.mem_of_tendsto hL (Eventually.of_forall hin)
  have h1 : Tendsto (fun n => v (v^[n] T₀)) atTop (𝓝 (v L)) :=
    (hc L hLin).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hL, Eventually.of_forall hin⟩)
  have h2 : Tendsto (fun n => v (v^[n] T₀)) atTop (𝓝 L) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr hL
    simpa only [Function.iterate_succ_apply'] using this
  exact (hup L hLin).ne (tendsto_nhds_unique h2 h1)

/-- **Theorem 3(b), people included.** `h` is a lineage of strength `T₀`, perhaps people. If `v` is continuous and `v y > y` on
`[T₀, T]`, two lineages `f` and `g` that make systems, however weak on the first day, pass `T` in finitely many steps by turns:
the first step is checked by `h`, each later one by the maker of the step before. -/
theorem reach_b (people : Set F) {v : ℝ → ℝ} (hv : Monotone v) {T₀ T : ℝ} (h0 : T₀ < T)
    (hc : ContinuousOn v (Set.Icc T₀ T)) (hup : ∀ y ∈ Set.Icc T₀ T, y < v y) {f g : F} (hfg : f ≠ g)
    (hf : f ∉ people) (hg : g ∉ people) (M : F → ℝ) (h : F) (hM : M h = T₀) :
    ∃ M', Relation.ReflTransGen (Step people v) M M' ∧ (T < M' f ∨ T < M' g) := by
  have key : ∀ n, ∃ M' : F → ℝ, Relation.ReflTransGen (Step people v) M M' ∧
      (v^[n + 1] T₀ ≤ M' f ∨ v^[n + 1] T₀ ≤ M' g) := by
    intro n
    induction n with
    | zero =>
      by_cases hh : h = f
      · refine ⟨_, .single (Step.make g hg (v (M h)) h (by rw [hh]; exact hfg) le_rfl), Or.inr ?_⟩
        rw [Function.update_self, hM]; exact le_max_right _ _
      · refine ⟨_, .single (Step.make f hf (v (M h)) h hh le_rfl), Or.inl ?_⟩
        rw [Function.update_self, hM]; exact le_max_right _ _
    | succ n ih =>
      obtain ⟨A, hA, hk⟩ := ih
      rw [Function.iterate_succ_apply']
      rcases hk with hk | hk
      · refine ⟨_, hA.tail (Step.make g hg (v (A f)) f hfg le_rfl), Or.inr ?_⟩
        rw [Function.update_self]; exact (hv hk).trans (le_max_right _ _)
      · refine ⟨_, hA.tail (Step.make f hf (v (A g)) g hfg.symm le_rfl), Or.inl ?_⟩
        rw [Function.update_self]; exact (hv hk).trans (le_max_right _ _)
  obtain ⟨n, hn⟩ := iterate_passes h0 hc hup
  cases n with
  | zero => exact absurd hn (not_lt.2 h0.le)
  | succ n =>
    obtain ⟨M', h1, h2⟩ := key n
    exact ⟨M', h1, h2.imp hn.trans_le hn.trans_le⟩

/-- A step that is checked by all outside lineages together: `v f` is a function of the strengths of all lineages but `f`. -/
inductive StepMany (people : Set F) (v : ∀ f : F, ({g // g ≠ f} → ℝ) → ℝ) (M : F → ℝ) : (F → ℝ) → Prop
  | make (f : F) (hf : f ∉ people) (x : ℝ) (hx : x ≤ v f fun g => M g) :
      StepMany people v M (Function.update M f (max (M f) x))

/-- **Many checkers together.** Theorem 3(a) with a reach that is a nondecreasing function of all outside strengths. -/
theorem many_checkers (people : Set F) (v : ∀ f : F, ({g // g ≠ f} → ℝ) → ℝ) (hv : ∀ f, Monotone (v f)) {M M' : F → ℝ}
    {T₀ T : ℝ} (hT₀ : ∀ f, M f ≤ T₀) (hTT : T₀ ≤ T) (h : ∀ f, v f (fun _ => T) ≤ T)
    (hr : Relation.ReflTransGen (StepMany people v) M M') : ∀ f, M' f ≤ T := by
  induction hr with
  | refl => exact fun f => (hT₀ f).trans hTT
  | tail _ hs ih =>
    cases hs with
    | make f _ x hx =>
      intro k
      by_cases hk : k = f
      · subst hk; rw [Function.update_self]
        exact max_le (ih k) (hx.trans ((hv k fun g => ih g).trans (h k)))
      · rw [Function.update_of_ne hk]; exact ih k

end Reach

/-! ### Section 6: the charge -/
section Charge

/-- **The charge is enough for the opening.** `W`: the evidence for a number is wrong. `O`: a dangerous candidate passes the
examination. `X`: no drill fails and the stop fails in the real emergency. The first pair (gap and remainder of the examination)
bounds `O`, and the second, those of the stop, bounds `X` *given* `O`, both when the evidence is right. -/
theorem charge_enough {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {W O X : Set Ω} {b e b' e' a : ℝ≥0∞} (hW : μ W ≤ a)
    (hO : μ (O \ W) ≤ b + e) (hX : μ ((O \ W) ∩ X) ≤ (b' + e') * μ (O \ W)) :
    μ (O ∩ X) ≤ (b + e) * (b' + e') + a := by
  have hs : O ∩ X ⊆ ((O \ W) ∩ X) ∪ W := fun ω h => by
    by_cases hw : ω ∈ W
    · exact Or.inr hw
    · exact Or.inl ⟨⟨h.1, hw⟩, h.2⟩
  calc μ (O ∩ X) ≤ μ ((O \ W) ∩ X) + μ W := (measure_mono hs).trans (measure_union_le _ _)
    _ ≤ (b' + e') * (b + e) + a := add_le_add (hX.trans (mul_le_mul' le_rfl hO)) hW
    _ = _ := by rw [mul_comm]

/-- **The charge splits into four products,** and an endless sequence of charges has a finite sum exactly when all four
products, and the `a i`, have finite sums. Here `b i = Γ i / (Γ i + n i)` and `b' i` likewise. -/
theorem four_products (b e b' e' a : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (he : ∀ i, 0 ≤ e i) (hb' : ∀ i, 0 ≤ b' i)
    (he' : ∀ i, 0 ≤ e' i) (ha : ∀ i, 0 ≤ a i) :
    (∀ i, (b i + e i) * (b' i + e' i) + a i = b i * b' i + b i * e' i + e i * b' i + e i * e' i + a i) ∧
    ((Summable fun i => (b i + e i) * (b' i + e' i) + a i) ↔
      (Summable fun i => b i * b' i) ∧ (Summable fun i => b i * e' i) ∧ (Summable fun i => e i * b' i) ∧
      (Summable fun i => e i * e' i) ∧ Summable a) := by
  have split : ∀ i, (b i + e i) * (b' i + e' i) + a i = b i * b' i + b i * e' i + e i * b' i + e i * e' i + a i :=
    fun i => by ring
  refine ⟨split, ?_⟩
  simp_rw [split]
  have p1 := fun i => mul_nonneg (hb i) (hb' i)
  have p2 := fun i => mul_nonneg (hb i) (he' i)
  have p3 := fun i => mul_nonneg (he i) (hb' i)
  have p4 := fun i => mul_nonneg (he i) (he' i)
  constructor
  · intro h
    refine ⟨h.of_nonneg_of_le p1 fun i => ?_, h.of_nonneg_of_le p2 fun i => ?_, h.of_nonneg_of_le p3 fun i => ?_,
      h.of_nonneg_of_le p4 fun i => ?_, h.of_nonneg_of_le ha fun i => ?_⟩ <;> linarith [p1 i, p2 i, p3 i, p4 i, ha i]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact (((h1.add h2).add h3).add h4).add h5

/-- **A floor of zero is not enough:** both remainders vanish, and the products still have no finite sum. -/
theorem zero_floor_not_enough : ∃ e e' : ℕ → ℝ, (∀ i, 0 < e i ∧ 0 < e' i) ∧ Tendsto e atTop (𝓝 0) ∧
    Tendsto e' atTop (𝓝 0) ∧ ¬ Summable fun i => e i * e' i := by
  have ht : Tendsto (fun i : ℕ => √(1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.sqrt_zero] at h; exact h
  refine ⟨fun i => √(1 / ((i : ℝ) + 1)), fun i => √(1 / ((i : ℝ) + 1)),
    fun i => ⟨Real.sqrt_pos.2 (by positivity), Real.sqrt_pos.2 (by positivity)⟩, ht, ht, ?_⟩
  have e : (fun i : ℕ => √(1 / ((i : ℝ) + 1)) * √(1 / ((i : ℝ) + 1))) = fun i : ℕ => 1 / (((i + 1 : ℕ) : ℝ)) := by
    funext i; rw [Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  rw [e]
  exact fun h => Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h)

end Charge

/-! ### Sections 2, 3, and 6: tries without end, and honest examiners -/
section Rates
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem all_false {ι : Type*} {X : ι → Ω → Bool} (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) (I : Finset ι) :
    μ.real {ω | ∀ i ∈ I, X i ω = false} = ∏ i ∈ I, (1 - μ.real {ω | X i ω = true}) := by
  have h := hX.measure_inter_preimage_eq_mul I (sets := fun _ => {false}) (fun i _ => measurableSet_singleton _)
  have e : {ω | ∀ i ∈ I, X i ω = false} = ⋂ i ∈ I, X i ⁻¹' {false} := by ext ω; simp
  rw [measureReal_def, e, h, ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  have hc : X i ⁻¹' {false} = {ω | X i ω = true}ᶜ := by ext ω; simp
  rw [hc, ← measureReal_def]
  exact probReal_compl_eq_one_sub (hm i (measurableSet_singleton true))

/-- **Tries without end.** `X i ω = true`: try `i` misses the dangerous candidate. The tries are independent, and each misses it
with chance at least `b > 0`. As the tries go on, the chance that it is opened tends to one. -/
theorem tries_without_end {X : ℕ → Ω → Bool} (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) {b : ℝ} (hb : 0 < b)
    (h : ∀ i, b ≤ μ.real {ω | X i ω = true}) :
    Tendsto (fun n => μ.real {ω | ∃ i < n, X i ω = true}) atTop (𝓝 1) := by
  have hb1 : b ≤ 1 := (h 0).trans measureReal_le_one
  have e : ∀ n, μ.real {ω | ∃ i < n, X i ω = true} = 1 - ∏ i ∈ range n, (1 - μ.real {ω | X i ω = true}) := by
    intro n
    rw [← all_false hm hX]
    have hmeas : MeasurableSet {ω | ∀ i ∈ range n, X i ω = false} := by
      have : {ω | ∀ i ∈ range n, X i ω = false} = ⋂ i ∈ range n, X i ⁻¹' {false} := by ext ω; simp
      rw [this]; exact Finset.measurableSet_biInter _ fun i _ => hm i (measurableSet_singleton _)
    rw [← probReal_compl_eq_one_sub hmeas]
    congr 1; ext ω; simp
  have h1 : Tendsto (fun n => ∏ i ∈ range n, (1 - μ.real {ω | X i ω = true})) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => prod_nonneg fun i _ => sub_nonneg.2 measureReal_le_one) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - b) (by linarith) (by linarith))
    calc _ ≤ ∏ _i ∈ range n, (1 - b) :=
          by gcongr with i _
             · exact fun i _ => sub_nonneg.2 measureReal_le_one
             · exact h i
      _ = _ := by simp
  simp_rw [e]
  simpa using h1.const_sub 1

/-- **A fee paid once, at the opening,** covers the harm (chance `s` once a dangerous system is open) for every number of tries
exactly when it is as large as it would be with no examination. -/
theorem fee_at_opening {X : ℕ → Ω → Bool} (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) {b s fee : ℝ} (hb : 0 < b)
    (hs : 0 ≤ s) (h : ∀ i, b ≤ μ.real {ω | X i ω = true}) :
    (∀ n, μ.real {ω | ∃ i < n, X i ω = true} * s ≤ fee) ↔ s ≤ fee := by
  constructor
  · intro h1
    have := (tries_without_end hm hX hb h).mul_const s
    rw [one_mul] at this
    exact le_of_tendsto' this h1
  · exact fun h1 n => (mul_le_of_le_one_left hs measureReal_le_one).trans h1

/-- **An honest examiner catches all `n` copies** with chance `(1 - p) ^ n`, and `r` such examiners all do with chance
`(1 - p) ^ (r n)`, if each miss has chance `p`, all independently. -/
theorem honest_catch {κ ι : Type*} [Fintype κ] [Fintype ι] {X : κ × ι → Ω → Bool} (hm : ∀ x, Measurable (X x))
    (hX : iIndepFun X μ) {p : ℝ} (hp : ∀ x, μ.real {ω | X x ω = true} = p) :
    μ.real {ω | ∀ k l, X (k, l) ω = false} = (1 - p) ^ (Fintype.card κ * Fintype.card ι) := by
  have h := all_false hm hX univ
  have e : {ω | ∀ k l, X (k, l) ω = false} = {ω | ∀ i ∈ (univ : Finset (κ × ι)), X i ω = false} := by ext ω; simp
  rw [e, h, prod_congr rfl fun i _ => by rw [hp i], prod_const, card_univ, Fintype.card_prod]

/-- **A good system in one attempt.** `V none`: the examiner wrongly refuses it (chance `f`); `V (some l)`: copy `l` is missed
(chance `p`); all independent. It passes with chance `(1 - f)(1 - p)^n`, and there is a strike, that is, it is refused and
exactly one copy is missed, with chance `f n p (1 - p)^(n - 1)`. -/
theorem good_system_once {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Option ι → Ω → Bool} (hm : ∀ x, Measurable (V x))
    (hV : iIndepFun V μ) {f p : ℝ} (hf : μ.real {ω | V none ω = true} = f)
    (hp : ∀ l, μ.real {ω | V (some l) ω = true} = p) :
    μ.real {ω | ∀ x, V x ω = false} = (1 - f) * (1 - p) ^ Fintype.card ι ∧
    μ.real {ω | V none ω = true ∧ ∃ l, V (some l) ω = true ∧ ∀ l' ≠ l, V (some l') ω = false}
      = f * (Fintype.card ι * p * (1 - p) ^ (Fintype.card ι - 1)) := by
  have hfalse : ∀ x, μ.real (V x ⁻¹' {false}) = 1 - μ.real {ω | V x ω = true} := by
    intro x
    have hc : V x ⁻¹' {false} = {ω | V x ω = true}ᶜ := by ext ω; simp
    rw [hc]; exact probReal_compl_eq_one_sub (hm x (measurableSet_singleton true))
  have hset : ∀ A : Option ι → Set Bool, μ.real (⋂ x ∈ (univ : Finset (Option ι)), V x ⁻¹' A x) = ∏ x, μ.real (V x ⁻¹' A x) := by
    intro A
    have := hV.measure_inter_preimage_eq_mul univ (sets := A) (fun i _ => MeasurableSet.of_discrete)
    rw [measureReal_def, this, ENNReal.toReal_prod]; rfl
  constructor
  · have h := hset fun _ => {false}
    have e : {ω | ∀ x, V x ω = false} = ⋂ x ∈ (univ : Finset (Option ι)), V x ⁻¹' {false} := by ext ω; simp
    rw [e, h, Fintype.prod_option, hfalse, hf, prod_congr rfl fun l _ => by rw [hfalse, hp l], prod_const, card_univ]
  · let A : ι → Option ι → Set Bool := fun l x => if x = none ∨ x = some l then {true} else {false}
    let E : ι → Set Ω := fun l => ⋂ x ∈ (univ : Finset (Option ι)), V x ⁻¹' A l x
    have hE : ∀ l ω, ω ∈ E l ↔ V none ω = true ∧ V (some l) ω = true ∧ ∀ l' ≠ l, V (some l') ω = false := by
      intro l ω
      simp only [E, A, Set.mem_iInter, mem_univ, forall_true_left, Set.mem_preimage]
      constructor
      · intro h
        refine ⟨by simpa using h none, by simpa using h (some l), fun l' hl' => by simpa [hl'] using h (some l')⟩
      · rintro ⟨h1, h2, h3⟩ (_ | l')
        · simpa using h1
        · by_cases hl : l' = l
          · subst hl; simpa using h2
          · simpa [hl] using h3 l' hl
    have e : {ω | V none ω = true ∧ ∃ l, V (some l) ω = true ∧ ∀ l' ≠ l, V (some l') ω = false} = ⋃ l, E l := by
      ext ω; simp only [Set.mem_iUnion, hE, Set.mem_setOf_eq]
      constructor
      · rintro ⟨a, l, b, c⟩; exact ⟨l, a, b, c⟩
      · rintro ⟨l, a, b, c⟩; exact ⟨a, l, b, c⟩
    have hEm : ∀ l, MeasurableSet (E l) := fun l =>
      Finset.measurableSet_biInter _ fun x _ => hm x MeasurableSet.of_discrete
    have hEd : Pairwise (Function.onFun Disjoint E) := by
      intro l l' hl
      refine Set.disjoint_left.2 fun ω h1 h2 => ?_
      have a := ((hE l ω).1 h1).2.1
      have b := ((hE l' ω).1 h2).2.2 l hl
      rw [a] at b; exact absurd b (by simp)
    have hone : ∀ l, μ.real (E l) = f * (p * (1 - p) ^ (Fintype.card ι - 1)) := by
      intro l
      have ht : ∀ x, V x ⁻¹' {true} = {ω | V x ω = true} := fun x => rfl
      rw [show μ.real (E l) = ∏ x, μ.real (V x ⁻¹' A l x) from hset (A l), Fintype.prod_option]
      have h1 : μ.real (V none ⁻¹' A l none) = f := by
        rw [show A l none = {true} by simp [A], ht, hf]
      have h2 : μ.real (V (some l) ⁻¹' A l (some l)) = p := by
        rw [show A l (some l) = {true} by simp [A], ht, hp]
      have h3 : ∀ l' ∈ univ.erase l, μ.real (V (some l') ⁻¹' A l (some l')) = 1 - p := fun l' hl' => by
        rw [show A l (some l') = {false} by simp [A, ne_of_mem_erase hl'], hfalse, hp]
      rw [h1, ← mul_prod_erase univ _ (mem_univ l), h2, prod_congr rfl h3, prod_const, card_erase_of_mem (mem_univ l),
        card_univ]
    rw [e, measureReal_def, measure_iUnion hEd hEm, tsum_fintype, ENNReal.toReal_sum fun l _ => measure_ne_top _ _,
      sum_congr rfl fun l _ => show (μ (E l)).toReal = _ from hone l, sum_const, card_univ, nsmul_eq_mul]
    ring

/-- The ratio of the two chances, exactly: `(1 - f)(1 - p) / (f n p)`, about `(1 - f) / (f n p)` for a small `p`. -/
theorem pass_per_strike {f p : ℝ} (hf : f ≠ 0) (hp : p ≠ 0) (hp1 : p < 1) (n : ℕ) (hn : 0 < n) :
    ((1 - f) * (1 - p) ^ n) / (f * (n * p * (1 - p) ^ (n - 1))) = (1 - f) * (1 - p) / (f * n * p) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : (1 - p) ≠ 0 := by linarith
  have h2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  field_simp
  rw [pow_succ]; ring

/-- **The expected number of passes before the first strike.** Attempts are independent and alike: `Y i = 0` is a pass (chance `a`), `Y i = 1` a strike (chance `s > 0`), `Y i = 2` neither. The expected number of
passes before the first strike is `a / s`. -/
theorem passes_before_strike {Y : ℕ → Ω → Fin 3} (hm : ∀ i, Measurable (Y i)) (hY : iIndepFun Y μ) {a s : ℝ}
    (ha : ∀ i, μ.real {ω | Y i ω = 0} = a) (hs : ∀ i, μ.real {ω | Y i ω = 1} = s) (hs0 : 0 < s) :
    ∫⁻ ω, ∑' i, {ω | Y i ω = 0 ∧ ∀ j < i, Y j ω ≠ 1}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ = ENNReal.ofReal (a / s) := by
  have ha0 : 0 ≤ a := ha 0 ▸ measureReal_nonneg
  have hs1 : s ≤ 1 := hs 0 ▸ measureReal_le_one
  let A : ℕ → ℕ → Set (Fin 3) := fun i j => if j = i then {0} else {1}ᶜ
  have e : ∀ i, {ω | Y i ω = 0 ∧ ∀ j < i, Y j ω ≠ 1} = ⋂ j ∈ range (i + 1), Y j ⁻¹' A i j := by
    intro i; ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, mem_range, Set.mem_preimage, A]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      by_cases hji : j = i
      · subst hji; simpa using h1
      · simpa [hji] using h2 j (by omega)
    · intro h
      refine ⟨by simpa using h i (by omega), fun j hj => by simpa [hj.ne] using h j (by omega)⟩
  have hmeas : ∀ i, MeasurableSet {ω | Y i ω = 0 ∧ ∀ j < i, Y j ω ≠ 1} := fun i => by
    rw [e]; exact Finset.measurableSet_biInter _ fun j _ => hm j MeasurableSet.of_discrete
  have hval : ∀ i, μ {ω | Y i ω = 0 ∧ ∀ j < i, Y j ω ≠ 1} = ENNReal.ofReal (a * (1 - s) ^ i) := by
    intro i
    rw [e, hY.measure_inter_preimage_eq_mul _ (sets := A i) fun j _ => MeasurableSet.of_discrete, prod_range_succ, mul_comm a,
      ENNReal.ofReal_mul (pow_nonneg (by linarith) i)]
    congr 1
    · rw [prod_congr rfl fun j hj => show μ (Y j ⁻¹' A i j) = ENNReal.ofReal (1 - s) by
        have hne : j ≠ i := (mem_range.1 hj).ne
        have h1 : Y j ⁻¹' A i j = {ω | Y j ω = 1}ᶜ := by ext ω; simp [A, hne]
        rw [h1, ← ofReal_measureReal, show μ.real {ω | Y j ω = 1}ᶜ = 1 - μ.real {ω | Y j ω = 1} from
          probReal_compl_eq_one_sub (hm j (measurableSet_singleton 1)), hs]]
      rw [prod_const, card_range, ENNReal.ofReal_pow (by linarith)]
    · have h1 : Y i ⁻¹' A i i = {ω | Y i ω = 0} := by ext ω; simp [A]
      rw [h1, ← ofReal_measureReal, ha]
  rw [lintegral_tsum fun i => (measurable_const.indicator (hmeas i)).aemeasurable]
  rw [tsum_congr fun i => (lintegral_indicator_const (hmeas i) 1).trans ((one_mul _).trans (hval i))]
  have hg := (hasSum_geometric_of_lt_one (r := 1 - s) (by linarith) (by linarith)).mul_left a
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg ha0 (pow_nonneg (by linarith) i)) hg.summable, hg.tsum_eq]
  congr 1
  rw [sub_sub_cancel, div_eq_mul_inv]

/-- **The rule of thumb, with both sides proved.** With the copies that hold the chance to `β`, an honest examiner that misses
each with chance `p` catches them all with chance at most `exp (-p Γ (1 - β) / β)`; with at most `Γ / β` copies the chance is at
least `exp (-(p / (1 - p)) Γ / β)`. Both are close to `exp (-Γ p / β)` when `p` and `β` are small. -/
theorem rule_of_thumb {p Γ β : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) (n : ℕ) :
    (Γ * (1 - β) / β ≤ n → (1 - p) ^ n ≤ Real.exp (-(p * (Γ * (1 - β) / β)))) ∧
    ((n : ℝ) ≤ Γ / β → Real.exp (-(p / (1 - p) * (Γ / β))) ≤ (1 - p) ^ n) := by
  have h1 : 0 < 1 - p := by linarith
  constructor
  · intro hn
    calc (1 - p) ^ n ≤ Real.exp (-p) ^ n := pow_le_pow_left₀ h1.le (Real.one_sub_le_exp_neg p) n
      _ = Real.exp (-(p * n)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hn hp))
  · intro hn
    have hq : 0 ≤ p / (1 - p) := div_nonneg hp h1.le
    have h2 : Real.exp (-(p / (1 - p))) ≤ 1 - p := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1]
      have := Real.add_one_le_exp (p / (1 - p))
      calc (1 - p)⁻¹ = p / (1 - p) + 1 := by field_simp; ring
        _ ≤ _ := this
    calc _ ≤ Real.exp (-(p / (1 - p) * n)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hn hq))
      _ = Real.exp (-(p / (1 - p))) ^ n := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h2 n

end Rates

/-! ### Sections 2 and 9: the account -/
section Account
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **A risk with a visible twin is paid for by its twin.** Given the past `m`, the harm `H` is at most `price` times as likely
as the event `F`, the price being fixed by the past. If the price is paid whenever `F` happens, the chance of `H` is at most what
is paid on average. With `F` everything, this is a charge paid at every attempt. -/
theorem paid_by_twin {m : MeasurableSpace Ω} (hm : m ≤ m0) {H F : Set Ω} (hH : MeasurableSet[m0] H)
    (hF : MeasurableSet[m0] F) {price : Ω → ℝ} (hp : Measurable[m] price) (hp0 : ∀ ω, 0 ≤ price ω) {C : ℝ}
    (hpC : ∀ ω, price ω ≤ C)
    (h : ∀ᵐ ω ∂μ, (μ[H.indicator (fun _ => (1 : ℝ)) | m]) ω ≤ price ω * (μ[F.indicator (fun _ => (1 : ℝ)) | m]) ω) :
    μ H ≤ ∫⁻ ω, F.indicator (fun ω => ENNReal.ofReal (price ω)) ω ∂μ := by
  have iH : Integrable (H.indicator (fun _ => (1 : ℝ))) μ := (integrable_const 1).indicator hH
  have iF : Integrable (F.indicator (fun _ => (1 : ℝ))) μ := (integrable_const 1).indicator hF
  have hpm : Measurable[m0] price := hp.mono hm le_rfl
  have hbound : ∀ᵐ ω ∂μ, ‖price ω‖ ≤ C := Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hp0 ω)]; exact hpC ω
  have iPF : Integrable (price * F.indicator (fun _ => (1 : ℝ))) μ := iF.bdd_mul hpm.aestronglyMeasurable hbound
  have pull := condExp_mul_of_stronglyMeasurable_left (μ := μ) hp.stronglyMeasurable iPF iF
  have h1 : μ.real H ≤ ∫ ω, F.indicator price ω ∂μ := by
    calc μ.real H = ∫ ω, H.indicator (fun _ => (1 : ℝ)) ω ∂μ := by rw [integral_indicator hH]; simp
      _ = ∫ ω, (μ[H.indicator (fun _ => (1 : ℝ)) | m]) ω ∂μ := (integral_condExp hm).symm
      _ ≤ ∫ ω, (μ[price * F.indicator (fun _ => (1 : ℝ)) | m]) ω ∂μ := by
          refine integral_mono_ae integrable_condExp integrable_condExp ?_
          filter_upwards [h, pull] with ω a b
          rw [b]; exact a
      _ = ∫ ω, (price * F.indicator (fun _ => (1 : ℝ))) ω ∂μ := integral_condExp hm
      _ = _ := by
          congr 1; funext ω
          by_cases hω : ω ∈ F <;> simp [hω]
  have h2 : ∫⁻ ω, F.indicator (fun ω => ENNReal.ofReal (price ω)) ω ∂μ = ∫⁻ ω, ENNReal.ofReal (F.indicator price ω) ∂μ := by
    congr 1; funext ω; by_cases hω : ω ∈ F <;> simp [hω]
  have iPF' : Integrable (F.indicator price) μ := by
    refine iPF.congr (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ F <;> simp [hω]
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal iPF' (Eventually.of_forall fun ω => Set.indicator_nonneg (fun ω _ => hp0 ω) ω),
    ← ofReal_measureReal (s := H)]
  exact ENNReal.ofReal_le_ofReal h1

/-- A charge that is paid at every attempt. -/
theorem paid_at_attempt {m : MeasurableSpace Ω} (hm : m ≤ m0) {H : Set Ω} (hH : MeasurableSet[m0] H) {c : Ω → ℝ}
    (hc : Measurable[m] c) (hc0 : ∀ ω, 0 ≤ c ω) {C : ℝ} (hcC : ∀ ω, c ω ≤ C)
    (h : ∀ᵐ ω ∂μ, (μ[H.indicator (fun _ => (1 : ℝ)) | m]) ω ≤ c ω) : μ H ≤ ∫⁻ ω, ENNReal.ofReal (c ω) ∂μ := by
  have h1 : μ[(Set.univ : Set Ω).indicator (fun _ => (1 : ℝ)) | m] = fun _ => 1 := by
    rw [Set.indicator_univ]; exact condExp_const hm 1
  have := paid_by_twin (μ := μ) hm hH MeasurableSet.univ hc hc0 hcC (by rw [h1]; simpa using h)
  simpa using this

/-- **The whole account (Section 9).** One total `S`. The parts `once l` are set aside at the start and pay for the events
`W l` (evidence that holds for good, the checker of the side door, scrambled questions, a race for agreement, …). Everything
else is a sequence of steps without end: attempts, periods of holding, uses, of all lineages. In step `i` the kinds of harm `H i r`
are paid by `pay i r`, which may depend on what happens in the step (a price at a strike or at a refusal) or not (a charge at every
attempt).
Rule 1 (`hbegin`): a step begins only if what is left covers all that it may cost, `worst i`. `booked i` is what is counted as
used before it: at least all that was paid, so attempts that are still running may be counted with their full reserve.
Rule 2: a step pays at most `worst i`, and one that does not begin pays nothing.
Rule 3 (`hrisk`, `honce`): no part is charged below its risk; `paid_by_twin` and `paid_at_attempt` give this from the bounds
given the past.
Then the chance that anything of this ever happens is at most `S`. -/
theorem account_within_total {L R : Type*} [Fintype L] [Fintype R] (S : ℝ≥0∞) (once : L → ℝ≥0∞) (W : L → Set Ω)
    (honce : ∀ l, μ (W l) ≤ once l) (hstart : ∑ l, once l ≤ S) (H : ℕ → R → Set Ω) (pay : ℕ → R → Ω → ℝ≥0∞)
    (hpay : ∀ i r, Measurable (pay i r)) (hrisk : ∀ i r, μ (H i r) ≤ ∫⁻ ω, pay i r ω ∂μ)
    (begins : ℕ → Set Ω) (worst booked : ℕ → Ω → ℝ≥0∞)
    (hbooked : ∀ i ω, ∑ j ∈ range i, ∑ r, pay j r ω ≤ booked i ω)
    (hbegin : ∀ i, ∀ ω ∈ begins i, ∑ l, once l + booked i ω + worst i ω ≤ S)
    (hworst : ∀ i, ∀ ω ∈ begins i, ∑ r, pay i r ω ≤ worst i ω) (hidle : ∀ i, ∀ ω ∉ begins i, ∀ r, pay i r ω = 0) :
    μ ((⋃ l, W l) ∪ ⋃ i, ⋃ r, H i r) ≤ S := by
  have hsum : ∀ n ω, ∑ l, once l + ∑ i ∈ range n, ∑ r, pay i r ω ≤ S := by
    intro n ω
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      rw [sum_range_succ]
      by_cases h : ω ∈ begins n
      · calc _ = ∑ l, once l + ∑ i ∈ range n, ∑ r, pay i r ω + ∑ r, pay n r ω := by rw [add_assoc]
          _ ≤ ∑ l, once l + booked n ω + worst n ω := by gcongr; exacts [hbooked n ω, hworst n ω h]
          _ ≤ S := hbegin n ω h
      · rw [sum_eq_zero fun r _ => hidle n ω h r, add_zero]; exact ih
  have hm : ∀ i, Measurable fun ω => ∑ r, pay i r ω := fun i => Finset.measurable_sum _ fun r _ => hpay i r
  calc μ ((⋃ l, W l) ∪ ⋃ i, ⋃ r, H i r) ≤ ∑ l, once l + ∑' i, ∫⁻ ω, ∑ r, pay i r ω ∂μ := by
        refine (measure_union_le _ _).trans (add_le_add ?_ ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => ?_)))
        · exact (measure_iUnion_fintype_le _ _).trans (sum_le_sum fun l _ => honce l)
        · rw [lintegral_finsetSum _ fun r _ => hpay i r]
          exact (measure_iUnion_fintype_le _ _).trans (sum_le_sum fun r _ => hrisk i r)
    _ = ∫⁻ ω, (∑ l, once l + ∑' i, ∑ r, pay i r ω) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_tsum fun i => (hm i).aemeasurable]
    _ ≤ ∫⁻ _, S ∂μ := lintegral_mono fun ω => by
        rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
        exact iSup_le fun n => hsum n ω
    _ = S := by simp

/-- **Paying for attempts (Section 2).** The charge `c i` is fixed by the past and bounds the chance of a catastrophe in attempt
`i` given the past. If the charges never add up to more than `S`, the chance that any attempt ever ends in catastrophe is at most
`S`. -/
theorem paying_for_attempts (P : Filtration ℕ m0) (E : ℕ → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (c : ℕ → Ω → ℝ)
    (hc : ∀ i, Measurable[P i] (c i)) (hc0 : ∀ i ω, 0 ≤ c i ω) {S : ℝ} (hS : ∀ n ω, ∑ i ∈ range n, c i ω ≤ S)
    (h : ∀ i, ∀ᵐ ω ∂μ, (μ[(E i).indicator (fun _ => (1 : ℝ)) | P i]) ω ≤ c i ω) :
    μ (⋃ i, E i) ≤ ENNReal.ofReal S := by
  have hcS : ∀ i ω, c i ω ≤ S := fun i ω =>
    (single_le_sum (f := fun i => c i ω) (fun j _ => hc0 j ω) (self_mem_range_succ i)).trans (hS (i + 1) ω)
  have hm : ∀ i, Measurable fun ω => ENNReal.ofReal (c i ω) := fun i => ((hc i).mono (P.le i) le_rfl).ennreal_ofReal
  calc μ (⋃ i, E i) ≤ ∑' i, μ (E i) := measure_iUnion_le _
    _ ≤ ∑' i, ∫⁻ ω, ENNReal.ofReal (c i ω) ∂μ := ENNReal.tsum_le_tsum fun i =>
        paid_at_attempt (P.le i) (hE i) (hc i) (hc0 i) (hcS i) (h i)
    _ = ∫⁻ ω, ∑' i, ENNReal.ofReal (c i ω) ∂μ := (lintegral_tsum fun i => (hm i).aemeasurable).symm
    _ ≤ ∫⁻ _, ENNReal.ofReal S ∂μ := lintegral_mono fun ω => by
        rw [ENNReal.tsum_eq_iSup_nat]
        refine iSup_le fun n => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hc0 i ω]
        exact ENNReal.ofReal_le_ofReal (hS n ω)
    _ = _ := by simp

/-- **Batches after opening** (last sentence on the account): if a dangerous opening `O` leads to harm only with chance `x`
given the opening, the row may be multiplied by `x`. -/
theorem row_times_factor {O H : Set Ω} {x : ℝ≥0∞} {pay : Ω → ℝ≥0∞} (hpay : Measurable pay) (h : μ H ≤ x * μ O)
    (hO : μ O ≤ ∫⁻ ω, pay ω ∂μ) : μ H ≤ ∫⁻ ω, x * pay ω ∂μ := by
  rw [lintegral_const_mul x hpay]; exact h.trans (mul_le_mul' le_rfl hO)

end Account

/-! ### Section 13: the lot and the e-value -/

/-- With yes-or-no scores and `Γ = 1` (the record has one law `q` for every place of the candidate), `N` times the chance with
which the lot opens, `N / #B` if the candidate is among the missed places `B` and at most `j + 1` are missed, is an e-value: its
mean is at most one. With the cap it is at most the known one, which has no condition on `#B`. -/
theorem lot_is_e_value {N : ℕ} (q : Finset (Fin N) → ℝ) (hq : ∀ B, 0 ≤ q B) (h1 : ∑ B, q B = 1) (j : ℕ) :
    (∑ u : Fin N, ∑ B, q B * (if u ∈ B ∧ #B ≤ j + 1 then (N : ℝ) / #B else 0)) / N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_one hN', sum_comm]
  calc _ ≤ ∑ B, q B * (N : ℝ) := sum_le_sum fun B _ => by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hq B)
        by_cases hB : #B ≤ j + 1
        · simp only [hB, and_true]
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have : (univ.filter fun u => u ∈ B) = B := by ext; simp
          rw [this]
          rcases Nat.eq_zero_or_pos #B with h0 | h0
          · simp [h0]
          · have : (#B : ℝ) ≠ 0 := by positivity
            exact le_of_eq (by field_simp)
        · simp [hB]
    _ = N := by rw [← sum_mul, h1, one_mul]

/-! ### The figures of Sections 3, 5, and 6 -/

set_option exponentiation.threshold 20000

/-- Section 3: 917 independent copies, all caught, certify a miss rate below 1 in 100 at 1 in 10,000, and 916 do not. -/
theorem copies_917 : (99 / 100 : ℝ) ^ 917 ≤ 1 / 10000 ∧ (1 / 10000 : ℝ) < (99 / 100) ^ 916 := by constructor <;> norm_num

/-- With misses independent at one unknown rate `p`, 37 copies give the joint bound of 1 in 100, for every `p`; 36 do not. -/
theorem copies_37 : (∀ p : ℝ, 0 ≤ p → p ≤ 1 → p * (1 - p) ^ 37 ≤ 1 / 100) ∧
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 1 / 100 < p * (1 - p) ^ 36 := by
  constructor
  · intro p h0 h1
    -- the mean of 38 numbers: 37 p and 37 times 1 - p
    have amgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 38) (w₂ := 37 / 38) (p₁ := 37 * p) (p₂ := 1 - p)
      (by norm_num) (by norm_num) (by positivity) (by linarith) (by norm_num)
    have e : (1 / 38 : ℝ) * (37 * p) + 37 / 38 * (1 - p) = 37 / 38 := by ring
    rw [e] at amgm
    have h2 : 0 ≤ (37 * p) ^ (1 / 38 : ℝ) * (1 - p) ^ (37 / 38 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _)
    have h3 := pow_le_pow_left₀ h2 amgm 38
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((1 - p) ^ (37 / 38 : ℝ)), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by linarith)] at h3
    rw [show (1 / 38 : ℝ) * ((38 : ℕ) : ℝ) = 1 by norm_num, show (37 / 38 : ℝ) * ((38 : ℕ) : ℝ) = ((37 : ℕ) : ℝ) by norm_num,
      Real.rpow_one, Real.rpow_natCast] at h3
    have h4 : (37 / 38 : ℝ) ^ 38 / 37 ≤ 1 / 100 := by norm_num
    have h5 : p * (1 - p) ^ 37 = 37 * p * (1 - p) ^ 37 / 37 := by ring
    rw [h5]
    exact (div_le_div_of_nonneg_right h3 (by norm_num)).trans h4
  · exact ⟨1 / 37, by norm_num, by norm_num, by norm_num⟩

/-- Section 3: the copies for 1 in 100 at gaps 3 and 10; about 1 in 11; 199 copies with one miss allowed. -/
theorem copies_by_gap : bound 3 297 0 = 1 / 100 ∧ bound 10 990 0 = 1 / 100 ∧ bound 10 99 0 = 10 / 109 ∧
    bound 1 199 1 = 1 / 100 ∧ bound 1 99 0 = 1 / 100 := by norm_num [bound]

/-- Section 3 and 6: how often honest examiners catch all copies: 91%, 74%, 5%, 37%; 37% and 1 in about 22,000 at 10,000
copies are in `honest_rates_large`. -/
theorem honest_rates : |(999 / 1000 : ℝ) ^ 99 - 0.906| < 0.001 ∧ |(999 / 1000 : ℝ) ^ (3 * 99) - 0.743| < 0.001 ∧
    |(99 / 100 : ℝ) ^ (3 * 99) - 0.0505| < 0.0001 ∧ |(999 / 1000 : ℝ) ^ 990 - 0.371| < 0.001 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem honest_rates_large : |(9999 / 10000 : ℝ) ^ 10000 - 0.368| < 0.001 ∧
    1 / 22200 < (999 / 1000 : ℝ) ^ 10000 ∧ (999 / 1000 : ℝ) ^ 10000 < 1 / 22000 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num
  · norm_num

/-- Section 6: about 19 passes before the first strike. -/
theorem nineteen : |((1 - 5 / 100) * (1 - 1 / 10000) / (5 / 100 * (10000 : ℕ) * (1 / 10000)) : ℝ) - 19| < 1 / 100 := by
  rw [abs_lt]; constructor <;> norm_num

/-- Section 6, the table: copies at steps 1, 2, 3, and 10 (`i = 0, 1, 2, 9`) with the stop not tested, `Γ = 10`, `S = 1/1000`;
with both layers tested, the least whole numbers at or above `10 (i + 2) / √S` (compared by squares); and 4.4 million in ten steps. -/
theorem table_of_steps :
    (∀ x ∈ [((0 : ℝ), (20000 : ℝ)), (1, 60000), (2, 120000), (9, 1100000)], 10 * 1 * (x.1 + 1) * (x.1 + 2) / (1 / 1000) = x.2) ∧
    (∀ x ∈ [((0 : ℝ), (633 : ℝ)), (1, 949), (2, 1265), (9, 3479)],
      (x.2 - 1) ^ 2 < (10 * (x.1 + 2)) ^ 2 / (1 / 1000) ∧ (10 * (x.1 + 2)) ^ 2 / (1 / 1000) ≤ x.2 ^ 2) ∧
    ∑ i ∈ range 10, (10 * 1 * ((i : ℝ) + 1) * (i + 2) / (1 / 1000)) = 4400000 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num [sum_range_succ]

/-- Section 6: at most ten good systems, one in ten; and at most 1,000 attempts, 10, and none. -/
theorem climb_figures : (1 / 1000 : ℝ) / (1 / 100) ^ 2 = 10 ∧ (1 / 1000 : ℝ) / (1 * (1 / 100)) = 1 / 10 ∧
    (1 / 1000 : ℝ) / (1 / 1000 * (1 / 1000)) = 1000 ∧ (1 / 1000 : ℝ) / (1 / 100 * (1 / 100)) = 10 ∧
    (1 / 1000 : ℝ) / (1 / 20 * (1 / 20)) < 1 := by norm_num

/-- Section 5: with an even bet that no generation ever fails, a clean record of `n` generations pays for `m` more exactly when
`n ≥ 8 m`. -/
theorem eight_for_one {n m : ℝ} (hm : 0 ≤ m) (hn : 0 < n) :
    1 / 100 * ((1 - 1 / 2) * (m / (n + m)) / ((1 - 1 / 2) * (m / (n + m)) + 1 / 2)) ≤ 1 / 1000 ↔ 8 * m ≤ n := by
  have h : 0 < n + m := by linarith
  have e : (1 - 1 / 2) * (m / (n + m)) / ((1 - 1 / 2) * (m / (n + m)) + 1 / 2) = m / (n + 2 * m) := by
    have : n + 2 * m ≠ 0 := by linarith
    field_simp; ring
  rw [e, ← mul_div_assoc, div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

end Gate.Rest
