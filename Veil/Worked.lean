/-
veil: the numbers of the worked examples. PROOFS, 4 December 2026.
The definitions and statements are those of statements/Worked_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
The paper's worked examples apply its closed forms to inputs and report the results, most of them rounded. Each
statement below takes the inputs as the text gives them, writes the closed form out, and states the reported number:
exactly where the text gives a fraction, and as `|x − v| ≤ half a unit of the last digit shown` where it gives a
decimal. The closed forms themselves are Lean-checked elsewhere (named in each docstring); these statements check that
the reported numbers are what the forms give. Section 7's own example is in `Veil.Mixtures`.
-/
import Veil.TopSum

open scoped BigOperators

namespace Veil.Worked

/-- (helper) A sequence that does not increase is at most `T` exactly from `K` on, when `f K ≤ T < f (K − 1)`. -/
theorem antitone_le_iff (f : ℕ → ℝ) (hf : ∀ k, f (k + 1) ≤ f k) (T : ℝ) (K : ℕ) (hK1 : 1 ≤ K)
    (hK : f K ≤ T) (hK' : T < f (K - 1)) : ∀ k, f k ≤ T ↔ K ≤ k := by
  have hmono : Antitone f := antitone_nat_of_succ_le hf
  intro k
  constructor
  · intro h
    by_contra hk
    push_neg at hk
    have := hmono (Nat.le_sub_one_of_lt hk)
    linarith
  · intro hk
    exact (hmono hk).trans hK

/-- (helper) A sequence that does not decrease is at least `T` exactly from `K` on, when `f (K − 1) < T ≤ f K`. -/
theorem monotone_le_iff (f : ℕ → ℝ) (hf : ∀ k, f k ≤ f (k + 1)) (T : ℝ) (K : ℕ) (hK1 : 1 ≤ K)
    (hK : T ≤ f K) (hK' : f (K - 1) < T) : ∀ k, T ≤ f k ↔ K ≤ k := by
  have hmono : Monotone f := monotone_nat_of_le_succ hf
  intro k
  constructor
  · intro h
    by_contra hk
    push_neg at hk
    have := hmono (Nat.le_sub_one_of_lt hk)
    linarith
  · intro hk
    exact hK.trans (hmono hk)

/-- (helper) `−log(1 − x)` to within `x^4/(1 − x)`: `x + x²/2 + x³/3`. -/
theorem neg_log_one_sub (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x + x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / (1 - x) ≤ -Real.log (1 - x) ∧
      -Real.log (1 - x) ≤ x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / (1 - x) := by
  have hs := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) 3
  have e : ∑ i ∈ Finset.range 3, x ^ (i + 1) / ((i : ℝ) + 1) = x + x ^ 2 / 2 + x ^ 3 / 3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [e, abs_of_nonneg hx0, show (3 : ℕ) + 1 = 4 from rfl, abs_le] at hs
  constructor <;> linarith [hs.1, hs.2]

/-- (helper) `149/50 < log 20 ≤ 3`: `20 = 2^4/(1 − 1/5)` with mathlib's bound on `log 2` from below, and
`20 ≤ e^3` with its bound on `e` from below. -/
theorem log_20 : 149 / 50 < Real.log 20 ∧ Real.log 20 ≤ 3 := by
  constructor
  · have h20 : Real.log 20 = 4 * Real.log 2 + -Real.log (1 - 1 / 5) := by
      rw [show (20 : ℝ) = 2 ^ 4 / (1 - 1 / 5) by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_pow]
      push_cast
      ring
    obtain ⟨ha1, -⟩ := neg_log_one_sub (1 / 5) (by norm_num) (by norm_num)
    rw [h20]
    generalize -Real.log (1 - 1 / 5) = a at ha1 ⊢
    have l2 := Real.log_two_gt_d9
    norm_num at ha1 l2 ⊢
    linarith
  · rw [Real.log_le_iff_le_exp (by norm_num), show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h3 : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    norm_num at h3 ⊢
    linarith

/-- **The round of Section 10: the common cap (its worked example).** With `n = 100`, `m = 6`, `γ = 1/1000`,
`s = 1/100`, `ρ_A = 77/500` and two authorizers, the escape chance is `ῑ = s + (1 − s)·ρ_A^2 = 836971/25000000`, and the
deliberate charge per unit is `c = γ·ῑ`; the allotment is `a = 9/100000`; records are `10⁻⁷` for 90 parties and `10⁻⁵`
for 10, so `U = Σ u = 90·10⁻⁷ + 10·10⁻⁵`. With no records the common cap `a/(c·m)` would be `375000/836971`; with these
records it is `θ* = a/(c·m + U) = 1125000/3873413` for every party, and the total work `100·θ*` is `29.04` to two
decimals (`Veil.floor_le_cap`, `cap_unique_at_full_floor`). -/
theorem worked_round_cap (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    1 / 100 + (1 - 1 / 100) * (77 / 500 : ℝ) ^ 2 = 836971 / 25000000 ∧
      a / (c * 6) = 375000 / 836971 ∧ a / (c * 6 + U) = 1125000 / 3873413 ∧
      |100 * (a / (c * 6 + U)) - 2904 / 100| ≤ 1 / 200 := by
  subst hc hU ha
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [abs_le]
  constructor <;> norm_num

/-- **The round of Section 10: the price of the floor (its worked example; Proposition 10.2).** Under the inputs of
`worked_round_cap`, the best `k` parties by record are the 90 at `10⁻⁷` first, so a set of `k` of them has hazard
`c·min(6, k) + min(k, 90)·10⁻⁷ + (k − min(k, 90))·10⁻⁵` per unit (`Veil.Program.hazard_ind`, `best_set_by_record`). The
ratio of size to hazard is largest at `k = 90` among `1 ≤ k ≤ 100`, so `R* = 90/(c·6 + 90·10⁻⁷)`; the price of the floor
`ϖ* = 1 − n/((c·m + U)·R*)` is `2875529/11620239`; below it the role lottery serves the ninety at
`a/(c·6 + 90·10⁻⁷) = 375000/874471`, a total of `38.59` to two decimals. -/
theorem worked_round_price (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 100 →
      (k : ℝ) / (c * (min 6 k : ℕ) + (min k 90 : ℕ) * (1 / 10 ^ 7) + ((k - min k 90 : ℕ) : ℝ) * (1 / 10 ^ 5)) ≤
        90 / (c * 6 + 90 * (1 / 10 ^ 7))) ∧
      1 - 100 / ((c * 6 + U) * (90 / (c * 6 + 90 * (1 / 10 ^ 7)))) = 2875529 / 11620239 ∧
      a / (c * 6 + 90 * (1 / 10 ^ 7)) = 375000 / 874471 ∧
      |90 * (a / (c * 6 + 90 * (1 / 10 ^ 7))) - 3859 / 100| ≤ 1 / 200 := by
  subst hc hU ha
  refine ⟨fun k hk1 hk100 => ?_, by norm_num, by norm_num, ?_⟩
  · have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    rcases le_total k 6 with h6 | h6
    · rw [Nat.min_eq_right h6, Nat.min_eq_left (by omega : k ≤ 90), Nat.sub_self]
      have hk6 : (k : ℝ) ≤ 6 := by exact_mod_cast h6
      push_cast
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
      nlinarith
    · rcases le_total k 90 with h90 | h90
      · rw [Nat.min_eq_left h6, Nat.min_eq_left h90, Nat.sub_self]
        have h90' : (k : ℝ) ≤ 90 := by exact_mod_cast h90
        push_cast
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
        nlinarith
      · rw [Nat.min_eq_left h6, Nat.min_eq_right h90, Nat.cast_sub h90]
        have h90' : (90 : ℝ) ≤ k := by exact_mod_cast h90
        push_cast
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
        nlinarith
  · rw [abs_le]
    constructor <;> norm_num

/-- **The round of Section 10: proportional shares and newcomers (its worked example; Propositions 10.3 and 10.4).**
Under the inputs of `worked_round_cap`: the proportional rule scales every demand by `λ` with `λ·hazard(D) = a`. A party
demanding `1` while the 99 others state `M` gets `λ = a/(c·6·M + U_others·M + u_p)`. Read with the party's record
`u_p = 10⁻⁷` (the others' records then sum to `89·10⁻⁷ + 10·10⁻⁵`), this is about `0.029` at `M = 10` and `0.0003` at
`M = 1000`. (With `u_p = 10⁻⁵` it would be `0.0299` at `M = 10`, which rounds to `0.030`; the paper gives the party the
record `10⁻⁷`.) Ten newcomers at `u₀ = 10⁻⁵`, at the common level `θ` with the rest, give
`θ = a/(c·6 + U + 10·(c + u₀)) ≈ 0.121`, and each unit of room displaces `n·(c + u₀)/(c·m + U) ≈ 14` units of
established work (`Veil.Program.room_displacement`). -/
theorem worked_round_others (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |a / (c * 6 * 10 + (89 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) * 10 + 1 / 10 ^ 7) - 29 / 1000| ≤ 1 / 2000 ∧
      |a / (c * 6 * 1000 + (89 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) * 1000 + 1 / 10 ^ 7) - 3 / 10000| ≤
        1 / 20000 ∧
      |a / (c * 6 + U + 10 * (c + 1 / 10 ^ 5)) - 121 / 1000| ≤ 1 / 2000 ∧
      |100 * (c + 1 / 10 ^ 5) / (c * 6 + U) - 14| ≤ 1 / 2 := by
  subst hc hU ha
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- **One adversarial lineage (Section 6, the worked example of Proposition 6.3, after Proposition 6.4).** In the round
of `worked_round_cap`, if one of `L` lineages may be adversarial and work moves freely among them, the round program has
`c·(1 − 1/L)` for `c` and `u_p + c/L` for `u_p` (Section 6, after Proposition 6.3), so at a common level `θ` the hazard
is `θ·(c·(1 − 1/L)·6 + c·100/L + U)`. The cap is `0.0958` with five lineages (total `9.58`), `0.1926` with twenty and
`0.2637` with a hundred. -/
theorem worked_lineage (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |a / (c * (1 - 1 / 5) * 6 + c * 100 / 5 + U) - 958 / 10000| ≤ 1 / 20000 ∧
      |100 * (a / (c * (1 - 1 / 5) * 6 + c * 100 / 5 + U)) - 958 / 100| ≤ 1 / 200 ∧
      |a / (c * (1 - 1 / 20) * 6 + c * 100 / 20 + U) - 1926 / 10000| ≤ 1 / 20000 ∧
      |a / (c * (1 - 1 / 100) * 6 + c * 100 / 100 + U) - 2637 / 10000| ≤ 1 / 20000 := by
  subst hc hU ha
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- **Proportional shares against the cap (Section 6, after Proposition 6.2).** Demands `D = (10, 3, 3)`, `m = 2` and
the budget `K = 6` on `Top_2`. The proportional rule `e = λ·D` with `λ = min(1, K/Top_2(D))` gives `λ = 6/13` and a
total of `96/13`; the cap `3` gives `(3, 3, 3)`, whose `Top_2` is `6 = K`, and a total of `9`. -/
theorem worked_proportional :
    topSum 2 (![10, 3, 3] : Fin 3 → ℝ) = 13 ∧ min 1 (6 / topSum 2 (![10, 3, 3] : Fin 3 → ℝ)) = 6 / 13 ∧
      (6 / 13 : ℝ) * (10 + 3 + 3) = 96 / 13 ∧
      topSum 2 (fun i : Fin 3 => min ((![10, 3, 3] : Fin 3 → ℝ) i) 3) = 6 ∧
      ∑ i : Fin 3, min ((![10, 3, 3] : Fin 3 → ℝ) i) 3 = 9 := by
  have h13 : topSum 2 (![10, 3, 3] : Fin 3 → ℝ) = 13 := by
    apply le_antisymm
    · refine (topSum_le_iff 2 _ 13 (by simp)).2 fun A hA => ?_
      have hmem : A ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hA⟩
      rw [show (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} by decide] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> norm_num [Finset.sum_pair]
    · have := le_topSum 2 (![10, 3, 3] : Fin 3 → ℝ) {0, 1} (by decide)
      norm_num [Finset.sum_pair] at this
      linarith
  have hcap : (fun i : Fin 3 => min ((![10, 3, 3] : Fin 3 → ℝ) i) 3) = fun _ => 3 := by
    funext i
    fin_cases i <;> norm_num
  refine ⟨h13, by rw [h13]; norm_num, by norm_num, ?_, ?_⟩
  · rw [hcap, topSum_const 2 3 (by simp)]
    norm_num
  · rw [Fin.sum_univ_three]
    norm_num

/-- **The floor over generations (Section 8, the worked example of Proposition 8.1).** With the floor `φ = 3/5000000`
and the allowance `9/1000`, full service of work `100` a round costs `100·φ` a round and lasts `150` rounds. If the
floor falls by the factor `0.99` a round, work `150` a round costs `150·φ·0.99^t` in round `t`, which sums to exactly
the allowance over all time; at the factor `0.999`, work `15` does. -/
theorem worked_generations :
    (9 / 1000 : ℝ) / (100 * (3 / 5000000)) = 150 ∧
      HasSum (fun t : ℕ => 150 * (3 / 5000000 : ℝ) * (99 / 100) ^ t) (9 / 1000) ∧
      HasSum (fun t : ℕ => 15 * (3 / 5000000 : ℝ) * (999 / 1000) ^ t) (9 / 1000) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have := (hasSum_geometric_of_lt_one (r := (99 / 100 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (150 * (3 / 5000000))
    convert this using 1
    norm_num
  · have := (hasSum_geometric_of_lt_one (r := (999 / 1000 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (15 * (3 / 5000000))
    convert this using 1
    norm_num

/-- **Spells of blind rounds (Section 2, "Blind rounds").** Forty rounds, each carrying an attempt that only a blind
round lets through, at the share `1/20`. A single spell that makes all forty blind together, with chance `1/20`, gives
at least one escape (and at least eight) with chance `1/20 = 0.05`. Independent blind rounds give at least one with
chance `1 − (19/20)^40`, which is `0.87` to two decimals, and at least eight with chance
`Σ_{j ≥ 8} C(40, j)·(1/20)^j·(19/20)^(40 − j)`, which is `0.0007` to four decimals. -/
theorem worked_spells :
    |1 - (19 / 20 : ℝ) ^ 40 - 87 / 100| ≤ 1 / 200 ∧
      |(∑ j ∈ Finset.Icc 8 40, ((40 : ℕ).choose j : ℝ) * (1 / 20) ^ j * (19 / 20) ^ (40 - j)) - 7 / 10000| ≤
        1 / 20000 := by
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    constructor <;> norm_num
  · rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    rw [show (40 + 1 - 8 : ℕ) = 33 from rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [abs_le]
    constructor <;> norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

/-- **Panel sizes under decaying charges (Section 7, before Proposition 7.11).** With `q_J = 1/4` and `ε_W = 1/100`, the
`j`-th trial meets the charge `ε_W/(j(j + 1))` with a unanimous panel of `k` judges exactly when
`q_J^k ≤ ε_W/(j(j + 1))` (`Veil.panel_size_iff`). At the millionth trial the least such `k` is `24`; at the first it is
`4`. -/
theorem worked_panel_sizes :
    (∀ k : ℕ, (1 / 4 : ℝ) ^ k ≤ (1 / 100) / (10 ^ 6 * (10 ^ 6 + 1)) ↔ 24 ≤ k) ∧
      (∀ k : ℕ, (1 / 4 : ℝ) ^ k ≤ (1 / 100) / (1 * (1 + 1)) ↔ 4 ≤ k) := by
  have hf : ∀ k, (fun k : ℕ => (1 / 4 : ℝ) ^ k) (k + 1) ≤ (fun k : ℕ => (1 / 4 : ℝ) ^ k) k :=
    fun k => pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  exact ⟨antitone_le_iff _ hf _ 24 (by norm_num) (by norm_num) (by norm_num),
    antitone_le_iff _ hf _ 4 (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Judges wrong together (Section 7, after Proposition 7.11).** With `ε_W = 1/100`, `s_J = 10⁻⁶` and `q_J = 1/4`: a
trial `j ≥ 1` can meet the decaying charge only while the floor `s_J` is below it, `s_J < ε_W/(j(j + 1))`, which holds
exactly for `j ≤ 99`; charging each trial `2·s_J` allows `ε_W/(2·s_J) = 5000` trials, each met by a panel of `k` judges,
`s_J + (1 − s_J)·q_J^k ≤ 2·s_J`, exactly when `k ≥ 10`. -/
theorem worked_trial_floor :
    (∀ j : ℕ, 1 ≤ j → ((1 / 10 ^ 6 : ℝ) < (1 / 100) / (j * (j + 1)) ↔ j ≤ 99)) ∧
      (1 / 100 : ℝ) / (2 * (1 / 10 ^ 6)) = 5000 ∧
      (∀ k : ℕ, (1 / 10 ^ 6 : ℝ) + (1 - 1 / 10 ^ 6) * (1 / 4) ^ k ≤ 2 * (1 / 10 ^ 6) ↔ 10 ≤ k) := by
  refine ⟨fun j hj => ?_, by norm_num, ?_⟩
  · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    rw [lt_div_iff₀ (by positivity)]
    constructor
    · intro h
      by_contra h99
      push_neg at h99
      have : (100 : ℝ) ≤ j := by exact_mod_cast h99
      nlinarith
    · intro h99
      have : (j : ℝ) ≤ 99 := by exact_mod_cast h99
      nlinarith
  · refine antitone_le_iff (fun k : ℕ => (1 / 10 ^ 6 : ℝ) + (1 - 1 / 10 ^ 6) * (1 / 4) ^ k) (fun k => ?_) _ 10
      (by norm_num) (by norm_num) (by norm_num)
    have := pow_le_pow_of_le_one (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (Nat.le_add_right k 1)
    nlinarith

/-- **The lock window's numbers (Section 9.4, after Proposition 9.7).** A quarter of the evidence surfaces at the rate
`3/10` and the rest at `1/50`; after `H` rounds the share still hidden is `(1/4)·(7/10)^H + (3/4)·(49/50)^H`. The first
round's rate is `9/100`; a window set at that rate for `z = 1/20` is the least `H` with `(91/100)^H ≤ 1/20`, which is
`32`, and leaves `0.393` hidden (to three decimals); the least window that leaves at most `1/20` hidden is `135`. With
`p₀ = 1/10` and `λ = 1/50`, `p₀ + (1 − p₀)·(1 − (49/50)^H)` is `0.399`, `0.672` and `0.956` (to three decimals) at
`H = 20, 50, 149` (`Veil.lock_catch`). -/
theorem worked_lock_numbers :
    (1 / 4 : ℝ) * (3 / 10) + 3 / 4 * (1 / 50) = 9 / 100 ∧
      (∀ H : ℕ, (91 / 100 : ℝ) ^ H ≤ 1 / 20 ↔ 32 ≤ H) ∧
      |(1 / 4 : ℝ) * (7 / 10) ^ 32 + 3 / 4 * (49 / 50) ^ 32 - 393 / 1000| ≤ 1 / 2000 ∧
      (∀ H : ℕ, (1 / 4 : ℝ) * (7 / 10) ^ H + 3 / 4 * (49 / 50) ^ H ≤ 1 / 20 ↔ 135 ≤ H) ∧
      |(1 / 10 : ℝ) + (1 - 1 / 10) * (1 - (49 / 50) ^ 20) - 399 / 1000| ≤ 1 / 2000 ∧
      |(1 / 10 : ℝ) + (1 - 1 / 10) * (1 - (49 / 50) ^ 50) - 672 / 1000| ≤ 1 / 2000 ∧
      |(1 / 10 : ℝ) + (1 - 1 / 10) * (1 - (49 / 50) ^ 149) - 956 / 1000| ≤ 1 / 2000 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact antitone_le_iff (fun H : ℕ => (91 / 100 : ℝ) ^ H)
      (fun H => pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ H)) _ 32 (by norm_num) (by norm_num)
      (by norm_num)
  · rw [abs_le]
    constructor <;> norm_num
  · refine antitone_le_iff (fun H : ℕ => (1 / 4 : ℝ) * (7 / 10) ^ H + 3 / 4 * (49 / 50) ^ H) (fun H => ?_) _
      135 (by norm_num) (by norm_num) (by norm_num)
    have h1 := pow_le_pow_of_le_one (a := (7 / 10 : ℝ)) (by norm_num) (by norm_num) (Nat.le_add_right H 1)
    have h2 := pow_le_pow_of_le_one (a := (49 / 50 : ℝ)) (by norm_num) (by norm_num) (Nat.le_add_right H 1)
    nlinarith
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num

/-- **What a stake buys (Section 9.3, its worked example).** With three authorizers and `m = 6`,
`G = γ·m·ῑ = (1/1000)·6·(1/100 + (99/100)·(77/500)^3)`, which is `8.17·10⁻⁵` to three digits. With `a = 9·10⁻⁵`,
`n = 100` and demand above the cap, the common cap is `a/(G + 100·u)` when every party's record is `u`, and the work
served is `100` times it: `110.2` at `u = 0`, `49.5` at `u = 10⁻⁶` and `15.5` at `u = 5·10⁻⁶`; lowering `u` from
`5·10⁻⁶` to `5·10⁻⁷` gains `52.9` units (each to one decimal). -/
theorem worked_stake :
    |(1 / 1000 : ℝ) * 6 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3) - 817 / 10 ^ 7| ≤ 1 / (2 * 10 ^ 7) ∧
      ∀ G : ℝ, G = 1 / 1000 * 6 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3) →
        |100 * ((9 / 10 ^ 5) / (G + 100 * 0)) - 1102 / 10| ≤ 1 / 20 ∧
        |100 * ((9 / 10 ^ 5) / (G + 100 * (1 / 10 ^ 6))) - 495 / 10| ≤ 1 / 20 ∧
        |100 * ((9 / 10 ^ 5) / (G + 100 * (5 / 10 ^ 6))) - 155 / 10| ≤ 1 / 20 ∧
        |100 * ((9 / 10 ^ 5) / (G + 100 * (5 / 10 ^ 7))) - 100 * ((9 / 10 ^ 5) / (G + 100 * (5 / 10 ^ 6))) -
          529 / 10| ≤ 1 / 20 := by
  refine ⟨?_, fun G hG => ?_⟩
  · rw [abs_le]
    constructor <;> norm_num
  · subst hG
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- **A tightening pays only if few leave (Section 9.2, its illustration).** If a tightening lowers the inside hazard
per unit from `1.0·10⁻⁶` to `0.8·10⁻⁶` and the share `x ∈ [0, 1]` of honest work leaves for an outside route with hazard
`5·10⁻⁶` per unit, the hazard per unit of the work does not rise exactly when `x ≤ 0.2/4.2`, which is `4.8%` to one
decimal. -/
theorem worked_tightening :
    (∀ x : ℝ, (1 - x) * (8 / 10 ^ 7) + x * (5 / 10 ^ 6) ≤ 1 / 10 ^ 6 ↔ x ≤ (2 / 10) / (42 / 10)) ∧
      |(2 / 10 : ℝ) / (42 / 10) - 48 / 1000| ≤ 1 / 2000 := by
  refine ⟨fun x => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · norm_num at h ⊢
    linarith
  · norm_num at h ⊢
    linarith
  · rw [abs_le]
    constructor <;> norm_num

/-- **Potency and escape together (Section 11, "Potency and escape together").** Kinds of attempt `i` (a finite type)
occur with chances `w i ≥ 0`, harm with potency `γ i` when they escape, and escape with chance `ι i ≥ 0`. If `Γ` bounds
every potency, the chance of a harm `Σ w·γ·ι` is at most `Γ·Σ w·ι`. The product of the means is not a bound: two kinds
of chance `1/2`, one caught always and harmless, the other never caught and harmful with chance `1`, give `1/2` against
`(1/2)·(1/2) = 1/4`. -/
theorem worked_potency {κ : Type} [Fintype κ] (w γ ι : κ → ℝ) (Γ : ℝ) (hw : ∀ i, 0 ≤ w i) (hι : ∀ i, 0 ≤ ι i)
    (hγ : ∀ i, γ i ≤ Γ) :
    ∑ i, w i * γ i * ι i ≤ Γ * ∑ i, w i * ι i ∧
      ∑ i : Fin 2, (1 / 2 : ℝ) * ![0, 1] i * ![0, 1] i = 1 / 2 ∧
      (∑ i : Fin 2, (1 / 2 : ℝ) * ![0, 1] i) * (∑ i : Fin 2, (1 / 2 : ℝ) * ![0, 1] i) = 1 / 4 := by
  refine ⟨?_, by norm_num [Fin.sum_univ_two], by norm_num [Fin.sum_univ_two]⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [mul_nonneg (sub_nonneg.2 (hγ i)) (mul_nonneg (hw i) (hι i))]

/-- **Seats against a quorum (Section 13, after Proposition 13.6, and "A state as the attacker").** Among `100` seats
with a two-thirds quorum `Q = 67`, the harmful level `min(2Q − N, N − Q + 1)` is `z = 34` (`Veil.harmfulLevel`). Six
units at a cap of `5` and a room of `2` hold `32 < 34`; at a cap of `6` they hold `38 ≥ 34`. With the room of `2`, `j`
states acting together may host `h` seats each exactly when `j·h + 2 < 34`: at most `31` for one state, `15` for two,
`10` for three; and the `100` seats need at least `4`, `7` and `10` jurisdictions. A state that also fields six fronts
at the cap of `5` may host `h` seats exactly when `h ≤ 1`. -/
theorem worked_seats :
    min (2 * 67 - 100) (100 - 67 + 1) = 34 ∧ 6 * 5 + 2 < 34 ∧ 34 ≤ 6 * 6 + 2 ∧
      (∀ h : ℕ, 1 * h + 2 < 34 ↔ h ≤ 31) ∧ (∀ h : ℕ, 2 * h + 2 < 34 ↔ h ≤ 15) ∧
      (∀ h : ℕ, 3 * h + 2 < 34 ↔ h ≤ 10) ∧
      (∀ J : ℕ, 100 ≤ J * 31 ↔ 4 ≤ J) ∧ (∀ J : ℕ, 100 ≤ J * 15 ↔ 7 ≤ J) ∧ (∀ J : ℕ, 100 ≤ J * 10 ↔ 10 ≤ J) ∧
      (∀ h : ℕ, 6 * 5 + 2 + h < 34 ↔ h ≤ 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun h => by omega, fun h => by omega, fun h => by omega,
    fun J => by omega, fun J => by omega, fun J => by omega, fun h => by omega⟩

/-- **An outsider's catch-up (Section 13, after Proposition 13.8).** An outsider with the share `φ` of capability
gaining the factor `1 + ζ` a generation reaches the insiders, `1 − φ ≤ φ·(1 + ζ)^t`, in generation `t`
(`Veil.catch_up_iff`; the case `φ = 5%`, `ζ = 30%` is `Veil.catch_up_example`). At `φ = 1%`, `ζ = 30%` the first such
generation is the eighteenth; at `φ = 5%`, `ζ = 10%`, the thirty-first. -/
theorem worked_catch_up :
    (∀ t : ℕ, 1 - (1 / 100 : ℝ) ≤ 1 / 100 * (1 + 3 / 10) ^ t ↔ 18 ≤ t) ∧
      (∀ t : ℕ, 1 - (1 / 20 : ℝ) ≤ 1 / 20 * (1 + 1 / 10) ^ t ↔ 31 ≤ t) := by
  refine ⟨?_, ?_⟩
  · refine monotone_le_iff (fun t : ℕ => 1 / 100 * (1 + 3 / 10 : ℝ) ^ t) (fun t => ?_) _ 18 (by norm_num)
      (by norm_num) (by norm_num)
    have := pow_le_pow_right₀ (a := (1 + 3 / 10 : ℝ)) (by norm_num) (Nat.le_add_right t 1)
    nlinarith
  · refine monotone_le_iff (fun t : ℕ => 1 / 20 * (1 + 1 / 10 : ℝ) ^ t) (fun t => ?_) _ 31 (by norm_num)
      (by norm_num) (by norm_num)
    have := pow_le_pow_right₀ (a := (1 + 1 / 10 : ℝ)) (by norm_num) (Nat.le_add_right t 1)
    nlinarith

/-- **Review under a flood (Section 14, after Proposition 14.1).** Honest filings of burst `20` and rate `10`, six
adversarial units at a quota of burst `5` and rate `1`, and review completing `Ω = 20` a round after a delay `T = 1`:
`Y₀ = 20 + 6·5`, `Y₁ = 10 + 6·1 ≤ Ω`; the backlog bound `Y₀ + Y₁·T` is `66` and the wait bound `T + Y₀/Ω` is `3.5`
(`Veil.backlog_le`, `wait_le`). -/
theorem worked_backlog :
    (10 + 6 * 1 : ℝ) ≤ 20 ∧ (20 + 6 * 5 : ℝ) + (10 + 6 * 1) * 1 = 66 ∧ (1 : ℝ) + (20 + 6 * 5) / 20 = 7 / 2 := by
  norm_num

/-- **How many plants deter (Section 14, after Proposition 14.6).** A judge moved by loss decides correctly exactly when
the share of plants exceeds `(g + e)/((g + e) + (1 − r)·(L − e))` (`Veil.plants_iff`). With `g = 1` and `L = 100`:
`1/101` when `e = 0` and `r = 0`; `1/51` when the judge recognizes half the plants (`r = 1/2`); `11/101` when a correct
decision costs it `e = 10`. -/
theorem worked_plants_deter :
    ((1 : ℝ) + 0) / ((1 + 0) + (1 - 0) * (100 - 0)) = 1 / 101 ∧
      ((1 : ℝ) + 0) / ((1 + 0) + (1 - 1 / 2) * (100 - 0)) = 1 / 51 ∧
      ((1 : ℝ) + 10) / ((1 + 10) + (1 - 0) * (100 - 10)) = 11 / 101 := by
  norm_num

/-- **Outcomes that need several roles (Section 14, after Proposition 14.9).** A coalition holding `S` of `N` roles
completes an outcome that needs `k` distinct roles alone with chance `C(S, k)/C(N, k)` (`Veil.composite_le`): `0.0092`
for `32` of `100` at `k = 4`; `0.0031` for `6` of `20` at `k = 4` and `0.0175` at `k = 3` (to four decimals). -/
theorem worked_composite :
    |((32 : ℕ).choose 4 : ℝ) / ((100 : ℕ).choose 4) - 92 / 10000| ≤ 1 / 20000 ∧
      |((6 : ℕ).choose 4 : ℝ) / ((20 : ℕ).choose 4) - 31 / 10000| ≤ 1 / 20000 ∧
      |((6 : ℕ).choose 3 : ℝ) / ((20 : ℕ).choose 3) - 175 / 10000| ≤ 1 / 20000 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

/-- **The simpler lock bound's count (Section 9.4, after Proposition 9.7).** At `λ = 1/50` and `z = 1/20` the simpler
bound `ln(1/z)/λ` (`Veil.lock_simple`) lies in `(149, 150]`, so it asks `150` rounds where `149` are enough
(`Veil.lock_example`). -/
theorem worked_lock_simple :
    (149 : ℝ) < Real.log (1 / (1 / 20)) / (1 / 50) ∧ Real.log (1 / (1 / 20)) / (1 / 50) ≤ 150 := by
  obtain ⟨h1, h2⟩ := log_20
  rw [show (1 : ℝ) / (1 / 20) = 20 by norm_num]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_le_iff₀ (by norm_num)]
    linarith

/-- **A successor's inputs (Section 14, after Proposition 14.7).** With `ε₂ = 1/100`, `n_ε + 1 = 100` and screening that
stops `99%` (`d = 99/100`), the condition `(m·q + ψ)·M ≤ ε₂·(n_ε + 1)/(1 − d)` of `Veil.inputs_share` allows the
coalition and the newcomers `100` units together, which of `10^8` units of input is the share `10⁻⁶`. -/
theorem worked_inputs :
    (1 / 100 : ℝ) * 100 / (1 - 99 / 100) = 100 ∧ (100 : ℝ) / 10 ^ 8 = 1 / 10 ^ 6 := by
  norm_num

end Veil.Worked
