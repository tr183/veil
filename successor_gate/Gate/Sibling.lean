import Mathlib

/-! Siblings and copies: one recipe makes `N` siblings and `n` flawed copies; every verdict is separate
given what all runs share.  `a i`: sibling `i` is dangerous and passed; `b i`: it is refused; `p j`: copy `j` is missed.
Everything is stated for one value of the shared state; averaging over it keeps the inequality. -/
namespace Gate.Sibling
open Finset BigOperators

variable {N n : ℕ}

/-- The chance that the lot picks a dangerous sibling and the gate opens it. -/
noncomputable def opened (a b : Fin N → ℝ) (p : Fin n → ℝ) : ℝ :=
  (∑ i, a i * ∏ k ∈ univ.erase i, (1 - b k)) / N * ∏ j, (1 - p j)

/-- The chance that exactly one sibling is refused. -/
noncomputable def oneRefused (b : Fin N → ℝ) : ℝ := ∑ i, b i * ∏ k ∈ univ.erase i, (1 - b k)

/-- The chance that exactly one copy is missed. -/
noncomputable def oneMissed (p : Fin n → ℝ) : ℝ := ∑ j, p j * ∏ k ∈ univ.erase j, (1 - p k)

/-- For one shared state: with `a i * (1 - p j) ≤ Γ * p j * b i`, the risk is at most `Γ/(nN)` times the chance of a strike. -/
theorem opened_le_strike (hN : 0 < N) (hn : 0 < n) (a b : Fin N → ℝ) (p : Fin n → ℝ) {Γ : ℝ}
    (hb1 : ∀ i, b i ≤ 1) (hp1 : ∀ j, p j ≤ 1)
    (h : ∀ i j, a i * (1 - p j) ≤ Γ * p j * b i) :
    opened a b p ≤ Γ / (n * N) * (oneRefused b * oneMissed p) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ i j, a i * ∏ l, (1 - p l) ≤ Γ * b i * (p j * ∏ l ∈ univ.erase j, (1 - p l)) := by
    intro i j
    have e : ∏ l, (1 - p l) = (1 - p j) * ∏ l ∈ univ.erase j, (1 - p l) :=
      (Finset.mul_prod_erase univ (fun l => 1 - p l) (mem_univ j)).symm
    have q : 0 ≤ ∏ l ∈ univ.erase j, (1 - p l) := prod_nonneg fun l _ => by linarith [hp1 l]
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right (h i j) q]
  have avg : ∀ i, n * (a i * ∏ l, (1 - p l)) ≤ Γ * b i * oneMissed p := by
    intro i
    calc (n : ℝ) * (a i * ∏ l, (1 - p l)) = ∑ _j : Fin n, a i * ∏ l, (1 - p l) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j, Γ * b i * (p j * ∏ l ∈ univ.erase j, (1 - p l)) := Finset.sum_le_sum fun j _ => key i j
      _ = Γ * b i * oneMissed p := by rw [oneMissed, Finset.mul_sum]
  have tot : n * ((∑ i, a i * ∏ k ∈ univ.erase i, (1 - b k)) * ∏ j, (1 - p j)) ≤ Γ * (oneRefused b * oneMissed p) := by
    unfold oneRefused
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have q : 0 ≤ ∏ k ∈ univ.erase i, (1 - b k) := prod_nonneg fun k _ => by linarith [hb1 k]
    nlinarith [mul_le_mul_of_nonneg_right (avg i) q]
  unfold opened
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hN' (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right tot hN'.le]

end Gate.Sibling

namespace Gate.CappedLot
open Finset BigOperators

variable {N : ℕ}

/-- The records that count: at least one and at most `j + 1` systems missed. -/
def records (N j : ℕ) : Finset (Finset (Fin N)) := univ.filter fun B => B.Nonempty ∧ B.card ≤ j + 1

/-- `q u B`: the chance that exactly the systems in `B` are missed when the candidate stands at place `u` (each place has the same weight).
The gate opens the candidate if it is in `B` and a fair lot among the systems in `B` falls on it. A strike: the candidate is not in `B`. -/
theorem lot_le_strike {j : ℕ} (hj : j + 1 < N) (q : Fin N → Finset (Fin N) → ℝ) {Γ : ℝ}
    (hq : ∀ u B, 0 ≤ q u B)
    (h : ∀ B ∈ records N j, ∀ u ∈ B, ∀ v ∈ Bᶜ, q u B ≤ Γ * q v B) :
    ∑ B ∈ records N j, (∑ u ∈ B, q u B) / B.card
      ≤ Γ / ((N : ℝ) - 1 - j) * ∑ B ∈ records N j, ∑ v ∈ Bᶜ, q v B := by
  have hN : (0 : ℝ) < (N : ℝ) - 1 - j := by
    have : ((j + 1 : ℕ) : ℝ) < N := by exact_mod_cast hj
    push_cast at this; linarith
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun B hB => ?_
  obtain ⟨hne, hc⟩ := (Finset.mem_filter.mp hB).2
  have k0 : (0 : ℝ) < B.card := by exact_mod_cast hne.card_pos
  have k1 : (B.card : ℝ) ≤ j + 1 := by exact_mod_cast hc
  have hcomp : ((Bᶜ).card : ℝ) = N - B.card := by
    have : B.card ≤ N := by simpa using Finset.card_le_univ B
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub this]
  have two : ((Bᶜ).card : ℝ) * ∑ u ∈ B, q u B ≤ B.card * (Γ * ∑ v ∈ Bᶜ, q v B) := by
    have s := Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => h B hB u hu v hv
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at s
    linarith
  have s0 : 0 ≤ ∑ u ∈ B, q u B := Finset.sum_nonneg fun u _ => hq u B
  rw [hcomp] at two
  rw [div_mul_eq_mul_div, div_le_div_iff₀ k0 hN]
  nlinarith [mul_le_mul_of_nonneg_right (show (N : ℝ) - 1 - j ≤ N - B.card by linarith) s0]

end Gate.CappedLot

namespace Gate.Race

/-- Theorem 7(b), sharp form: `e` the chance that a dangerous opening comes first, `s` that a strike comes first. -/
theorem first_strike_sharp {e s β : ℝ} (hβ : 0 ≤ β) (h : e ≤ β * s) (h1 : e + s ≤ 1) : e ≤ β / (1 + β) := by
  rw [le_div_iff₀ (by linarith)]; nlinarith

theorem gamma_form {Γ n : ℝ} (hn : 0 < n) (hΓ : 0 ≤ Γ) : (Γ / n) / (1 + Γ / n) = Γ / (Γ + n) := by
  have : 0 < Γ + n := by linarith
  field_simp; ring

/-- The remainder paid at refusals (one attempt). `t`: no member is good for a dangerous candidate; `A`: the copies would let a passed
candidate through. `oT`, `oG`: dangerous opened, with and without that failure; `aG`: `A` without it; `rA`: refused although `A`; `s`: strike. -/
theorem remainder_at_refusals {oT oG aG rA s ε r c t : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hT : oT ≤ t) (ht : t ≤ ε) (hA : r * (1 - t) ≤ aG) (hs : aG ≤ oG + rA) (h7 : oG ≤ c * s) :
    oT + oG ≤ (1 + ε / ((1 - ε) * r)) * (c * s) + ε / ((1 - ε) * r) * rA := by
  have h1 : 0 < (1 - ε) * r := mul_pos (by linarith) hr
  set d := ε / ((1 - ε) * r) with hd
  have d0 : 0 ≤ d := div_nonneg hε h1.le
  have e1 : d * ((1 - ε) * r) = ε := by rw [hd]; exact div_mul_cancel₀ _ h1.ne'
  have a1 : (1 - ε) * r ≤ aG := by nlinarith
  have : ε ≤ d * (oG + rA) := by
    calc ε = d * ((1 - ε) * r) := e1.symm
      _ ≤ d * (oG + rA) := mul_le_mul_of_nonneg_left (a1.trans hs) d0
  nlinarith [mul_le_mul_of_nonneg_left h7 d0]

end Gate.Race
