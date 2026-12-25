/-
veil: release 57, what no rule for findings can do (Proposition 7.20a). PROOFS, 23 December 2026.
The statements are those of statements/FindingsLimit_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.JoinedLaw

/-!
# Veil.FindingsLimit: what no rule for findings can do

Proposition 7.20a of version 5, and the weaker adversary of Section S5.7. Entries, outcomes of attempts, and the lots
of a rule live in measurable spaces of any kind, countable or not. A life has no end, and its law is the one that the
Ionescu-Tulcea theorem gives. Events are numbered from `1`, and event `n + 1` follows a past of `n` events.

1. Paths. 2. One event, in relative entropy: Gibbs' inequality in the place of densities over a whole record, so no
   space has to be standard.
3. `Setting`, `Setting.Ratio` (the premise), `Setting.play` and `Setting.life` (an adversary), `Setting.mimic` (its
   other requests, the text's `R`), and a rule for findings (`everFound`, `foundFirst`, `harmFirst`).
4. Proposition 7.20a. `mimic_event`: one event of the mimic; `mimic_record_le`: any record without a harm is at most as
   likely as for the honest party. `mimic_found_le`: part (a). `mimic_harms_within`, `mimic_harms_ever`: part (b).
   `two_chances`: the text after it.
5. The adversary of Section S5.7, which attempts at event `t` with chance `c/t` and otherwise sends requests such as an
   honest party sends. `slow_entropy`: one event in relative entropy; `slow_record_le`, `slow_record_close`: its record;
   `slow_found_le`, `slow_harms_ever`: (a) and the long run of (b), with `ε` raised by `c π √((Λ - 1)/12)`;
   `slow_raise_small`: a raise as small as it likes.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.FindingsLimit

open Veil.JoinedLaw (Past past)

/-! ### 1. Paths of events -/

section Paths

variable {E : Type*} [MeasurableSpace E]

/-- (definition) A path whose coordinates up to `n` are the past `p.1`, and whose later ones are all `p.2`. -/
def nextPath (n : ℕ) (p : Past (fun _ => E) n × E) : ℕ → E := fun i =>
  if h : i ≤ n then p.1 ⟨i, Finset.mem_Iic.2 h⟩ else p.2

/-- (helper) Joining the next coordinate to the past is measurable. -/
theorem measurable_nextPath (n : ℕ) : Measurable (nextPath (E := E) n) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i ≤ n
  · simp only [nextPath, h, dite_true]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [nextPath, h, dite_false]
    exact measurable_snd

/-- (definition) The function `f` of a path depends on the coordinates up to `n` alone. -/
def UpTo {β : Type*} (n : ℕ) (f : (ℕ → E) → β) : Prop := ∀ x y : ℕ → E, (∀ i ≤ n, x i = y i) → f x = f y

omit [MeasurableSpace E] in
/-- (helper) The coordinates up to `n` are the past's. -/
theorem nextPath_le (n : ℕ) (x : ℕ → E) (u : E) (i : ℕ) (hi : i ≤ n) : nextPath n (past n x, u) i = x i := by
  simp [nextPath, hi]

omit [MeasurableSpace E] in
/-- (helper) Coordinate `n + 1` is the new one. -/
theorem nextPath_self (n : ℕ) (p : Past (fun _ => E) n × E) : nextPath n p (n + 1) = p.2 := by
  simp [nextPath]

omit [MeasurableSpace E] in
/-- (helper) The past and the next coordinate give the path back, up to `n + 1`. -/
theorem nextPath_eq (n : ℕ) (x : ℕ → E) (i : ℕ) (hi : i ≤ n + 1) : nextPath n (past n x, x (n + 1)) i = x i := by
  rcases Nat.le_succ_iff.1 hi with h | rfl
  · exact nextPath_le n x _ i h
  · exact nextPath_self n _

variable (κ : (n : ℕ) → Kernel (Past (fun _ => E) n) E) [∀ n, IsMarkovKernel (κ n)]

/-- (helper) The mean of a function of the coordinates up to `n + 1`: draw the past, and then the next one. -/
theorem integral_next (z₀ : Past (fun _ => E) 0) (n : ℕ) (f : (ℕ → E) → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hn : UpTo (n + 1) f) :
    ∫ x, f x ∂(Kernel.traj (X := fun _ => E) κ 0 z₀) = ∫ x, ∫ u, f (nextPath n (past n x, u)) ∂(κ n (past n x))
      ∂(Kernel.traj (X := fun _ => E) κ 0 z₀) := by
  have hm : Measurable fun ω : ℕ → E => (past (E := fun _ => E) n ω, ω (n + 1)) :=
    (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply _)
  have hg := hf.comp (measurable_nextPath (E := E) n)
  have h1 := integral_map (μ := Kernel.traj (X := fun _ => E) κ 0 z₀) hm.aemeasurable hg.aestronglyMeasurable
  have h2 : ∀ x, (f ∘ nextPath n) (past n x, x (n + 1)) = f x := fun x => hn _ _ (nextPath_eq n x)
  simp_rw [h2] at h1
  rw [← h1, ← Kernel.partialTraj_compProd_eq_map_traj (Nat.zero_le n), Measure.integral_compProd,
    ← Kernel.traj_map_frestrictLe_apply, integral_map (Preorder.measurable_frestrictLe n).aemeasurable]
  · rfl
  · exact (hg.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
  · exact Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun p => hB _)

/-- (helper) A function of the start alone is known. -/
theorem integral_start (z₀ : Past (fun _ => E) 0) (e₀ : E) (h0 : ∀ i, z₀ i = e₀) (f : (ℕ → E) → ℝ) (hf : Measurable f)
    (hn : UpTo 0 f) : ∫ x, f x ∂(Kernel.traj (X := fun _ => E) κ 0 z₀) = f fun _ => e₀ := by
  have hg : Measurable fun z : Past (fun _ => E) 0 => f (fun _ => z ⟨0, Finset.mem_Iic.2 le_rfl⟩) :=
    hf.comp (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  have h1 := integral_map (μ := Kernel.traj (X := fun _ => E) κ 0 z₀)
    (Preorder.measurable_frestrictLe 0).aemeasurable hg.aestronglyMeasurable
  rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
    integral_dirac' _ _ hg.stronglyMeasurable, h0] at h1
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun x => hn _ _ fun i hi => ?_)
  obtain rfl : i = 0 := Nat.le_zero.1 hi
  rfl

end Paths

/-! ### 2. One event, in relative entropy -/

section Gibbs

variable {X : Type*} [MeasurableSpace X]

/-- (helper) An elementary inequality: `m v ≤ m² - 2 m + e^v` for `m ≥ 0`. -/
theorem young (m v : ℝ) (hm : 0 ≤ m) : m * v ≤ m ^ 2 - 2 * m + Real.exp v := by
  rcases hm.eq_or_lt with rfl | hm
  · simpa using (Real.exp_pos v).le
  have h1 := Real.log_le_sub_one_of_pos hm
  have h2 := Real.add_one_le_exp (v - Real.log m)
  rw [Real.exp_sub, Real.exp_log hm, le_div_iff₀ hm] at h2
  nlinarith

/-- (helper) One event, seen through a payoff `G` on its entry. If `Q` has at most `Λ` times the chances of `P`, the
mixture of `Q`, with weight `a`, and `P` has a relative entropy from `P` of at most `a² (Λ - 1)`, and by Gibbs'
inequality the mean of `G` under it is at most `log E_P[e^G] + a² (Λ - 1)`. -/
theorem gibbs_step (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {Λ a L : ℝ}
    (hQ : ∀ s, MeasurableSet s → Q.real s ≤ Λ * P.real s) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (G : X → ℝ)
    (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hGL : ∀ x, G x ≤ L) :
    a * ∫ x, G x ∂Q + (1 - a) * ∫ x, G x ∂P ≤ Real.log (∫ x, Real.exp (G x) ∂P) + a ^ 2 * (Λ - 1) := by
  have hΛ : 1 ≤ Λ := by simpa using hQ Set.univ MeasurableSet.univ
  have hle : Q ≤ ENNReal.ofReal Λ • P := by
    refine Measure.le_iff.2 fun t ht => ?_
    rw [_root_.smul_apply, smul_eq_mul, ← ofReal_measureReal, ← ofReal_measureReal,
      ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (hQ t ht)
  have hac : Q ≪ P := (Measure.absolutelyContinuous_of_le hle).trans (Measure.smul_absolutelyContinuous)
  set q : X → ℝ := fun x => (Q.rnDeriv P x).toReal with hq
  have hqm : Measurable q := (Measure.measurable_rnDeriv Q P).ennreal_toReal
  have hq0 : ∀ x, 0 ≤ q x := fun x => ENNReal.toReal_nonneg
  have hqΛ : ∀ᵐ x ∂P, q x ≤ Λ := by
    have : Q.rnDeriv P ≤ᵐ[P] fun _ => ENNReal.ofReal Λ := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv Q P) fun s hs _ => ?_
      rw [setLIntegral_const]
      exact (Measure.setLIntegral_rnDeriv_le s).trans (Measure.le_iff.1 hle s hs)
    filter_upwards [this] with x hx
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hx
  have hint : ∀ f : X → ℝ, Measurable f → ∀ B, (∀ᵐ x ∂P, |f x| ≤ B) → Integrable f P := fun f hf B hB =>
    Integrable.of_bound hf.aestronglyMeasurable B hB
  have hqi : Integrable q P := hint q hqm Λ (hqΛ.mono fun x hx => by rwa [abs_of_nonneg (hq0 x)])
  have hq1 : ∫ x, q x ∂P = 1 := by
    have := integral_rnDeriv_smul (f := fun _ => (1 : ℝ)) hac
    simpa using this
  have hqG : ∫ x, G x ∂Q = ∫ x, q x * G x ∂P := by
    have := integral_rnDeriv_smul (f := G) hac
    simpa [smul_eq_mul] using this.symm
  have hq2i : Integrable (fun x => q x ^ 2) P := hint _ (hqm.pow_const 2) (Λ ^ 2) (hqΛ.mono fun x hx => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hq0 x) hx 2)
  have hq2 : ∫ x, q x ^ 2 ∂P ≤ Λ := by
    calc ∫ x, q x ^ 2 ∂P ≤ ∫ x, Λ * q x ∂P := integral_mono_ae hq2i (hqi.const_mul Λ)
          (hqΛ.mono fun x hx => by have := hq0 x; simp only; nlinarith)
      _ = Λ := by rw [integral_const_mul, hq1, mul_one]
  have hei : Integrable (fun x => Real.exp (G x)) P := hint _ hG.exp (Real.exp L)
    (ae_of_all _ fun x => by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (hGL x))
  have hGi : Integrable G P := hint G hG L (ae_of_all _ fun x => by rw [abs_of_nonneg (hG0 x)]; exact hGL x)
  have hqGi : Integrable (fun x => q x * G x) P := hint _ (hqm.mul hG) (Λ * L) (hqΛ.mono fun x hx => by
    rw [abs_of_nonneg (mul_nonneg (hq0 x) (hG0 x))]
    exact mul_le_mul hx (hGL x) (hG0 x) (by linarith))
  set Z := ∫ x, Real.exp (G x) ∂P with hZ
  have hZ1 : 1 ≤ Z := by
    have := integral_mono (integrable_const (μ := P) (1 : ℝ)) hei fun x => Real.one_le_exp (hG0 x)
    simpa using this
  have hZ0 : 0 < Z := by linarith
  have hm0 : ∀ x, 0 ≤ a * q x + (1 - a) := fun x => by have := mul_nonneg ha0 (hq0 x); linarith
  have hpt : ∀ x, (a * q x + (1 - a)) * (G x - Real.log Z)
      ≤ (a * q x + (1 - a)) ^ 2 - 2 * (a * q x + (1 - a)) + Real.exp (G x) / Z := fun x => by
    have := young (a * q x + (1 - a)) (G x - Real.log Z) (hm0 x)
    rwa [Real.exp_sub, Real.exp_log hZ0] at this
  have h1 : ∫ x, (a * q x + (1 - a)) * (G x - Real.log Z) ∂P
      = a * ∫ x, q x * G x ∂P + (1 - a) * ∫ x, G x ∂P - Real.log Z := by
    have : ∀ x, (a * q x + (1 - a)) * (G x - Real.log Z)
        = a * (q x * G x) + (1 - a) * G x - (a * Real.log Z) * q x - (1 - a) * Real.log Z := fun x => by ring
    simp_rw [this]
    rw [integral_sub, integral_sub, integral_add, integral_const_mul, integral_const_mul, integral_const_mul, hq1]
    · simp; ring
    all_goals fun_prop
  have h2 : ∫ x, ((a * q x + (1 - a)) ^ 2 - 2 * (a * q x + (1 - a)) + Real.exp (G x) / Z) ∂P
      = a ^ 2 * (∫ x, q x ^ 2 ∂P - 1) := by
    have : ∀ x, (a * q x + (1 - a)) ^ 2 - 2 * (a * q x + (1 - a)) + Real.exp (G x) / Z
        = a ^ 2 * q x ^ 2 + (- 2 * a ^ 2) * q x + (a ^ 2 - 1) + Z⁻¹ * Real.exp (G x) := fun x => by
      field_simp; ring
    simp_rw [this]
    rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul, hq1,
      ← hZ, inv_mul_cancel₀ hZ0.ne']
    · simp; ring
    all_goals fun_prop
  have h3 := integral_mono (μ := P) (f := fun x => (a * q x + (1 - a)) * (G x - Real.log Z))
    (g := fun x => (a * q x + (1 - a)) ^ 2 - 2 * (a * q x + (1 - a)) + Real.exp (G x) / Z) ?_ ?_ hpt
  · rw [h1, h2] at h3
    rw [hqG]
    nlinarith [mul_le_mul_of_nonneg_left hq2 (sq_nonneg a)]
  · have : ∀ x, (a * q x + (1 - a)) * (G x - Real.log Z)
        = a * (q x * G x) + (1 - a) * G x - (a * Real.log Z) * q x - (1 - a) * Real.log Z := fun x => by ring
    simp_rw [this]
    fun_prop
  · have : ∀ x, (a * q x + (1 - a)) ^ 2 - 2 * (a * q x + (1 - a)) + Real.exp (G x) / Z
        = a ^ 2 * q x ^ 2 + (- 2 * a ^ 2) * q x + (a ^ 2 - 1) + Z⁻¹ * Real.exp (G x) := fun x => by
      field_simp; ring
    simp_rw [this]
    fun_prop

/-- (helper) The relative entropy itself, for the law `E` of an entry given no harm: `Q` with weight `a (1 - h)` and
`P` with weight `1 - a`, made a law. -/
theorem mixture_entropy_le (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {Λ a h : ℝ}
    (hQ : ∀ s, MeasurableSet s → Q.real s ≤ Λ * P.real s) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hah : a * h < 1) (E : Measure X) [IsProbabilityMeasure E]
    (hE : ∀ s, MeasurableSet s → E.real s = (a * (1 - h) * Q.real s + (1 - a) * P.real s) / (1 - a * h)) :
    InformationTheory.klDiv E P ≤ ENNReal.ofReal ((Λ - 1) * a ^ 2) := by
  have hΛ : 1 ≤ Λ := by simpa using hQ Set.univ MeasurableSet.univ
  set b := a * (1 - h) / (1 - a * h) with hb
  have hd : 0 < 1 - a * h := by linarith
  have hb0 : 0 ≤ b := div_nonneg (mul_nonneg ha0 (by linarith)) hd.le
  have hba : b ≤ a := by
    rw [hb, div_le_iff₀ hd]; nlinarith [mul_nonneg ha0 hh0]
  have hb1 : 1 - b = (1 - a) / (1 - a * h) := by rw [hb]; field_simp; ring
  have hle : Q ≤ ENNReal.ofReal Λ • P := by
    refine Measure.le_iff.2 fun t ht => ?_
    rw [_root_.smul_apply, smul_eq_mul, ← ofReal_measureReal, ← ofReal_measureReal,
      ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (hQ t ht)
  have hac : Q ≪ P := (Measure.absolutelyContinuous_of_le hle).trans (Measure.smul_absolutelyContinuous)
  set q : X → ℝ := fun x => (Q.rnDeriv P x).toReal with hq
  have hqm : Measurable q := (Measure.measurable_rnDeriv Q P).ennreal_toReal
  have hq0 : ∀ x, 0 ≤ q x := fun x => ENNReal.toReal_nonneg
  have hqΛ : ∀ᵐ x ∂P, q x ≤ Λ := by
    have : Q.rnDeriv P ≤ᵐ[P] fun _ => ENNReal.ofReal Λ := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv Q P) fun s hs _ => ?_
      rw [setLIntegral_const]
      exact (Measure.setLIntegral_rnDeriv_le s).trans (Measure.le_iff.1 hle s hs)
    filter_upwards [this] with x hx
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hx
  have hqi : Integrable q P := Integrable.of_bound hqm.aestronglyMeasurable Λ (hqΛ.mono fun x hx => by
    rwa [Real.norm_of_nonneg (hq0 x)])
  have hq2i : Integrable (fun x => q x ^ 2) P := Integrable.of_bound (hqm.pow_const 2).aestronglyMeasurable (Λ ^ 2)
    (hqΛ.mono fun x hx => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hq0 x) hx 2)
  have hq1 : ∫ x, q x ∂P = 1 := by simpa using integral_rnDeriv_smul (f := fun _ => (1 : ℝ)) hac
  have hq2 : ∫ x, q x ^ 2 ∂P ≤ Λ := by
    calc ∫ x, q x ^ 2 ∂P ≤ ∫ x, Λ * q x ∂P := integral_mono_ae hq2i (hqi.const_mul Λ)
          (hqΛ.mono fun x hx => by have := hq0 x; simp only; nlinarith)
      _ = Λ := by rw [integral_const_mul, hq1, mul_one]
  have hm0 : ∀ x, 0 ≤ b * q x + (1 - b) := fun x => by
    have := mul_nonneg hb0 (hq0 x); linarith
  have hEd : E = P.withDensity fun x => ENNReal.ofReal (b * q x + (1 - b)) := by
    refine Measure.ext fun s hs => ?_
    have hi : Integrable (fun x => b * q x + (1 - b)) P := (hqi.const_mul b).add (integrable_const _)
    have h1 : ∫ x in s, q x ∂P = Q.real s := Measure.setIntegral_toReal_rnDeriv hac s
    rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hm0),
      integral_add (hqi.const_mul b).integrableOn (integrable_const _), integral_const_mul, h1, setIntegral_const,
      ← ofReal_measureReal, hE s hs]
    congr 1
    rw [smul_eq_mul, hb1, hb]; ring
  have hmm : Measurable fun x => ENNReal.ofReal (b * q x + (1 - b)) := ((hqm.const_mul b).add_const _).ennreal_ofReal
  have hEac : E ≪ P := hEd ▸ withDensity_absolutelyContinuous _ _
  have hrn : (fun x => (E.rnDeriv P x).toReal) =ᵐ[P] fun x => b * q x + (1 - b) := by
    rw [hEd]
    filter_upwards [Measure.rnDeriv_withDensity P hmm] with x hx
    rw [hx, ENNReal.toReal_ofReal (hm0 x)]
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hEac]
  have h2 : ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (E.rnDeriv P x).toReal) ∂P
      ≤ ∫⁻ x, ENNReal.ofReal (b ^ 2 * (q x - 1) ^ 2) ∂P := by
    refine lintegral_mono_ae (hrn.mono fun x hx => ENNReal.ofReal_le_ofReal ?_)
    have hx' : (E.rnDeriv P x).toReal = b * q x + (1 - b) := hx
    rw [hx', InformationTheory.klFun_apply]
    rcases (hm0 x).eq_or_lt with h0 | h0
    · have : b * (q x - 1) = -1 := by linarith
      rw [← mul_pow, this, ← h0]; simp
    · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h0) h0.le
      nlinarith
  refine h2.trans ?_
  have h3 : ∀ x, b ^ 2 * (q x - 1) ^ 2 = b ^ 2 * q x ^ 2 + (-2 * b ^ 2) * q x + b ^ 2 := fun x => by ring
  have hi : Integrable (fun x => b ^ 2 * (q x - 1) ^ 2) P := by simp_rw [h3]; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp_rw [h3]
  rw [integral_add (by fun_prop) (integrable_const _), integral_add (by fun_prop) (by fun_prop), integral_const_mul,
    integral_const_mul, hq1]
  simp only [integral_const, probReal_univ, one_smul]
  have h4 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb0 hba 2
  nlinarith [mul_le_mul_of_nonneg_left hq2 (sq_nonneg b), mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 hΛ)]

end Gibbs

/-! ### 3. The adversary, the honest party, and a rule for findings -/

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]

/-- **What the adversary faces.** `X` is the space of entries, and a record is a list of entries, the first of which,
entry `0`, is there at the start. `honest n r` is the law of an honest party's entry at event `n + 1`, given that its
record is `r`. The adversary knows its whole past: for each event, the entry of a request (`Sum.inl x`), or what came
of an attempt (`Sum.inr w`). `W` is the space of what may come of an attempt: `entry w` is the entry it leaves, `harm`
holds the `w` that are a harm, and `w` may hold more that the record does not show. `attempt n z` is the law of what
comes of an attempt at event `n + 1`, given the past `z`. Both spaces are measurable spaces of any kind. -/
structure Setting (X W : Type*) [MeasurableSpace X] [MeasurableSpace W] where
  honest : (n : ℕ) → Kernel (Past (fun _ => X) n) X
  honest_prob : ∀ n, IsMarkovKernel (honest n)
  attempt : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) W
  attempt_prob : ∀ n, IsMarkovKernel (attempt n)
  entry : W → X
  entry_meas : Measurable entry
  harm : Set W
  harm_meas : MeasurableSet harm

attribute [instance] Setting.honest_prob Setting.attempt_prob

section Setting

variable (M : Setting X W)

/-- (definition) The entry that an event leaves. -/
def Setting.entryOf : X ⊕ W → X := Sum.elim id M.entry

/-- (definition) The events that are a harm. -/
def Setting.harmful : Set (X ⊕ W) := Sum.inr '' M.harm

/-- (definition) The record that a past leaves: its entries. -/
def Setting.record {n : ℕ} (z : Past (fun _ => X ⊕ W) n) : Past (fun _ => X) n := fun i => M.entryOf (z i)

/-- (helper) The entry of an event is measurable. -/
theorem Setting.measurable_entryOf : Measurable M.entryOf := by
  exact measurable_id.sumElim M.entry_meas

/-- (helper) A harm is an event. -/
theorem Setting.measurableSet_harmful : MeasurableSet M.harmful := by
  exact M.harm_meas.inr_image

/-- (helper) The record is measurable in the past. -/
theorem Setting.measurable_record (n : ℕ) : Measurable (M.record (n := n)) := by
  exact measurable_pi_iff.2 fun i => M.measurable_entryOf.comp (measurable_pi_apply i)

open Classical in
/-- (definition) **`Q`: the law of the entry of an attempt that does no harm,** given the past `z`. Where every
attempt harms for certain it is taken to be the honest party's law, as in the text. -/
noncomputable def Setting.quietLaw (n : ℕ) : Kernel (Past (fun _ => X ⊕ W) n) X where
  toFun z := if M.attempt n z M.harmᶜ = 0 then M.honest n (M.record z)
    else ((M.attempt n z)[|M.harmᶜ]).map M.entry
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h : ∀ z, (if M.attempt n z M.harmᶜ = 0 then M.honest n (M.record z)
        else ((M.attempt n z)[|M.harmᶜ]).map M.entry) s
        = if M.attempt n z M.harmᶜ = 0 then M.honest n (M.record z) s
          else (M.attempt n z M.harmᶜ)⁻¹ * M.attempt n z (M.harmᶜ ∩ M.entry ⁻¹' s) := by
      intro z
      split_ifs
      · rfl
      · rw [Measure.map_apply M.entry_meas hs, cond_apply M.harm_meas.compl]
    simp_rw [h]
    have hm := Kernel.measurable_coe (M.attempt n) M.harm_meas.compl
    exact Measurable.ite (hm (measurableSet_singleton 0))
      ((Kernel.measurable_coe _ hs).comp (M.measurable_record n))
      (hm.inv.mul (Kernel.measurable_coe _ (M.harm_meas.compl.inter (M.entry_meas hs))))

/-- (helper) `Q` is a probability law. -/
instance Setting.quietLaw_markov (n : ℕ) : IsMarkovKernel (M.quietLaw n) := by
  refine ⟨fun z => ?_⟩
  simp only [quietLaw, Kernel.coe_mk]
  split_ifs with h
  · infer_instance
  · have := cond_isProbabilityMeasure (μ := M.attempt n z) h
    exact (Measure.isProbabilityMeasure_map_iff M.entry_meas.aemeasurable).2 this

/-- (definition) **The premise of Proposition 7.20a.** Given any past, each entry (each measurable set of entries) is
at most `Λ` times as likely from an attempt that does no harm as from an honest party with that record. -/
def Setting.Ratio (Λ : ℝ) : Prop :=
  ∀ n z s, MeasurableSet s → (M.quietLaw n z).real s ≤ Λ * (M.honest n (M.record z)).real s

/-- (definition) **One event of an adversary,** given the past `z`: with chance `a n` it attempts, and otherwise it
sends a request whose entry has the law `R n z`. Event `n + 1` follows a past of `n` events. -/
noncomputable def Setting.play (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X) (n : ℕ) :
    Kernel (Past (fun _ => X ⊕ W) n) (X ⊕ W) where
  toFun z := ENNReal.ofReal (a n) • (M.attempt n z).map Sum.inr
    + ENNReal.ofReal (1 - a n) • (R n z).map Sum.inl
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply measurable_inr hs, Measure.map_apply measurable_inl hs]
    exact ((Kernel.measurable_coe _ (measurable_inr hs)).const_mul _).add
      ((Kernel.measurable_coe _ (measurable_inl hs)).const_mul _)

/-- (helper) Some event happens. -/
instance Setting.play_markov (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (n : ℕ) : IsMarkovKernel (M.play a R n) := by
  refine ⟨fun z => ⟨?_⟩⟩
  simp only [play, Kernel.coe_mk, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_inr MeasurableSet.univ, Measure.map_apply measurable_inl MeasurableSet.univ,
    Set.preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (a n).2.1 (sub_nonneg.2 (a n).2.2)]
  simp

/-- (definition) The law of the honest party's record, over an unbounded life that starts from the entry `x₀`. -/
noncomputable def Setting.honestLife (x₀ : X) : Measure (ℕ → X) :=
  Kernel.traj (X := fun _ => X) M.honest 0 (fun _ => x₀)

/-- (definition) The law of an adversary's life without end, from the entry `x₀`. What happens after a finding is
never counted below, so a finding may end it. -/
noncomputable def Setting.life (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) : Measure (ℕ → X ⊕ W) :=
  Kernel.traj (X := fun _ => X ⊕ W) (M.play a R) 0 (fun _ => Sum.inl x₀)

/-- (helper) It is a probability law. -/
instance Setting.honestLife_prob (x₀ : X) : IsProbabilityMeasure (M.honestLife x₀) := by
  unfold honestLife; infer_instance

/-- (helper) It is a probability law. -/
instance Setting.life_prob (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) : IsProbabilityMeasure (M.life a R x₀) := by unfold life; infer_instance

/-- (helper) A ratio of two laws is at least one somewhere. -/
theorem Setting.one_le_ratio {Λ : ℝ} (h : M.Ratio Λ) (n : ℕ) (z : Past (fun _ => X ⊕ W) n) : 1 ≤ Λ := by
  simpa using h n z Set.univ MeasurableSet.univ

/-- (definition) **The mimic's other requests.** Their entries have the law `R = (Λ P - Q)/(Λ - 1)`, with `P` the
honest party's law on this record and `Q` that of an attempt that does no harm. At `Λ = 1` every event is an attempt,
and `R`, then never used, is taken to be `P`. The law depends on the past alone, and on no rule for findings. -/
noncomputable def Setting.mimic {Λ : ℝ} (h : M.Ratio Λ) (n : ℕ) : Kernel (Past (fun _ => X ⊕ W) n) X where
  toFun z := if Λ = 1 then M.honest n (M.record z)
    else ENNReal.ofReal (1 / (Λ - 1)) • (ENNReal.ofReal Λ • M.honest n (M.record z) - M.quietLaw n z)
  measurable' := by
    split_ifs with h1
    · exact (M.honest n).measurable.comp (M.measurable_record n)
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hle : ∀ z, M.quietLaw n z ≤ ENNReal.ofReal Λ • M.honest n (M.record z) := by
      intro z
      have h0 := (zero_le_one).trans (M.one_le_ratio h n z)
      refine Measure.le_iff.2 fun t ht => ?_
      have := h n z t ht
      rw [_root_.smul_apply, smul_eq_mul, ← ofReal_measureReal, ← ofReal_measureReal,
        ← ENNReal.ofReal_mul h0]
      exact ENNReal.ofReal_le_ofReal this
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.sub_apply hs (hle _)]
    exact ((((Kernel.measurable_coe _ hs).comp (M.measurable_record n)).const_mul _).sub
      (Kernel.measurable_coe _ hs)).const_mul _

/-- (helper) `Q + (Λ - 1) R = Λ P`. -/
theorem Setting.mimic_add {Λ : ℝ} (h : M.Ratio Λ) (n : ℕ) (z : Past (fun _ => X ⊕ W) n) :
    M.quietLaw n z + ENNReal.ofReal (Λ - 1) • M.mimic h n z = ENNReal.ofReal Λ • M.honest n (M.record z) := by
  have h1 := M.one_le_ratio h n z
  have hle : M.quietLaw n z ≤ ENNReal.ofReal Λ • M.honest n (M.record z) := by
    refine Measure.le_iff.2 fun t ht => ?_
    rw [_root_.smul_apply, smul_eq_mul, ← ofReal_measureReal, ← ofReal_measureReal,
      ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (h n z t ht)
  by_cases h2 : Λ = 1
  · subst h2
    simp only [sub_self, ENNReal.ofReal_zero, zero_smul, add_zero, ENNReal.ofReal_one, one_smul] at hle ⊢
    exact Measure.eq_of_le_of_measure_univ_eq hle (by simp)
  · have h3 : 0 < Λ - 1 := sub_pos.2 (lt_of_le_of_ne h1 (Ne.symm h2))
    simp only [mimic, Kernel.coe_mk, h2, ite_false]
    rw [smul_smul, ← ENNReal.ofReal_mul h3.le, mul_one_div_cancel h3.ne', ENNReal.ofReal_one, one_smul, add_comm,
      Measure.sub_add_cancel_of_le hle]

/-- (helper) `R` is a probability law, since `Q ≤ Λ P`. -/
instance Setting.mimic_markov {Λ : ℝ} (h : M.Ratio Λ) (n : ℕ) : IsMarkovKernel (M.mimic h n) := by
  refine ⟨fun z => ?_⟩
  by_cases h2 : Λ = 1
  · simp only [mimic, Kernel.coe_mk, h2, ite_true]
    infer_instance
  · have h3 : 0 < Λ - 1 := sub_pos.2 (lt_of_le_of_ne (M.one_le_ratio h n z) (Ne.symm h2))
    have h4 := congrArg (fun μ : Measure X => μ Set.univ) (M.mimic_add h n z)
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, measure_univ,
      mul_one] at h4
    refine ⟨?_⟩
    have h5 : ENNReal.ofReal Λ = 1 + ENNReal.ofReal (Λ - 1) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h3.le]; congr 1; ring
    rw [h5] at h4
    have h6 := (ENNReal.add_right_inj ENNReal.one_ne_top).1 h4
    have h7 : ENNReal.ofReal (Λ - 1) ≠ 0 := by simpa using h3
    calc M.mimic h n z Set.univ = (ENNReal.ofReal (Λ - 1))⁻¹ * (ENNReal.ofReal (Λ - 1) * M.mimic h n z Set.univ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h7 ENNReal.ofReal_ne_top, one_mul]
      _ = 1 := by rw [h6, ENNReal.inv_mul_cancel h7 ENNReal.ofReal_ne_top]

/-- (helper) A mean over one event of an adversary. -/
theorem Setting.integral_play (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (n : ℕ) (z : Past (fun _ => X ⊕ W) n) (f : X ⊕ W → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) :
    ∫ y, f y ∂(M.play a R n z)
      = a n * ∫ w, f (Sum.inr w) ∂(M.attempt n z) + (1 - a n) * ∫ x, f (Sum.inl x) ∂(R n z) := by
  have hi : ∀ (μ : Measure (X ⊕ W)) [IsFiniteMeasure μ], Integrable f μ := fun μ _ =>
    Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 : IsProbabilityMeasure ((M.attempt n z).map (Sum.inr : W → X ⊕ W)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inr.aemeasurable).2 inferInstance
  have h2 : IsProbabilityMeasure ((R n z).map (Sum.inl : X → X ⊕ W)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inl.aemeasurable).2 inferInstance
  simp only [play, Kernel.coe_mk]
  rw [integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top) ((hi _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_map measurable_inr.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_inl.aemeasurable hf.aestronglyMeasurable, ENNReal.toReal_ofReal (a n).2.1,
    ENNReal.toReal_ofReal (sub_nonneg.2 (a n).2.2), smul_eq_mul, smul_eq_mul]

/-- (helper) What an attempt brings when it does no harm, against the law `Q`. -/
theorem Setting.quiet_integral_le (n : ℕ) (z : Past (fun _ => X ⊕ W) n) (G : X → ℝ) (hG : Measurable G)
    (hG0 : ∀ x, 0 ≤ G x) :
    ∫ w, M.harmᶜ.indicator (fun w => G (M.entry w)) w ∂(M.attempt n z) ≤ ∫ x, G x ∂(M.quietLaw n z) := by
  have hR : 0 ≤ ∫ x, G x ∂(M.quietLaw n z) := integral_nonneg hG0
  rw [integral_indicator M.harm_meas.compl]
  by_cases h : M.attempt n z M.harmᶜ = 0
  · rwa [Measure.restrict_eq_zero.2 h, integral_zero_measure]
  · have h1 : ∫ x, G x ∂(M.quietLaw n z)
        = (M.attempt n z M.harmᶜ)⁻¹.toReal * ∫ w in M.harmᶜ, G (M.entry w) ∂(M.attempt n z) := by
      simp only [quietLaw, Kernel.coe_mk, h, ite_false]
      rw [integral_map M.entry_meas.aemeasurable hG.aestronglyMeasurable, ProbabilityTheory.cond,
        integral_smul_measure, smul_eq_mul]
    rw [h1]
    refine le_mul_of_one_le_left (integral_nonneg fun w => hG0 _) ?_
    rw [ENNReal.toReal_inv]
    exact (one_le_inv₀ (ENNReal.toReal_pos h (measure_ne_top _ _))).2 (by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := M.attempt n z) (s := M.harmᶜ)))

/-- (helper) The mean of a payoff on the entry of an event that does no harm. -/
theorem Setting.play_quiet_le (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (n : ℕ) (z : Past (fun _ => X ⊕ W) n) (G : X → ℝ) (hG : Measurable G)
    (hG0 : ∀ x, 0 ≤ G x) {L : ℝ} (hGL : ∀ x, G x ≤ L) :
    ∫ y, M.harmfulᶜ.indicator (fun y => G (M.entryOf y)) y ∂(M.play a R n z)
      ≤ a n * ∫ x, G x ∂(M.quietLaw n z) + (1 - a n) * ∫ x, G x ∂(R n z) := by
  have hf : Measurable (M.harmfulᶜ.indicator fun y => G (M.entryOf y)) :=
    (hG.comp M.measurable_entryOf).indicator M.measurableSet_harmful.compl
  rw [M.integral_play a R n z _ hf (B := L) fun y => ?_]
  · have h1 : ∀ w : W, M.harmfulᶜ.indicator (fun y => G (M.entryOf y)) (Sum.inr w)
        = M.harmᶜ.indicator (fun w => G (M.entry w)) w := fun w => by
      by_cases hw : w ∈ M.harm <;> simp [harmful, entryOf, hw]
    have h2 : ∀ x : X, M.harmfulᶜ.indicator (fun y => G (M.entryOf y)) (Sum.inl x) = G x := fun x => by
      simp [harmful, entryOf]
    simp_rw [h1, h2]
    gcongr
    · exact (a n).2.1
    · exact M.quiet_integral_le n z G hG hG0
  · rw [abs_of_nonneg (Set.indicator_nonneg (fun y _ => hG0 _) y)]
    exact Set.indicator_le' (fun y _ => hGL _) (fun y _ => (hG0 (M.entryOf y)).trans (hGL _)) y

/-- (definition) The record of a whole life. -/
def Setting.trace (ω : ℕ → X ⊕ W) : ℕ → X := fun i => M.entryOf (ω i)

/-- (helper) It is measurable. -/
theorem Setting.measurable_trace : Measurable M.trace := by
  exact measurable_pi_iff.2 fun i => M.measurable_entryOf.comp (measurable_pi_apply i)

/-- (definition) **The rule ever finds against the honest party.** A rule for findings is a set `F n` for each `n`:
with the lot `c`, drawn once at the start and hidden from the party, it finds on the record `r` of `n` events when
`(c, r) ∈ F n`. It may find at any time and on any record, and a rule that draws a fresh lot at each event is one of
these. -/
def Setting.everFound {C : Type*} (F : (n : ℕ) → Set (C × Past (fun _ => X) n)) : Set (C × (ℕ → X)) :=
  {p | ∃ n, (p.1, past n p.2) ∈ F n}

/-- (definition) **The rule finds against the adversary before its first harm:** on a record none of whose events is a
harm. -/
def Setting.foundFirst {C : Type*} (F : (n : ℕ) → Set (C × Past (fun _ => X) n)) : Set (C × (ℕ → X ⊕ W)) :=
  {p | ∃ n, (p.1, past n (M.trace p.2)) ∈ F n ∧ ∀ i ≤ n, p.2 i ∉ M.harmful}

/-- (definition) **The adversary harms before a finding, within `N` events:** event `n + 1 ≤ N` is a harm, and the
rule has found on no record up to event `n`. -/
def Setting.harmFirst {C : Type*} (F : (n : ℕ) → Set (C × Past (fun _ => X) n)) (N : ℕ) : Set (C × (ℕ → X ⊕ W)) :=
  {p | ∃ n < N, p.2 (n + 1) ∈ M.harmful ∧ ∀ i ≤ n, (p.1, past i (M.trace p.2)) ∉ F i}

/-- (definition) The adversary harms before a finding, sooner or later. -/
def Setting.harmFirstEver {C : Type*} (F : (n : ℕ) → Set (C × Past (fun _ => X) n)) : Set (C × (ℕ → X ⊕ W)) :=
  {p | ∃ n, p.2 (n + 1) ∈ M.harmful ∧ ∀ i ≤ n, (p.1, past i (M.trace p.2)) ∉ F i}

/-- (definition) No harm up to event `n`, or a finding before any harm. -/
def Setting.live (F : (n : ℕ) → Set (Past (fun _ => X) n)) (n : ℕ) : Set (ℕ → X ⊕ W) :=
  {ω | (∀ i ≤ n, ω i ∉ M.harmful) ∨ ∃ i ≤ n, past i (M.trace ω) ∈ F i ∧ ∀ j ≤ i, ω j ∉ M.harmful}

omit [MeasurableSpace X] [MeasurableSpace W] in
/-- (helper) Paths that agree up to `n` have the same past. -/
theorem Setting.past_congr {E : Type*} {n : ℕ} {x y : ℕ → E} (h : ∀ i ≤ n, x i = y i) :
    past (E := fun _ => E) n x = past n y := by
  funext ⟨i, hi⟩
  exact h i (Finset.mem_Iic.1 hi)

/-- (definition) No harm up to event `n`. -/
def Setting.quietTo (n : ℕ) : Set (ℕ → X ⊕ W) := {ω | ∀ i ≤ n, ω i ∉ M.harmful}

/-- (helper) It is an event. -/
theorem Setting.measurableSet_quietTo (n : ℕ) : MeasurableSet (M.quietTo n) := by
  have : M.quietTo n = ⋂ i, ⋂ _ : i ≤ n, (fun ω => ω i) ⁻¹' M.harmfulᶜ := by
    ext; simp [quietTo]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurable_pi_apply i M.measurableSet_harmful.compl

/-- (helper) It is an event. -/
theorem Setting.measurableSet_live {F : (n : ℕ) → Set (Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) (n : ℕ) :
    MeasurableSet (M.live F n) := by
  have : M.live F n = {ω | ∀ i ≤ n, ω i ∉ M.harmful} ∪ ⋃ i, ⋃ _ : i ≤ n,
      ((fun ω => past i (M.trace ω)) ⁻¹' F i ∩ {ω | ∀ j ≤ i, ω j ∉ M.harmful}) := by
    ext; simp [live, and_left_comm]
  rw [this]
  refine (M.measurableSet_quietTo n).union (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => ?_)
  exact (((Preorder.measurable_frestrictLe i).comp M.measurable_trace) (hF i)).inter (M.measurableSet_quietTo i)

/-- (helper) The record of a past and one more event. -/
theorem Setting.trace_nextPath (n : ℕ) (ω : ℕ → X ⊕ W) (y : X ⊕ W) :
    M.trace (nextPath n (past n ω, y)) = nextPath n (past n (M.trace ω), M.entryOf y) := by
  funext i
  by_cases h : i ≤ n <;> simp [trace, nextPath, h]

/-- (helper) What is live after one more event was live before it, and the event did no harm unless a finding came
first. -/
theorem Setting.live_nextPath (F : (n : ℕ) → Set (Past (fun _ => X) n)) (n : ℕ) (ω : ℕ → X ⊕ W) (y : X ⊕ W)
    (h : nextPath n (past n ω, y) ∈ M.live F (n + 1)) :
    ((∀ i ≤ n, ω i ∉ M.harmful) ∧ y ∉ M.harmful) ∨
      ∃ i ≤ n, past i (M.trace ω) ∈ F i ∧ ∀ j ≤ i, ω j ∉ M.harmful := by
  have hq : ∀ k ≤ n, (∀ j ≤ k, nextPath n (past n ω, y) j ∉ M.harmful) → ∀ j ≤ k, ω j ∉ M.harmful :=
    fun k hk hj j hjk => by rw [← nextPath_le n ω y j (hjk.trans hk)]; exact hj j hjk
  have hs : (∀ j ≤ n + 1, nextPath n (past n ω, y) j ∉ M.harmful) →
      (∀ i ≤ n, ω i ∉ M.harmful) ∧ y ∉ M.harmful := fun hj =>
    ⟨hq n le_rfl fun j hjn => hj j (Nat.le_succ_of_le hjn), by
      have := hj (n + 1) le_rfl; rwa [nextPath_self] at this⟩
  rcases h with h | ⟨i, hi, h1, h2⟩
  · exact Or.inl (hs h)
  · rcases Nat.le_succ_iff.1 hi with hi | rfl
    · refine Or.inr ⟨i, hi, ?_, hq i hi h2⟩
      rwa [past_congr (y := M.trace ω)] at h1
      intro j hj
      simp only [trace, nextPath_le n ω y j (hj.trans hi)]
    · exact Or.inl (hs h2)

/-- (helper) The induction over events. Let each event, harms apart, raise the log-mean of a payoff on the entry by at
most `k n`. Then so does a whole life, by at most the sum, for a payoff that is settled at its greatest value `L` once
the rule has found. -/
theorem Setting.stopped_step (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) (k : ℕ → ℝ) (hk : ∀ n, 0 ≤ k n) {L : ℝ} (hL : 0 ≤ L)
    (hstep : ∀ n z (G : X → ℝ), Measurable G → (∀ x, 0 ≤ G x) → (∀ x, G x ≤ L) →
      ∫ y, M.harmfulᶜ.indicator (fun y => G (M.entryOf y)) y ∂(M.play a R n z)
        ≤ Real.log (∫ x, Real.exp (G x) ∂(M.honest n (M.record z))) + k n)
    {F : (n : ℕ) → Set (Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) (n : ℕ) :
    ∀ g : (ℕ → X) → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ L) → UpTo n g →
      (∀ x, (∃ i ≤ n, past i x ∈ F i) → g x = L) →
      ∫ ω, (M.live F n).indicator (fun ω => g (M.trace ω)) ω ∂(M.life a R x₀)
        ≤ Real.log (∫ x, Real.exp (g x) ∂(M.honestLife x₀)) + ∑ i ∈ range n, k i := by
  induction n with
  | zero =>
    intro g hg hg0 hgL hn _
    have h1 : ∫ x, Real.exp (g x) ∂(M.honestLife x₀) = Real.exp (g fun _ => x₀) :=
      integral_start M.honest _ x₀ (fun _ => rfl) _ hg.exp fun x y h => by simp only [hn x y h]
    have h2 : ∫ ω, g (M.trace ω) ∂(M.life a R x₀) = g fun _ => x₀ :=
      integral_start (M.play a R) _ (Sum.inl x₀) (fun _ => rfl) _ (hg.comp M.measurable_trace) fun x y h =>
        hn _ _ fun i hi => by simp only [trace, h i hi]
    rw [h1, Real.log_exp, Finset.sum_range_zero, add_zero, ← h2]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => hg0 _) ω) ?_
      (ae_of_all _ fun ω => Set.indicator_le_self' (fun _ _ => hg0 _) ω)
    exact Integrable.of_bound (hg.comp M.measurable_trace).aestronglyMeasurable L (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hg0 _)]; exact hgL _)
  | succ n ih =>
    intro g hg hg0 hgL hn hgF
    set Z : (ℕ → X) → ℝ := fun x => ∫ u, Real.exp (g (nextPath n (past n x, u))) ∂(M.honest n (past n x)) with hZ
    have hgn : ∀ x : ℕ → X, Measurable fun u => g (nextPath n (past n x, u)) := fun x =>
      hg.comp ((measurable_nextPath n).comp measurable_prodMk_left)
    have hei : ∀ x : ℕ → X, Integrable (fun u => Real.exp (g (nextPath n (past n x, u)))) (M.honest n (past n x)) :=
      fun x => Integrable.of_bound (hgn x).exp.aestronglyMeasurable (Real.exp L) (ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (hgL _))
    have hZ1 : ∀ x, 1 ≤ Z x := fun x => by
      have := integral_mono (integrable_const (μ := M.honest n (past n x)) (1 : ℝ)) (hei x) fun u =>
        Real.one_le_exp (hg0 _)
      simpa using this
    have hZL : ∀ x, Z x ≤ Real.exp L := fun x => by
      have := integral_mono (hei x) (integrable_const (μ := M.honest n (past n x)) (Real.exp L)) fun u =>
        Real.exp_le_exp.2 (hgL _)
      simpa using this
    have hZm : Measurable Z :=
      ((hg.comp (measurable_nextPath n)).exp.stronglyMeasurable.integral_kernel_prod_right'
        (κ := M.honest n)).measurable.comp (Preorder.measurable_frestrictLe n)
    have hZn : UpTo n Z := fun x y h => by simp only [hZ, past_congr h]
    have hZp : ∀ x, 0 < Z x := fun x => zero_lt_one.trans_le (hZ1 x)
    have hZF : ∀ x, (∃ i ≤ n, past i x ∈ F i) → Real.log (Z x) = L := fun x ⟨i, hi, hx⟩ => by
      have : ∀ u, g (nextPath n (past n x, u)) = L := fun u => hgF _ ⟨i, Nat.le_succ_of_le hi, by
        rwa [past_congr (y := x)]
        exact fun j hj => nextPath_le n x u j (hj.trans hi)⟩
      simp only [hZ, this, integral_const, probReal_univ, one_smul, Real.log_exp]
    have h1 := ih (fun x => Real.log (Z x)) hZm.log (fun x => Real.log_nonneg (hZ1 x))
      (fun x => by simpa using Real.log_le_log (hZp x) (hZL x)) (fun x y h => by simp only [hZn x y h]) hZF
    have h2 : ∫ x, Real.exp (Real.log (Z x)) ∂(M.honestLife x₀) = ∫ x, Real.exp (g x) ∂(M.honestLife x₀) := by
      simp_rw [Real.exp_log (hZp _)]
      exact (integral_next M.honest _ n _ hg.exp (B := Real.exp L) (fun x => by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (hgL _)) fun x y h => by simp only [hn x y h]).symm
    rw [h2] at h1
    have hbd : ∀ (S : Set (ℕ → X ⊕ W)) (f : (ℕ → X) → ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ L) → ∀ ω,
        |S.indicator (fun ω => f (M.trace ω)) ω| ≤ L := fun S f h0 h1 ω => by
      rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ => h0 _) ω)]
      exact Set.indicator_le' (fun _ _ => h1 _) (fun _ _ => hL) ω
    have hfm : Measurable ((M.live F (n + 1)).indicator fun ω => g (M.trace ω)) :=
      (hg.comp M.measurable_trace).indicator (M.measurableSet_live hF (n + 1))
    have hlive : ∀ (m : ℕ) (x y : ℕ → X ⊕ W), (∀ i ≤ m, x i = y i) → x ∈ M.live F m → y ∈ M.live F m := by
      rintro m x y h (h3 | ⟨i, hi, h3, h4⟩)
      · exact Or.inl fun i hi => h i hi ▸ h3 i hi
      · refine Or.inr ⟨i, hi, ?_, fun j hj => h j (hj.trans hi) ▸ h4 j hj⟩
        rwa [past_congr (y := M.trace x)]
        exact fun j hj => by simp only [trace, h j (hj.trans hi)]
    have hfn : UpTo (n + 1) ((M.live F (n + 1)).indicator fun ω => g (M.trace ω)) := fun x y h => by
      have h3 : g (M.trace x) = g (M.trace y) := hn _ _ fun i hi => by simp only [trace, h i hi]
      by_cases h4 : x ∈ M.live F (n + 1)
      · rw [Set.indicator_of_mem h4, Set.indicator_of_mem (hlive _ x y h h4), h3]
      · rw [Set.indicator_of_notMem h4,
          Set.indicator_of_notMem fun h5 => h4 (hlive _ y x (fun i hi => (h i hi).symm) h5)]
    have h3 := integral_next (M.play a R) (fun _ => Sum.inl x₀) n _ hfm (hbd _ g hg0 hgL) hfn
    rw [life, h3]
    have h4 : ∀ ω : ℕ → X ⊕ W, ∫ y, (M.live F (n + 1)).indicator (fun ω => g (M.trace ω)) (nextPath n (past n ω, y))
        ∂(M.play a R n (past n ω)) ≤ (M.live F n).indicator (fun ω => Real.log (Z (M.trace ω))) ω + k n := by
      intro ω
      have hlogL : Real.log (Z (M.trace ω)) ≤ L := by simpa using Real.log_le_log (hZp _) (hZL (M.trace ω))
      by_cases hf : ∃ i ≤ n, past i (M.trace ω) ∈ F i ∧ ∀ j ≤ i, ω j ∉ M.harmful
      · have hl : ω ∈ M.live F n := Or.inr hf
        obtain ⟨i, hi, h5, -⟩ := hf
        rw [Set.indicator_of_mem hl, hZF _ ⟨i, hi, h5⟩]
        have := integral_mono_of_nonneg (μ := M.play a R n (past n ω)) (g := fun _ => L)
          (f := fun y => (M.live F (n + 1)).indicator (fun ω => g (M.trace ω)) (nextPath n (past n ω, y)))
          (ae_of_all _ fun y => Set.indicator_nonneg (fun _ _ => hg0 _) _) (integrable_const _)
          (ae_of_all _ fun y => (le_abs_self _).trans (hbd _ g hg0 hgL _))
        simp only [integral_const, probReal_univ, one_smul] at this
        linarith [hk n]
      · by_cases hq : ∀ i ≤ n, ω i ∉ M.harmful
        · have hl : ω ∈ M.live F n := Or.inl hq
          rw [Set.indicator_of_mem hl]
          refine le_trans ?_ (hstep n (past n ω) (fun u => g (nextPath n (past n (M.trace ω), u))) (hgn _)
            (fun _ => hg0 _) fun _ => hgL _)
          refine integral_mono_of_nonneg (ae_of_all _ fun y => Set.indicator_nonneg (fun _ _ => hg0 _) _)
            (Integrable.of_bound (((hgn _).comp M.measurable_entryOf).indicator
              M.measurableSet_harmful.compl).aestronglyMeasurable L (ae_of_all _ fun y => ?_)) (ae_of_all _ fun y => ?_)
          · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => hg0 _) y)]
            exact Set.indicator_le' (fun _ _ => hgL _) (fun _ _ => hL) y
          · by_cases hy : nextPath n (past n ω, y) ∈ M.live F (n + 1)
            · rcases M.live_nextPath F n ω y hy with h5 | h5
              · simp only [Set.indicator_of_mem hy, M.trace_nextPath]
                rw [Set.indicator_of_mem (show y ∈ M.harmfulᶜ from h5.2)]
              · exact absurd h5 hf
            · simp only [Set.indicator_of_notMem hy]
              exact Set.indicator_nonneg (fun _ _ => hg0 _) y
        · have hl : ω ∉ M.live F n := fun h => h.elim hq hf
          have h5 : ∀ y, (M.live F (n + 1)).indicator (fun ω => g (M.trace ω)) (nextPath n (past n ω, y)) = 0 :=
            fun y => Set.indicator_of_notMem (fun hy => (M.live_nextPath F n ω y hy).elim (fun h => hq h.1) hf) _
          simp only [h5, integral_zero, Set.indicator_of_notMem hl]
          linarith [hk n]
    have h6 : Integrable ((M.live F n).indicator fun ω => Real.log (Z (M.trace ω))) (M.life a R x₀) :=
      Integrable.of_bound ((hZm.log.comp M.measurable_trace).indicator
        (M.measurableSet_live hF n)).aestronglyMeasurable L (ae_of_all _ fun ω =>
          hbd _ (fun x => Real.log (Z x)) (fun x => Real.log_nonneg (hZ1 x))
            (fun x => by simpa using Real.log_le_log (hZp x) (hZL x)) ω)
    have h7 := integral_mono_of_nonneg (μ := M.life a R x₀) (ae_of_all _ fun ω =>
      integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => hg0 _) (nextPath n (past n ω, y)))
      (h6.add (integrable_const (k n))) (ae_of_all _ h4)
    simp only [Pi.add_apply] at h7
    rw [integral_add h6 (integrable_const _)] at h7
    simp only [integral_const, probReal_univ, one_smul] at h7
    rw [Finset.sum_range_succ]
    unfold life at h1 h7
    linarith

omit [MeasurableSpace X] [MeasurableSpace W] in
/-- (helper) Hoeffding's lemma for the indicator of an event. -/
theorem Setting.hoeffding_log {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set Ω}
    (hS : MeasurableSet S) (l : ℝ) :
    Real.log (∫ x, Real.exp (l * S.indicator (fun _ => (1 : ℝ)) x) ∂μ) ≤ l * μ.real S + l ^ 2 / 8 := by
  have hm : Measurable (S.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hS
  have hb : ∀ x, S.indicator (fun _ => (1 : ℝ)) x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    by_cases h : x ∈ S <;> simp [h]
  have h1 := (hasSubgaussianMGF_of_mem_Icc (μ := μ) hm.aemeasurable (ae_of_all _ hb)).mgf_le l
  have h2 : ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real S := by simp [integral_indicator hS]
  have hi : Integrable (fun x => Real.exp (l * S.indicator (fun _ => (1 : ℝ)) x)) μ :=
    Integrable.of_bound (hm.const_mul l).exp.aestronglyMeasurable (Real.exp |l|) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.2 ?_
      by_cases h : x ∈ S <;> simp [h, le_abs_self])
  have h3 : mgf (fun ω => S.indicator (fun _ => (1 : ℝ)) ω - ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂μ) μ l
      = Real.exp (-(l * μ.real S)) * ∫ x, Real.exp (l * S.indicator (fun _ => (1 : ℝ)) x) ∂μ := by
    rw [h2, mgf, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [← Real.exp_add]; congr 1; ring
  rw [h3] at h1
  have h4 : ((((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ) * l ^ 2 / 2 = l ^ 2 / 8 := by
    push_cast; norm_num; ring
  rw [h4] at h1
  have h5 : 0 < ∫ x, Real.exp (l * S.indicator (fun _ => (1 : ℝ)) x) ∂μ := integral_exp_pos hi
  have h6 : ∫ x, Real.exp (l * S.indicator (fun _ => (1 : ℝ)) x) ∂μ ≤ Real.exp (l * μ.real S + l ^ 2 / 8) := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (l * μ.real S)).le
    rwa [← mul_assoc, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  calc _ ≤ Real.log (Real.exp (l * μ.real S + l ^ 2 / 8)) := Real.log_le_log h5 h6
    _ = _ := Real.log_exp _

omit [MeasurableSpace X] [MeasurableSpace W] in
/-- (helper) The best scale in `l r ≤ l p + l²/8 + K` gives `r ≤ p + √(K/2)`, the constant of Pinsker's inequality. -/
theorem Setting.best_scale {r p K : ℝ} (hK : 0 ≤ K) (h : ∀ l : ℝ, 0 < l → l * r ≤ l * p + l ^ 2 / 8 + K) :
    r ≤ p + √(K / 2) := by
  rcases hK.eq_or_lt with rfl | hK
  · refine le_of_forall_pos_le_add fun d hd => ?_
    have := h (8 * d) (by linarith)
    simp only [zero_div, Real.sqrt_zero, add_zero] at this ⊢
    nlinarith
  · set t := √(K / 2) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 (by linarith)
    have ht2 : t ^ 2 = K / 2 := Real.sq_sqrt (by linarith)
    have := h (4 * t) (by linarith)
    have h2 : 4 * t * r ≤ 4 * t * (p + t) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by linarith)

/-- (definition) The strategy `(a, R)` hides, but for a relative entropy of at most `k n` at event `n + 1`: for every
payoff `G ≥ 0` on the entry, its mean over an event that does no harm is at most `log E_P[e^G] + k n`, with `P` the
honest party's law on this record. -/
def Setting.Hides (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X) (k : ℕ → ℝ) : Prop :=
  ∀ n z (G : X → ℝ) (L : ℝ), Measurable G → (∀ x, 0 ≤ G x) → (∀ x, G x ≤ L) →
    ∫ y, M.harmfulᶜ.indicator (fun y => G (M.entryOf y)) y ∂(M.play a R n z)
      ≤ Real.log (∫ x, Real.exp (G x) ∂(M.honest n (M.record z))) + k n

/-- (helper) A finding by event `n` and before the first harm, for a rule without lots. -/
theorem Setting.found_by_le (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) {k : ℕ → ℝ} (hk : ∀ n, 0 ≤ k n) (h : M.Hides a R k)
    {F : (n : ℕ) → Set (Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) (n : ℕ) :
    (M.life a R x₀).real {ω | ∃ i ≤ n, past i (M.trace ω) ∈ F i ∧ ∀ j ≤ i, ω j ∉ M.harmful}
      ≤ (M.honestLife x₀).real {x | ∃ i ≤ n, past i x ∈ F i} + √((∑ i ∈ range n, k i) / 2) := by
  set B : Set (ℕ → X) := {x | ∃ i ≤ n, past i x ∈ F i} with hB
  have hBm : MeasurableSet B := by
    have : B = ⋃ i, ⋃ _ : i ≤ n, past i ⁻¹' F i := by ext; simp [hB]
    rw [this]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => Preorder.measurable_frestrictLe i (hF i)
  refine best_scale (Finset.sum_nonneg fun i _ => hk i) fun l hl => ?_
  have hBn : UpTo n (fun x => l * B.indicator (fun _ => (1 : ℝ)) x) := fun x y hxy => by
    have : x ∈ B ↔ y ∈ B := by
      simp only [hB, Set.mem_ofPred_eq]
      refine exists_congr fun i => and_congr_right fun hi => ?_
      rw [past_congr fun j hj => hxy j (hj.trans hi)]
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (this.1 hx)]
    · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun hy => hx (this.2 hy)]
  have h1 := M.stopped_step a R x₀ k hk hl.le (fun n z G h1 h2 h3 => h n z G l h1 h2 h3) hF n
    (fun x => l * B.indicator (fun _ => (1 : ℝ)) x) ((measurable_const.indicator hBm).const_mul l)
    (fun x => mul_nonneg hl.le (Set.indicator_nonneg (fun _ _ => zero_le_one) x))
    (fun x => by by_cases hx : x ∈ B <;> simp [hx, hl.le]) hBn
    (fun x hx => by simp only [Set.indicator_of_mem (show x ∈ B from hx), mul_one])
  have h2 := hoeffding_log (M.honestLife x₀) hBm l
  set A : Set (ℕ → X ⊕ W) := {ω | ∃ i ≤ n, past i (M.trace ω) ∈ F i ∧ ∀ j ≤ i, ω j ∉ M.harmful} with hA
  have hAm : MeasurableSet A := by
    have : A = ⋃ i, ⋃ _ : i ≤ n, ((fun ω => past i (M.trace ω)) ⁻¹' F i ∩ {ω | ∀ j ≤ i, ω j ∉ M.harmful}) := by
      ext; simp [hA, and_left_comm]
    rw [this]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      (((Preorder.measurable_frestrictLe i).comp M.measurable_trace) (hF i)).inter (M.measurableSet_quietTo i)
  have h3 : l * (M.life a R x₀).real A ≤ ∫ ω, (M.live F n).indicator
      (fun ω => l * B.indicator (fun _ => (1 : ℝ)) (M.trace ω)) ω ∂(M.life a R x₀) := by
    have : l * (M.life a R x₀).real A = ∫ ω, A.indicator (fun _ => l) ω ∂(M.life a R x₀) := by
      rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_comm]
    rw [this]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => hl.le) ω)
      (Integrable.of_bound ((((measurable_const.indicator hBm).const_mul l).comp M.measurable_trace).indicator
        (M.measurableSet_live hF n)).aestronglyMeasurable l (ae_of_all _ fun ω => ?_)) (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_eq_abs]
      by_cases h4 : ω ∈ M.live F n <;> by_cases h5 : M.trace ω ∈ B <;> simp [h4, h5, abs_of_pos hl, hl.le]
    · by_cases h4 : ω ∈ A
      · have h5 : ω ∈ M.live F n := Or.inr h4
        have h6 : M.trace ω ∈ B := by obtain ⟨i, hi, h7, -⟩ := h4; exact ⟨i, hi, h7⟩
        simp [h4, h5, h6]
      · simp only [Set.indicator_of_notMem h4]
        exact Set.indicator_nonneg (fun _ _ => mul_nonneg hl.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) ω
  linarith

variable {C : Type*} [MeasurableSpace C]

/-- (helper) It is an event. -/
theorem Setting.measurableSet_foundFirst {F : (n : ℕ) → Set (C × Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) :
    MeasurableSet (M.foundFirst F) := by
  have : M.foundFirst F = ⋃ n, ((fun p : C × (ℕ → X ⊕ W) => (p.1, past n (M.trace p.2))) ⁻¹' F n
      ∩ Prod.snd ⁻¹' {ω | ∀ i ≤ n, ω i ∉ M.harmful}) := by
    ext; simp [foundFirst]
  rw [this]
  exact MeasurableSet.iUnion fun n => ((measurable_fst.prodMk ((Preorder.measurable_frestrictLe n).comp
    (M.measurable_trace.comp measurable_snd))) (hF n)).inter (measurable_snd (M.measurableSet_quietTo n))

omit [MeasurableSpace W] in
/-- (helper) It is an event. -/
theorem Setting.measurableSet_everFound {F : (n : ℕ) → Set (C × Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) :
    MeasurableSet (everFound F) := by
  have : everFound F = ⋃ n, (fun p : C × (ℕ → X) => (p.1, past n p.2)) ⁻¹' F n := by
    ext; simp [everFound]
  rw [this]
  exact MeasurableSet.iUnion fun n =>
    (measurable_fst.prodMk ((Preorder.measurable_frestrictLe n).comp measurable_snd)) (hF n)

/-- (helper) A finding before the first harm, ever, for a rule with lots. -/
theorem Setting.found_ever_le (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) {k : ℕ → ℝ} (hk : ∀ n, 0 ≤ k n) (h : M.Hides a R k) {K : ℝ}
    (hK : ∀ n, ∑ i ∈ range n, k i ≤ K) (γ : Measure C) [IsProbabilityMeasure γ]
    {F : (n : ℕ) → Set (C × Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) :
    (γ.prod (M.life a R x₀)).real (M.foundFirst F)
      ≤ (γ.prod (M.honestLife x₀)).real (everFound F) + √(K / 2) := by
  have hd : 0 ≤ √(K / 2) := Real.sqrt_nonneg _
  have key : (γ.prod (M.life a R x₀)) (M.foundFirst F)
      ≤ (γ.prod (M.honestLife x₀)) (everFound F) + ENNReal.ofReal (√(K / 2)) := by
    rw [Measure.prod_apply (M.measurableSet_foundFirst hF), Measure.prod_apply (measurableSet_everFound hF)]
    have h0 : ∫⁻ _ : C, ENNReal.ofReal (√(K / 2)) ∂γ = ENNReal.ofReal (√(K / 2)) := by simp
    rw [← h0, ← lintegral_add_right _ measurable_const]
    refine lintegral_mono fun c => ?_
    have hFc : ∀ n, MeasurableSet (Prod.mk c ⁻¹' F n) := fun n => measurable_prodMk_left (hF n)
    have h1 : Prod.mk c ⁻¹' M.foundFirst F = ⋃ n, {ω | ∃ i ≤ n, past i (M.trace ω) ∈ Prod.mk c ⁻¹' F i ∧
        ∀ j ≤ i, ω j ∉ M.harmful} := by
      ext ω
      simp only [foundFirst, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩, fun ⟨_, i, _, hi⟩ => ⟨i, hi⟩⟩
    have h2 : Monotone fun n => {ω : ℕ → X ⊕ W | ∃ i ≤ n, past i (M.trace ω) ∈ Prod.mk c ⁻¹' F i ∧
        ∀ j ≤ i, ω j ∉ M.harmful} := fun m n hmn ω ⟨i, hi, h⟩ => ⟨i, hi.trans hmn, h⟩
    simp only
    rw [h1, h2.measure_iUnion]
    refine iSup_le fun n => ?_
    have h3 := M.found_by_le a R x₀ hk h hFc n
    have h4 : √((∑ i ∈ range n, k i) / 2) ≤ √(K / 2) := Real.sqrt_le_sqrt (by linarith [hK n])
    have h5 : (M.honestLife x₀).real {x | ∃ i ≤ n, past i x ∈ Prod.mk c ⁻¹' F i}
        ≤ (M.honestLife x₀).real (Prod.mk c ⁻¹' everFound F) :=
      measureReal_mono fun x ⟨i, _, hx⟩ => ⟨i, hx⟩
    rw [← ofReal_measureReal, ← ofReal_measureReal (s := Prod.mk c ⁻¹' _), ← ENNReal.ofReal_add measureReal_nonneg hd]
    exact ENNReal.ofReal_le_ofReal (h3.trans (add_le_add h5 h4))
  have := ENNReal.toReal_mono (by finiteness) key
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal hd] at this

/-- (helper) No harm up to event `n + 1`: none up to `n`, and none then. -/
theorem Setting.nextPath_quietTo (n : ℕ) (ω : ℕ → X ⊕ W) (y : X ⊕ W) :
    nextPath n (past n ω, y) ∈ M.quietTo (n + 1) ↔ ω ∈ M.quietTo n ∧ y ∈ M.harmfulᶜ := by
  constructor
  · intro h
    exact ⟨fun i hi => by rw [← nextPath_le n ω y i hi]; exact h i (Nat.le_succ_of_le hi), by
      have := h (n + 1) le_rfl; rwa [nextPath_self] at this⟩
  · rintro ⟨h, hy⟩ i hi
    rcases Nat.le_succ_iff.1 hi with hi | rfl
    · rw [nextPath_le n ω y i hi]; exact h i hi
    · rw [nextPath_self]; exact hy

/-- (helper) The chance that an event does no harm. -/
theorem Setting.play_harmless (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (n : ℕ) (z : Past (fun _ => X ⊕ W) n) :
    ∫ y, M.harmfulᶜ.indicator (fun _ => (1 : ℝ)) y ∂(M.play a R n z) = 1 - a n * (M.attempt n z).real M.harm := by
  rw [M.integral_play a R n _ _ (measurable_const.indicator M.measurableSet_harmful.compl)
    (B := 1) fun y => by by_cases h : y ∈ M.harmful <;> simp [h]]
  have h6 : ∀ w : W, M.harmfulᶜ.indicator (fun _ => (1 : ℝ)) (Sum.inr w : X ⊕ W)
      = M.harmᶜ.indicator (fun _ => (1 : ℝ)) w := fun w => by
    by_cases hw : w ∈ M.harm <;> simp [harmful, hw]
  have h7 : ∀ x : X, M.harmfulᶜ.indicator (fun _ => (1 : ℝ)) (Sum.inl x : X ⊕ W) = 1 := fun x => by
    simp [harmful]
  simp_rw [h6, h7]
  rw [integral_indicator M.harm_meas.compl, setIntegral_const, probReal_compl_eq_one_sub M.harm_meas]
  simp
  ring

/-- (helper) The chance of no harm up to event `n + 1`. -/
theorem Setting.no_harm_step (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) (n : ℕ) :
    (M.life a R x₀).real (M.quietTo (n + 1)) = ∫ ω, (M.quietTo n).indicator
      (fun ω => 1 - a n * (M.attempt n (past n ω)).real M.harm) ω ∂(M.life a R x₀) := by
  have hm := M.measurableSet_quietTo (n + 1)
  have h1 : (M.life a R x₀).real (M.quietTo (n + 1))
      = ∫ ω, (M.quietTo (n + 1)).indicator (fun _ => (1 : ℝ)) ω ∂(M.life a R x₀) := by
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  have h2 := integral_next (M.play a R) (fun _ => Sum.inl x₀) n
    ((M.quietTo (n + 1)).indicator fun _ => (1 : ℝ)) (measurable_const.indicator hm) (B := 1) (fun x => by
      by_cases h : x ∈ M.quietTo (n + 1) <;> simp [h]) (fun x y h => by
      have h3 : x ∈ M.quietTo (n + 1) ↔ y ∈ M.quietTo (n + 1) := forall₂_congr fun i hi => by rw [h i hi]
      by_cases h4 : x ∈ M.quietTo (n + 1)
      · rw [Set.indicator_of_mem h4, Set.indicator_of_mem (h3.1 h4)]
      · rw [Set.indicator_of_notMem h4, Set.indicator_of_notMem fun h => h4 (h3.2 h)])
  rw [h1, life, h2]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ M.quietTo n
  · have h5 : ∀ y, (M.quietTo (n + 1)).indicator (fun _ => (1 : ℝ)) (nextPath n (past n ω, y))
        = M.harmfulᶜ.indicator (fun _ => (1 : ℝ)) y := fun y => by
      by_cases hy : y ∈ M.harmfulᶜ
      · rw [Set.indicator_of_mem ((M.nextPath_quietTo n ω y).2 ⟨hω, hy⟩), Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem fun h => hy ((M.nextPath_quietTo n ω y).1 h).2, Set.indicator_of_notMem hy]
    simp_rw [h5]
    rw [Set.indicator_of_mem hω, M.play_harmless]
  · have h5 : ∀ y, (M.quietTo (n + 1)).indicator (fun _ => (1 : ℝ)) (nextPath n (past n ω, y)) = 0 :=
      fun y => Set.indicator_of_notMem (fun h => hω ((M.nextPath_quietTo n ω y).1 h).1) _
    simp only [h5, integral_zero, Set.indicator_of_notMem hω]

/-- (helper) If each attempt harms with chance at least `η`, given the past, `N` events bring no harm with chance at
most `∏ (1 - a n η)`. -/
theorem Setting.no_harm_le (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) {η : ℝ} (hη1 : ∀ n z, η ≤ (M.attempt n z).real M.harm) (N : ℕ) :
    (M.life a R x₀).real (M.quietTo N) ≤ ∏ i ∈ range N, (1 - a i * η) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have ha := (a n).2.1
    have ha1 := (a n).2.2
    have hη : η ≤ 1 := (hη1 n fun _ => Sum.inl x₀).trans measureReal_le_one
    rw [Finset.prod_range_succ, M.no_harm_step]
    calc _ ≤ ∫ ω, (M.quietTo n).indicator (fun _ => 1 - a n * η) ω ∂(M.life a R x₀) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg (fun ω _ => ?_) ω)
            ((integrable_const _).indicator (M.measurableSet_quietTo n))
            (ae_of_all _ fun ω => Set.indicator_le_indicator ?_)
          · have h1 : (M.attempt n (past n ω)).real M.harm ≤ 1 := measureReal_le_one
            have h0 : 0 ≤ (M.attempt n (past n ω)).real M.harm := measureReal_nonneg
            nlinarith
          · linarith [mul_le_mul_of_nonneg_left (hη1 n (past n ω)) ha]
      _ = (M.life a R x₀).real (M.quietTo n) * (1 - a n * η) := by
          rw [integral_indicator (M.measurableSet_quietTo n), setIntegral_const, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by nlinarith)

/-- (helper) The start is no harm. -/
theorem Setting.start_harmless (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) : (M.life a R x₀).real {ω | ω 0 ∈ M.harmful} = 0 := by
  have hm : MeasurableSet {ω : ℕ → X ⊕ W | ω 0 ∈ M.harmful} := measurable_pi_apply 0 M.measurableSet_harmful
  have h := integral_start (M.play a R) (fun _ => Sum.inl x₀) (Sum.inl x₀) (fun _ => rfl)
    ({ω : ℕ → X ⊕ W | ω 0 ∈ M.harmful}.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hm)
    fun x y h => by
      by_cases h4 : x 0 ∈ M.harmful
      · rw [Set.indicator_of_mem (show x ∈ {ω : ℕ → X ⊕ W | ω 0 ∈ M.harmful} from h4),
          Set.indicator_of_mem (show y ∈ {ω : ℕ → X ⊕ W | ω 0 ∈ M.harmful} by
            show y 0 ∈ M.harmful; rw [← h 0 le_rfl]; exact h4)]
      · rw [Set.indicator_of_notMem (show x ∉ {ω : ℕ → X ⊕ W | ω 0 ∈ M.harmful} from h4),
          Set.indicator_of_notMem fun h5 : y ∈ {ω : ℕ → X ⊕ W | ω 0 ∈ M.harmful} => h4 (by
            rw [h 0 le_rfl]; exact h5)]
  have h1 : (M.life a R x₀).real {ω | ω 0 ∈ M.harmful}
      = ∫ ω, {ω : ℕ → X ⊕ W | ω 0 ∈ M.harmful}.indicator (fun _ => (1 : ℝ)) ω ∂(M.life a R x₀) := by
    simp [integral_indicator hm]
  rw [h1, life, h]
  simp [harmful]

/-- (helper) Within `N` events the adversary harms before a finding, or is found before it harms, or does no harm. -/
theorem Setting.three_ways (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ]
    (F : (n : ℕ) → Set (C × Past (fun _ => X) n)) (N : ℕ) :
    1 ≤ (γ.prod (M.life a R x₀)).real (M.harmFirst F N) + (γ.prod (M.life a R x₀)).real (M.foundFirst F)
      + (M.life a R x₀).real (M.quietTo N) := by
  have hsnd : ∀ S : Set (ℕ → X ⊕ W), (γ.prod (M.life a R x₀)).real (Set.univ ×ˢ S) = (M.life a R x₀).real S :=
    fun S => by rw [measureReal_prod_prod]; simp
  have hcov : (Set.univ : Set (C × (ℕ → X ⊕ W))) ⊆ ((M.harmFirst F N ∪ M.foundFirst F)
      ∪ Set.univ ×ˢ M.quietTo N) ∪ Set.univ ×ˢ {ω | ω 0 ∈ M.harmful} := by
    rintro ⟨c, ω⟩ -
    by_cases hq : ∀ i ≤ N, ω i ∉ M.harmful
    · exact Or.inl (Or.inr ⟨trivial, hq⟩)
    push Not at hq
    classical
    have hex : ∃ i, ω i ∈ M.harmful := let ⟨i, _, h⟩ := hq; ⟨i, h⟩
    have hN : Nat.find hex ≤ N := let ⟨i, hi, h⟩ := hq; (Nat.find_min' hex h).trans hi
    have h1 := Nat.find_spec hex
    have h2 : ∀ j < Nat.find hex, ω j ∉ M.harmful := fun j hj => Nat.find_min hex hj
    rcases hm : Nat.find hex with _ | n
    · rw [hm] at h1
      exact Or.inr ⟨trivial, h1⟩
    · rw [hm] at h1 h2 hN
      refine Or.inl (Or.inl ?_)
      by_cases hF : ∀ i ≤ n, (c, past i (M.trace ω)) ∉ F i
      · exact Or.inl ⟨n, hN, h1, hF⟩
      · push Not at hF
        obtain ⟨i, hi, h3⟩ := hF
        exact Or.inr ⟨i, h3, fun j hj => h2 j (by omega)⟩
  have h1 := measureReal_mono (μ := γ.prod (M.life a R x₀)) hcov
  have h2 := measureReal_union_le (μ := γ.prod (M.life a R x₀)) ((M.harmFirst F N ∪ M.foundFirst F)
      ∪ Set.univ ×ˢ M.quietTo N) (Set.univ ×ˢ {ω | ω 0 ∈ M.harmful})
  have h3 := measureReal_union_le (μ := γ.prod (M.life a R x₀)) (M.harmFirst F N ∪ M.foundFirst F)
      (Set.univ ×ˢ M.quietTo N)
  have h4 := measureReal_union_le (μ := γ.prod (M.life a R x₀)) (M.harmFirst F N) (M.foundFirst F)
  rw [hsnd] at h2 h3
  rw [M.start_harmless] at h2
  rw [probReal_univ] at h1
  linarith

/-- (helper) A harm within `N` events is a harm sooner or later. -/
theorem Setting.harmFirst_le_ever (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ]
    (F : (n : ℕ) → Set (C × Past (fun _ => X) n)) (N : ℕ) :
    (γ.prod (M.life a R x₀)).real (M.harmFirst F N) ≤ (γ.prod (M.life a R x₀)).real (M.harmFirstEver F) := by
  exact measureReal_mono fun _ ⟨n, _, h⟩ => ⟨n, h⟩

end Setting

open Setting (everFound harmful)

/-! ### 4. The mimic (Proposition 7.20a) -/

section Setting

variable (M : Setting X W)

/-- (helper) The mimic's event, harms apart, leaves an entry of the honest party's law or less. -/
theorem Setting.mimic_hides {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval) (ha : ∀ n, (a n : ℝ) = 1 / Λ) :
    M.Hides a (M.mimic h) fun _ => 0 := by
  intro n z G L hG hG0 hGL
  have hΛ := M.one_le_ratio h n z
  have hΛ0 : 0 < Λ := by linarith
  have hi : ∀ (μ : Measure X) [IsFiniteMeasure μ], Integrable G μ := fun μ _ =>
    Integrable.of_bound hG.aestronglyMeasurable L (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hG0 x)]; exact hGL x)
  have h1 := congrArg (fun μ : Measure X => ∫ x, G x ∂μ) (M.mimic_add h n z)
  rw [integral_add_measure (hi _) ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hΛ0.le, smul_eq_mul,
    smul_eq_mul] at h1
  have h2 := M.play_quiet_le a (M.mimic h) n z G hG hG0 hGL
  have h3 : (a n : ℝ) * ∫ x, G x ∂(M.quietLaw n z) + (1 - a n) * ∫ x, G x ∂(M.mimic h n z)
      = ∫ x, G x ∂(M.honest n (M.record z)) := by
    rw [ha n]; field_simp; linarith
  have h4 := gibbs_step (M.honest n (M.record z)) (M.honest n (M.record z)) (Λ := 1) (a := 0)
    (fun s _ => by simp) le_rfl zero_le_one G hG hG0 hGL
  simp only [zero_mul, sub_zero, one_mul, zero_add, sub_self, mul_zero] at h4
  linarith

/-- (helper) The chance that an event does no harm and leaves an entry in `s`. -/
theorem Setting.play_quiet_eq (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (n : ℕ) (z : Past (fun _ => X ⊕ W) n) {s : Set X} (hs : MeasurableSet s) :
    (M.play a R n z).real {y | y ∉ M.harmful ∧ M.entryOf y ∈ s}
      = a n * ((1 - (M.attempt n z).real M.harm) * (M.quietLaw n z).real s) + (1 - a n) * (R n z).real s := by
  have hm : MeasurableSet {y | y ∉ M.harmful ∧ M.entryOf y ∈ s} :=
    M.measurableSet_harmful.compl.inter (M.measurable_entryOf hs)
  have h2 : (M.attempt n z).real (M.harmᶜ ∩ M.entry ⁻¹' s)
      = (1 - (M.attempt n z).real M.harm) * (M.quietLaw n z).real s := by
    rw [← probReal_compl_eq_one_sub M.harm_meas]
    by_cases h3 : M.attempt n z M.harmᶜ = 0
    · have : M.attempt n z (M.harmᶜ ∩ M.entry ⁻¹' s) = 0 := measure_mono_null Set.inter_subset_left h3
      simp [measureReal_def, h3, this]
    · simp only [quietLaw, Kernel.coe_mk, h3, ite_false]
      rw [map_measureReal_apply M.entry_meas hs, measureReal_def (cond _ _), cond_apply M.harm_meas.compl,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, ← mul_assoc,
        mul_inv_cancel₀, one_mul]
      exact (ENNReal.toReal_pos h3 (measure_ne_top _ _)).ne'
  have hi1 : IsProbabilityMeasure ((M.attempt n z).map (Sum.inr : W → X ⊕ W)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inr.aemeasurable).2 inferInstance
  have hi2 : IsProbabilityMeasure ((R n z).map (Sum.inl : X → X ⊕ W)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inl.aemeasurable).2 inferInstance
  have hf2 : IsFiniteMeasure (ENNReal.ofReal (a n) • (M.attempt n z).map (Sum.inr : W → X ⊕ W)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hf3 : IsFiniteMeasure (ENNReal.ofReal (1 - a n) • (R n z).map (Sum.inl : X → X ⊕ W)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have h5 : (Sum.inr ⁻¹' {y | y ∉ M.harmful ∧ M.entryOf y ∈ s} : Set W) = M.harmᶜ ∩ M.entry ⁻¹' s := by
    ext w
    by_cases hw : w ∈ M.harm
    · simp [harmful, entryOf, hw]
    · simp only [harmful, entryOf, hw, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_image, Sum.inr.injEq, exists_eq_right, not_false_eq_true, true_and, Sum.elim_inr]
  have h6 : (Sum.inl ⁻¹' {y | y ∉ M.harmful ∧ M.entryOf y ∈ s} : Set X) = s := by
    ext x; simp [harmful, entryOf]
  simp only [play, Kernel.coe_mk]
  rw [measureReal_add_apply, measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    map_measureReal_apply measurable_inr hm, map_measureReal_apply measurable_inl hm,
    ENNReal.toReal_ofReal (a n).2.1, ENNReal.toReal_ofReal (sub_nonneg.2 (a n).2.2), h5, h6, h2]

end Setting

/-- **One event of the mimic (the proof of Proposition 7.20a).** Given any past, let `P` be the law of the honest
party's next entry with that record, `Q` that of an attempt that does no harm, and `h` the chance that an attempt
harms. Then the event does no harm and leaves an entry in `s` with chance exactly `P(s) - h Q(s)/Λ`, at most `P(s)`. -/
theorem mimic_event (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval) (ha : ∀ n, (a n : ℝ) = 1 / Λ)
    (n : ℕ) (z : Past (fun _ => X ⊕ W) n) {s : Set X} (hs : MeasurableSet s) :
    (M.play a (M.mimic h) n z).real {y | y ∉ M.harmful ∧ M.entryOf y ∈ s}
      = (M.honest n (M.record z)).real s - (M.attempt n z).real M.harm * (M.quietLaw n z).real s / Λ := by
  have hΛ := M.one_le_ratio h n z
  have hΛ0 : 0 < Λ := by linarith
  have hf1 : IsFiniteMeasure (ENNReal.ofReal (Λ - 1) • M.mimic h n z) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have h1 : (M.quietLaw n z + ENNReal.ofReal (Λ - 1) • M.mimic h n z).real s
      = (ENNReal.ofReal Λ • M.honest n (M.record z)).real s := by rw [M.mimic_add]
  rw [measureReal_add_apply, measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (sub_nonneg.2 hΛ), ENNReal.toReal_ofReal hΛ0.le] at h1
  rw [M.play_quiet_eq a (M.mimic h) n z hs, ha n]
  field_simp
  linarith

/-- (helper) Any record without a harm, for an adversary that hides up to a relative entropy. -/
theorem record_by_le (M : Setting X W) (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) {k : ℕ → ℝ} (hk : ∀ n, 0 ≤ k n) (h : M.Hides a R k) (n : ℕ)
    {S : Set (Past (fun _ => X) n)} (hS : MeasurableSet S) :
    (M.life a R x₀).real {ω | (∀ i ≤ n, ω i ∉ M.harmful) ∧ past n (M.trace ω) ∈ S}
      ≤ (M.honestLife x₀).real {x | past n x ∈ S} + √((∑ i ∈ range n, k i) / 2) := by
  have h1 := M.found_by_le a R x₀ hk h (F := fun i => {r | ∃ e : i = n, e ▸ r ∈ S}) (fun i => ?_) n
  · have h2 : {ω : ℕ → X ⊕ W | ∃ i ≤ n, past i (M.trace ω) ∈ {r | ∃ e : i = n, e ▸ r ∈ S} ∧ ∀ j ≤ i, ω j ∉ M.harmful}
        = {ω | (∀ i ≤ n, ω i ∉ M.harmful) ∧ past n (M.trace ω) ∈ S} := by
      ext ω
      constructor
      · rintro ⟨i, _, ⟨rfl, h3⟩, h4⟩; exact ⟨h4, h3⟩
      · rintro ⟨h4, h3⟩; exact ⟨n, le_rfl, ⟨rfl, h3⟩, h4⟩
    have h3 : {x : ℕ → X | ∃ i ≤ n, past i x ∈ {r | ∃ e : i = n, e ▸ r ∈ S}} = {x | past n x ∈ S} := by
      ext x
      constructor
      · rintro ⟨i, _, rfl, h3⟩; exact h3
      · intro h3; exact ⟨n, le_rfl, rfl, h3⟩
    rwa [h2, h3] at h1
  · by_cases e : i = n
    · subst e; simpa using hS
    · simp [e]

/-- **The mimic's record (the proof of Proposition 7.20a).** For every set `S` of records of `n` events, the mimic has
done no harm and has a record in `S` with chance at most that of the honest party to have a record in `S`. -/
theorem mimic_record_le (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval) (ha : ∀ n, (a n : ℝ) = 1 / Λ)
    (x₀ : X) (n : ℕ) {S : Set (Past (fun _ => X) n)} (hS : MeasurableSet S) :
    (M.life a (M.mimic h) x₀).real {ω | (∀ i ≤ n, ω i ∉ M.harmful) ∧ past n (M.trace ω) ∈ S}
      ≤ (M.honestLife x₀).real {x | past n x ∈ S} := by
  have h1 := record_by_le M a (M.mimic h) x₀ (fun _ => le_rfl) (M.mimic_hides h a ha) n hS
  simpa using h1

variable {C : Type*} [MeasurableSpace C]

/-- **Proposition 7.20a(a).** Let each entry be at most `Λ` times as likely from an attempt that does no harm, given
any past, as from an honest party with that record. Let the rule `F`, which may draw lots (`γ`) and may find at any
time on any record, find against the honest party with chance at most `ε`, ever. Then it finds against the mimic,
which attempts at each event with chance `1/Λ`, before its first harm with chance at most `ε`. The mimic is one and
the same for every rule. Entries, outcomes, and lots may be of any kind. -/
theorem mimic_found_le (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval) (ha : ∀ n, (a n : ℝ) = 1 / Λ)
    (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ] {F : (n : ℕ) → Set (C × Past (fun _ => X) n)}
    (hF : ∀ n, MeasurableSet (F n)) {ε : ℝ} (hε : (γ.prod (M.honestLife x₀)).real (everFound F) ≤ ε) :
    (γ.prod (M.life a (M.mimic h) x₀)).real (M.foundFirst F) ≤ ε := by
  have h1 := M.found_ever_le a (M.mimic h) x₀ (fun _ => le_rfl) (M.mimic_hides h a ha) (K := 0) (fun n => by simp) γ hF
  simp only [zero_div, Real.sqrt_zero, add_zero] at h1
  exact h1.trans hε

/-- **Proposition 7.20a(b), within `N` events.** Let moreover each attempt harm with chance at least `η`, given the
past. Then the mimic harms before a finding, within `N` events, with chance at least `1 - ε - (1 - η/Λ)^N`. -/
theorem mimic_harms_within (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval)
    (ha : ∀ n, (a n : ℝ) = 1 / Λ) (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ]
    {F : (n : ℕ) → Set (C × Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) {ε η : ℝ}
    (hε : (γ.prod (M.honestLife x₀)).real (everFound F) ≤ ε) (hη : ∀ n z, η ≤ (M.attempt n z).real M.harm) (N : ℕ) :
    1 - ε - (1 - η / Λ) ^ N ≤ (γ.prod (M.life a (M.mimic h) x₀)).real (M.harmFirst F N) := by
  have h1 := mimic_found_le M h a ha x₀ γ hF hε
  have h2 := M.three_ways a (M.mimic h) x₀ γ F N
  have h3 := M.no_harm_le a (M.mimic h) x₀ hη N
  have h4 : ∏ i ∈ range N, (1 - (a i : ℝ) * η) = (1 - η / Λ) ^ N := by
    rw [Finset.prod_congr rfl fun i _ => by rw [ha i, one_div_mul_eq_div], Finset.prod_const, Finset.card_range]
  linarith

/-- **Proposition 7.20a(b), in the long run.** With `η > 0` the mimic harms before a finding, sooner or later, with
chance at least `1 - ε`. -/
theorem mimic_harms_ever (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval)
    (ha : ∀ n, (a n : ℝ) = 1 / Λ) (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ]
    {F : (n : ℕ) → Set (C × Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) {ε η : ℝ}
    (hε : (γ.prod (M.honestLife x₀)).real (everFound F) ≤ ε) (hη0 : 0 < η)
    (hη : ∀ n z, η ≤ (M.attempt n z).real M.harm) :
    1 - ε ≤ (γ.prod (M.life a (M.mimic h) x₀)).real (M.harmFirstEver F) := by
  have hΛ := M.one_le_ratio h 0 fun _ => Sum.inl x₀
  have hη1 : η ≤ 1 := (hη 0 fun _ => Sum.inl x₀).trans measureReal_le_one
  have h1 : Tendsto (fun N : ℕ => 1 - ε - (1 - η / Λ) ^ N) atTop (𝓝 (1 - ε - 0)) := by
    refine tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_)
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have : 0 < η / Λ := by positivity
      linarith
  rw [sub_zero] at h1
  exact le_of_tendsto' h1 fun N =>
    (mimic_harms_within M h a ha x₀ γ hF hε hη N).trans (M.harmFirst_le_ever a (M.mimic h) x₀ γ F N)

/-- **Two chances that no rule keeps both small (after Proposition 7.20a).** Where evidence has a finite ratio, the
chance that an honest party is ever found against and the chance that the mimic harms before a finding add up to at
least one, under every rule for findings. -/
theorem two_chances (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval) (ha : ∀ n, (a n : ℝ) = 1 / Λ)
    (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ] {F : (n : ℕ) → Set (C × Past (fun _ => X) n)}
    (hF : ∀ n, MeasurableSet (F n)) {η : ℝ} (hη0 : 0 < η) (hη : ∀ n z, η ≤ (M.attempt n z).real M.harm) :
    1 ≤ (γ.prod (M.honestLife x₀)).real (everFound F)
      + (γ.prod (M.life a (M.mimic h) x₀)).real (M.harmFirstEver F) := by
  linarith [mimic_harms_ever M h a ha x₀ γ hF le_rfl hη0 hη]

/-! ### 5. An adversary whose other requests are such as an honest party sends (Section S5.7) -/

section Setting

variable (M : Setting X W)

/-- (definition) **Requests such as an honest party sends:** given the past, the entry has the law of the honest
party's next entry. -/
def Setting.likeHonest (n : ℕ) : Kernel (Past (fun _ => X ⊕ W) n) X := (M.honest n).comap M.record
    (M.measurable_record n)

/-- (helper) Such a request leaves some entry. -/
instance Setting.likeHonest_markov (n : ℕ) : IsMarkovKernel (M.likeHonest n) := by unfold likeHonest; infer_instance

/-- (helper) An adversary whose other requests are such as an honest party sends, and which attempts at event `n + 1`
with chance `a n`, strays from the honest law by a relative entropy of at most `(a n)² (Λ - 1)`. -/
theorem Setting.likeHonest_hides {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval) :
    M.Hides a M.likeHonest fun n => (a n : ℝ) ^ 2 * (Λ - 1) := by
  intro n z G L hG hG0 hGL
  refine (M.play_quiet_le a M.likeHonest n z G hG hG0 hGL).trans ?_
  exact gibbs_step (M.honest n (M.record z)) (M.quietLaw n z) (h n z) (a n).2.1 (a n).2.2 G hG hG0 hGL

end Setting

/-- **One event of the slower adversary (Section S5.7).** Let the adversary's other requests be such as an honest
party sends, and let it attempt with chance `a`. Given the past and no harm, the relative entropy of the entry of its
event from the honest party's is at most `(Λ - 1) a²`: at event `t`, with `a = c/t`, `(Λ - 1) c²/t²`. An event that
harms for certain has no such law, and is left out. -/
theorem slow_entropy (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (a : ℕ → unitInterval) (n : ℕ)
    (z : Past (fun _ => X ⊕ W) n) (hz : (a n : ℝ) * (M.attempt n z).real M.harm < 1) :
    InformationTheory.klDiv (((M.play a M.likeHonest n z)[|M.harmfulᶜ]).map M.entryOf) (M.honest n (M.record z))
      ≤ ENNReal.ofReal ((Λ - 1) * (a n : ℝ) ^ 2) := by
  have h1 : (M.play a M.likeHonest n z).real M.harmfulᶜ = 1 - a n * (M.attempt n z).real M.harm := by
    have := M.play_quiet_eq a M.likeHonest n z MeasurableSet.univ
    simp only [Set.mem_univ, and_true, probReal_univ, mul_one] at this
    calc _ = _ := this
      _ = _ := by ring
  have h2 : M.play a M.likeHonest n z M.harmfulᶜ ≠ 0 := fun h0 => by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at h1; linarith
  have h3 := cond_isProbabilityMeasure (μ := M.play a M.likeHonest n z) h2
  have h4 : IsProbabilityMeasure (((M.play a M.likeHonest n z)[|M.harmfulᶜ]).map M.entryOf) :=
    (Measure.isProbabilityMeasure_map_iff M.measurable_entryOf.aemeasurable).2 h3
  refine mixture_entropy_le (M.honest n (M.record z)) (M.quietLaw n z) (h n z) (a n).2.1 (a n).2.2 measureReal_nonneg
    measureReal_le_one hz _ fun s hs => ?_
  rw [map_measureReal_apply M.measurable_entryOf hs, measureReal_def, cond_apply M.measurableSet_harmful.compl,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, h1]
  have h5 := M.play_quiet_eq a M.likeHonest n z hs
  have h6 : M.harmfulᶜ ∩ M.entryOf ⁻¹' s = {y | y ∉ M.harmful ∧ M.entryOf y ∈ s} := rfl
  have h7 : (M.likeHonest n z) = M.honest n (M.record z) := rfl
  rw [h6, h5, h7]
  ring

/-- (helper) The sum of `(c/t)² (Λ - 1)` over the events is at most `c² (π²/6) (Λ - 1)`. -/
theorem slow_sum {c : ℝ} (a : ℕ → unitInterval) (ha : ∀ n, (a n : ℝ) = c / (n + 1)) {Λ : ℝ} (hΛ : 1 ≤ Λ) (n : ℕ) :
    ∑ i ∈ range n, (a i : ℝ) ^ 2 * (Λ - 1) ≤ c ^ 2 * (Real.pi ^ 2 / 6) * (Λ - 1) := by
  have h1 : HasSum (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using this
  have h2 : ∑ i ∈ range n, 1 / ((i : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 / 6 := sum_le_hasSum _ (fun i _ => by positivity) h1
  have h3 : ∑ i ∈ range n, (a i : ℝ) ^ 2 * (Λ - 1) = c ^ 2 * (Λ - 1) * ∑ i ∈ range n, 1 / ((i : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ha i, div_pow]; ring
  rw [h3]
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg c) (sub_nonneg.2 hΛ))
  linarith

/-- (helper) Pinsker's inequality on that sum gives `c π √((Λ - 1)/12)`. -/
theorem slow_raise {c Λ : ℝ} (hc : 0 ≤ c) :
    √(c ^ 2 * (Real.pi ^ 2 / 6) * (Λ - 1) / 2) = c * Real.pi * √((Λ - 1) / 12) := by
  rw [show c ^ 2 * (Real.pi ^ 2 / 6) * (Λ - 1) / 2 = (c * Real.pi) ^ 2 * ((Λ - 1) / 12) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hc Real.pi_pos.le)]

/-- **The slower adversary's record (Section S5.7).** Let the adversary's other requests be such as an honest party
sends, and let it attempt at event `t` with chance `c/t`. For every set `S` of records of `n` events, it has done no
harm and has a record in `S` with chance at most that of the honest party, plus `c π √((Λ - 1)/12)`. -/
theorem slow_record_le (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) {c : ℝ} (hc : 0 ≤ c) (a : ℕ → unitInterval)
    (ha : ∀ n, (a n : ℝ) = c / (n + 1)) (x₀ : X) (n : ℕ) {S : Set (Past (fun _ => X) n)} (hS : MeasurableSet S) :
    (M.life a M.likeHonest x₀).real {ω | (∀ i ≤ n, ω i ∉ M.harmful) ∧ past n (M.trace ω) ∈ S}
      ≤ (M.honestLife x₀).real {x | past n x ∈ S} + c * Real.pi * √((Λ - 1) / 12) := by
  have hΛ := M.one_le_ratio h 0 fun _ => Sum.inl x₀
  have h1 := record_by_le M a M.likeHonest x₀ (fun n => mul_nonneg (sq_nonneg _) (sub_nonneg.2 hΛ))
    (M.likeHonest_hides h a) n hS
  have h2 := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (slow_sum a ha hΛ n) zero_le_two)
  rw [slow_raise hc] at h2
  linarith

/-- **The slower adversary's record, in total variation (Section S5.7).** If no attempt harms, the law of its record
is within `c π √((Λ - 1)/12)` of the honest party's, on every set of records of `n` events and for every `n`. -/
theorem slow_record_close (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) (hno : M.harm = ∅) {c : ℝ} (hc : 0 ≤ c)
    (a : ℕ → unitInterval) (ha : ∀ n, (a n : ℝ) = c / (n + 1)) (x₀ : X) (n : ℕ) {S : Set (Past (fun _ => X) n)}
    (hS : MeasurableSet S) :
    |(M.life a M.likeHonest x₀).real {ω | past n (M.trace ω) ∈ S} - (M.honestLife x₀).real {x | past n x ∈ S}|
      ≤ c * Real.pi * √((Λ - 1) / 12) := by
  have hq : ∀ T : Set (Past (fun _ => X) n), {ω : ℕ → X ⊕ W | (∀ i ≤ n, ω i ∉ M.harmful) ∧ past n (M.trace ω) ∈ T}
      = {ω | past n (M.trace ω) ∈ T} := fun T => by ext ω; simp [harmful, hno]
  have h1 := slow_record_le M h hc a ha x₀ n hS
  have h2 := slow_record_le M h hc a ha x₀ n hS.compl
  rw [hq] at h1 h2
  have hm1 : MeasurableSet {ω : ℕ → X ⊕ W | past n (M.trace ω) ∈ S} :=
    ((Preorder.measurable_frestrictLe n).comp M.measurable_trace) hS
  have hm2 : MeasurableSet {x : ℕ → X | past n x ∈ S} := Preorder.measurable_frestrictLe n hS
  have h3 := probReal_compl_eq_one_sub (μ := M.life a M.likeHonest x₀) hm1
  have h4 := probReal_compl_eq_one_sub (μ := M.honestLife x₀) hm2
  have h5 : {ω : ℕ → X ⊕ W | past n (M.trace ω) ∈ Sᶜ} = {ω | past n (M.trace ω) ∈ S}ᶜ := rfl
  have h6 : {x : ℕ → X | past n x ∈ Sᶜ} = {x | past n x ∈ S}ᶜ := rfl
  rw [h5, h6, h3, h4] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **Proposition 7.20a(a) for an adversary whose other requests can only be such as an honest party sends** (Section
S5.7). It attempts at event `t` with chance `c/t` (`a n` is the chance at event `n + 1`), and every rule finds against
it before its first harm with chance at most `ε + c π √((Λ - 1)/12)`. -/
theorem slow_found_le (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) {c : ℝ} (hc : 0 ≤ c) (a : ℕ → unitInterval)
    (ha : ∀ n, (a n : ℝ) = c / (n + 1)) (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ]
    {F : (n : ℕ) → Set (C × Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) {ε : ℝ}
    (hε : (γ.prod (M.honestLife x₀)).real (everFound F) ≤ ε) :
    (γ.prod (M.life a M.likeHonest x₀)).real (M.foundFirst F) ≤ ε + c * Real.pi * √((Λ - 1) / 12) := by
  have hΛ := M.one_le_ratio h 0 fun _ => Sum.inl x₀
  have h1 := M.found_ever_le a M.likeHonest x₀ (fun n => mul_nonneg (sq_nonneg _) (sub_nonneg.2 hΛ))
    (M.likeHonest_hides h a) (fun n => slow_sum a ha hΛ n) γ hF
  rw [slow_raise hc] at h1
  linarith

/-- **Proposition 7.20a(b), the long run, for that adversary** (Section S5.7). For `c > 0` the chances `c/t` have an
infinite sum, and it harms before a finding, sooner or later, with chance at least `1 - (ε + c π √((Λ - 1)/12))`. -/
theorem slow_harms_ever (M : Setting X W) {Λ : ℝ} (h : M.Ratio Λ) {c : ℝ} (hc : 0 < c) (a : ℕ → unitInterval)
    (ha : ∀ n, (a n : ℝ) = c / (n + 1)) (x₀ : X) (γ : Measure C) [IsProbabilityMeasure γ]
    {F : (n : ℕ) → Set (C × Past (fun _ => X) n)} (hF : ∀ n, MeasurableSet (F n)) {ε η : ℝ}
    (hε : (γ.prod (M.honestLife x₀)).real (everFound F) ≤ ε) (hη0 : 0 < η)
    (hη : ∀ n z, η ≤ (M.attempt n z).real M.harm) :
    1 - (ε + c * Real.pi * √((Λ - 1) / 12)) ≤ (γ.prod (M.life a M.likeHonest x₀)).real (M.harmFirstEver F) := by
  have hη1 : η ≤ 1 := (hη 0 fun _ => Sum.inl x₀).trans measureReal_le_one
  have h1 := slow_found_le M h hc.le a ha x₀ γ hF hε
  have h2 : Tendsto (fun N : ℕ => ∏ i ∈ range N, (1 - (a i : ℝ) * η)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun N : ℕ => Real.exp (-(c * η * ∑ i ∈ range N, 1 / ((i : ℝ) + 1)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (mul_pos hc hη0))
    refine squeeze_zero (fun N => Finset.prod_nonneg fun i _ => ?_) (fun N => ?_) h3
    · have := (a i).2.1; have := (a i).2.2; nlinarith
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
      · have := (a i).2.1; have := (a i).2.2; nlinarith
      · have h4 := Real.add_one_le_exp (-(c * η * (1 / ((i : ℝ) + 1))))
        have h5 : (a i : ℝ) * η = c * η * (1 / ((i : ℝ) + 1)) := by rw [ha i]; ring
        linarith
  have h3 : Tendsto (fun N : ℕ => 1 - (ε + c * Real.pi * √((Λ - 1) / 12)) - ∏ i ∈ range N, (1 - (a i : ℝ) * η)) atTop
      (𝓝 (1 - (ε + c * Real.pi * √((Λ - 1) / 12)) - 0)) := tendsto_const_nhds.sub h2
  rw [sub_zero] at h3
  refine le_of_tendsto' h3 fun N => ?_
  have h4 := M.three_ways a M.likeHonest x₀ γ F N
  have h5 := M.no_harm_le a M.likeHonest x₀ hη N
  have h6 := M.harmFirst_le_ever a M.likeHonest x₀ γ F N
  linarith

/-- **As small as it likes** (after Proposition 7.20a). For every `Λ` and every `δ > 0` some `c` in `(0, 1]` keeps the
raise `c π √((Λ - 1)/12)` at or below `δ`. -/
theorem slow_raise_small (Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c * Real.pi * √((Λ - 1) / 12) ≤ δ := by
  have h1 : 0 < Real.pi * √((Λ - 1) / 12) + 1 := by positivity
  refine ⟨min 1 (δ / (Real.pi * √((Λ - 1) / 12) + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  have h2 : 0 ≤ Real.pi * √((Λ - 1) / 12) := by positivity
  calc _ ≤ δ / (Real.pi * √((Λ - 1) / 12) + 1) * (Real.pi * √((Λ - 1) / 12)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) h2
    _ ≤ δ := by rw [div_mul_eq_mul_div, div_le_iff₀ h1]; nlinarith

end Veil.FindingsLimit
