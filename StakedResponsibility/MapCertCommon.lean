import StakedResponsibility.MapCert

/-!
# Data of MapCert: what the generated files share

`lineStake ρ S cs` is the stake S with its care replaced by a real ρ: the points of a line of a plane on which ρ_c
varies. `le_line`, `line_le` and `line_dom` place such a point between a box's corners and in the domain.
-/

namespace AfS.Map

/-- The stake S, with overhead c_s, at care ρ. -/
noncomputable def lineStake (ρ : ℝ) (S : StkP ℚ) (cs : ℕ) : Stake :=
  ⟨ρ, (S.νs : ℝ), (S.θ : ℝ), cs, (S.ω : ℝ), (S.χ : ℝ), (S.ε : ℝ)⟩

theorem le_line (Sb S : StkP ℚ) (csb cs : ℕ) (ρ : ℝ) (hρ : ((Sb.ρ : ℚ) : ℝ) ≤ ρ)
    (h : decide (Sb.θ ≤ S.θ ∧ Sb.χ ≤ S.χ ∧ csb ≤ cs ∧ Sb.ε ≤ S.ε ∧ S.νs ≤ Sb.νs ∧ S.ω ≤ Sb.ω) = true) :
    StakeLE (Sb.cast.toStake csb) (lineStake ρ S cs) := by
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨hρ, Rat.cast_le.mpr h1, Rat.cast_le.mpr h2, h3, Rat.cast_le.mpr h4, Rat.cast_le.mpr h5,
    Rat.cast_le.mpr h6⟩

theorem line_le (S Sw : StkP ℚ) (cs csw : ℕ) (ρ : ℝ) (hρ : ρ ≤ ((Sw.ρ : ℚ) : ℝ))
    (h : decide (S.θ ≤ Sw.θ ∧ S.χ ≤ Sw.χ ∧ cs ≤ csw ∧ S.ε ≤ Sw.ε ∧ Sw.νs ≤ S.νs ∧ Sw.ω ≤ S.ω) = true) :
    StakeLE (lineStake ρ S cs) (Sw.cast.toStake csw) := by
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨hρ, Rat.cast_le.mpr h1, Rat.cast_le.mpr h2, h3, Rat.cast_le.mpr h4, Rat.cast_le.mpr h5,
    Rat.cast_le.mpr h6⟩

theorem stakeLE_refl (φ : Stake) : StakeLE φ φ := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem line_dom (E : EnvP ℚ) (S : StkP ℚ) (cs : ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (h : domOK E S = true) :
    InDomain E.cast.toEnv (lineStake ρ S cs) := by
  have d := inDomain_of E S cs h
  exact ⟨⟨h0, h1⟩, d.νs_mem, d.θ_mem, d.χ_mem, d.ω_mem, d.ε_nonneg, d.εη_le⟩

end AfS.Map
