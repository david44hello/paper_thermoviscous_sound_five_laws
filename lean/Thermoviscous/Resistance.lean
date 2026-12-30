-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Resistance
open Real Filter Topology

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Rayleigh quotient is attained at the Riesz representative. -/
theorem rayleigh (u : E) (hu : u ≠ 0) (load : E → ℝ)
    (hload : ∀ v, load v = ⟪u,v⟫) :
    IsGreatest {q : ℝ | ∃ v : E, v ≠ 0 ∧ q = (load v)^2 / ‖v‖^2} (‖u‖^2) := by
  constructor
  · refine ⟨u, hu, ?_⟩
    rw [hload, real_inner_self_eq_norm_sq,
      eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))]
    ring
  · rintro q ⟨v, hv, rfl⟩
    rw [hload, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hv) 2)]
    simpa only [sq_abs, mul_pow] using
      (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2)

/-- f and s are the zero-extended Dirichlet representatives with opposite source signs.
The interface functional is the Green formula residual on general tests. -/
theorem series_bound (u f s : E) (flux : E → ℝ)
    (hsplit : ⟪f,s⟫ = 0) (hf : ⟪u,f⟫ = ‖f‖^2) (hs : ⟪u,s⟫ = ‖s‖^2)
    (hgreen : ∀ v, ⟪u,v⟫ - ⟪f,v⟫ - ⟪s,v⟫ = flux v) :
    ‖f‖^2 + ‖s‖^2 ≤ ‖u‖^2 ∧
    (‖u‖^2 = ‖f‖^2 + ‖s‖^2 ↔ ∀ v, flux v = 0) := by
  let r := u - f - s
  have hr (v : E) : ⟪r,v⟫ = flux v := by
    unfold r
    rw [inner_sub_left, inner_sub_left, hgreen]
  have hfu : ⟪f,u⟫ = ‖f‖^2 := by
    rw [real_inner_comm, hf]
  have hsu : ⟪s,u⟫ = ‖s‖^2 := by
    rw [real_inner_comm, hs]
  have hsf : ⟪s,f⟫ = 0 := by
    rw [real_inner_comm, hsplit]
  have henergy : ‖r‖^2 = ‖u‖^2 - (‖f‖^2 + ‖s‖^2) := by
    rw [← real_inner_self_eq_norm_sq r]
    unfold r
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
      hf, hs, hfu, hsu, hsplit, hsf]
    ring
  constructor
  · apply sub_nonneg.mp
    rw [← henergy]
    exact sq_nonneg _
  · constructor
    · intro heq v
      have hsq : ‖r‖^2 = 0 := by
        rw [henergy, heq, sub_self]
      have hrzero : r = 0 := by
        by_contra hne
        exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)) hsq
      rw [← hr, hrzero, inner_zero_left]
    · intro hflux
      apply sub_eq_zero.mp
      rw [← henergy, ← real_inner_self_eq_norm_sq r, hr, hflux]

end Thermoviscous.Resistance
