-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.HarmonicBound
open Real Filter Topology

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pythagoras (C : E → E) (ω τ : ℝ) (a b u v : E)
    (hω : 0 < ω) (_hτ : 0 < τ)
    (hs : ∀ x y, ⟪x,C y⟫ = ⟪C x,y⟫)
    (hb : ∀ x, ‖C x‖ ≤ τ*‖x‖)
    (hr : a = u - ω • C v) (hi : b = v + ω • C u) :
    ‖a‖^2 + ‖b‖^2 = ‖u‖^2+‖v‖^2+‖u-a‖^2+‖v-b‖^2 ∧
    (1-(ω*τ)^2)*(‖a‖^2+‖b‖^2) ≤ ‖u‖^2+‖v‖^2 := by
  have hu : u - a = ω • C v := by
    rw [hr]
    abel
  have hv : v - b = -(ω • C u) := by
    rw [hi]
    abel
  have henergy :
      ‖a‖^2 + ‖b‖^2 = ‖u‖^2 + ‖v‖^2 + ‖u-a‖^2 + ‖v-b‖^2 := by
    rw [hu, hv, norm_neg, hr, hi]
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hs u v, hs v u]
    ring
  have hsq (x : E) : ‖ω • C x‖^2 ≤ (ω*τ)^2 * ‖x‖^2 := by
    have h : ‖ω • C x‖ ≤ ω * τ * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hω, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb x) hω.le
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hle : ‖u‖^2 + ‖v‖^2 ≤ ‖a‖^2 + ‖b‖^2 := by
    rw [henergy]
    linarith only [sq_nonneg ‖u-a‖, sq_nonneg ‖v-b‖]
  have herr :
      ‖u-a‖^2 + ‖v-b‖^2 ≤ (ω*τ)^2 * (‖a‖^2 + ‖b‖^2) := by
    rw [hu, hv, norm_neg]
    calc
      _ ≤ (ω*τ)^2 * ‖v‖^2 + (ω*τ)^2 * ‖u‖^2 :=
        add_le_add (hsq v) (hsq u)
      _ = (ω*τ)^2 * (‖u‖^2 + ‖v‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  refine ⟨henergy, ?_⟩
  linarith only [henergy, herr]

private lemma two_term_bound (x y r s : ℝ) :
    |x| * r + |y| * s ≤ √(x^2 + y^2) * √(r^2 + s^2) := by
  have h :
      (|x| * r + |y| * s)^2 ≤ (√(x^2 + y^2) * √(r^2 + s^2))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (|x| * r + |y| * s)^2 + (|x| * s - |y| * r)^2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = (|x|^2 + |y|^2) * (r^2 + s^2) := by ring
      _ = _ := by rw [sq_abs, sq_abs]
  exact le_of_sq_le_sq h (by positivity)

theorem fluctuation (g u v : E) (x y : ℝ) :
    |x*⟪g,u⟫ + y*⟪g,v⟫| ≤ √(x^2+y^2)*‖g‖*√(‖u‖^2+‖v‖^2) := by
  calc
    _ = |⟪g, x • u + y • v⟫| := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    _ ≤ ‖g‖ * ‖x • u + y • v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖g‖ * (√(x^2+y^2) * √(‖u‖^2+‖v‖^2)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact two_term_bound x y ‖u‖ ‖v‖
    _ = _ := by ring

end Thermoviscous.HarmonicBound
