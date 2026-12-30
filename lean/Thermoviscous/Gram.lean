-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Gram
open Real Filter Topology

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem gram_lower_bound (A S R b u v t : ℝ)
    (hc : 0 < A + S) (hAR : 0 ≤ A * R) (hgram : b^2 ≤ S * R) :
    2 * √(A * R) * |t * u| ≤
      (A + S) * (u^2 + v^2) - 2 * b * t * v + R * t^2 := by
  rw [abs_mul]
  refine le_of_mul_le_mul_left ?_ hc
  apply sub_nonneg.mp
  calc
    0 ≤ ((A + S) * v - b * t)^2 +
        ((A + S) * |u| - √(A * R) * |t|)^2 +
        (S * R - b^2) * t^2 :=
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hgram) (sq_nonneg _))
    _ = (A + S) * ((A + S) * (u^2 + v^2) - 2 * b * t * v + R * t^2) -
        (A + S) * (2 * √(A * R) * (|t| * |u|)) := by
      simp only [sub_sq, mul_pow, sq_abs, Real.sq_sqrt hAR]
      ring

theorem eliminate_shear (f g : E) (A u v t : ℝ) (hA : 0 < A) :
    2 * √(A*‖f‖^2) * |t*u| ≤
      (A+‖g‖^2)*(u^2+v^2)-2*⟪f,g⟫*t*v+‖f‖^2*t^2 := by
  refine gram_lower_bound A (‖g‖^2) (‖f‖^2) ⟪f,g⟫ u v t
    (by positivity) (by positivity) ?_
  calc
    ⟪f,g⟫^2 = |⟪f,g⟫|^2 := (sq_abs _).symm
    _ ≤ (‖f‖ * ‖g‖)^2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm f g) 2
    _ = ‖g‖^2 * ‖f‖^2 := by ring

theorem drive_error (x e a D D₀ Q Q₀ : ℝ) (hx : 0 ≤ x) (hxu : x < 1)
    (he : 0 ≤ e) (ha : 0 < a)
    (hstatic : a*|Q₀| ≤ D₀) (hpyth : (1-x^2)*D₀ ≤ D)
    (hdrive : |Q - Q₀| ≤ e/2*D) :
    (1-x^2)*a/(1+(1-x^2)*a*e/2)*|Q| ≤ D := by
  have hx2 : 0 < 1 - x^2 := by
    have h := mul_pos (sub_pos.mpr hxu) (add_pos_of_pos_of_nonneg zero_lt_one hx)
    linarith only [h]
  have hw : 0 < (1 - x^2) * a := mul_pos hx2 ha
  have hden : 0 < 1 + (1 - x^2) * a * e / 2 := by
    positivity
  have htri : |Q| ≤ |Q₀| + e / 2 * D := by
    rcases abs_le.mp hdrive with ⟨hlo, hhi⟩
    exact abs_le.mpr ⟨by linarith [neg_le_abs Q₀],
      by linarith [le_abs_self Q₀]⟩
  have hbase : (1 - x^2) * (a * |Q₀|) ≤ D :=
    (mul_le_mul_of_nonneg_left hstatic hx2.le).trans hpyth
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  linarith only [hbase, mul_le_mul_of_nonneg_left htri hw.le]

/-- Effective resistance and bare pressure scale in the normalized error window. -/
theorem power_bound (z e c r χ U P D Q : ℝ) (hz : 0 < z)
    (he : 0 < e) (hP : 0 < P)
    (hd : z*(P*U^2 + 4*P*χ^2*c^2*r) ≤ D)
    (hq : Q ≤ 2*χ*P*U + (1-e)*D) :
    Q-D ≤ χ^2*P*(1/(e*z) - 4*(e*z)*c^2*r) := by
  have hw : 0 < e * z := mul_pos he hz
  have hmain : Q - D ≤
      2 * χ * P * U - (e * z) * (P * U^2 + 4 * P * χ^2 * c^2 * r) := by
    linarith only [hq, mul_le_mul_of_nonneg_left hd he.le]
  refine hmain.trans ?_
  refine le_of_mul_le_mul_left ?_ hw
  rw [one_div, mul_left_comm (e * z) (χ^2 * P),
    mul_sub (e * z) ((e * z)⁻¹), mul_inv_cancel₀ hw.ne']
  linarith only [mul_nonneg hP.le (sq_nonneg (e * z * U - χ))]

end Thermoviscous.Gram
