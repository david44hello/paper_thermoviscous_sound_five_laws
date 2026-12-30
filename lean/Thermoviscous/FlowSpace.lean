-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.FlowSpace
open Real Filter Topology

open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem darcy (X : E → F) (J : F → E) (w : E) (t : F)
    (hX : ∀ e, ‖X e‖ ≤ ‖e‖) (hJ : ∀ f, ‖J f‖ = ‖f‖)
    (hadj : ∀ e f, ⟪X e,f⟫ = ⟪e,J f⟫) (hinv : ∀ f, X (J f) = f)
    (hw : w ≠ 0) (hweak : ⟪X w,t⟫ = ‖w‖^2) :
    0 < ‖w‖^2 ∧ ‖w‖^2 ≤ ‖t‖^2 ∧
    (‖w‖^2 = ‖t‖^2 ↔ w = J t) ∧ 0 < ‖X w‖^2 ∧
    1 ≤ ‖w‖^2 / ‖X w‖^2 ∧ ‖w‖^2 / ‖X w‖^2 ≤ ‖t‖^2 / ‖w‖^2 ∧
    (w = J t → ‖w‖^2 / ‖X w‖^2 = 1) := by
  have hwpos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) 2
  have hdiff : ‖w - J t‖ ^ 2 = ‖t‖ ^ 2 - ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, ← hadj w t, hweak, hJ t]
    ring
  have hle : ‖w‖ ^ 2 ≤ ‖t‖ ^ 2 := by
    apply sub_nonneg.mp
    rw [← hdiff]
    exact sq_nonneg _
  have hxne : X w ≠ 0 := by
    intro hx
    rw [hx, inner_zero_left] at hweak
    exact hwpos.ne hweak
  have hxpos : 0 < ‖X w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hxne) 2
  have hcs : ‖w‖ ^ 2 ≤ ‖X w‖ * ‖t‖ := by
    rw [← hweak]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply norm_inner_le_norm
  refine ⟨hwpos, hle, ?_, hxpos, ?_, ?_, ?_⟩
  · constructor
    · intro h
      by_contra hne
      have hpos : 0 < ‖w - J t‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
      rw [hdiff, h, sub_self] at hpos
      exact (lt_irrefl _) hpos
    · intro h
      rw [h, hJ t]
  · rw [le_div_iff₀ hxpos, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hX w) 2
  · rw [div_le_div_iff₀ hxpos hwpos]
    calc
      ‖w‖ ^ 2 * ‖w‖ ^ 2 = (‖w‖ ^ 2) ^ 2 := (sq _).symm
      _ ≤ (‖X w‖ * ‖t‖) ^ 2 := pow_le_pow_left₀ hwpos.le hcs 2
      _ = ‖t‖ ^ 2 * ‖X w‖ ^ 2 := by rw [mul_pow, mul_comm]
  · intro h
    have heq : ‖X w‖ = ‖w‖ := by
      rw [h, hinv t, hJ t]
    rw [heq, div_self hwpos.ne']

end Thermoviscous.FlowSpace
