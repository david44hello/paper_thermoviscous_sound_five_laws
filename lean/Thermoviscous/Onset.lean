-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Onset
open Real Filter Topology

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz on the weighted gradient pair after Green's formula.
A is the viscosity-weighted axial gradient energy before the factor 1/2.
The estimate uses only the axial part of viscous loss, leaving the
divergence term available to rule out equality at marginal onset. -/
theorem gradient_bound (F G : E) (c τ A Q K : ℝ)
    (hc : 0 < c) (ht : 1 ≤ τ)
    (hQ : 2*Q = ⟪F,G⟫) (hK : 2*K = ‖F‖^2)
    (hG : c^2 * ‖G‖^2 ≤ A) :
    (c * √τ * |Q|)^2 ≤ K*(τ*A/2) := by
  have hτ : 0 ≤ τ := by linarith
  have habs : 2*|Q| ≤ ‖F‖*‖G‖ := by
    simpa only [← hQ, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      using abs_real_inner_le_norm F G
  calc
    _ = (c^2 * τ / 4)*(2*|Q|)^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hτ]; ring
    _ ≤ (c^2 * τ / 4)*(‖F‖*‖G‖)^2 := by gcongr
    _ = (τ*‖F‖^2/4)*(c^2 * ‖G‖^2) := by ring
    _ ≤ (τ*‖F‖^2/4)*A := by gcongr
    _ = _ := by rw [← hK]; ring

theorem amgm {K V : ℝ} (hK : 0 ≤ K) (hV : 0 ≤ V) :
    2*√(K*V) ≤ K+V := by
  nlinarith [Real.sq_sqrt (mul_nonneg hK hV), Real.sqrt_nonneg (K*V),
    sq_nonneg (K-V)]

/-- Theorem 3.2. With Q the drive and W the net work, K and V are
the fluid thermal and full viscous losses. Vₐ is the axial contribution
including tortuosity. The last premise in the marginal case is the
pressure-work identity when the positive divergence loss vanishes. -/
theorem conclusions {c τ Q W K V Vₐ : ℝ} (hc : 0 < c) (ht : 1 ≤ τ)
    (hK : 0 ≤ K) (hA : 0 ≤ Vₐ) (hv : Vₐ ≤ V)
    (hbal : W ≤ Q - K - V) (hcs : (c * √τ * |Q|)^2 ≤ K*Vₐ) :
    |Q| ≤ √(K*V)/(c*√τ) ∧
    √(K*V)/(c*√τ) ≤ (K+V)/(2*c*√τ) ∧
    (0 < W → 0 < Q ∧ 1/c > 2*√τ ∧ W/Q ≤ 1-2*c*√τ) ∧
    (W = 0 → 0 < K+V → (Vₐ = V → W = -V) → 1/c > 2*√τ) ∧
    (Q < 0 → W < 0 ∧ (-Q)/(-W) ≤ 1/(1+2*c*√τ)) ∧ 2 ≤ 2*√τ := by
  have ht0 : 0 < τ := by linarith
  have hs : 1 ≤ √τ := by nlinarith [Real.sq_sqrt ht0.le, Real.sqrt_nonneg τ]
  have hd : 0 < c*√τ := by positivity
  have hV := hA.trans hv
  have aux : c*√τ*|Q| ≤ √(K*Vₐ) := by
    nlinarith [Real.sq_sqrt (mul_nonneg hK hA), Real.sqrt_nonneg (K*Vₐ)]
  have loss : 2*c*√τ*|Q| ≤ K+Vₐ := by linarith only [aux, amgm hK hA]
  refine ⟨?_, ?_, ?_, ?_, ?_, by linarith⟩
  · rw [le_div_iff₀ hd, mul_comm]
    exact aux.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv hK))
  · rw [show 2*c*√τ = 2*(c*√τ) by ring, ← div_div (K+V) 2 (c*√τ)]
    exact div_le_div_of_nonneg_right (by linarith only [amgm hK hV]) hd.le
  · intro hw
    have hq : 0 < Q := by linarith
    rw [abs_of_pos hq] at loss
    refine ⟨hq, ?_, (div_le_iff₀ hq).2 (by linarith)⟩
    rw [gt_iff_lt, lt_div_iff₀ hc]
    apply lt_of_mul_lt_mul_right _ hq.le
    linarith
  · intro hw hp hzero
    have hq : 0 < Q := by linarith
    rw [abs_of_pos hq] at loss
    rw [gt_iff_lt, lt_div_iff₀ hc]
    by_contra! h
    have he : Q ≤ 2*c*√τ*Q := by linarith only [mul_le_mul_of_nonneg_right h hq.le]
    have eq : Vₐ = V := by linarith
    have hV0 : V = 0 := by linarith [hzero eq]
    rw [eq, hV0, mul_zero] at hcs
    rw [abs_of_pos hq] at hcs
    exact (not_lt_of_ge hcs) (by positivity)
  · intro hq
    have hw : W < 0 := by linarith
    rw [abs_of_neg hq] at loss
    refine ⟨hw, ?_⟩
    rw [div_le_div_iff₀ (neg_pos.mpr hw) (by positivity)]
    linarith

/-- A nonzero optimal reduced mode attains the local engine ceiling. -/
theorem equality_example (c : ℝ) (hc : 0 < c) (hu : c < 1/2) :
    ∃ Q W K V : ℝ, 0 < Q ∧ 0 < W ∧ 0 < K ∧ 0 < V ∧ W = Q-K-V ∧
      (c*|Q|)^2 = K*V ∧ W/Q = 1-2*c := by
  exact ⟨1, 1-2*c, c, c, by norm_num, by linarith, hc, hc, by ring,
    by simp [sq], by simp⟩

end Thermoviscous.Onset
