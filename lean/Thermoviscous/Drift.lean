-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.CapacityWindow

@[expose] public section
noncomputable section
namespace Thermoviscous.PhysicalExchange
open Harmonic Real

variable {P : Parameters} {V G M : Type*}
variable [AddCommGroup V] [Module ℂ V]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M]
variable {A : Cell P V G M}

/-- The imposed affine background has gradient e. Its periodic
corrector is the one appearing in the advective forcing of this cell.
The Euler equation is the ordinary conductivity cell problem. -/
structure Corrector (A : Cell P V G M) where
  e : G
  weak : ∀ t : V, inner ℂ (A.grad t) (e + A.grad A.corrector) = 0

namespace Corrector
variable (B : Corrector A)

def direction := B.e + A.grad A.corrector
def conductivity := ‖B.direction‖^2/P.Vf
def drift (t : V) :=
  P.Vf*B.conductivity*‖A.mean t‖^2*P.g^2/(2*P.T0)

theorem split (t : V) :
    ‖A.grad t - (A.mean t * (P.g:ℂ)) • B.direction‖^2/(2*P.T0) =
      A.thermal t + B.drift t ∧ 0 ≤ B.drift t := by
  have hv := P.Vf_pos
  have ht := P.T0_pos
  constructor
  · rw [Auxiliary.norm_sub_sq_complex, inner_smul_right,
      show inner ℂ (A.grad t) B.direction = 0 from B.weak t,
      mul_zero,Complex.zero_re,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,mul_pow,sq_abs]
    unfold drift conductivity Cell.thermal
    field_simp
    ring
  · unfold drift conductivity
    positivity

theorem capacity_quotient :
    (1-P.chi)/P.chi = P.Cf/P.Cs := by
  have ht := P.total_pos
  have hs := P.Cs_pos
  unfold Parameters.chi
  field_simp
  unfold Parameters.total
  ring

theorem coefficient {p u : ℂ} {t : V} (h : A.IsHarmonic p u t) :
    B.drift t =
      (‖P.wallHeat p u‖^2/(2*P.T0)*P.Rf) *
      (B.conductivity/P.kf * P.phi * ((1-P.chi)/P.chi)^2 *
        (P.alpha^2 * P.g^2/(P.omega^2 * P.kt))) := by
  have hω := P.omega_pos
  have hk := P.kf_pos
  have ht := P.kt_pos
  have hφ := P.phi_pos
  have hv := P.Vf_pos
  have hc := P.cf_pos
  have hs := P.Cs_pos
  have hT := P.T0_pos
  rw [A.wall_heat_eq h,Parameters.iw,norm_mul,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hω,abs_of_pos hs,capacity_quotient]
  unfold drift Parameters.Rf Parameters.Cf Parameters.alpha
  field_simp

theorem ratio {p u : ℂ} {t : V} (h : A.IsHarmonic p u t) (hq : P.wallHeat p u ≠ 0)
    {ν cs pr γ : ℝ} (hν : 0 < ν) (hc : 0 < cs) (hp : 0 < pr)
    (hg : 1 < γ) (ha : P.alpha = ν/pr)
    (hcpl : coupling P ^ 2 = (γ-1)*pr*P.omega^2/(cs^2*P.g^2))
    (hz : P.g ≠ 0) :
    B.drift t/(‖P.wallHeat p u‖^2/(2*P.T0)*P.Rf) =
      B.conductivity/P.kf * (P.phi*(γ-1)/pr) * ((1-P.chi)/P.chi)^2 *
      (ν^2/(cs^2 * coupling P^2 * P.kt)) := by
  have hω := P.omega_pos
  have hT := P.T0_pos
  have hr := P.Rf_pos
  have hn := norm_pos_iff.mpr hq
  have hγ := sub_pos.mpr hg
  rw [B.coefficient h,mul_div_cancel_left₀ _ (by positivity),ha,hcpl]
  field_simp

end Corrector
end Thermoviscous.PhysicalExchange
