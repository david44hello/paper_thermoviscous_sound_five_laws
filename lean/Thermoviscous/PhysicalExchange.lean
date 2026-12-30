-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Harmonic
public import Thermoviscous.CellEnergy
public import Thermoviscous.Conjugate
@[expose] public section
noncomputable section
namespace Thermoviscous.PhysicalExchange

open Harmonic
open scoped RealInnerProductSpace ComplexConjugate

set_option maxHeartbeats 1000000

/- Theorem 7.1(2,3), dimensional Darcy-coupled harmonic cell.

The analytic inputs are those of Harmonic.step_one, the real form of the
energy space with its weak capacity Poisson solver, and the zero-extended
phase torsion data below. The pressure phase is chosen real positive.
The axial gradient can have either sign. No assumption is made on the
complex velocity or on the size or direction of the shear representer.

The realization on a physical torus and the homogenization limit remain
outside this reduction.
-/

variable {P : Parameters}

def coupling (P : Parameters) : ℝ := P.invC⁻¹

def permeabilityRatio (P : Parameters) : ℝ := P.kt / P.k0

def axialLoss (P : Parameters) (κ : ℝ) : ℝ :=
  P.Vf * κ * P.T0 * P.g ^ 2

theorem coupling_eq (P : Parameters) (cp γ : ℝ)
    (hcp : 0 < cp) (hγ : 1 < γ) :
    coupling P = P.coupling cp γ := by
  rw [coupling, P.invC_eq_coupling_inv cp γ hcp hγ, inv_inv]

theorem coupling_sq (P : Parameters) :
    coupling P ^ 2 =
      P.mu * P.omega ^ 2 / (P.kf * P.T0 * P.g ^ 2) := by
  have hk := P.kf_pos
  have ht := P.T0_pos
  have hm := P.mu_pos
  have hw := P.omega_pos
  unfold coupling Parameters.invC
  rw [inv_pow, Real.sq_sqrt (by positivity), inv_div]

/-- The pressure, velocity and temperature units are common to both loads. -/
structure Scaling (P : Parameters) where
  p : ℝ
  p_pos : 0 < p
  gradient : P.g ≠ 0

namespace Scaling

variable (d : Scaling P)

def P0 : ℝ := d.p ^ 2 * P.g ^ 2 * P.k0 / (8 * P.mu)

def power : ℝ := d.P0 * P.volume

def speed : ℝ := d.p * P.g * P.k0 / (2 * P.mu)

def N : ℝ := Real.sqrt (2 * P.T0 * d.power)

/-- The gradient-independent form of the conduction figure of merit,
using cf = ρ₀ cp and ν = μ / ρ₀. -/
def theta (κ : ℝ) : ℝ :=
  2 * (κ / P.kf) * P.omega * P.mu * P.cf * P.T0 / d.p ^ 2

theorem P0_pos : 0 < d.P0 := by
  have hp := d.p_pos
  have hg := sq_pos_of_ne_zero d.gradient
  have hk := P.k0_pos
  have hm := P.mu_pos
  unfold P0
  positivity

theorem power_pos : 0 < d.power :=
  mul_pos d.P0_pos P.volume_pos

theorem speed_ne : d.speed ≠ 0 :=
  div_ne_zero
    (mul_ne_zero (mul_ne_zero d.p_pos.ne' d.gradient) P.k0_pos.ne')
    (mul_pos (by norm_num) P.mu_pos).ne'

theorem N_pos : 0 < d.N :=
  Real.sqrt_pos.mpr (mul_pos P.twice_temperature_pos d.power_pos)

theorem N_sq : d.N ^ 2 = 2 * P.T0 * d.power :=
  Real.sq_sqrt (mul_pos P.twice_temperature_pos d.power_pos).le

theorem speed_power :
    P.mu * P.volume / (2 * P.k0) * d.speed ^ 2 = d.power := by
  have hk := P.k0_pos
  have hm := P.mu_pos
  unfold speed power P0
  field_simp
  ring

theorem speed_ratio :
    |d.speed / d.N| =
      Real.sqrt (P.k0 / (P.mu * P.T0 * P.volume)) := by
  have hk := P.k0_pos
  have hm := P.mu_pos
  have ht := P.T0_pos
  have hv := P.volume_pos
  have hu := d.speed_ne
  apply Auxiliary.eq_of_sq_eq_sq (abs_nonneg _) (Real.sqrt_nonneg _)
  rw [sq_abs, div_pow, d.N_sq, ← d.speed_power,
    Real.sq_sqrt (by positivity)]
  field_simp

theorem base_drive (u : ℂ) :
    P.baseDrive (d.p : ℂ) u =
      d.power * (2 * P.chi * (u.re / d.speed)) := by
  have hp := d.p_pos
  have hg := d.gradient
  have hk := P.k0_pos
  have hm := P.mu_pos
  rw [Parameters.baseDrive, Complex.conj_ofReal, Auxiliary.re_real_mul]
  unfold power P0 speed
  field_simp
  ring

/-- The ideal-gas pressure identity identifies Θ with its definition
in terms of the actual axial conduction loss. -/
theorem theta_definition (κ γ p₀ : ℝ) (hγ : 1 < γ)
    (hgas : γ * p₀ = (γ - 1) * P.cf * P.T0) :
    d.theta κ =
      coupling P ^ 2 * (axialLoss P κ / P.Vf) /
        ((γ - 1) / (2 * γ * p₀) * P.omega * d.p ^ 2) := by
  have hp := d.p_pos
  have hg := d.gradient
  have hv := P.Vf_pos
  have hc := P.cf_pos
  have ht := P.T0_pos
  have hk := P.kf_pos
  have hw := P.omega_pos
  have hγ' := sub_pos.mpr hγ
  rw [coupling_sq, mul_assoc 2 γ p₀, hgas]
  unfold theta axialLoss
  field_simp

theorem theta_units (κ : ℝ) :
    4 * d.power * permeabilityRatio P * d.theta κ =
      P.xR * axialLoss P κ := by
  have hp := d.p_pos
  have hv := P.Vf_pos
  have hy := P.volume_pos
  have hc := P.cf_pos
  have hk := P.kf_pos
  have h₀ := P.k0_pos
  have hm := P.mu_pos
  unfold power P0 permeabilityRatio theta axialLoss
    Parameters.xR Parameters.phi Parameters.alpha
  field_simp
  ring

end Scaling

variable {V G M : Type*}
variable [AddCommGroup V] [Module ℂ V]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M]
variable {A : Cell P V G M}

/-- E is the real capacity-gauged energy space. `test` embeds a real
field into the complex test space. X and Y give the real and imaginary
parts after centering. C is the real weak Poisson solver applied to the
capacity load. Its symmetry and operator estimate are derived below. -/
structure RealCell (A : Cell P V G M) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  test : E → V
  X : V → E
  Y : V → E
  C : E →ₗ[ℝ] E
  gauge : ∀ x, A.Gauge (test x)
  split : ∀ v, A.center v = test (X v) + Complex.I • test (Y v)
  energy : ∀ x y,
    inner ℂ (A.grad (test x)) (A.grad (test y)) = (⟪x,y⟫ : ℂ)
  mass_form : ∀ x y,
    inner ℂ (A.mass (test x)) (A.mass (test y)) = (⟪x,C y⟫ : ℂ)
  real_tests : ∀ x,
    (A.fluid (test x)).im = 0 ∧
    (A.solid (test x)).im = 0 ∧
    (A.adv (test x)).im = 0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ratio (D : PoissonPair A) : ℝ :=
  permeabilityRatio P * (D.effectiveResistance / P.Rf)

def aEff (D : PoissonPair A) : ℝ :=
  2 * coupling P * Real.sqrt (ratio D)

def gammaErr (D : PoissonPair A) (l : ℝ) : ℝ :=
  (1 - (1 - l) * D.epsilon / 2) * (1 - P.xConj ^ 2)

def powerFactor (D : PoissonPair A) : ℝ :=
  1 / gammaErr D 0 - 4 * gammaErr D 0 * coupling P ^ 2 * ratio D

theorem ratio_nonneg (D : PoissonPair A) : 0 ≤ ratio D :=
  mul_nonneg (div_pos P.kt_pos P.k0_pos).le
    (div_nonneg D.effectiveResistance_nonneg P.Rf_pos.le)

theorem aEff_nonneg (D : PoissonPair A) : 0 ≤ aEff D :=
  mul_nonneg
    (mul_nonneg (by norm_num) (inv_nonneg.mpr P.invC_nonneg))
    (Real.sqrt_nonneg _)

theorem aEff_sq (D : PoissonPair A) :
    aEff D ^ 2 = 4 * coupling P ^ 2 * ratio D := by
  rw [aEff, mul_pow, Real.sq_sqrt (ratio_nonneg D)]
  ring

/-- The fields are the zero extensions of w_f/(κ_f V_f) and
w_s/(κ_s V_s), both with positive source. The work identities are
their phasewise weak Dirichlet equations tested on themselves.
The permeability identity is the defining fluid torsion integral. -/
structure Torsion (A : Cell P V G M) where
  f : V
  s : V
  solid_f : A.solid f = 0
  fluid_s : A.fluid s = 0
  disjoint : inner ℂ (A.grad f) (A.grad s) = 0
  fluid_work : ‖A.grad f‖ ^ 2 = (A.fluid f).re
  solid_work : ‖A.grad s‖ ^ 2 = (A.solid s).re
  permeability : P.kt = P.phi * P.kf * P.Vf * (A.fluid f).re

namespace Torsion

variable (T : Torsion A)

def Rs : ℝ := (A.solid T.s).re

theorem Rs_nonneg : 0 ≤ T.Rs := by
  rw [Rs, ← T.solid_work]
  exact sq_nonneg _

theorem series (D : PoissonPair A) :
    P.Rf + T.Rs ≤ D.effectiveResistance := by
  have hf : P.Rf = (A.fluid T.f).re := by
    unfold Parameters.Rf
    apply (div_eq_iff
      (mul_pos (mul_pos P.phi_pos P.kf_pos) P.Vf_pos).ne').2
    rw [T.permeability, mul_comm (A.fluid T.f).re]
  have h := sq_nonneg ‖A.grad D.exchange - A.grad (T.f - T.s)‖
  rw [Auxiliary.norm_sub_sq_complex, D.exchange_eq] at h
  simp only [map_sub, T.fluid_s, T.solid_f, sub_zero, zero_sub,
    sub_neg_eq_add, Complex.add_re] at h
  rw [Auxiliary.norm_sub_sq_complex, T.disjoint, Complex.zero_re,
    T.fluid_work, T.solid_work] at h
  rw [hf, Rs, PoissonPair.effectiveResistance]
  linarith only [h]

theorem ratio_le (D : PoissonPair A) :
    permeabilityRatio P * (1 + T.Rs / P.Rf) ≤ ratio D := by
  unfold ratio
  apply mul_le_mul_of_nonneg_left _ (div_pos P.kt_pos P.k0_pos).le
  rw [← div_self P.Rf_pos.ne', ← add_div]
  exact div_le_div_of_nonneg_right (T.series D) P.Rf_pos.le

theorem attenuation_le (D : PoissonPair A) :
    2 * coupling P *
      Real.sqrt (permeabilityRatio P * (1 + T.Rs / P.Rf)) ≤ aEff D :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (T.ratio_le D))
    (mul_nonneg (by norm_num) (inv_nonneg.mpr P.invC_nonneg))

def conductionFactor (D : PoissonPair A) (l : ℝ) : ℝ :=
  (1 - l) ^ 2 / gammaErr D l -
    4 * gammaErr D l * coupling P ^ 2 *
      (permeabilityRatio P * (1 + T.Rs / P.Rf))

end Torsion

namespace RealCell

variable (R : RealCell A E)

theorem norm_test (x : E) : ‖A.grad (R.test x)‖ = ‖x‖ := by
  apply Auxiliary.eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _)
  have h := congrArg Complex.re (R.energy x x)
  simpa only [Auxiliary.inner_diag, Complex.ofReal_re,
    real_inner_self_eq_norm_sq] using h

theorem pairing (x : E) (v : V) :
    inner ℂ (A.grad (R.test x)) (A.grad v) =
      (⟪x,R.X v⟫ : ℂ) + Complex.I * (⟪x,R.Y v⟫ : ℂ) := by
  rw [← A.grad_center v, R.split, map_add, map_smul,
    inner_add_right, inner_smul_right, R.energy, R.energy]

theorem temperature_sq (v : V) :
    ‖A.grad v‖ ^ 2 = ‖R.X v‖ ^ 2 + ‖R.Y v‖ ^ 2 := by
  rw [← A.grad_center v, R.split, map_add, map_smul,
    ← sub_neg_eq_add, Auxiliary.norm_sub_sq_complex,
    inner_neg_right, inner_smul_right, R.energy, norm_neg, norm_smul,
    Complex.norm_I, R.norm_test, R.norm_test]
  simp [Complex.mul_re]

theorem symmetric (x y : E) : ⟪x,R.C y⟫ = ⟪R.C x,y⟫ := by
  have h := congrArg Complex.re
    (Auxiliary.inner_reverse (A.mass (R.test x)) (A.mass (R.test y)))
  simp only [R.mass_form, Complex.conj_re, Complex.ofReal_re] at h
  exact h.trans (real_inner_comm _ _)

theorem capacity (B : PeriodicData A) (x : E) :
    ‖R.C x‖ ≤ P.tau * ‖x‖ := by
  have h := B.mass_pair_bound (R.gauge (R.C x)) (R.gauge x)
  rw [R.mass_form, real_inner_self_eq_norm_sq, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    R.norm_test, R.norm_test] at h
  rcases (norm_nonneg (R.C x)).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg P.tau_pos.le (norm_nonneg _)
  · apply le_of_mul_le_mul_right _ hz
    rw [pow_two] at h
    exact h.trans_eq (by ring)

/-- Reality of a weak load on real tests forces the imaginary gradient
of its representative to vanish, independently of the constant mode. -/
theorem real_gradient (v : V)
    (h : ∀ z, (inner ℂ (A.grad v) (A.grad (R.test z))).im = 0) :
    A.grad v = A.grad (R.test (R.X v)) := by
  have hi := h (R.Y v)
  rw [Auxiliary.inner_reverse, R.pairing] at hi
  simp only [Complex.conj_im, Complex.add_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
    real_inner_self_eq_norm_sq] at hi
  have hz : ‖R.Y v‖ ^ 2 = 0 := by linarith only [hi]
  have hg : A.grad (R.test (R.Y v)) = 0 := by
    rw [← norm_eq_zero, R.norm_test]
    exact sq_eq_zero_iff.mp hz
  rw [← A.grad_center v, R.split, map_add, map_smul, hg,
    smul_zero, add_zero]

variable (D : PoissonPair A) (d : Scaling P)

theorem exchange_grad :
    A.grad D.exchange = A.grad (R.test (R.X D.exchange)) := by
  apply R.real_gradient
  intro z
  obtain ⟨hf, hs, _⟩ := R.real_tests z
  rw [D.exchange_eq, Complex.sub_im, hf, hs, sub_zero]

theorem shear_grad :
    A.grad D.shear = A.grad (R.test (R.X D.shear)) := by
  apply R.real_gradient
  intro z
  obtain ⟨hf, _, ha⟩ := R.real_tests z
  rw [D.shear_eq, Cell.shearLoad, Complex.neg_im, Complex.sub_im,
    ha, hf, sub_zero, neg_zero]

def b : E := P.K • (P.chi • R.X D.exchange - R.X D.shear)

theorem advection_grad : D.v₂ = A.grad (R.test (R.b D)) := by
  have hv : D.v₂ =
      A.grad ((P.K : ℂ) • ((P.chi : ℂ) • D.exchange - D.shear)) := by
    simp only [PoissonPair.v₂, PoissonPair.mismatch, map_smul, map_sub]
  rw [hv]
  apply A.grad_unique
  intro v
  rw [map_smul, map_sub, map_smul, R.exchange_grad D, R.shear_grad D,
    inner_smul_left, inner_sub_left, inner_smul_left]
  simp only [Complex.conj_ofReal, R.pairing, b, real_inner_smul_left,
    inner_sub_left, Complex.ofReal_mul, Complex.ofReal_sub]
  ring

def f : E :=
  (P.omega * P.Vf * d.p * P.chi / d.N) • R.X D.exchange

def g : E := (d.speed / d.N) • R.b D

def U (t : V) : E := d.N⁻¹ • R.X t

def W (t : V) : E := d.N⁻¹ • R.Y t

theorem norm_f_sq :
    ‖R.f D d‖ ^ 2 = 4 * P.chi ^ 2 * coupling P ^ 2 * ratio D := by
  have hq : ‖R.X D.exchange‖ ^ 2 = D.effectiveResistance := by
    rw [PoissonPair.effectiveResistance, R.exchange_grad D, R.norm_test]
  have hp := d.p_pos
  have hg := d.gradient
  have hv := P.Vf_pos
  have hy := P.volume_pos
  have ht := P.T0_pos
  have hk := P.kf_pos
  have h₀ := P.k0_pos
  have h₁ := P.kt_pos
  have hm := P.mu_pos
  rw [f, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq,
    div_pow, d.N_sq, coupling_sq]
  unfold ratio permeabilityRatio Parameters.Rf Parameters.phi
    Scaling.power Scaling.P0
  field_simp
  ring

theorem norm_f : ‖R.f D d‖ = P.chi * aEff D := by
  apply Auxiliary.eq_of_sq_eq_sq (norm_nonneg _)
    (mul_nonneg P.chi_pos.le (aEff_nonneg D))
  rw [R.norm_f_sq, mul_pow P.chi, aEff_sq]
  ring

theorem norm_g : ‖R.g D d‖ = D.epsilon := by
  rw [g, norm_smul, Real.norm_eq_abs, d.speed_ratio,
    ← R.norm_test (R.b D), ← R.advection_grad D, D.norm_v₂,
    PoissonPair.epsilon, P.epsilonRem_eq_driveScale, Parameters.driveScale]
  ring

theorem gap_eq (l : ℝ) :
    CellEnergy.gap (R.g D d) (P.omega * P.tau) l = gammaErr D l := by
  unfold CellEnergy.gap gammaErr Parameters.xConj
  rw [R.norm_g]

variable {u : ℂ} {t : V}

/-- The two dimensional weak equations follow from the same complex
equation and the static superposition of Step 1. -/
theorem components (h : StepOne D (d.p : ℂ) u t) (z : E) :
    ⟪z,R.X t⟫ - P.omega * ⟪z,R.C (R.Y t)⟫ =
        -u.re * ⟪z,R.b D⟫ ∧
    ⟪z,R.Y t⟫ + P.omega * ⟪z,R.C (R.X t)⟫ =
        P.omega * P.Vf * d.p * P.chi * ⟪z,R.X D.exchange⟫ -
          u.im * ⟪z,R.b D⟫ := by
  have e := h.centered_equation (R.test z)
  rw [← h.static_equation (R.test z), D.grad_quasiStatic_expanded,
    R.exchange_grad D, R.advection_grad D, R.split t] at e
  simp only [map_add, map_smul, inner_add_right, inner_sub_right,
    inner_smul_right, R.energy, R.mass_form] at e
  have hr := congrArg Complex.re e
  have hi := congrArg Complex.im e
  simp only [Parameters.pressureLoad, Parameters.iw,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at hr hi
  constructor
  · linarith only [hr]
  · linarith only [hi]

private theorem eq_of_tests {x y : E}
    (h : ∀ z, ⟪z,x⟫ = ⟪z,y⟫) : x = y := by
  have he : ‖x - y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right, h, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

theorem response (B : PeriodicData A) (h : StepOne D (d.p : ℂ) u t) :
    CellEnergy.Response R.C (R.f D d) (R.g D d) (R.U d t) (R.W d t)
      (u.re / d.speed) (u.im / d.speed) P.omega P.tau := by
  have hu := d.speed_ne
  have hn := d.N_pos
  refine ⟨P.omega_pos, P.tau_pos, R.symmetric, R.capacity B, ?_, ?_⟩
  · apply eq_of_tests
    intro z
    simp only [g, U, W, inner_sub_right, real_inner_smul_right, map_smul]
    calc
      _ = (-u.re * ⟪z,R.b D⟫) / d.N := by field_simp
      _ = _ := by rw [← (R.components D d h z).1]; ring
  · apply eq_of_tests
    intro z
    simp only [f, g, U, W, inner_sub_right, inner_add_right,
      real_inner_smul_right, map_smul]
    calc
      _ = (P.omega * P.Vf * d.p * P.chi * ⟪z,R.X D.exchange⟫ -
          u.im * ⟪z,R.b D⟫) / d.N := by field_simp
      _ = _ := by rw [← (R.components D d h z).2]; ring

theorem diss_eq (u : ℂ) (t : V) :
    P.viscous u + A.thermal t =
      d.power * CellEnergy.diss (R.U d t) (R.W d t)
        (u.re / d.speed) (u.im / d.speed) := by
  have hu := d.speed_ne
  have hp := d.power_pos
  have ht := P.T0_pos
  have hk := P.k0_pos
  rw [Parameters.viscous, Cell.thermal, R.temperature_sq,
    Complex.sq_norm, Complex.normSq_apply, CellEnergy.diss, mul_add d.power]
  refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
  · rw [← d.speed_power]
    field_simp
  · simp only [U, W, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, inv_pow, d.N_sq]
    field_simp

theorem drive_eq (h : StepOne D (d.p : ℂ) u t) :
    A.drive (d.p : ℂ) u t =
      d.power * CellEnergy.drive (R.g D d) (R.U d t) (R.W d t)
        (u.re / d.speed) (u.im / d.speed) P.chi := by
  have hu := d.speed_ne
  have hn := d.N_pos
  have ht := P.T0_pos
  have hp : d.power = d.N ^ 2 / (2 * P.T0) := by
    rw [d.N_sq, eq_div_iff P.twice_temperature_pos.ne', mul_comm]
  rw [CellEnergy.drive, mul_sub, ← d.base_drive u,
    ← sub_add_cancel (A.drive (d.p : ℂ) u t) (P.baseDrive (d.p : ℂ) u),
    h.drive_identity, R.advection_grad D, A.grad_center, R.pairing, hp]
  simp only [g, U, W, real_inner_smul_left, real_inner_smul_right,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  field_simp
  ring

theorem work_density (h : StepOne D (d.p : ℂ) u t) :
    (A.drive (d.p : ℂ) u t - (P.viscous u + A.thermal t)) / P.volume =
      d.P0 * (CellEnergy.drive (R.g D d) (R.U d t) (R.W d t)
        (u.re / d.speed) (u.im / d.speed) P.chi -
        CellEnergy.diss (R.U d t) (R.W d t)
          (u.re / d.speed) (u.im / d.speed)) := by
  rw [R.drive_eq D d h, R.diss_eq d, ← mul_sub,
    Scaling.power, div_eq_iff P.volume_pos.ne']
  ring

include R

/-- Exact joint bound for every complex velocity. The rational penalty
itself only needs the frequency restriction. -/
theorem joint (B : PeriodicData A)
    (h : A.IsHarmonic (d.p : ℂ) u t) (hx : P.xConj < 1) :
    CellEnergy.penalty (aEff D) P.xConj D.epsilon *
      |A.drive (d.p : ℂ) u t| ≤ P.viscous u + A.thermal t := by
  rcases (aEff_nonneg D).eq_or_lt with hz | ha
  · rw [← hz]
    simpa [CellEnergy.penalty] using
      add_nonneg (P.viscous_nonneg u) (A.thermal_nonneg t)
  have s := Harmonic.step_one B D h
  have hb := CellEnergy.bound (R.response D d B s) P.chi (aEff D)
    P.chi_pos ha (R.norm_f D d) hx
  rw [R.norm_g] at hb
  rw [R.drive_eq D d s, R.diss_eq d, abs_mul, abs_of_pos d.power_pos,
    mul_left_comm _ d.power]
  exact mul_le_mul_of_nonneg_left hb d.power_pos.le

/-- The printed nonnegative-bracket condition is used after elimination
of both velocity components, including the shear cross term. -/
theorem power (B : PeriodicData A)
    (h : A.IsHarmonic (d.p : ℂ) u t)
    (hx : P.xConj < 1) (he : D.epsilon < 2)
    (hs : 0 ≤ powerFactor D) :
    (A.drive (d.p : ℂ) u t - (P.viscous u + A.thermal t)) / P.volume ≤
      P.chi ^ 2 * d.P0 * powerFactor D := by
  have s := Harmonic.step_one B D h
  have he' : ‖R.g D d‖ < 2 := by rw [R.norm_g]; exact he
  have hw := CellEnergy.power (R.response D d B s) (R.norm_f_sq D d)
    hx he' (by rw [R.gap_eq]; exact hs)
  rw [R.gap_eq] at hw
  rw [R.work_density D d s]
  refine (mul_le_mul_of_nonneg_left hw d.P0_pos.le).trans_eq ?_
  unfold powerFactor
  ring

/-- A supremum formulation needs no existence theorem for a maximizer. -/
theorem maximum_power (B : PeriodicData A)
    (hne : ∃ u t, A.IsHarmonic (d.p : ℂ) u t)
    (hx : P.xConj < 1) (he : D.epsilon < 2)
    (hs : 0 ≤ powerFactor D) :
    sSup {w : ℝ | ∃ u t, A.IsHarmonic (d.p : ℂ) u t ∧
      w = A.drive (d.p : ℂ) u t - (P.viscous u + A.thermal t)} /
      P.volume ≤ P.chi ^ 2 * d.P0 * powerFactor D := by
  apply (div_le_iff₀ P.volume_pos).2
  refine csSup_le ?_ ?_
  · obtain ⟨u, t, h⟩ := hne
    exact ⟨_, u, t, h, rfl⟩
  · rintro w ⟨u, t, h, rfl⟩
    exact (div_le_iff₀ P.volume_pos).1 (R.power D d B h hx he hs)

theorem finite_window (B : PeriodicData A)
    (h : A.IsHarmonic (d.p : ℂ) u t)
    (hx : P.xConj ≤ 1 / 2) (he : D.epsilon ≤ 1)
    (hs : 0 ≤ powerFactor D) :
    (A.drive (d.p : ℂ) u t - (P.viscous u + A.thermal t)) / P.volume ≤
      P.chi ^ 2 * d.P0 * (8 / 3) := by
  have s := Harmonic.step_one B D h
  have hw := CellEnergy.uniform_power (R.response D d B s)
    (R.norm_f_sq D d) (ratio_nonneg D) hx
    (by rw [R.norm_g]; exact he) (by rw [R.gap_eq]; exact hs)
  rw [R.work_density D d s]
  exact (mul_le_mul_of_nonneg_left hw d.P0_pos.le).trans_eq (by ring)

end RealCell

/-- Feasibility at efficiency l forces the conduction bracket to be
nonnegative. This also accounts for the weaker series resistance used
in that bracket. -/
theorem conduction_factor_nonneg (T : Torsion A) (D : PoissonPair A)
    {l : ℝ} (hl : 0 < l) (hl1 : l < 1)
    (hx : P.xConj < 1) (he : D.epsilon < 2)
    (hb : CellEnergy.penalty (aEff D) P.xConj D.epsilon < 1 - l) :
    0 ≤ T.conductionFactor D l := by
  have hx₀ := P.xConj_pos
  have he₀ := D.epsilon_nonneg
  have ha := aEff_nonneg D
  have hz : 0 < 1 - P.xConj ^ 2 := by nlinarith
  have hg : 0 < gammaErr D l := by
    unfold gammaErr
    apply mul_pos _ hz
    linarith only [he, mul_nonneg hl.le he₀]
  have hd : 0 < 1 + (1 - P.xConj ^ 2) * aEff D * D.epsilon / 2 := by
    positivity
  unfold CellEnergy.penalty at hb
  have hb' := (div_lt_iff₀ hd).1 hb
  have hga : gammaErr D l * aEff D < 1 - l := by
    unfold gammaErr
    linarith only [hb']
  have hsq := pow_le_pow_left₀ (mul_nonneg hg.le ha) hga.le 2
  rw [mul_pow, aEff_sq] at hsq
  have hr := mul_le_mul_of_nonneg_left (T.ratio_le D)
    (show 0 ≤ gammaErr D l ^ 2 * (4 * coupling P ^ 2) by positivity)
  unfold Torsion.conductionFactor
  rw [sub_nonneg, le_div_iff₀ hg]
  linarith only [hsq, hr]

namespace RealCell

variable (R : RealCell A E) (D : PoissonPair A) (d : Scaling P)
variable {u : ℂ} {t : V}

include R

/-- A nonnegative extra loss decreases the available work. The
conduction inequality holds at the efficiency computed from that
smaller work, including its effect on the error factor. -/
theorem conduction_of_work_le (B : PeriodicData A) (T : Torsion A)
    (h : A.IsHarmonic (d.p : ℂ) u t)
    (hx : P.xConj < 1) (he : D.epsilon < 2)
    (κ : ℝ) (hκ : 0 < κ)
    {w : ℝ} (hw : 0 < w) (hw' : w ≤ A.drive (d.p : ℂ) u t - (P.viscous u + A.thermal t)) :
    let l := w /
      (A.drive (d.p : ℂ) u t + axialLoss P κ)
    0 < l ∧ l < 1 ∧ 0 ≤ T.conductionFactor D l ∧
      permeabilityRatio P * d.theta κ / P.chi ^ 2 ≤
        P.xR / (4 * l) * T.conductionFactor D l := by
  intro l
  have hd := add_nonneg (P.viscous_nonneg u) (A.thermal_nonneg t)
  have hq := hd.trans_lt (sub_pos.mp (hw.trans_le hw'))
  have hc : 0 < axialLoss P κ :=
    mul_pos (mul_pos (mul_pos P.Vf_pos hκ) P.T0_pos)
      (sq_pos_of_ne_zero d.gradient)
  have hp := add_pos hq hc
  have hl : 0 < l := div_pos hw hp
  have hl1 : l < 1 := (div_lt_iff₀ hp).2 (by linarith only [hd, hc, hw'])
  have hbalance :
      l * (A.drive (d.p : ℂ) u t + axialLoss P κ) ≤
        A.drive (d.p : ℂ) u t - (P.viscous u + A.thermal t) :=
    (div_mul_cancel₀ _ hp.ne').le.trans hw'
  have hj := R.joint D d B h hx
  rw [abs_of_pos hq] at hj
  have hb : CellEnergy.penalty (aEff D) P.xConj D.epsilon < 1 - l := by
    apply lt_of_mul_lt_mul_right _ hq.le
    linarith only [hj, hbalance, mul_pos hl hc]
  have hs := conduction_factor_nonneg T D hl hl1 hx he hb
  refine ⟨hl, hl1, hs, ?_⟩
  have s := Harmonic.step_one B D h
  have hθ : 4 * permeabilityRatio P * d.theta κ =
      P.xR * (axialLoss P κ / d.power) := by
    rw [← mul_div_assoc, eq_div_iff d.power_pos.ne', ← d.theta_units κ]
    ring
  have hcond :
      l * (axialLoss P κ / d.power) ≤
        (1 - l) * CellEnergy.drive (R.g D d) (R.U d t) (R.W d t)
          (u.re / d.speed) (u.im / d.speed) P.chi -
        CellEnergy.diss (R.U d t) (R.W d t)
          (u.re / d.speed) (u.im / d.speed) := by
    rw [R.drive_eq D d s, R.diss_eq d] at hbalance
    rw [← mul_div_assoc, div_le_iff₀ d.power_pos]
    linarith only [hbalance]
  have he' : ‖R.g D d‖ < 2 := by rw [R.norm_g]; exact he
  have hc' := CellEnergy.conduction (R.response D d B s)
    (R.norm_f_sq D d) hx he' l (permeabilityRatio P)
    (T.Rs / P.Rf) P.xR (axialLoss P κ / d.power) (d.theta κ)
    hl hl1 P.chi_pos (T.ratio_le D) P.xR_pos hθ hcond
    (by rw [R.gap_eq]; exact hs)
  rw [R.gap_eq] at hc'
  exact hc'

/-- The efficiency is computed from the physical drive, total harmonic
dissipation and steady axial conduction. The normalized conduction
constraint and the conversion factor for Θ are both proved here. -/
theorem conduction (B : PeriodicData A) (T : Torsion A)
    (h : A.IsHarmonic (d.p : ℂ) u t)
    (hx : P.xConj < 1) (he : D.epsilon < 2)
    (κ : ℝ) (hκ : 0 < κ)
    (hw : 0 < A.drive (d.p : ℂ) u t - (P.viscous u + A.thermal t)) :
    let l := (A.drive (d.p : ℂ) u t - (P.viscous u + A.thermal t)) /
      (A.drive (d.p : ℂ) u t + axialLoss P κ)
    0 < l ∧ l < 1 ∧ 0 ≤ T.conductionFactor D l ∧
      permeabilityRatio P * d.theta κ / P.chi ^ 2 ≤
        P.xR / (4 * l) * T.conductionFactor D l := by
  exact R.conduction_of_work_le D d B T h hx he κ hκ hw le_rfl

end RealCell

end Thermoviscous.PhysicalExchange
