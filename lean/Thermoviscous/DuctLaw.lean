-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Global
@[expose] public section
noncomputable section
namespace Thermoviscous.DuctLaw

open MeasureTheory Set Filter
open scoped ComplexConjugate

set_option maxHeartbeats 1200000

/-!
## Dimensional Rott channel energy law

Theorem 3.2(B) and the local input to Theorem 3.4(2).

The transverse analytical realization consists of the area measure,
the complex linear graph of the zero-trace Sobolev gradient, and the
real Hilbert representation of complex L² gradient fields. The weak
equations below are the dimensional momentum and entropy PDEs against
arbitrary zero-trace tests. All section integrals are unnormalized.

The axial mass equation is imposed on the derivative of ρ₀ U₁.
The density product rule, pressure work, entropy contraction, rotation,
material identity and derivative of acoustic power are proved below.

The additional cascade inputs are ordinary axial regularity, the bath
conditions, the sign of steady conduction, and the stipulated constant
total energy flux. The acoustic power derivative is always the actual
derivative of the pressure-flow product.

No spectral representation or transfer coefficient is used.
-/

/-! ### Gas and axial density derivative -/

structure Gas where
  p₀ : ℝ
  cp : ℝ
  cv : ℝ
  ω : ℝ
  pressure_pos : 0 < p₀
  cv_pos : 0 < cv
  cv_lt_cp : cv < cp
  frequency_pos : 0 < ω

namespace Gas

variable (a : Gas)

def gamma : ℝ := a.cp / a.cv

def rho (T : ℝ) : ℝ :=
  a.p₀ / (a.cp - a.cv) / T

def capacity (T : ℝ) : ℝ :=
  a.rho T * a.cp

theorem cp_pos : 0 < a.cp :=
  a.cv_pos.trans a.cv_lt_cp

theorem gamma_gt_one : 1 < a.gamma :=
  (one_lt_div a.cv_pos).2 a.cv_lt_cp

theorem rho_pos {T : ℝ} (hT : 0 < T) :
    0 < a.rho T :=
  div_pos (div_pos a.pressure_pos (sub_pos.mpr a.cv_lt_cp)) hT

theorem rho_hasDerivAt {T : ℝ → ℝ} {x b : ℝ}
    (hd : HasDerivAt T b x) (ht : 0 < T x) :
    HasDerivAt (fun t => (a.rho (T t) : ℂ))
      ((-(a.rho (T x)) * (b / T x) : ℝ) : ℂ) x := by
  have hr : HasDerivAt (fun t => a.rho (T t))
      (-(a.rho (T x)) * (b / T x)) x := by
    have he :
        -(a.rho (T x)) * (b / T x) =
          (0 * T x - a.p₀ / (a.cp - a.cv) * b) / T x ^ 2 := by
      unfold rho
      field_simp [ht.ne', (sub_pos.mpr a.cv_lt_cp).ne']
      ring
    rw [he]
    exact (hasDerivAt_const x (a.p₀ / (a.cp - a.cv))).div hd ht.ne'
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr

end Gas

/-! ### Complex contractions and the phase rotation -/

def rePair (z w : ℂ) : ℝ :=
  (conj z * w).re

theorem rePair_swap (z w : ℂ) :
    rePair z w = rePair w z := by
  simp only [rePair, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem rePair_integral {Y : Type*} [MeasurableSpace Y]
    {m : Measure Y} {f : Y → ℂ} (p : ℂ) (hf : Integrable f m) :
    (∫ y, rePair p (f y) ∂m) = rePair p (∫ y, f y ∂m) := by
  unfold rePair
  calc
    _ = (∫ y, conj p * f y ∂m).re :=
      Complex.reCLM.integral_comp_comm (hf.const_mul (conj p))
    _ = _ := by rw [integral_const_mul]

theorem acoustic_product_rule {p U : ℝ → ℂ} {x : ℝ}
    {dp dU : ℂ} (hp : HasDerivAt p dp x) (hu : HasDerivAt U dU x) :
    HasDerivAt (fun t => rePair (p t) (U t) / 2)
      ((rePair dp (U x) + rePair (p x) dU) / 2) x := by
  have hc : HasDerivAt (fun t => conj (p t)) (conj dp) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hp
  have hr : HasDerivAt (fun t => (conj (p t) * U t).re)
      (conj dp * U x + conj (p x) * dU).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hc.mul hu)
  rw [Complex.add_re] at hr
  exact hr.div_const 2

section Rotation

variable {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [InnerProductSpace ℝ V]

theorem quarter_turn_inner (v w : V) :
    inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w := by
  have h : ‖Complex.I • v - Complex.I • w‖ ^ 2 = ‖v - w‖ ^ 2 := by
    rw [← smul_sub, norm_smul, Complex.norm_I, one_mul]
  rw [norm_sub_sq_real, norm_sub_sq_real] at h
  simp only [norm_smul, Complex.norm_I, one_mul] at h
  linarith only [h]

theorem quarter_turn_skew (v w : V) :
    inner ℝ (Complex.I • v) w = -inner ℝ v (Complex.I • w) := by
  have h := quarter_turn_inner v (Complex.I • w)
  rw [smul_smul, Complex.I_mul_I, neg_smul, one_smul,
    inner_neg_right] at h
  linarith only [h]

end Rotation

/-! ### Physical section data

`wall` is the graph of v ↦ ∇⊥v for complex H₀¹ profiles, represented
by their values and L² gradients. In particular it is closed under
multiplication by i. Its concrete Sobolev realization and the usual
integrability of the pairings are analytical inputs.

The fields `z` and `gz` are T₁ and ∇⊥T₁ in dimensional units.
`gu` is ∇⊥u. The temperature T is constant across each section.
-/

structure Pore (Y V : Type*) [MeasurableSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℂ V] where
  area : Measure Y
  wall : Submodule ℂ ((Y → ℂ) × V)

structure Station (Y V : Type*) where
  T : ℝ
  μ : ℝ
  κ : ℝ
  conduction : ℝ
  p : ℂ
  u : Y → ℂ
  z : Y → ℂ
  gu : V
  gz : V

variable {Y V : Type*} [MeasurableSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [InnerProductSpace ℝ V]

namespace Station

variable (s : Station Y V)

def flow (P : Pore Y V) : ℂ :=
  ∫ y, s.u y ∂P.area

def densityRatio (a : Gas) (y : Y) : ℂ :=
  s.p / (a.p₀ : ℂ) - s.z y / (s.T : ℂ)

def densityIntegral (a : Gas) (P : Pore Y V) : ℂ :=
  ∫ y, (a.rho s.T : ℂ) * s.densityRatio a y ∂P.area

/-- The dimensional amplitude ρ₀ T₀ s₁. -/
def entropyAmplitude (a : Gas) (y : Y) : ℂ :=
  (a.capacity s.T : ℂ) * s.z y - s.p

def twiceHeatDensity (a : Gas) (y : Y) : ℝ :=
  rePair (s.u y) (s.entropyAmplitude a y)

def entropyHeat (a : Gas) (P : Pore Y V) : ℝ :=
  (∫ y, s.twiceHeatDensity a y ∂P.area) / 2

def momentumSource (a : Gas) (dp : ℂ) (y : Y) : ℂ :=
  Complex.I * ((a.ω * a.rho s.T : ℝ) : ℂ) * s.u y + dp

def entropySource (a : Gas) (b : ℝ) (y : Y) : ℂ :=
  Complex.I * (a.ω : ℂ) * s.entropyAmplitude a y +
    ((a.capacity s.T * b : ℝ) : ℂ) * s.u y

def expansion (a : Gas) (b : ℝ) (y : Y) : ℂ :=
  ((b / s.T : ℝ) : ℂ) * s.u y -
    Complex.I * (a.ω : ℂ) * s.densityRatio a y

def rotated : V :=
  s.T⁻¹ • (Complex.I • s.gz)

def slice (a : Gas) (P : Pore Y V) : Global.Slice V where
  prandtl := s.μ * a.cp / s.κ
  soundSpeed := Real.sqrt ((a.gamma - 1) * a.cp * s.T)
  viscosity := s.μ
  kappaT := s.κ * s.T
  velocityGradient := s.gu
  rotatedThetaGradient := s.rotated
  entropyHeat := s.entropyHeat a P
  conductionHeat := s.conduction

omit [MeasurableSpace Y] in
theorem rotated_norm :
    ‖s.rotated‖ = ‖s.T⁻¹ • s.gz‖ := by
  simp only [rotated, norm_smul, Complex.norm_I, one_mul]

/-- Global's loss on the dimensional gradients. -/
theorem dissipation_eq (a : Gas) (P : Pore Y V) (ht : 0 < s.T) :
    (s.slice a P).dissipation =
      s.μ / 2 * ‖s.gu‖ ^ 2 + s.κ / (2 * s.T) * ‖s.gz‖ ^ 2 := by
  change s.μ / 2 * ‖s.gu‖ ^ 2 +
    s.κ * s.T / 2 * ‖s.rotated‖ ^ 2 = _
  rw [s.rotated_norm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [ht.ne']

section
omit [MeasurableSpace Y] [NormedAddCommGroup V] [NormedSpace ℂ V] [InnerProductSpace ℝ V]

theorem momentum_self (a : Gas) (dp : ℂ) (y : Y) :
    rePair (s.u y) (s.momentumSource a dp y) = rePair dp (s.u y) := by
  simp only [rePair, momentumSource, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The advection term has identically zero pairing with i u. -/
theorem entropy_velocity (a : Gas) (b : ℝ) (y : Y) :
    rePair (Complex.I * s.u y) (s.entropySource a b y) =
      a.ω * s.twiceHeatDensity a y := by
  simp only [rePair, entropySource, twiceHeatDensity,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The pressure contraction split before transverse integration.
The compressibility contribution proportional to iω |p|² vanishes. -/
theorem pressure_split (a : Gas) (b : ℝ) (y : Y) :
    rePair s.p (s.expansion a b y) =
      s.T⁻¹ * rePair (s.z y) (s.entropySource a b y) -
        (b / s.T) * s.twiceHeatDensity a y := by
  simp only [rePair, expansion, densityRatio, entropySource,
    twiceHeatDensity, entropyAmplitude, div_eq_mul_inv,
    ← Complex.ofReal_inv, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

end

/-- Expanded averaged continuity, obtained below by differentiating
ρ₀ U. Here b is T₀' and dU is the derivative of the volume flow. -/
def Continuity (a : Gas) (P : Pore Y V) (b : ℝ) (dU : ℂ) : Prop :=
  ((-(a.rho s.T) * (b / s.T) : ℝ) : ℂ) * s.flow P +
      (a.rho s.T : ℂ) * dU =
    -(Complex.I * (a.ω : ℂ)) * s.densityIntegral a P

end Station

/-! ### Dimensional weak PDEs

The real pairing against every complex test gives the weak complex
equation, since i times a test is again admissible. The diffusion
terms use the transverse Dirichlet Green form. There are no axial
integration-by-parts terms in either transverse equation.
-/

structure Rott (a : Gas) (P : Pore Y V) (s : Station Y V)
    (b : ℝ) (dp : ℂ) : Prop where
  temp_pos : 0 < s.T
  viscosity_pos : 0 < s.μ
  conductivity_pos : 0 < s.κ
  no_slip : (s.u, s.gu) ∈ P.wall
  isothermal : (s.z, s.gz) ∈ P.wall
  velocity_integrable : Integrable s.u P.area
  density_integrable : Integrable (s.densityRatio a) P.area
  heat_integrable : Integrable (s.twiceHeatDensity a) P.area
  momentum :
    ∀ (v : Y → ℂ) (gv : V), (v, gv) ∈ P.wall →
      Integrable (fun y => rePair (v y) (s.momentumSource a dp y)) P.area ∧
      (∫ y, rePair (v y) (s.momentumSource a dp y) ∂P.area) =
        -s.μ * inner ℝ gv s.gu
  entropy :
    ∀ (v : Y → ℂ) (gv : V), (v, gv) ∈ P.wall →
      Integrable (fun y => rePair (v y) (s.entropySource a b y)) P.area ∧
      (∫ y, rePair (v y) (s.entropySource a b y) ∂P.area) =
        -s.κ * inner ℝ gv s.gz

namespace Rott

variable {a : Gas} {P : Pore Y V} {s : Station Y V}
  {b : ℝ} {dp dU : ℂ}

theorem expansion_integrable (h : Rott a P s b dp) :
    Integrable (s.expansion a b) P.area := by
  exact (h.velocity_integrable.const_mul ((b / s.T : ℝ) : ℂ)).sub
    (h.density_integrable.const_mul (Complex.I * (a.ω : ℂ)))

/-- Only averaged continuity is needed here. No pointwise axial
derivative of the transverse velocity profile is assumed. -/
theorem flow_derivative (h : Rott a P s b dp)
    (hm : s.Continuity a P b dU) :
    dU = ∫ y, s.expansion a b y ∂P.area := by
  have hr : (a.rho s.T : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (a.rho_pos h.temp_pos).ne'
  unfold Station.Continuity Station.densityIntegral Station.flow at hm
  rw [Complex.ofReal_mul, Complex.ofReal_neg, integral_const_mul] at hm
  apply mul_left_cancel₀ hr
  unfold Station.expansion
  rw [integral_sub (h.velocity_integrable.const_mul _)
        (h.density_integrable.const_mul _),
      integral_const_mul, integral_const_mul]
  linear_combination hm

/-- Momentum tested with u. -/
theorem momentum_work (h : Rott a P s b dp) :
    rePair dp (s.flow P) = -s.μ * ‖s.gu‖ ^ 2 := by
  have hm := (h.momentum s.u s.gu h.no_slip).2
  have he :
      (fun y => rePair (s.u y) (s.momentumSource a dp y)) =
        fun y => rePair dp (s.u y) :=
    funext (s.momentum_self a dp)
  rw [he, rePair_integral dp h.velocity_integrable,
    real_inner_self_eq_norm_sq] at hm
  exact hm

/-- Dimensional entropy equation tested with T₁. -/
theorem thermal_work (h : Rott a P s b dp) :
    (∫ y, rePair (s.z y) (s.entropySource a b y) ∂P.area) =
      -s.κ * ‖s.gz‖ ^ 2 := by
  have ht := (h.entropy s.z s.gz h.isothermal).2
  rw [real_inner_self_eq_norm_sq] at ht
  exact ht

/-- Entropy equation tested with i u. The sign of the rotation is
fixed by the positive-frequency convention and the Green form. -/
theorem entropy_test (h : Rott a P s b dp) :
    2 * a.ω * (s.slice a P).entropyHeat =
      (s.slice a P).kappaT *
        inner ℝ (s.slice a P).velocityGradient
          (s.slice a P).rotatedThetaGradient := by
  have hi :
      ((fun y => Complex.I * s.u y), Complex.I • s.gu) ∈ P.wall :=
    P.wall.smul_mem Complex.I h.no_slip
  have ht := (h.entropy (fun y => Complex.I * s.u y)
    (Complex.I • s.gu) hi).2
  have he :
      (fun y => rePair (Complex.I * s.u y) (s.entropySource a b y)) =
        fun y => a.ω * s.twiceHeatDensity a y :=
    funext (s.entropy_velocity a b)
  rw [he, integral_const_mul, quarter_turn_skew] at ht
  change 2 * a.ω * ((∫ y, s.twiceHeatDensity a y ∂P.area) / 2) =
    s.κ * s.T * inner ℝ s.gu (s.T⁻¹ • (Complex.I • s.gz))
  rw [real_inner_smul_right]
  calc
    _ = a.ω * (∫ y, s.twiceHeatDensity a y ∂P.area) := by ring
    _ = -s.κ * (-inner ℝ s.gu (Complex.I • s.gz)) := ht
    _ = _ := by field_simp [h.temp_pos.ne']

/-- The pressure term in the derivative of acoustic power. -/
theorem pressure_work (h : Rott a P s b dp)
    (hm : s.Continuity a P b dU) :
    rePair s.p dU =
      s.T⁻¹ * (-s.κ * ‖s.gz‖ ^ 2) -
        (b / s.T) * (∫ y, s.twiceHeatDensity a y ∂P.area) := by
  have hi := (h.entropy s.z s.gz h.isothermal).1
  have he :
      (fun y => rePair s.p (s.expansion a b y)) =
        fun y => s.T⁻¹ * rePair (s.z y) (s.entropySource a b y) -
          (b / s.T) * s.twiceHeatDensity a y :=
    funext (s.pressure_split a b)
  rw [h.flow_derivative hm, ← rePair_integral s.p h.expansion_integrable,
    he, integral_sub (hi.const_mul _) (h.heat_integrable.const_mul _),
    integral_const_mul, integral_const_mul, h.thermal_work]

/-- Local acoustic law with the exact dissipation used in Global. -/
theorem acoustic_work (h : Rott a P s b dp)
    (hm : s.Continuity a P b dU) :
    (rePair dp (s.flow P) + rePair s.p dU) / 2 =
      -(s.slice a P).entropyHeat * (b / s.T) -
        (s.slice a P).dissipation := by
  rw [h.momentum_work, h.pressure_work hm,
    s.dissipation_eq a P h.temp_pos]
  change _ = -((∫ y, s.twiceHeatDensity a y ∂P.area) / 2) *
    (b / s.T) - _
  field_simp [h.temp_pos.ne']
  ring

theorem slice_valid (h : Rott a P s b dp) (hc : 0 ≤ s.conduction) :
    (s.slice a P).Valid a.ω a.gamma := by
  have hg := sub_pos.mpr a.gamma_gt_one
  have hs := mul_pos (mul_pos hg a.cp_pos) h.temp_pos
  have hp := div_pos (mul_pos h.viscosity_pos a.cp_pos) h.conductivity_pos
  refine ⟨Real.sqrt_pos.mpr hs, (mul_pos h.conductivity_pos h.temp_pos).le,
    (mul_pos hp hg).le, ?_, hc, h.entropy_test⟩
  change s.μ * Real.sqrt ((a.gamma - 1) * a.cp * s.T) ^ 2 =
    s.κ * s.T * (s.μ * a.cp / s.κ * (a.gamma - 1))
  rw [Real.sq_sqrt hs.le]
  field_simp [h.conductivity_pos.ne']

theorem unscaled_loss (h : Rott a P s b dp) (hc : 0 ≤ s.conduction) :
    (s.slice a P).rate a.ω a.gamma * |s.entropyHeat a P| ≤
      (s.slice a P).dissipation :=
  (h.slice_valid hc).unscaled_loss a.frequency_pos

end Rott

/-! ### Axial realization on actual pressure and volume flow -/

structure Profile (Y V : Type*) [MeasurableSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℂ V] where
  gas : Gas
  pore : Pore Y V
  station : ℝ → Station Y V
  length : ℝ
  enthalpy : ℝ

namespace Profile

variable (d : Profile Y V)

def temperature (x : ℝ) : ℝ := (d.station x).T

def pressure (x : ℝ) : ℂ := (d.station x).p

def flow (x : ℝ) : ℂ := (d.station x).flow d.pore

def massFlux (x : ℝ) : ℂ :=
  (d.gas.rho (d.temperature x) : ℂ) * d.flow x

def power (x : ℝ) : ℝ :=
  rePair (d.pressure x) (d.flow x) / 2

def sliceAt (x : ℝ) : Global.Slice V :=
  (d.station x).slice d.gas d.pore

omit [InnerProductSpace ℝ V] in
theorem power_eq (x : ℝ) :
    d.power x = (d.pressure x * conj (d.flow x)).re / 2 := by
  unfold power
  rw [rePair_swap]
  unfold rePair
  rw [mul_comm (conj (d.flow x))]

/-- The mass equation is (ρ₀ U₁)' = -iω ∫ ρ₁.
The ideal-gas density perturbation is defined in `densityIntegral`. -/
structure EquationsAt (x : ℝ) : Prop where
  temperature_diff : DifferentiableAt ℝ d.temperature x
  pressure_diff : DifferentiableAt ℝ d.pressure x
  flow_diff : DifferentiableAt ℝ d.flow x
  transverse :
    Rott d.gas d.pore (d.station x)
      (deriv d.temperature x) (deriv d.pressure x)
  mass :
    HasDerivAt d.massFlux
      (-(Complex.I * (d.gas.ω : ℂ)) *
        (d.station x).densityIntegral d.gas d.pore) x

variable {d} {x : ℝ}

theorem EquationsAt.continuity (h : d.EquationsAt x) :
    (d.station x).Continuity d.gas d.pore
      (deriv d.temperature x) (deriv d.flow x) := by
  have hr := d.gas.rho_hasDerivAt h.temperature_diff.hasDerivAt
    h.transverse.temp_pos
  exact (hr.mul h.flow_diff.hasDerivAt).unique h.mass

theorem EquationsAt.acoustic_derivative (h : d.EquationsAt x) :
    HasDerivAt d.power
      (-(d.sliceAt x).entropyHeat *
        (deriv d.temperature x / d.temperature x) -
          (d.sliceAt x).dissipation) x := by
  have he :
      (rePair (deriv d.pressure x) (d.flow x) +
        rePair (d.pressure x) (deriv d.flow x)) / 2 =
        -(d.sliceAt x).entropyHeat *
          (deriv d.temperature x / d.temperature x) -
            (d.sliceAt x).dissipation :=
    h.transverse.acoustic_work h.continuity
  rw [← he]
  exact acoustic_product_rule h.pressure_diff.hasDerivAt h.flow_diff.hasDerivAt

theorem EquationsAt.acoustic_balance (h : d.EquationsAt x) :
    deriv d.power x =
      -(d.sliceAt x).entropyHeat *
        (deriv d.temperature x / d.temperature x) -
          (d.sliceAt x).dissipation :=
  h.acoustic_derivative.deriv

/-- Direct plateau specialization. The velocity entropy test and its
loss bound remain available even when the drive is identically zero. -/
theorem EquationsAt.plateau (h : d.EquationsAt x)
    (hz : deriv d.temperature x = 0)
    (hc : 0 ≤ (d.station x).conduction) :
    deriv d.power x = -(d.sliceAt x).dissipation ∧
    2 * d.gas.ω * (d.sliceAt x).entropyHeat =
      (d.sliceAt x).kappaT *
        inner ℝ (d.sliceAt x).velocityGradient
          (d.sliceAt x).rotatedThetaGradient ∧
    (d.sliceAt x).rate d.gas.ω d.gas.gamma *
        |(d.sliceAt x).entropyHeat| ≤ (d.sliceAt x).dissipation := by
  refine ⟨?_, h.transverse.entropy_test, h.transverse.unscaled_loss hc⟩
  rw [h.acoustic_balance, hz, zero_div, mul_zero, zero_sub]

/-! ### Absolute continuity and the Global.Channel interface

The regularity hypotheses concern the actual scalar representatives
and their derivatives. Continuous extensions outside the closed
interval allow the use of Global.PrimitiveOn. The FTC is applied on
each subinterval, allowing the model equations to hold almost everywhere.
-/

structure Regular (f : ℝ → ℝ) (L : ℝ) : Prop where
  continuous : Continuous f
  integrable : IntervalIntegrable (deriv f) volume 0 L
  ac :
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L →
      AbsolutelyContinuousOnInterval f u v

theorem Regular.primitive {f : ℝ → ℝ} {L : ℝ}
    (h : Regular f L) (hl : 0 ≤ L) :
    Global.PrimitiveOn f (deriv f) 0 L := by
  refine ⟨hl, h.continuous, h.integrable, ?_⟩
  intro u v hu huv hv
  exact (h.ac u v hu huv hv).integral_deriv_eq_sub

private theorem positive_part_integrable {f : ℝ → ℝ} {L : ℝ}
    (hf : IntervalIntegrable f volume 0 L) :
    IntervalIntegrable (fun x => max (f x) 0) volume 0 L := by
  have he : (fun x => max (f x) 0) =
      fun x => (f x + ‖f x‖) * (2 : ℝ)⁻¹ := by
    funext x
    rw [Real.norm_eq_abs]
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
    · rw [max_eq_right h, abs_of_nonpos h]
      ring
  rw [he]
  exact (hf.add hf.norm).mul_const _

structure Boundary (d : Profile Y V) (r : Global.Baths) : Prop where
  ordered : 0 ≤ d.length
  temperature_regular : Regular d.temperature d.length
  power_regular : Regular d.power d.length
  cold : d.temperature 0 = r.cold
  hot : d.temperature d.length = r.hot
  positive : ∀ x ∈ Icc 0 d.length, 0 < d.temperature x
  monotone :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 d.length → 0 ≤ deriv d.temperature x

def channel (d : Profile Y V) {r : Global.Baths} (b : d.Boundary r) :
    Global.Channel V r where
  length := d.length
  frequency := d.gas.ω
  gamma := d.gas.gamma
  enthalpy := d.enthalpy
  temperature := d.temperature
  temperatureDerivative := deriv d.temperature
  acousticPower := d.power
  powerDerivative := deriv d.power
  sectionAt := d.sliceAt
  frequency_pos := d.gas.frequency_pos
  temperature_primitive := b.temperature_regular.primitive b.ordered
  power_primitive := b.power_regular.primitive b.ordered
  cold_temperature := b.cold
  hot_temperature := b.hot
  temperature_pos := b.positive
  monotone_gradient := b.monotone

/-- Additional hypotheses of the adiabatic-sidewall model.
The last field is ordinary integrability of the material rate. -/
structure Model (d : Profile Y V) : Prop where
  equations :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 d.length → d.EquationsAt x
  conduction :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 d.length →
      0 ≤ (d.station x).conduction
  total_flux :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 d.length →
      d.enthalpy = d.power x +
        (d.station x).entropyHeat d.gas d.pore -
        (d.station x).conduction
  rate_integrable :
    IntervalIntegrable
      (fun x => (d.sliceAt x).rate d.gas.ω d.gas.gamma)
      volume 0 d.length

variable {r : Global.Baths}

/-- Both paper-specific fields of Global.Channel.Valid are consequences
of the same dimensional solution at almost every axial station. -/
theorem channel_valid (b : d.Boundary r) (h : d.Model) :
    (d.channel b).Valid := by
  have hr : IntervalIntegrable (d.channel b).attenuation
      volume 0 (d.channel b).length := h.rate_integrable
  refine ⟨?_, h.total_flux, ?_, ?_, ?_⟩
  · filter_upwards [h.equations, h.conduction] with x he hc
    intro hx
    exact (he hx).transverse.slice_valid (hc hx)
  · filter_upwards [h.equations] with x he
    intro hx
    exact (he hx).acoustic_balance
  · exact positive_part_integrable
      ((d.channel b).gradient_integrable.sub hr)
  · exact (d.channel b).gradient_integrable.add hr

/-- The existing comparison argument now applies to the physical
pressure-flow power on this profile. -/
theorem cascade_ceilings (b : d.Boundary r) (h : d.Model) :
    (0 < (d.channel b).F d.length →
      (d.channel b).engineEfficiency ≤
        1 - Real.exp (-(d.channel b).gainIntegral)) ∧
    (0 < (d.channel b).G 0 →
      (d.channel b).refrigeratorCOP ≤
        1 / (Real.exp (d.channel b).costIntegral - 1)) := by
  have hv := channel_valid b h
  exact ⟨fun hh => hv.engine_integral_ceiling hh,
    fun hc => hv.refrigerator_integral_ceiling hc⟩

end Profile

end Thermoviscous.DuctLaw
