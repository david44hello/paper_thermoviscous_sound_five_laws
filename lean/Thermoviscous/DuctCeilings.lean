-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.DuctLaw
public import Thermoviscous.BridgeOnset
@[expose] public section
noncomputable section
namespace Thermoviscous.DuctCeilings

open Thermoviscous.DuctLaw
open MeasureTheory Filter
open scoped ComplexConjugate

set_option maxHeartbeats 1200000

/-!
## Theorem 3.2(B) on a dimensional Rott profile

The main entry point is `caseB`. Its sole hypothesis is the existing
`DuctLaw.Profile.EquationsAt` at the station under consideration.

The analytical boundary is the transverse Sobolev gradient graph,
its real Hilbert representation, admissibility and integrability of
the weak tests, and axial differentiability as encoded in DuctLaw.
The model inputs are the ideal-gas data, the transverse momentum
and entropy equations and averaged mass conservation.

The work is the derivative of the actual pressure-flow power.
The drive estimate is obtained from the velocity entropy test.
All quantities use unnormalized section integrals and τν = 1.

No sign of the temperature slope or axial conduction is required.
The reciprocal physical gradient factor is used on plateaus, where
every positive finite lower bound on the extended coupling is valid.

The result is local. Axial boundary conditions, spectral realization
of sharpness sequences and existence of a global oscillatory mode
are separate questions.

This draft has been checked against the local source signatures.
It has not been compiled.
-/

variable {Y V : Type*} [MeasurableSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [InnerProductSpace ℝ V]

variable (d : Profile Y V) (x : ℝ)

/-! ### Dimensional section quantities -/

def logSlope : ℝ :=
  deriv d.temperature x / d.temperature x

def drive : ℝ :=
  -(d.sliceAt x).entropyHeat * logSlope d x

def thermal : ℝ :=
  (d.sliceAt x).kappaT / 2 *
    ‖(d.sliceAt x).rotatedThetaGradient‖ ^ 2

def viscous : ℝ :=
  (d.sliceAt x).viscosity / 2 *
    ‖(d.sliceAt x).velocityGradient‖ ^ 2

def materialRoot : ℝ :=
  Real.sqrt ((d.sliceAt x).prandtl * (d.gas.gamma - 1))

/-- The dimensionless physical gradient in the onset inequality. -/
def gradientFactor : ℝ :=
  (d.sliceAt x).soundSpeed * |logSlope d x| /
    (d.gas.ω * materialRoot d x)

/-- The finite H4 expression for c, used at nonzero log slope.
The zero-slope convention is implemented by `drive_bound` and `plateau`.
-/
def coupling : ℝ :=
  d.gas.ω * materialRoot d x /
    ((d.sliceAt x).soundSpeed * |logSlope d x|)

theorem dissipation_eq :
    (d.sliceAt x).dissipation = thermal d x + viscous d x :=
  add_comm (viscous d x) (thermal d x)

theorem one_div_coupling :
    1 / coupling d x = gradientFactor d x := by
  rw [coupling, gradientFactor, one_div, inv_div]

variable {d x}

/-! ### Material identities and the two losses -/

theorem log_derivative (h : d.EquationsAt x) :
    HasDerivAt (fun t => Real.log (d.temperature t))
      (logSlope d x) x :=
  h.temperature_diff.hasDerivAt.log h.transverse.temp_pos.ne'

theorem gradientFactor_eq (h : d.EquationsAt x) :
    gradientFactor d x =
      (d.sliceAt x).soundSpeed *
        |deriv (fun t => Real.log (d.temperature t)) x| /
        (d.gas.ω *
          Real.sqrt ((d.sliceAt x).prandtl * (d.gas.gamma - 1))) := by
  unfold gradientFactor materialRoot
  rw [(log_derivative h).deriv]

theorem soundSpeed_pos (h : d.EquationsAt x) :
    0 < (d.sliceAt x).soundSpeed := by
  change 0 < Real.sqrt
    ((d.gas.gamma - 1) * d.gas.cp * (d.station x).T)
  exact Real.sqrt_pos.mpr
    (mul_pos (mul_pos (sub_pos.mpr d.gas.gamma_gt_one) d.gas.cp_pos)
      h.transverse.temp_pos)

theorem material_pos (h : d.EquationsAt x) :
    0 < (d.sliceAt x).prandtl * (d.gas.gamma - 1) := by
  have hp : 0 < (d.sliceAt x).prandtl :=
    div_pos (mul_pos h.transverse.viscosity_pos d.gas.cp_pos)
      h.transverse.conductivity_pos
  exact mul_pos hp (sub_pos.mpr d.gas.gamma_gt_one)

theorem denominator_pos (h : d.EquationsAt x) :
    0 < d.gas.ω * materialRoot d x :=
  mul_pos d.gas.frequency_pos (Real.sqrt_pos.mpr (material_pos h))

theorem gradientFactor_nonneg (h : d.EquationsAt x) :
    0 ≤ gradientFactor d x :=
  div_nonneg (mul_nonneg (soundSpeed_pos h).le (abs_nonneg _))
    (denominator_pos h).le

theorem coupling_pos (h : d.EquationsAt x)
    (hg : logSlope d x ≠ 0) :
    0 < coupling d x :=
  div_pos (denominator_pos h)
    (mul_pos (soundSpeed_pos h) (abs_pos.mpr hg))

/-- The exact conversion κ T Pr (γ - 1) = μ cₛ². -/
theorem transport_identity (h : d.EquationsAt x) :
    (d.sliceAt x).kappaT * materialRoot d x ^ 2 =
      (d.sliceAt x).viscosity * (d.sliceAt x).soundSpeed ^ 2 := by
  have ht := mul_pos
    (mul_pos (sub_pos.mpr d.gas.gamma_gt_one) d.gas.cp_pos)
    h.transverse.temp_pos
  unfold materialRoot
  rw [Real.sq_sqrt (material_pos h).le]
  change (d.station x).κ * (d.station x).T *
      ((d.station x).μ * d.gas.cp / (d.station x).κ *
        (d.gas.gamma - 1)) =
    (d.station x).μ *
      Real.sqrt ((d.gas.gamma - 1) * d.gas.cp * (d.station x).T) ^ 2
  rw [Real.sq_sqrt ht.le]
  calc
    _ = ((d.station x).μ * d.gas.cp / (d.station x).κ *
          (d.station x).κ) *
        ((d.gas.gamma - 1) * (d.station x).T) := by ring
    _ = _ := by
      rw [div_mul_cancel₀ _ h.transverse.conductivity_pos.ne']
      ring

theorem thermal_nonneg (h : d.EquationsAt x) :
    0 ≤ thermal d x := by
  have hk : 0 < (d.sliceAt x).kappaT :=
    mul_pos h.transverse.conductivity_pos h.transverse.temp_pos
  unfold thermal
  exact mul_nonneg (div_nonneg hk.le (by norm_num)) (sq_nonneg _)

theorem viscous_nonneg (h : d.EquationsAt x) :
    0 ≤ viscous d x := by
  have hm : 0 < (d.sliceAt x).viscosity :=
    h.transverse.viscosity_pos
  unfold viscous
  exact mul_nonneg (div_nonneg hm.le (by norm_num)) (sq_nonneg _)

theorem dissipation_nonneg (h : d.EquationsAt x) :
    0 ≤ (d.sliceAt x).dissipation := by
  rw [dissipation_eq]
  exact add_nonneg (thermal_nonneg h) (viscous_nonneg h)

/-- Identification with the original dimensional gradients ∇u and ∇T₁.
The norm of the rotated fractional gradient accounts for T₀⁻².
-/
theorem dimensional_losses (h : d.EquationsAt x) :
    viscous d x =
      (d.station x).μ / 2 * ‖(d.station x).gu‖ ^ 2 ∧
    thermal d x =
      (d.station x).κ / (2 * (d.station x).T) *
        ‖(d.station x).gz‖ ^ 2 := by
  have hs :
      viscous d x + thermal d x =
        viscous d x + (d.station x).κ / (2 * (d.station x).T) *
          ‖(d.station x).gz‖ ^ 2 :=
    (d.station x).dissipation_eq d.gas d.pore h.transverse.temp_pos
  exact ⟨rfl, add_left_cancel hs⟩

/-! ### Work from the actual axial equations -/

/-- DuctLaw derives the acoustic derivative by the product rule,
the momentum and thermal tests, and differentiated mass conservation.
-/
theorem work_derivative (h : d.EquationsAt x) :
    HasDerivAt d.power
      (drive d x - thermal d x - viscous d x) x := by
  have he :
      drive d x - thermal d x - viscous d x =
        drive d x - (d.sliceAt x).dissipation := by
    rw [dissipation_eq]
    ring
  rw [he]
  exact h.acoustic_derivative

theorem work_eq (h : d.EquationsAt x) :
    deriv d.power x = drive d x - thermal d x - viscous d x :=
  (work_derivative h).deriv

theorem pressure_flow_derivative (h : d.EquationsAt x) :
    HasDerivAt
      (fun t => (d.pressure t * conj (d.flow t)).re / 2)
      (drive d x - thermal d x - viscous d x) x := by
  have hp :
      d.power = fun t => (d.pressure t * conj (d.flow t)).re / 2 :=
    funext (fun t => d.power_eq t)
  rw [← hp]
  exact work_derivative h

/-! ### Cauchy–Schwarz before multiplication by the axial slope -/

/-- The geometric-mean estimate on the actual entropy heat flux.

The entropy equation tested with i u eliminates the advective
self-pairing. The real Hilbert Cauchy–Schwarz inequality then gives
the product of the two transverse gradient energies.
-/
theorem entropy_product (h : d.EquationsAt x) :
    d.gas.ω * materialRoot d x * |(d.sliceAt x).entropyHeat| ≤
      (d.sliceAt x).soundSpeed *
        Real.sqrt (thermal d x * viscous d x) := by
  let s := d.sliceAt x
  have ht :
      2 * d.gas.ω * s.entropyHeat =
        s.kappaT * inner ℝ s.velocityGradient s.rotatedThetaGradient :=
    h.transverse.entropy_test
  have hm :
      s.kappaT * materialRoot d x ^ 2 =
        s.viscosity * s.soundSpeed ^ 2 :=
    transport_identity h
  have hcs :
      (inner ℝ s.velocityGradient s.rotatedThetaGradient) ^ 2 ≤
        ‖s.velocityGradient‖ ^ 2 * ‖s.rotatedThetaGradient‖ ^ 2 := by
    have hi := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm s.velocityGradient s.rotatedThetaGradient) 2
    rw [sq_abs, mul_pow] at hi
    exact hi
  have hkv := mul_nonneg (thermal_nonneg h) (viscous_nonneg h)
  change d.gas.ω * materialRoot d x * |s.entropyHeat| ≤
    s.soundSpeed * Real.sqrt (thermal d x * viscous d x)
  apply Korn.compare_squares
    (mul_nonneg (soundSpeed_pos h).le (Real.sqrt_nonneg _))
  calc
    _ = materialRoot d x ^ 2 / 4 *
          (2 * d.gas.ω * s.entropyHeat) ^ 2 := by
      rw [mul_pow, sq_abs]
      ring
    _ = (materialRoot d x ^ 2 * s.kappaT ^ 2 / 4) *
          (inner ℝ s.velocityGradient s.rotatedThetaGradient) ^ 2 := by
      rw [ht]
      ring
    _ ≤ (materialRoot d x ^ 2 * s.kappaT ^ 2 / 4) *
          (‖s.velocityGradient‖ ^ 2 * ‖s.rotatedThetaGradient‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (s.kappaT * materialRoot d x ^ 2) *
          (s.kappaT * ‖s.rotatedThetaGradient‖ ^ 2 *
            ‖s.velocityGradient‖ ^ 2 / 4) := by ring
    _ = s.soundSpeed ^ 2 * (thermal d x * viscous d x) := by
      rw [hm]
      change _ = s.soundSpeed ^ 2 *
        ((s.kappaT / 2 * ‖s.rotatedThetaGradient‖ ^ 2) *
          (s.viscosity / 2 * ‖s.velocityGradient‖ ^ 2))
      ring
    _ = (s.soundSpeed * Real.sqrt (thermal d x * viscous d x)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hkv]

/-- The unscaled arithmetic-mean estimate in Global's rate convention.
It remains valid at every zero of T₀'.
-/
theorem entropy_sum (h : d.EquationsAt x) :
    (d.sliceAt x).rate d.gas.ω d.gas.gamma *
        |(d.sliceAt x).entropyHeat| ≤
      (d.sliceAt x).dissipation := by
  have ha := Korn.sqrt_product_le_mean
    (thermal_nonneg h) (viscous_nonneg h)
  have he := (entropy_product h).trans
    (mul_le_mul_of_nonneg_left ha (soundSpeed_pos h).le)
  change 2 * d.gas.ω * materialRoot d x /
      (d.sliceAt x).soundSpeed * |(d.sliceAt x).entropyHeat| ≤
    (d.sliceAt x).dissipation
  rw [div_mul_eq_mul_div, div_le_iff₀ (soundSpeed_pos h),
    dissipation_eq]
  linarith only [he]

/-! ### Drive product and sum in physical gradient units -/

theorem drive_product (h : d.EquationsAt x) :
    |drive d x| ≤
      gradientFactor d x * Real.sqrt (thermal d x * viscous d x) := by
  unfold drive gradientFactor
  rw [abs_mul, abs_neg, div_mul_eq_mul_div,
    le_div_iff₀ (denominator_pos h)]
  calc
    _ = (d.gas.ω * materialRoot d x * |(d.sliceAt x).entropyHeat|) *
          |logSlope d x| := by ring
    _ ≤ ((d.sliceAt x).soundSpeed *
          Real.sqrt (thermal d x * viscous d x)) * |logSlope d x| :=
      mul_le_mul_of_nonneg_right (entropy_product h) (abs_nonneg _)
    _ = _ := by ring

theorem drive_arithmetic (h : d.EquationsAt x) :
    gradientFactor d x * Real.sqrt (thermal d x * viscous d x) ≤
      gradientFactor d x / 2 * (thermal d x + viscous d x) := by
  calc
    _ ≤ gradientFactor d x * ((thermal d x + viscous d x) / 2) :=
      mul_le_mul_of_nonneg_left
        (Korn.sqrt_product_le_mean (thermal_nonneg h) (viscous_nonneg h))
        (gradientFactor_nonneg h)
    _ = _ := by ring

theorem drive_sum (h : d.EquationsAt x) :
    |drive d x| ≤
      gradientFactor d x / 2 * (thermal d x + viscous d x) :=
  (drive_product h).trans (drive_arithmetic h)

/-! ### Finite coupling lower bounds and the reduced-model interface -/

/-- The condition on c is precisely the local finite lower-bound
convention of Korn. It is vacuous on a plateau.
-/
theorem drive_bound (h : d.EquationsAt x)
    {c : ℝ} (hc : 0 < c)
    (hl : logSlope d x ≠ 0 → c ≤ coupling d x) :
    Korn.DriveBound (drive d x) (thermal d x) (viscous d x) 1 c := by
  have hf : gradientFactor d x ≤ 1 / c := by
    by_cases hg : logSlope d x = 0
    · rw [gradientFactor, hg, abs_zero, mul_zero, zero_div]
      exact (one_div_pos.mpr hc).le
    · rw [← one_div_coupling d x,
        div_le_div_iff₀ (coupling_pos h hg) hc]
      simpa only [one_mul] using hl hg
  have hp := (drive_product h).trans
    (mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _))
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc] at hp
  have hs := pow_le_pow_left₀
    (mul_nonneg (abs_nonneg (drive d x)) hc.le) hp 2
  rw [mul_pow, sq_abs,
    Real.sq_sqrt (mul_nonneg (thermal_nonneg h) (viscous_nonneg h))] at hs
  apply Korn.drive_bound_of_square hc le_rfl
    (thermal_nonneg h) (viscous_nonneg h)
  rw [mul_one, mul_comm (c ^ 2)]
  exact hs

/-- The two inequalities of the paper at the exact local coupling. -/
theorem drive_inequalities (h : d.EquationsAt x)
    (hg : logSlope d x ≠ 0) :
    |drive d x| ≤
      1 / coupling d x * Real.sqrt (thermal d x * viscous d x) ∧
    1 / coupling d x * Real.sqrt (thermal d x * viscous d x) ≤
      1 / (2 * coupling d x) * (thermal d x + viscous d x) := by
  have hb := drive_bound h (coupling_pos h hg) (fun _ => le_rfl)
  constructor
  · simpa only [Real.sqrt_one, mul_one] using hb.geometric
  · simpa only [Real.sqrt_one, mul_one] using hb.arithmetic

/-- The scalar conclusion theorem receives the proved drive bound
and the exact derivative equality from this same profile.
-/
theorem finite_conclusions (h : d.EquationsAt x)
    {c : ℝ} (hc : 0 < c)
    (hl : logSlope d x ≠ 0 → c ≤ coupling d x) :
    (0 < deriv d.power x →
      0 < drive d x ∧ 2 < 1 / c ∧
        deriv d.power x / drive d x ≤ 1 - 2 * c) ∧
    (deriv d.power x = 0 →
      0 < thermal d x + viscous d x → 2 ≤ 1 / c) ∧
    (drive d x < 0 →
      deriv d.power x < 0 ∧
        (-drive d x) / (-deriv d.power x) ≤ 1 / (1 + 2 * c)) := by
  simpa only [Real.sqrt_one, mul_one] using
    (BridgeOnset.reduced_conclusions hc (drive_bound h hc hl)
      (work_eq h).le)

/-! ### Zero gradient -/

structure PlateauLaw (d : Profile Y V) (x : ℝ) : Prop where
  gradient_zero : gradientFactor d x = 0
  drive_zero : drive d x = 0
  work : deriv d.power x = -(d.sliceAt x).dissipation
  nonpositive : deriv d.power x ≤ 0
  strict_loss :
    0 < (d.sliceAt x).dissipation → deriv d.power x < 0
  stationary :
    deriv d.power x = 0 ↔ thermal d x = 0 ∧ viscous d x = 0
  all_bounds :
    ∀ c : ℝ, 0 < c →
      Korn.DriveBound (drive d x) (thermal d x) (viscous d x) 1 c

/-- Direct specialization of the equations at T₀' = 0.
No division by T₀' or limiting argument is involved.
-/
theorem plateau (h : d.EquationsAt x)
    (hz : deriv d.temperature x = 0) :
    PlateauLaw d x := by
  have hg : logSlope d x = 0 := by
    rw [logSlope, hz, zero_div]
  have hq : drive d x = 0 := by
    rw [drive, hg, mul_zero]
  have hw := h.acoustic_balance
  rw [hz, zero_div, mul_zero, zero_sub] at hw
  have hd := dissipation_nonneg h
  have hk := thermal_nonneg h
  have hv := viscous_nonneg h
  refine ⟨?_, hq, hw, ?_, ?_, ?_, ?_⟩
  · rw [gradientFactor, hg, abs_zero, mul_zero, zero_div]
  · linarith only [hw, hd]
  · intro hp
    linarith only [hw, hp]
  · constructor
    · intro he
      constructor <;> linarith only [work_eq h, hq, he, hk, hv]
    · rintro ⟨hk₀, hv₀⟩
      linarith only [work_eq h, hq, hk₀, hv₀]
  · intro c hc
    exact drive_bound h hc (fun hn => (hn hg).elim)

/-! ### Theorem 3.2(B) at an arbitrary station -/

/-- This record contains conclusions only. All signs specifying
operating regimes occur inside the corresponding implications.
-/
structure LocalLaw (d : Profile Y V) (x : ℝ) : Prop where
  thermal_nonnegative : 0 ≤ thermal d x
  viscous_nonnegative : 0 ≤ viscous d x
  geometric :
    |drive d x| ≤
      gradientFactor d x * Real.sqrt (thermal d x * viscous d x)
  arithmetic :
    gradientFactor d x * Real.sqrt (thermal d x * viscous d x) ≤
      gradientFactor d x / 2 * (thermal d x + viscous d x)
  sum_bound :
    |drive d x| ≤
      gradientFactor d x / 2 * (thermal d x + viscous d x)
  work :
    deriv d.power x = drive d x - thermal d x - viscous d x
  engine :
    0 < deriv d.power x →
      0 < drive d x ∧
      2 < gradientFactor d x ∧
      0 < coupling d x ∧ coupling d x < 1 / 2 ∧
      deriv d.power x / drive d x ≤ 1 - 2 * coupling d x
  marginal :
    deriv d.power x = 0 → 0 < (d.sliceAt x).dissipation →
      0 < drive d x ∧
      2 ≤ gradientFactor d x ∧
      0 < coupling d x ∧ coupling d x ≤ 1 / 2
  refrigerator :
    drive d x < 0 →
      deriv d.power x < 0 ∧
      0 < coupling d x ∧
      (-drive d x) / (-deriv d.power x) ≤
        1 / (1 + 2 * coupling d x)
  plateau :
    deriv d.temperature x = 0 → PlateauLaw d x

theorem caseB (h : d.EquationsAt x) :
    LocalLaw d x := by
  have hk := thermal_nonneg h
  have hv := viscous_nonneg h
  have hb := work_eq h
  have hn : drive d x ≠ 0 → logSlope d x ≠ 0 := by
    intro hq hg
    apply hq
    rw [drive, hg, mul_zero]
  refine ⟨hk, hv, drive_product h, drive_arithmetic h,
    drive_sum h, hb, ?_, ?_, ?_, plateau h⟩
  · intro hw
    have hq : 0 < drive d x := by
      linarith only [hw, hb, hk, hv]
    have hc := coupling_pos h (hn hq.ne')
    obtain ⟨_, ht, he⟩ :=
      (finite_conclusions h hc (fun _ => le_rfl)).1 hw
    have hhalf : coupling d x < 1 / 2 := by
      have ht' := (lt_div_iff₀ hc).mp ht
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith only [ht']
    rw [one_div_coupling] at ht
    exact ⟨hq, ht, hc, hhalf, he⟩
  · intro hw hp
    rw [dissipation_eq] at hp
    have hq : 0 < drive d x := by
      linarith only [hw, hp, hb]
    have hc := coupling_pos h (hn hq.ne')
    have ht := (finite_conclusions h hc (fun _ => le_rfl)).2.1 hw hp
    have hhalf : coupling d x ≤ 1 / 2 := by
      have ht' := (le_div_iff₀ hc).mp ht
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith only [ht']
    rw [one_div_coupling] at ht
    exact ⟨hq, ht, hc, hhalf⟩
  · intro hq
    have hc := coupling_pos h (hn hq.ne)
    obtain ⟨hw, hr⟩ :=
      (finite_conclusions h hc (fun _ => le_rfl)).2.2 hq
    exact ⟨hw, hc, hr⟩

/-! ### Explicit physical onset and marginal equality -/

/-- The dimensional onset comparison with |∂ₓ ln T₀|. -/
theorem physical_onset (h : d.EquationsAt x) :
    (0 < deriv d.power x →
      2 * (d.gas.ω *
        Real.sqrt ((d.sliceAt x).prandtl * (d.gas.gamma - 1))) <
      (d.sliceAt x).soundSpeed *
        |deriv (fun t => Real.log (d.temperature t)) x|) ∧
    (deriv d.power x = 0 → 0 < (d.sliceAt x).dissipation →
      2 * (d.gas.ω *
        Real.sqrt ((d.sliceAt x).prandtl * (d.gas.gamma - 1))) ≤
      (d.sliceAt x).soundSpeed *
        |deriv (fun t => Real.log (d.temperature t)) x|) := by
  have H := caseB h
  constructor
  · intro hw
    have ht := (H.engine hw).2.1
    rw [gradientFactor, lt_div_iff₀ (denominator_pos h)] at ht
    rw [(log_derivative h).deriv]
    exact ht
  · intro hw hp
    have ht := (H.marginal hw hp).2.1
    rw [gradientFactor, le_div_iff₀ (denominator_pos h)] at ht
    rw [(log_derivative h).deriv]
    exact ht

/-- At equality in the reduced marginal threshold, the two
dissipations must agree. This does not assert existence of a mode.
-/
theorem marginal_equal_losses (h : d.EquationsAt x)
    (hw : deriv d.power x = 0)
    (hf : gradientFactor d x = 2) :
    thermal d x = viscous d x := by
  have hi := (le_abs_self (drive d x)).trans (drive_product h)
  rw [hf] at hi
  have ha :
      thermal d x + viscous d x ≤
        2 * Real.sqrt (thermal d x * viscous d x) := by
    linarith only [work_eq h, hw, hi]
  have hk := thermal_nonneg h
  have hv := viscous_nonneg h
  have hs := pow_le_pow_left₀ (add_nonneg hk hv) ha 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hk hv)] at hs
  by_contra hne
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linarith only [hs, hp]

/-! ### Essential supremum on the transverse section -/

/-- All background coefficients are frozen across a section.
A nonzero drive itself excludes a null area measure.
-/
theorem section_gradient_sup (h : d.EquationsAt x)
    (hq : drive d x ≠ 0) :
    BridgeOnset.gradientSup d.pore.area (fun _ => gradientFactor d x) =
      ENNReal.ofReal (gradientFactor d x) := by
  apply le_antisymm
  · apply (BridgeOnset.gradientSup_le_iff (gradientFactor_nonneg h)).mpr
    exact Eventually.of_forall (fun _ => le_rfl)
  · have ha :
        ∀ᵐ _y ∂d.pore.area,
          ENNReal.ofReal (gradientFactor d x) ≤
            BridgeOnset.gradientSup d.pore.area
              (fun _ => gradientFactor d x) := by
      unfold BridgeOnset.gradientSup
      exact ENNReal.ae_le_essSup _
    by_contra hn
    apply hq
    have hz :
        (d.station x).twiceHeatDensity d.gas =ᵐ[d.pore.area]
          (fun _ => (0 : ℝ)) := by
      filter_upwards [ha] with y hy
      exact (hn hy).elim
    change -((∫ y, (d.station x).twiceHeatDensity d.gas y
        ∂d.pore.area) / 2) * logSlope d x = 0
    rw [integral_congr_ae hz, integral_zero, zero_div, neg_zero, zero_mul]

/-- The paper's essential-supremum form for the local cross-section.
The measure here is the actual pore area at the given axial station.
-/
theorem section_onset (h : d.EquationsAt x) :
    (0 < deriv d.power x →
      ENNReal.ofReal 2 <
        BridgeOnset.gradientSup d.pore.area
          (fun _ => gradientFactor d x)) ∧
    (deriv d.power x = 0 → 0 < (d.sliceAt x).dissipation →
      ENNReal.ofReal 2 ≤
        BridgeOnset.gradientSup d.pore.area
          (fun _ => gradientFactor d x)) := by
  have H := caseB h
  constructor
  · intro hw
    have he := H.engine hw
    rw [section_gradient_sup h he.1.ne']
    by_contra! hn
    have ht : gradientFactor d x ≤ 2 :=
      (ENNReal.ofReal_le_ofReal_iff
        (by norm_num : (0 : ℝ) ≤ 2)).mp hn
    exact (not_le_of_gt he.2.1) ht
  · intro hw hp
    have hm := H.marginal hw hp
    rw [section_gradient_sup h hm.1.ne']
    exact ENNReal.ofReal_le_ofReal hm.2.1

end Thermoviscous.DuctCeilings
