-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis
@[expose] public section
noncomputable section
namespace Thermoviscous.Global

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

set_option maxHeartbeats 1200000

/-!
The global finite-temperature estimates of Theorem 3.4.

The input to the three-dimensional argument consists of the separate
weighted weak balances, Green pairings, port data, the acoustic work
balance and the drive estimate. The weak Green pairings below
are explicit inputs.

For the channel, the input consists of the transverse entropy test,
the local acoustic balance, the constant total enthalpy flux and
one-dimensional integral primitives. The latter encode the FTC for
absolutely continuous representatives, including nonsmooth temperature
profiles. The logarithmic FTC and the sign propagation arguments are
proved below.

-/

structure Baths where
  cold : ℝ
  hot : ℝ
  cold_pos : 0 < cold
  cold_lt_hot : cold < hot

namespace Baths

theorem hot_pos (r : Baths) : 0 < r.hot :=
  r.cold_pos.trans r.cold_lt_hot

def ratio (r : Baths) : ℝ := r.cold / r.hot

def etaC (r : Baths) : ℝ := 1 - r.ratio

def copC (r : Baths) : ℝ := r.cold / (r.hot - r.cold)

theorem ratio_pos (r : Baths) : 0 < r.ratio :=
  div_pos r.cold_pos r.hot_pos

theorem ratio_lt_one (r : Baths) : r.ratio < 1 := by
  unfold ratio
  exact (div_lt_one r.hot_pos).2 r.cold_lt_hot

theorem etaC_pos (r : Baths) : 0 < r.etaC :=
  sub_pos.mpr r.ratio_lt_one

theorem copC_pos (r : Baths) : 0 < r.copC :=
  div_pos r.cold_pos (sub_pos.mpr r.cold_lt_hot)

theorem log_gap_pos (r : Baths) :
    0 < Real.log r.hot - Real.log r.cold :=
  sub_pos.mpr (Real.log_lt_log r.cold_pos r.cold_lt_hot)

end Baths

def globalLoss (cmin tau : ℝ) : ℝ :=
  2 * cmin * Real.sqrt tau

theorem globalLoss_nonneg {cmin tau : ℝ} (hc : 0 ≤ cmin) :
    0 ≤ globalLoss cmin tau := by
  unfold globalLoss
  positivity

/-! ## The weighted thermal identity -/

def amplitudeSq (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

theorem amplitudeSq_nonneg (z : ℂ) : 0 ≤ amplitudeSq z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

-- One real component of
-- grad(T theta) dot grad(theta / T).
def thermalComponent (T dT z dz : ℝ) : ℝ :=
  (T * dz + z * dT) * (dz / T - z * dT / T ^ 2)

theorem thermalComponent_eq {T : ℝ} (hT : 0 < T)
    (dT z dz : ℝ) :
    thermalComponent T dT z dz =
      dz ^ 2 - z ^ 2 * (dT ^ 2 / T ^ 2) := by
  unfold thermalComponent
  field_simp [hT.ne']
  ring

theorem complex_thermalComponent_eq {T : ℝ} (hT : 0 < T)
    (dT : ℝ) (z dz : ℂ) :
    thermalComponent T dT z.re dz.re +
        thermalComponent T dT z.im dz.im =
      amplitudeSq dz - amplitudeSq z * (dT ^ 2 / T ^ 2) := by
  rw [thermalComponent_eq hT, thermalComponent_eq hT]
  unfold amplitudeSq
  ring

/-- Pointwise data on the disjoint union of fluid and solid.
The viscous density is used only in the fluid. -/
structure Cell where
  fluid : Bool
  temperature : ℝ
  conductivity : ℝ
  viscousDensity : ℝ
  theta : ℂ
  gradTemperature : Fin 3 → ℝ
  gradTheta : Fin 3 → ℂ

namespace Cell

def gradThetaSq (c : Cell) : ℝ :=
  ∑ i, amplitudeSq (c.gradTheta i)

def gradTemperatureSq (c : Cell) : ℝ :=
  ∑ i, c.gradTemperature i ^ 2

def viscous (c : Cell) : ℝ :=
  if c.fluid then c.viscousDensity else 0

def thermal (c : Cell) : ℝ :=
  c.conductivity * c.temperature / 2 * c.gradThetaSq

def fluidLoss (c : Cell) : ℝ :=
  if c.fluid then c.viscousDensity + c.thermal else 0

def solidLoss (c : Cell) : ℝ :=
  if c.fluid then 0 else c.thermal

def conduction (c : Cell) : ℝ :=
  c.conductivity * c.gradTemperatureSq / c.temperature ^ 2

/-- The volume pairing in the Green formula with test
`conj(T₁) / (2 T₀²)`. -/
def thermalTest (c : Cell) : ℝ :=
  c.conductivity / 2 *
    ∑ i,
      (thermalComponent c.temperature (c.gradTemperature i)
          c.theta.re (c.gradTheta i).re +
       thermalComponent c.temperature (c.gradTemperature i)
          c.theta.im (c.gradTheta i).im)

def rawProduction (c : Cell) : ℝ :=
  c.viscous / c.temperature + c.thermalTest + c.conduction

def production (c : Cell) : ℝ :=
  (c.fluidLoss + c.solidLoss) / c.temperature +
    (1 - amplitudeSq c.theta / 2) * c.conduction

structure Admissible (r : Baths) (c : Cell) : Prop where
  lower : r.cold ≤ c.temperature
  upper : c.temperature ≤ r.hot
  conductivity_nonneg : 0 ≤ c.conductivity
  viscous_nonneg : 0 ≤ c.viscousDensity
  small_amplitude : amplitudeSq c.theta ≤ 2

theorem gradThetaSq_nonneg (c : Cell) : 0 ≤ c.gradThetaSq := by
  unfold gradThetaSq
  exact Finset.sum_nonneg fun i _ => amplitudeSq_nonneg _

theorem gradTemperatureSq_nonneg (c : Cell) :
    0 ≤ c.gradTemperatureSq := by
  unfold gradTemperatureSq
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem loss_split (c : Cell) :
    c.fluidLoss + c.solidLoss = c.viscous + c.thermal := by
  cases h : c.fluid <;>
    simp [fluidLoss, solidLoss, viscous, h]

theorem thermalTest_eq (c : Cell) (hT : 0 < c.temperature) :
    c.thermalTest =
      c.thermal / c.temperature -
        amplitudeSq c.theta / 2 * c.conduction := by
  have hs :
      (∑ i,
        (thermalComponent c.temperature (c.gradTemperature i)
            c.theta.re (c.gradTheta i).re +
         thermalComponent c.temperature (c.gradTemperature i)
            c.theta.im (c.gradTheta i).im)) =
        c.gradThetaSq -
          amplitudeSq c.theta *
            (c.gradTemperatureSq / c.temperature ^ 2) := by
    unfold gradThetaSq gradTemperatureSq
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact complex_thermalComponent_eq hT _ _ _
  unfold thermalTest
  rw [hs]
  unfold thermal conduction
  field_simp [hT.ne']

theorem rawProduction_eq (c : Cell) (hT : 0 < c.temperature) :
    c.rawProduction = c.production := by
  unfold rawProduction production
  rw [c.thermalTest_eq hT, c.loss_split]
  ring

namespace Admissible

variable {r : Baths} {c : Cell}

theorem temperature_pos (h : Admissible r c) :
    0 < c.temperature :=
  lt_of_lt_of_le r.cold_pos h.lower

theorem thermal_nonneg (h : Admissible r c) :
    0 ≤ c.thermal := by
  have hk := h.conductivity_nonneg
  have ht := h.temperature_pos
  have hg := c.gradThetaSq_nonneg
  unfold thermal
  positivity

theorem fluidLoss_nonneg (h : Admissible r c) :
    0 ≤ c.fluidLoss := by
  unfold fluidLoss
  split
  · exact add_nonneg h.viscous_nonneg h.thermal_nonneg
  · exact le_rfl

theorem solidLoss_nonneg (h : Admissible r c) :
    0 ≤ c.solidLoss := by
  unfold solidLoss
  split
  · exact le_rfl
  · exact h.thermal_nonneg

theorem conduction_nonneg (h : Admissible r c) :
    0 ≤ c.conduction := by
  unfold conduction
  exact div_nonneg
    (mul_nonneg h.conductivity_nonneg c.gradTemperatureSq_nonneg)
    (sq_nonneg _)

theorem weighted_loss_le (h : Admissible r c) :
    (c.fluidLoss + c.solidLoss) / c.temperature ≤ c.production := by
  have hp : 0 ≤ 1 - amplitudeSq c.theta / 2 := by
    linarith only [h.small_amplitude]
  exact le_add_of_nonneg_right (mul_nonneg hp h.conduction_nonneg)

theorem loss_le_hot_mul_production (h : Admissible r c) :
    c.fluidLoss + c.solidLoss ≤ r.hot * c.production := by
  have hd : 0 ≤ c.fluidLoss + c.solidLoss :=
    add_nonneg h.fluidLoss_nonneg h.solidLoss_nonneg
  calc
    c.fluidLoss + c.solidLoss =
        c.temperature * ((c.fluidLoss + c.solidLoss) / c.temperature) := by
          field_simp [h.temperature_pos.ne']
    _ ≤ r.hot * ((c.fluidLoss + c.solidLoss) / c.temperature) :=
      mul_le_mul_of_nonneg_right h.upper
        (div_nonneg hd h.temperature_pos.le)
    _ ≤ r.hot * c.production :=
      mul_le_mul_of_nonneg_left h.weighted_loss_le r.hot_pos.le

end Admissible
end Cell

/-! ## Streaming and the separate weak balances -/

/-- The sign convention is that of the prime mover, also when the
device runs in reverse. -/
structure Powers where
  hotHeat : ℝ
  coldHeat : ℝ
  work : ℝ
  drive : ℝ
  fluid : ℝ
  solid : ℝ
  boundary : ℝ

namespace Powers

def total (p : Powers) : ℝ := p.fluid + p.solid

def etaII (p : Powers) (r : Baths) : ℝ :=
  p.work / p.hotHeat / r.etaC

def copII (p : Powers) (r : Baths) : ℝ :=
  (-p.coldHeat) / (-p.work) / r.copC

def portEntropy (p : Powers) (r : Baths) : ℝ :=
  p.coldHeat / r.cold - p.hotHeat / r.hot

def workResidual (p : Powers) : ℝ :=
  p.work - (p.drive - p.total + p.boundary)

def energyResidual (p : Powers) : ℝ :=
  p.coldHeat - (p.hotHeat - p.work)

theorem etaII_eq (p : Powers) (r : Baths) :
    p.etaII r = p.work / (r.etaC * p.hotHeat) := by
  unfold etaII
  rw [div_div, mul_comm p.hotHeat]

theorem copII_eq (p : Powers) (r : Baths) :
    p.copII r = ((-p.coldHeat) / r.copC) / (-p.work) := by
  unfold copII
  rw [div_div, div_div, mul_comm (-p.work)]

end Powers

/-- The two product rules after taking the scalar product of the
mass flux with the background temperature gradient. -/
def streamEnergyDensity (cp T divMass massGrad : ℝ) : ℝ :=
  cp * (T * divMass + massGrad) / T

def streamLogDensity (cp T divMass massGrad : ℝ) : ℝ :=
  cp * (Real.log T * divMass + massGrad / T)

theorem streamEnergyDensity_eq (cp T divMass massGrad : ℝ)
    (hdiv : divMass = 0) :
    streamEnergyDensity cp T divMass massGrad =
      streamLogDensity cp T divMass massGrad := by
  unfold streamEnergyDensity streamLogDensity
  rw [hdiv]
  ring

section Volume

variable {X : Type*} [MeasurableSpace X]

/-- The mass Green formula tested with `cp * log T₀`.
The port temperature is constant on each port.
Sidewall mass flux is zero. Internal mass flux need not vanish. -/
structure Streaming (r : Baths) (μ : Measure X) (T : X → ℝ) where
  cp : ℝ
  divMass : X → ℝ
  massGrad : X → ℝ
  hotMass : ℝ
  coldMass : ℝ
  divergence_free : ∀ᵐ x ∂μ, divMass x = 0
  hot_zero : hotMass = 0
  cold_zero : coldMass = 0
  log_integrable :
    Integrable (fun x => streamLogDensity cp (T x)
      (divMass x) (massGrad x)) μ
  green :
    (∫ x, streamLogDensity cp (T x)
      (divMass x) (massGrad x) ∂μ) =
      cp * (Real.log r.hot * hotMass + Real.log r.cold * coldMass)

namespace Streaming

variable {r : Baths} {μ : Measure X} {T : X → ℝ}

def energy (s : Streaming r μ T) : ℝ :=
  ∫ x, streamEnergyDensity s.cp (T x)
    (s.divMass x) (s.massGrad x) ∂μ

theorem density_ae (s : Streaming r μ T) :
    (fun x => streamEnergyDensity s.cp (T x)
      (s.divMass x) (s.massGrad x)) =ᵐ[μ]
    (fun x => streamLogDensity s.cp (T x)
      (s.divMass x) (s.massGrad x)) := by
  filter_upwards [s.divergence_free] with x hx
  exact streamEnergyDensity_eq _ _ _ _ hx

theorem energy_integrable (s : Streaming r μ T) :
    Integrable (fun x => streamEnergyDensity s.cp (T x)
      (s.divMass x) (s.massGrad x)) μ :=
  s.log_integrable.congr s.density_ae.symm

theorem energy_zero (s : Streaming r μ T) : s.energy = 0 := by
  unfold energy
  rw [integral_congr_ae s.density_ae, s.green, s.hot_zero, s.cold_zero]
  ring

end Streaming

/-- Integrated weak data before the Clausius cancellation.

`acousticTest` and `heatTest` are the integrals of the respective
divergences divided by T₀. The heat test excludes streaming.
`weightedDrive` is the drive density integrated with weight 1/T₀.
`sourceFluid` and `sourceSolid` are the real thermal source tests.
The common interface pairing has opposite outward orientations.
`greenFluid` and `greenSolid` encode the two thermal Green formulas.
The homogeneous solid equation makes its real source test zero. -/
structure Tests (r : Baths) (μ : Measure X) (p : Powers) where
  state : X → Cell
  admissible : ∀ᵐ x ∂μ, Cell.Admissible r (state x)
  streaming : Streaming r μ (fun x => (state x).temperature)
  fluid_integrable : Integrable (fun x => (state x).fluidLoss) μ
  solid_integrable : Integrable (fun x => (state x).solidLoss) μ
  viscous_integrable :
    Integrable (fun x =>
      (state x).viscous / (state x).temperature) μ
  test_integrable : Integrable (fun x => (state x).thermalTest) μ
  conduction_integrable : Integrable (fun x => (state x).conduction) μ
  fluid_total : p.fluid = ∫ x, (state x).fluidLoss ∂μ
  solid_total : p.solid = ∫ x, (state x).solidLoss ∂μ
  acousticTest : ℝ
  heatTest : ℝ
  weightedDrive : ℝ
  sourceFluid : ℝ
  sourceSolid : ℝ
  testFluid : ℝ
  testSolid : ℝ
  interfacePairing : ℝ
  outerFluidPairing : ℝ
  outerSolidPairing : ℝ
  outerFluid_zero : outerFluidPairing = 0
  outerSolid_zero : outerSolidPairing = 0
  greenFluid :
    sourceFluid = outerFluidPairing + interfacePairing - testFluid
  greenSolid :
    sourceSolid = outerSolidPairing - interfacePairing - testSolid
  solid_equation : sourceSolid = 0
  test_split :
    testFluid + testSolid = ∫ x, (state x).thermalTest ∂μ
  acoustic_equation :
    acousticTest =
      weightedDrive + sourceFluid -
        ∫ x, (state x).viscous / (state x).temperature ∂μ
  heat_green :
    heatTest =
      p.portEntropy r - weightedDrive -
        ∫ x, (state x).conduction ∂μ

namespace Tests

variable {r : Baths} {μ : Measure X} {p : Powers}

def entropyResidual (s : Tests r μ p) : ℝ :=
  s.acousticTest + s.heatTest + s.streaming.energy

theorem raw_integrable (s : Tests r μ p) :
    Integrable (fun x => (s.state x).rawProduction) μ :=
  (s.viscous_integrable.add s.test_integrable).add
    s.conduction_integrable

theorem production_ae (s : Tests r μ p) :
    (fun x => (s.state x).rawProduction) =ᵐ[μ]
      (fun x => (s.state x).production) := by
  filter_upwards [s.admissible] with x hx
  exact (s.state x).rawProduction_eq hx.temperature_pos

theorem production_integrable (s : Tests r μ p) :
    Integrable (fun x => (s.state x).production) μ :=
  s.raw_integrable.congr s.production_ae

theorem interface_cancellation (s : Tests r μ p) :
    s.sourceFluid = -(∫ x, (s.state x).thermalTest ∂μ) := by
  linarith only [s.greenFluid, s.greenSolid, s.solid_equation,
    s.outerFluid_zero, s.outerSolid_zero, s.test_split]

theorem raw_integral (s : Tests r μ p) :
    (∫ x, (s.state x).rawProduction ∂μ) =
      (∫ x, (s.state x).viscous / (s.state x).temperature ∂μ) +
      (∫ x, (s.state x).thermalTest ∂μ) +
      (∫ x, (s.state x).conduction ∂μ) := by
  unfold Cell.rawProduction
  have hsum : Integrable (fun x => (s.state x).viscous / (s.state x).temperature +
      (s.state x).thermalTest) μ := s.viscous_integrable.add s.test_integrable
  rw [integral_add hsum
        s.conduction_integrable,
      integral_add s.viscous_integrable s.test_integrable]

/-- The Clausius identity, with the residual of the weighted total
energy equation still visible. -/
theorem clausius_identity (s : Tests r μ p) :
    p.portEntropy r =
      (∫ x, (s.state x).production ∂μ) + s.entropyResidual := by
  rw [← integral_congr_ae s.production_ae, s.raw_integral]
  unfold entropyResidual
  rw [s.streaming.energy_zero]
  linarith only [s.acoustic_equation, s.heat_green,
    s.interface_cancellation]

theorem fluid_nonneg (s : Tests r μ p) : 0 ≤ p.fluid := by
  rw [s.fluid_total]
  apply integral_nonneg_of_ae
  filter_upwards [s.admissible] with x hx
  exact hx.fluidLoss_nonneg

theorem solid_nonneg (s : Tests r μ p) : 0 ≤ p.solid := by
  rw [s.solid_total]
  apply integral_nonneg_of_ae
  filter_upwards [s.admissible] with x hx
  exact hx.solidLoss_nonneg

/-- Both fluid and solid losses are retained in this estimate. -/
theorem total_le_hot_production (s : Tests r μ p) :
    p.total ≤ r.hot * (∫ x, (s.state x).production ∂μ) := by
  unfold Powers.total
  rw [s.fluid_total, s.solid_total,
      ← integral_add s.fluid_integrable s.solid_integrable,
      ← integral_const_mul]
  apply integral_mono_ae
    (s.fluid_integrable.add s.solid_integrable)
    (s.production_integrable.const_mul r.hot)
  filter_upwards [s.admissible] with x hx
  exact hx.loss_le_hot_mul_production

theorem clausius_bound (s : Tests r μ p) {δ : ℝ}
    (he : r.hot * |s.entropyResidual| ≤ δ) :
    p.total ≤ r.hot * p.portEntropy r + δ := by
  have hn := mul_le_mul_of_nonneg_left
    (neg_le_abs s.entropyResidual) r.hot_pos.le
  rw [s.clausius_identity]
  linarith only [s.total_le_hot_production, he, hn]

end Tests

/-! ## The mean-conduction remainder -/

def meanRemainder (μ : Measure X) (theta : X → ℂ)
    (divK : X → ℝ) : ℝ :=
  (∫ x, amplitudeSq (theta x) * divK x ∂μ) / 4

theorem meanRemainder_zero {μ : Measure X} {theta : X → ℂ}
    {divK : X → ℝ} (hh : ∀ᵐ x ∂μ, divK x = 0) :
    meanRemainder μ theta divK = 0 := by
  have hz :
      (fun x => amplitudeSq (theta x) * divK x) =ᵐ[μ]
        (fun _ => (0 : ℝ)) := by
    filter_upwards [hh] with x hx
    simp [hx]
  unfold meanRemainder
  rw [integral_congr_ae hz]
  simp

/-- A uniform squared-amplitude estimate and an L¹ estimate for the
background divergence give the printed fourth-order error. -/
theorem meanRemainder_fourth_order {μ : Measure X}
    {theta : X → ℂ} {divK : X → ℝ} {M N ε : ℝ}
    (hM : 0 ≤ M)
    (htheta : ∀ᵐ x ∂μ, amplitudeSq (theta x) ≤ M * ε ^ 2)
    (hi : Integrable (fun x => amplitudeSq (theta x) * divK x) μ)
    (hd : Integrable (fun x => |divK x|) μ)
    (hdiv : (∫ x, |divK x| ∂μ) ≤ N * ε ^ 2) :
    |meanRemainder μ theta divK| ≤ M * N / 4 * ε ^ 4 := by
  have hb :
      ∀ᵐ x ∂μ,
        |amplitudeSq (theta x) * divK x| ≤ M * ε ^ 2 * |divK x| := by
    filter_upwards [htheta] with x hx
    rw [abs_mul, abs_of_nonneg (amplitudeSq_nonneg _)]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hi' := hd.const_mul (M * ε ^ 2)
  have ha :
      |∫ x, amplitudeSq (theta x) * divK x ∂μ| ≤
        M * ε ^ 2 * (∫ x, |divK x| ∂μ) := by
    rw [← integral_const_mul, abs_le]
    constructor
    · rw [← integral_neg]
      apply integral_mono_ae hi'.neg hi
      filter_upwards [hb] with x hx
      exact (abs_le.mp hx).1
    · apply integral_mono_ae hi hi'
      filter_upwards [hb] with x hx
      exact (abs_le.mp hx).2
  have hscale : 0 ≤ M * ε ^ 2 :=
    mul_nonneg hM (sq_nonneg _)
  unfold meanRemainder
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  calc
    _ ≤ (M * ε ^ 2 * (∫ x, |divK x| ∂μ)) / 4 :=
      div_le_div_of_nonneg_right ha (by norm_num)
    _ ≤ (M * ε ^ 2 * (N * ε ^ 2)) / 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv hscale) (by norm_num)
    _ = M * N / 4 * ε ^ 4 := by ring

end Volume

/-! ## Global balance algebra and finite-amplitude errors -/

/-- `δ` is a common energy-scale error allowance.
An entropy residual is multiplied by T_H before comparison with δ.
The drive error is measured in the multiplicative form
`a * |drive| ≤ fluid + δ`. -/
structure Estimates (r : Baths) (p : Powers) (a δ : ℝ) : Prop where
  error_nonneg : 0 ≤ δ
  fluid_nonneg : 0 ≤ p.fluid
  solid_nonneg : 0 ≤ p.solid
  first_law : p.coldHeat ≤ p.hotHeat - p.work + δ
  clausius : p.total ≤ r.hot * p.portEntropy r + δ
  acoustic : |p.workResidual| ≤ δ
  drive_loss : a * |p.drive| ≤ p.fluid + δ

section Volume

variable {X : Type*} [MeasurableSpace X]
variable {r : Baths} {μ : Measure X} {p : Powers} {a δ : ℝ}

/-- Only the outside balance residuals and the drive inequality
remain as inputs after the weak tests have been supplied. -/
theorem Tests.estimates (s : Tests r μ p)
    (hδ : 0 ≤ δ)
    (he : |p.energyResidual| ≤ δ)
    (hs : r.hot * |s.entropyResidual| ≤ δ)
    (hw : |p.workResidual| ≤ δ)
    (hd : a * |p.drive| ≤ p.fluid + δ) :
    Estimates r p a δ := by
  refine ⟨hδ, s.fluid_nonneg, s.solid_nonneg, ?_,
    s.clausius_bound hs, hw, hd⟩
  have h := (abs_le.mp he).2
  unfold Powers.energyResidual at h
  linarith only [h]

theorem Tests.exact_estimates (s : Tests r μ p)
    (he : p.coldHeat = p.hotHeat - p.work)
    (hs : s.acousticTest + s.heatTest + s.streaming.energy = 0)
    (hw : p.work = p.drive - p.total + p.boundary)
    (hd : a * |p.drive| ≤ p.fluid) :
    Estimates r p a 0 := by
  apply s.estimates (le_refl 0)
  · simp [Powers.energyResidual, he]
  · simp [Tests.entropyResidual, hs]
  · simp [Powers.workResidual, hw]
  · simpa using hd

/-- Splitting the acoustic residual into the explicitly integrated
mean-conduction term and any further modeling error. -/
theorem acoustic_error_of_remainders
    {theta : X → ℂ} {divK : X → ℝ} {extra A B : ℝ}
    (hw : p.work = p.drive - p.total + p.boundary +
      meanRemainder μ theta divK + extra)
    (hA : |meanRemainder μ theta divK| ≤ A)
    (hB : |extra| ≤ B) :
    |p.workResidual| ≤ A + B := by
  have he : p.workResidual = meanRemainder μ theta divK + extra := by
    unfold Powers.workResidual
    linarith only [hw]
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hA hB)

end Volume

def engineCeiling (r : Baths) (a : ℝ) : ℝ :=
  (1 - a) / (1 - r.etaC * a)

def refrigeratorCeiling (a : ℝ) : ℝ :=
  1 / (1 + a)

/-- The first estimate will give a denominator lower bound.
The second gives the sharp leading coefficient. -/
structure Comparison (x y z K δ : ℝ) : Prop where
  coarse : x ≤ y + 2 * δ
  fine : x ≤ z * y + K * δ

namespace Comparison

theorem exact {x y z K : ℝ} (h : Comparison x y z K 0)
    (hx : 0 < x) : x / y ≤ z := by
  have hy : 0 < y := by linarith only [h.coarse, hx]
  apply (div_le_iff₀ hy).2
  simpa using h.fine

theorem ratio_bound {x y z K δ : ℝ} (h : Comparison x y z K δ)
    (hy : 0 < y) :
    x / y ≤ z + K * δ / y := by
  apply (div_le_iff₀ hy).2
  rw [add_mul, div_mul_cancel₀ _ hy.ne']
  exact h.fine

end Comparison

namespace Estimates

variable {r : Baths} {p : Powers} {a δ : ℝ}

theorem total_nonneg (h : Estimates r p a δ) : 0 ≤ p.total :=
  add_nonneg h.fluid_nonneg h.solid_nonneg

theorem drive_le_total (h : Estimates r p a δ) :
    a * |p.drive| ≤ p.total + δ := by
  unfold Powers.total
  linarith only [h.drive_loss, h.solid_nonneg]

/-- Rewriting the weighted Clausius inequality in heat-engine signs. -/
theorem engine_entropy (h : Estimates r p a δ) :
    p.work + r.ratio * p.total ≤ r.etaC * p.hotHeat + 2 * δ := by
  have hr := r.ratio_pos
  have hc := r.cold_pos
  have hh := r.hot_pos
  have herr : r.ratio * δ ≤ δ := by
    simpa using mul_le_mul_of_nonneg_right
      r.ratio_lt_one.le h.error_nonneg
  calc
    p.work + r.ratio * p.total ≤
        p.work + r.ratio * (r.hot * p.portEntropy r + δ) :=
      add_le_add_right
        (mul_le_mul_of_nonneg_left h.clausius hr.le) _
    _ = p.work + p.coldHeat - r.ratio * p.hotHeat + r.ratio * δ := by
      unfold Powers.portEntropy Baths.ratio
      field_simp [hc.ne', hh.ne']
      ring
    _ ≤ r.etaC * p.hotHeat + 2 * δ := by
      unfold Baths.etaC
      linarith only [h.first_law, herr]

/-- The total loss in this inequality includes the solid contribution. -/
theorem refrigerator_entropy (h : Estimates r p a δ) :
    (-p.coldHeat) / r.copC + p.total ≤ -p.work + 2 * δ := by
  have hc := r.cold_pos
  have hh := r.hot_pos
  have hg := sub_pos.mpr r.cold_lt_hot
  calc
    (-p.coldHeat) / r.copC + p.total ≤
        (-p.coldHeat) / r.copC +
          (r.hot * p.portEntropy r + δ) :=
      add_le_add_right h.clausius _
    _ = p.coldHeat - p.hotHeat + δ := by
      unfold Powers.portEntropy Baths.copC
      field_simp [hc.ne', hh.ne', hg.ne']
      ring
    _ ≤ -p.work + 2 * δ := by
      linarith only [h.first_law]

theorem engine_work (h : Estimates r p a δ)
    (ha : 0 ≤ a) (hb : p.boundary ≤ 0) :
    a * p.work ≤ (1 - a) * p.total + (1 + a) * δ := by
  have hu := (abs_le.mp h.acoustic).2
  unfold Powers.workResidual at hu
  have hw : p.work ≤ |p.drive| - p.total + δ := by
    linarith only [hu, hb, le_abs_self p.drive]
  have hm := mul_le_mul_of_nonneg_left hw ha
  linarith only [hm, h.drive_le_total]

theorem refrigerator_work (h : Estimates r p a δ)
    (ha : 0 ≤ a) (hb : p.boundary = 0) :
    a * (-p.work) ≤ (1 + a) * p.total + (1 + a) * δ := by
  have hl := (abs_le.mp h.acoustic).1
  unfold Powers.workResidual at hl
  have hw : -p.work ≤ |p.drive| + p.total + δ := by
    linarith only [hl, hb, neg_le_abs p.drive]
  have hm := mul_le_mul_of_nonneg_left hw ha
  linarith only [hm, h.drive_le_total]

/-- A uniform bound for the error coefficient, even when `a`
varies with the small-amplitude parameter. -/
theorem engine_comparison (h : Estimates r p a δ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : p.boundary ≤ 0) :
    Comparison p.work (r.etaC * p.hotHeat)
      (engineCeiling r a) (4 / r.ratio) δ := by
  have hd := mul_nonneg r.ratio_pos.le h.total_nonneg
  have hr := r.ratio_pos
  have hden : r.ratio ≤ 1 - r.etaC * a := by
    have hm := mul_le_mul_of_nonneg_left ha1 r.etaC_pos.le
    unfold Baths.etaC at hm ⊢
    linarith only [hm]
  have hl : 0 < 1 - r.etaC * a := hr.trans_le hden
  have hw := mul_le_mul_of_nonneg_left
    (h.engine_work ha hb) hr.le
  have hs := mul_le_mul_of_nonneg_left
    h.engine_entropy (sub_nonneg.mpr ha1)
  have hmain :
      (1 - r.etaC * a) * p.work ≤
        (1 - a) * (r.etaC * p.hotHeat) +
        (2 * (1 - a) + r.ratio * (1 + a)) * δ := by
    unfold Baths.etaC at hs ⊢
    linarith only [hw, hs]
  have hc : 2 * (1 - a) + r.ratio * (1 + a) ≤ 4 := by
    have hm := mul_le_mul_of_nonneg_right r.ratio_lt_one.le
      (show 0 ≤ 1 + a by linarith)
    linarith only [hm, ha]
  have hfour : 4 ≤ (1 - r.etaC * a) * (4 / r.ratio) := by
    calc
      (4 : ℝ) = r.ratio * (4 / r.ratio) := by
        field_simp [hr.ne']
      _ ≤ (1 - r.etaC * a) * (4 / r.ratio) :=
        mul_le_mul_of_nonneg_right hden (by positivity)
  have hcancel :
      (1 - r.etaC * a) * engineCeiling r a = 1 - a := by
    unfold engineCeiling
    rw [mul_comm, div_mul_cancel₀ _ hl.ne']
  constructor
  · linarith only [h.engine_entropy, hd]
  · apply le_of_mul_le_mul_left _ hl
    calc
      (1 - r.etaC * a) * p.work ≤
          (1 - a) * (r.etaC * p.hotHeat) +
          (2 * (1 - a) + r.ratio * (1 + a)) * δ := hmain
      _ ≤ (1 - a) * (r.etaC * p.hotHeat) +
            ((1 - r.etaC * a) * (4 / r.ratio)) * δ :=
        add_le_add_right
          (mul_le_mul_of_nonneg_right (hc.trans hfour) h.error_nonneg) _
      _ = (1 - r.etaC * a) *
            (engineCeiling r a * (r.etaC * p.hotHeat) +
             4 / r.ratio * δ) := by
        rw [mul_add, ← mul_assoc (1 - r.etaC * a)
          (engineCeiling r a), hcancel]
        ring

theorem refrigerator_comparison (h : Estimates r p a δ)
    (ha : 0 ≤ a) (hb : p.boundary = 0) :
    Comparison ((-p.coldHeat) / r.copC) (-p.work)
      (refrigeratorCeiling a) 3 δ := by
  have hl : 0 < 1 + a := by linarith
  have hs := mul_le_mul_of_nonneg_left h.refrigerator_entropy hl.le
  have hw := h.refrigerator_work ha hb
  have hcancel : (1 + a) * refrigeratorCeiling a = 1 := by
    unfold refrigeratorCeiling
    rw [mul_comm, div_mul_cancel₀ _ hl.ne']
  constructor
  · linarith only [h.refrigerator_entropy, h.total_nonneg]
  · apply le_of_mul_le_mul_left _ hl
    rw [mul_add, ← mul_assoc (1 + a) (refrigeratorCeiling a),
      hcancel, one_mul]
    linarith only [hs, hw]

theorem engine_finite_error (h : Estimates r p a δ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : p.boundary ≤ 0)
    (hq : 0 < p.hotHeat) :
    p.etaII r ≤ engineCeiling r a +
      (4 / r.ratio) * δ / (r.etaC * p.hotHeat) := by
  rw [p.etaII_eq]
  exact (h.engine_comparison ha ha1 hb).ratio_bound
    (mul_pos r.etaC_pos hq)

theorem refrigerator_finite_error (h : Estimates r p a δ)
    (ha : 0 ≤ a) (hb : p.boundary = 0) (hw : 0 < -p.work) :
    p.copII r ≤ refrigeratorCeiling a + 3 * δ / (-p.work) := by
  rw [p.copII_eq]
  exact (h.refrigerator_comparison ha hb).ratio_bound hw

end Estimates

/-- Exact prime-mover part of equation global_3d. -/
theorem global_engine {r : Baths} {p : Powers} {cmin tau : ℝ}
    (h : Estimates r p (globalLoss cmin tau) 0)
    (hc : 0 ≤ cmin) (ha : globalLoss cmin tau < 1)
    (hb : p.boundary ≤ 0) (hw : 0 < p.work) :
    p.work / p.hotHeat / r.etaC ≤
      (1 - 2 * cmin * Real.sqrt tau) /
        (1 - r.etaC * (2 * cmin * Real.sqrt tau)) := by
  change p.etaII r ≤ engineCeiling r (globalLoss cmin tau)
  rw [p.etaII_eq]
  exact (h.engine_comparison (globalLoss_nonneg hc) ha.le hb).exact hw

/-- Exact refrigerator part of equation global_3d. -/
theorem global_refrigerator {r : Baths} {p : Powers} {cmin tau : ℝ}
    (h : Estimates r p (globalLoss cmin tau) 0)
    (hc : 0 ≤ cmin) (hb : p.boundary = 0)
    (hq : 0 < -p.coldHeat) :
    (-p.coldHeat) / (-p.work) / r.copC ≤
      1 / (1 + 2 * cmin * Real.sqrt tau) := by
  change p.copII r ≤ refrigeratorCeiling (globalLoss cmin tau)
  rw [p.copII_eq]
  exact (h.refrigerator_comparison (globalLoss_nonneg hc) hb).exact
    (div_pos hq r.copC_pos)

/-! ## The uniform small-amplitude statement -/

/-- A one-sided upper bound with a uniform O(ε²) allowance as ε → 0⁺. -/
def UpperToSecondOrder (f ceiling : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≤ ceiling ε + K * ε ^ 2

theorem comparison_second_order
    {x y z : ℝ → ℝ} {K B m : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hm : 0 < m)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Comparison (x ε) (y ε) (z ε) K (B * ε ^ 4) ∧
      m * ε ^ 2 ≤ x ε) :
    UpperToSecondOrder (fun ε => x ε / y ε) z := by
  have hcont : Continuous (fun ε : ℝ => 4 * B * ε ^ 2) := by
    fun_prop
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 4 * B * ε ^ 2 < m := by
    have h0 : 4 * B * (0 : ℝ) ^ 2 < m := by simpa using hm
    have hnh : ∀ᶠ ε in 𝓝 (0 : ℝ), 4 * B * ε ^ 2 < m :=
      hcont.continuousAt.eventually (gt_mem_nhds h0)
    exact hnh.filter_mono nhdsWithin_le_nhds
  refine ⟨2 * K * B / m, by positivity, ?_⟩
  filter_upwards [h, hsmall, self_mem_nhdsWithin] with ε he hs hε
  have hep : 0 < ε := hε
  have hscale := mul_le_mul_of_nonneg_right hs.le (sq_nonneg ε)
  have hden : m * ε ^ 2 ≤ 2 * y ε := by
    linarith only [he.1.coarse, he.2, hscale]
  have hy : 0 < y ε := by
    have hp : 0 < m * ε ^ 2 := by positivity
    linarith only [hp, hden]
  have herr :
      K * (B * ε ^ 4) ≤ (2 * K * B / m * ε ^ 2) * y ε := by
    calc
      K * (B * ε ^ 4) =
          (K * B * ε ^ 2 / m) * (m * ε ^ 2) := by
        field_simp [hm.ne']
      _ ≤ (K * B * ε ^ 2 / m) * (2 * y ε) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      _ = (2 * K * B / m * ε ^ 2) * y ε := by ring
  apply (div_le_iff₀ hy).2
  rw [add_mul]
  exact he.1.fine.trans (add_le_add_right herr _)

theorem global_engine_asymptotic (r : Baths)
    (p : ℝ → Powers) (a : ℝ → ℝ) {B c₀ : ℝ}
    (hB : 0 ≤ B) (hc₀ : 0 < c₀)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Estimates r (p ε) (a ε) (B * ε ^ 4) ∧
      0 ≤ a ε ∧ a ε < 1 ∧ (p ε).boundary ≤ 0 ∧
      c₀ * ε ^ 2 ≤ (p ε).work) :
    UpperToSecondOrder (fun ε => (p ε).etaII r)
      (fun ε => (1 - a ε) / (1 - r.etaC * a ε)) := by
  have heq :
      (fun ε => (p ε).etaII r) =
        (fun ε => (p ε).work / (r.etaC * (p ε).hotHeat)) := by
    funext ε
    exact (p ε).etaII_eq r
  rw [heq]
  apply comparison_second_order
    (x := fun ε => (p ε).work)
    (y := fun ε => r.etaC * (p ε).hotHeat)
    (K := 4 / r.ratio) (B := B) (m := c₀)
    (div_nonneg (by norm_num) r.ratio_pos.le) hB hc₀
  filter_upwards [h] with ε he
  obtain ⟨hs, ha, ha1, hb, hw⟩ := he
  exact ⟨hs.engine_comparison ha ha1.le hb, hw⟩

theorem global_refrigerator_asymptotic (r : Baths)
    (p : ℝ → Powers) (a : ℝ → ℝ) {B c₀ : ℝ}
    (hB : 0 ≤ B) (hc₀ : 0 < c₀)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Estimates r (p ε) (a ε) (B * ε ^ 4) ∧
      0 ≤ a ε ∧ (p ε).boundary = 0 ∧
      c₀ * ε ^ 2 ≤ -(p ε).coldHeat) :
    UpperToSecondOrder (fun ε => (p ε).copII r)
      (fun ε => 1 / (1 + a ε)) := by
  have heq :
      (fun ε => (p ε).copII r) =
        (fun ε => ((-(p ε).coldHeat) / r.copC) / (-(p ε).work)) := by
    funext ε
    exact (p ε).copII_eq r
  rw [heq]
  apply comparison_second_order
    (x := fun ε => (-(p ε).coldHeat) / r.copC)
    (y := fun ε => -(p ε).work)
    (K := 3) (B := B) (m := c₀ / r.copC)
    (by norm_num) hB (div_pos hc₀ r.copC_pos)
  filter_upwards [h] with ε he
  obtain ⟨hs, ha, hb, hq⟩ := he
  refine ⟨hs.refrigerator_comparison ha hb, ?_⟩
  calc
    c₀ / r.copC * ε ^ 2 = c₀ * ε ^ 2 / r.copC := by ring
    _ ≤ (-(p ε).coldHeat) / r.copC :=
      div_le_div_of_nonneg_right hq r.copC_pos.le

/-! ## Interval primitives and a logarithmic FTC

The primitive is specified by its increments on every subinterval.
This formulation allows the representative derivative to be changed
on a null set. Global continuity of the representative can be obtained
by constant extension at both endpoints.
-/

namespace Interval

theorem integrable_subinterval {f : ℝ → ℝ} {a b u v : ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    IntervalIntegrable f volume u v := by
  constructor
  · exact hf.1.mono_set (Ioc_subset_Ioc hu hv)
  · simp [Ioc_eq_empty_of_le huv]

theorem integral_le_ae {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b)
    (h : ∀ᵐ x ∂volume, x ∈ Ioc a b → f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab]
  apply integral_mono_ae hf.1 hg.1
  filter_upwards [ae_restrict_of_ae h,
    ae_restrict_mem measurableSet_Ioc] with x hx hmem
  exact hx hmem

theorem integral_nonneg_ae {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (h : ∀ᵐ x ∂volume, x ∈ Ioc a b → 0 ≤ f x) :
    0 ≤ ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae h,
    ae_restrict_mem measurableSet_Ioc] with x hx hmem
  exact hx hmem

theorem integral_le_on {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Icc a b, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  apply integral_le_ae hab hf hg
  exact Eventually.of_forall fun x hx => h x ⟨hx.1.le, hx.2⟩

theorem abs_integral_le {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Icc a b, |f x| ≤ g x) :
    |∫ x in a..b, f x| ≤ ∫ x in a..b, g x := by
  apply abs_le.mpr
  constructor
  · rw [← intervalIntegral.integral_neg]
    exact integral_le_on hab hg.neg hf
      (fun x hx => (abs_le.mp (h x hx)).1)
  · exact integral_le_on hab hf hg
      (fun x hx => (abs_le.mp (h x hx)).2)

/-- A finite subdivision principle with a prescribed maximum mesh. -/
theorem chain_of_small_intervals {a b δ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ)
    (P : ℝ → ℝ → Prop)
    (small : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      v - u < δ → P u v)
    (join : ∀ u v w : ℝ, a ≤ u → u ≤ v → v ≤ w → w ≤ b →
      P u v → P v w → P u w) :
    P a b := by
  have hd : 0 < δ / 2 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (δ / 2))
  have hlen := (div_lt_iff₀ hd).mp hn
  have aux :
      ∀ m : ℕ, ∀ u : ℝ, a ≤ u → u ≤ b →
        b - u ≤ (m : ℝ) * (δ / 2) → P u b := by
    intro m
    induction m with
    | zero =>
        intro u hu hub ht
        norm_num at ht
        exact small u b hu hub le_rfl (by linarith)
    | succ m ih =>
        intro u hu hub ht
        rw [Nat.cast_succ] at ht
        by_cases hs : b - u < δ
        · exact small u b hu hub le_rfl hs
        · let v : ℝ := u + δ / 2
          have huv : u ≤ v := by
            dsimp [v]
            linarith
          have hvb : v ≤ b := by
            dsimp [v]
            linarith
          have hsmall : P u v :=
            small u v hu huv hvb (by dsimp [v]; linarith)
          have hrest : P v b := by
            apply ih v (hu.trans huv) hvb
            dsimp [v]
            linarith
          exact join u v b hu huv hvb le_rfl hsmall hrest
  exact aux n a le_rfl hab hlen.le

theorem log_increment_upper {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y - Real.log x ≤ (y - x) * x⁻¹ := by
  rw [← Real.log_div hy.ne' hx.ne']
  calc
    Real.log (y / x) ≤ y / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hy hx)
    _ = (y - x) * x⁻¹ := by
      field_simp [hx.ne']

theorem log_increment_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) * y⁻¹ ≤ Real.log y - Real.log x := by
  linarith only [log_increment_upper hy hx]

end Interval

structure PrimitiveOn (f d : ℝ → ℝ) (a b : ℝ) : Prop where
  ordered : a ≤ b
  continuous : Continuous f
  integrable : IntervalIntegrable d volume a b
  increment :
    ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      (∫ x in u..v, d x) = f v - f u

namespace PrimitiveOn

variable {f d : ℝ → ℝ} {a b : ℝ}

theorem of_hasDerivAt
    (hab : a ≤ b) (hc : Continuous f)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (hi : IntervalIntegrable d volume a b) :
    PrimitiveOn f d a b := by
  refine ⟨hab, hc, hi, ?_⟩
  intro u v hu huv hv
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [uIcc_of_le huv] at hx
    exact hd x ⟨hu.trans hx.1, hx.2.trans hv⟩
  · exact Interval.integrable_subinterval hi hu huv hv

theorem restrict (p : PrimitiveOn f d a b)
    {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    PrimitiveOn f d u v := by
  refine ⟨huv, p.continuous,
    Interval.integrable_subinterval p.integrable hu huv hv, ?_⟩
  intro x y hx hxy hy
  exact p.increment x y (hu.trans hx) hxy (hy.trans hv)

theorem sub_const (p : PrimitiveOn f d a b) (c : ℝ) :
    PrimitiveOn (fun x => f x - c) d a b := by
  refine ⟨p.ordered, p.continuous.sub continuous_const, p.integrable, ?_⟩
  intro u v hu huv hv
  rw [p.increment u v hu huv hv]
  ring

theorem const_sub (p : PrimitiveOn f d a b) (c : ℝ) :
    PrimitiveOn (fun x => c - f x) (fun x => -d x) a b := by
  refine ⟨p.ordered, continuous_const.sub p.continuous,
    p.integrable.neg, ?_⟩
  intro u v hu huv hv
  rw [intervalIntegral.integral_neg, p.increment u v hu huv hv]
  ring

theorem full_increment (p : PrimitiveOn f d a b) :
    (∫ x in a..b, d x) = f b - f a :=
  p.increment a b le_rfl p.ordered le_rfl

theorem quotient_integrable (p : PrimitiveOn f d a b)
    (hf : ∀ x ∈ Icc a b, 0 < f x) :
    IntervalIntegrable (fun x => d x / f x) volume a b := by
  have hw : ContinuousOn (fun x => (f x)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le p.ordered]
    exact p.continuous.continuousOn.inv₀
      (fun x hx => (hf x hx).ne')
  simpa only [div_eq_mul_inv] using
    p.integrable.mul_continuousOn hw

/-- Classical log derivative and FTC for a differentiable representative. -/
theorem log_integral_of_hasDerivAt (p : PrimitiveOn f d a b)
    (hf : ∀ x ∈ Icc a b, 0 < f x)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (d x) x) :
    (∫ x in a..b, d x / f x) = Real.log (f b) - Real.log (f a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [uIcc_of_le p.ordered] at hx
    exact (hd x hx).log (hf x hx).ne'
  · exact p.quotient_integrable hf

/-- On a short interval, replacing the reciprocal temperature or
reciprocal heat flux by its value at either endpoint costs at most
the reciprocal oscillation times the integral of the absolute derivative. -/
theorem reciprocal_error (p : PrimitiveOn f d a b)
    (hf : ∀ x ∈ Icc a b, 0 < f x)
    {u v z ε : ℝ}
    (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b)
    (hosc : ∀ x ∈ Icc u v, |(f z)⁻¹ - (f x)⁻¹| ≤ ε) :
    |(f v - f u) * (f z)⁻¹ - (∫ x in u..v, d x / f x)| ≤
      ε * (∫ x in u..v, |d x|) := by
  have hd := Interval.integrable_subinterval p.integrable hu huv hv
  have hq := Interval.integrable_subinterval
    (p.quotient_integrable hf) hu huv hv
  have ha : IntervalIntegrable (fun x => |d x|) volume u v := by
    simpa only [Real.norm_eq_abs] using hd.norm
  rw [← p.increment u v hu huv hv,
      ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub (hd.mul_const _) hq,
      ← intervalIntegral.integral_const_mul]
  apply Interval.abs_integral_le huv
    ((hd.mul_const _).sub hq) (ha.const_mul _)
  intro x hx
  have he :
      d x * (f z)⁻¹ - d x / f x =
        ((f z)⁻¹ - (f x)⁻¹) * d x := by
    rw [div_eq_mul_inv]
    ring
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_right (hosc x hx) (abs_nonneg _)

/-- A logarithmic FTC derived directly from the integral increments.
No pointwise differentiability at the endpoints or at corners is needed. -/
theorem log_integral (p : PrimitiveOn f d a b)
    (hf : ∀ x ∈ Icc a b, 0 < f x) :
    (∫ x in a..b, d x / f x) = Real.log (f b) - Real.log (f a) := by
  let w : ℝ → ℝ := fun x => (f x)⁻¹
  have hw : ContinuousOn w (Icc a b) :=
    p.continuous.continuousOn.inv₀ (fun x hx => (hf x hx).ne')
  have hucont :=
    isCompact_Icc.uniformContinuousOn_of_continuous hw
  have hiq := p.quotient_integrable hf
  have hia : IntervalIntegrable (fun x => |d x|) volume a b := by
    simpa only [Real.norm_eq_abs] using p.integrable.norm
  have hbound :
      ∀ ε : ℝ, 0 < ε →
        |(Real.log (f b) - Real.log (f a)) -
          (∫ x in a..b, d x / f x)| ≤
          ε * (∫ x in a..b, |d x|) := by
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ :=
      Metric.uniformContinuousOn_iff.mp hucont ε hε
    let P : ℝ → ℝ → Prop := fun u v =>
      |(Real.log (f v) - Real.log (f u)) -
        (∫ x in u..v, d x / f x)| ≤
        ε * (∫ x in u..v, |d x|)
    apply Interval.chain_of_small_intervals p.ordered hδ P
    · intro u v hu huv hv hlen
      have hu' : u ∈ Icc a b := ⟨hu, huv.trans hv⟩
      have hv' : v ∈ Icc a b := ⟨hu.trans huv, hv⟩
      have hnear :
          ∀ z ∈ Icc u v, ∀ x ∈ Icc u v,
            |(f z)⁻¹ - (f x)⁻¹| ≤ ε := by
        intro z hz x hx
        have hz' : z ∈ Icc a b := ⟨hu.trans hz.1, hz.2.trans hv⟩
        have hx' : x ∈ Icc a b := ⟨hu.trans hx.1, hx.2.trans hv⟩
        have hdist : dist z x < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith only [hz.1, hz.2, hx.1, hx.2, hlen]
        have hc : dist (w z) (w x) < ε :=
          hclose z hz' x hx' hdist
        rw [Real.dist_eq] at hc
        exact hc.le
      have hleft := p.reciprocal_error hf hu huv hv
        (hnear u ⟨le_rfl, huv⟩)
      have hright := p.reciprocal_error hf hu huv hv
        (hnear v ⟨huv, le_rfl⟩)
      have hlogu := Interval.log_increment_upper (hf u hu') (hf v hv')
      have hlogl := Interval.log_increment_lower (hf u hu') (hf v hv')
      change |(Real.log (f v) - Real.log (f u)) -
        (∫ x in u..v, d x / f x)| ≤
        ε * (∫ x in u..v, |d x|)
      apply abs_le.mpr
      constructor
      · linarith only [(abs_le.mp hright).1, hlogl]
      · linarith only [(abs_le.mp hleft).2, hlogu]
    · intro u v t hu huv hvt ht huvP hvtP
      have hq₁ := Interval.integrable_subinterval hiq hu huv (hvt.trans ht)
      have hq₂ := Interval.integrable_subinterval hiq (hu.trans huv) hvt ht
      have ha₁ := Interval.integrable_subinterval hia hu huv (hvt.trans ht)
      have ha₂ := Interval.integrable_subinterval hia (hu.trans huv) hvt ht
      change |(Real.log (f t) - Real.log (f u)) -
        (∫ x in u..t, d x / f x)| ≤
        ε * (∫ x in u..t, |d x|)
      rw [← intervalIntegral.integral_add_adjacent_intervals hq₁ hq₂,
          ← intervalIntegral.integral_add_adjacent_intervals ha₁ ha₂,
          mul_add]
      have he :
          Real.log (f t) - Real.log (f u) -
            ((∫ x in u..v, d x / f x) + (∫ x in v..t, d x / f x)) =
          (Real.log (f v) - Real.log (f u) -
            (∫ x in u..v, d x / f x)) +
          (Real.log (f t) - Real.log (f v) -
            (∫ x in v..t, d x / f x)) := by ring
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add huvP hvtP)
  by_contra hne
  let D : ℝ :=
    |(Real.log (f b) - Real.log (f a)) -
      (∫ x in a..b, d x / f x)|
  let M : ℝ := ∫ x in a..b, |d x|
  have hD : 0 < D :=
    abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hM : 0 < |M| + 1 := by positivity
  have he : 0 < D / (|M| + 1) := div_pos hD hM
  have hstrict : D / (|M| + 1) * M < D := by
    calc
      D / (|M| + 1) * M <
          D / (|M| + 1) * (|M| + 1) :=
        mul_lt_mul_of_pos_left (by linarith [le_abs_self M]) he
      _ = D := div_mul_cancel₀ _ hM.ne'
  exact (not_le.mpr hstrict) (hbound _ he)

end PrimitiveOn

/-! ## Sign propagation and integrated differential inequalities -/

namespace PrimitiveOn

variable {f d k : ℝ → ℝ} {a b : ℝ}

theorem log_upper (p : PrimitiveOn f d a b)
    (hf : ∀ x ∈ Icc a b, 0 < f x)
    (hk : IntervalIntegrable k volume a b)
    (hd : ∀ᵐ x ∂volume, x ∈ Ioc a b → d x ≤ k x * f x) :
    Real.log (f b) - Real.log (f a) ≤ ∫ x in a..b, k x := by
  rw [← p.log_integral hf]
  apply Interval.integral_le_ae p.ordered (p.quotient_integrable hf) hk
  filter_upwards [hd] with x hx
  intro hmem
  exact (div_le_iff₀ (hf x ⟨hmem.1.le, hmem.2⟩)).2 (hx hmem)

theorem log_lower (p : PrimitiveOn f d a b)
    (hf : ∀ x ∈ Icc a b, 0 < f x)
    (hk : IntervalIntegrable k volume a b)
    (hd : ∀ᵐ x ∂volume, x ∈ Ioc a b → k x * f x ≤ d x) :
    (∫ x in a..b, k x) ≤ Real.log (f b) - Real.log (f a) := by
  rw [← p.log_integral hf]
  apply Interval.integral_le_ae p.ordered hk (p.quotient_integrable hf)
  filter_upwards [hd] with x hx
  intro hmem
  exact (le_div_iff₀ (hf x ⟨hmem.1.le, hmem.2⟩)).2 (hx hmem)

theorem exp_upper (p : PrimitiveOn f d a b)
    (hf : ∀ x ∈ Icc a b, 0 < f x)
    (hk : IntervalIntegrable k volume a b)
    (hd : ∀ᵐ x ∂volume, x ∈ Ioc a b → d x ≤ k x * f x) :
    f b ≤ Real.exp (∫ x in a..b, k x) * f a := by
  have h := p.log_upper hf hk hd
  have hfa := hf a ⟨le_rfl, p.ordered⟩
  have hfb := hf b ⟨p.ordered, le_rfl⟩
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_sub, Real.exp_log hfb, Real.exp_log hfa] at he
  exact (div_le_iff₀ hfa).mp he

theorem exp_lower (p : PrimitiveOn f d a b)
    (hf : ∀ x ∈ Icc a b, 0 < f x)
    (hk : IntervalIntegrable k volume a b)
    (hd : ∀ᵐ x ∂volume, x ∈ Ioc a b → k x * f x ≤ d x) :
    Real.exp (∫ x in a..b, k x) * f a ≤ f b := by
  have h := p.log_lower hf hk hd
  have hfa := hf a ⟨le_rfl, p.ordered⟩
  have hfb := hf b ⟨p.ordered, le_rfl⟩
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_sub, Real.exp_log hfb, Real.exp_log hfa] at he
  exact (le_div_iff₀ hfa).mp he

/-- A positive terminal value and the upper differential inequality
force a positive value at every earlier section. The proof uses a
last crossing of a strictly positive level, so there is no division
by a possibly vanishing flux. -/
theorem positive_backwards (p : PrimitiveOn f d a b)
    (hfb : 0 < f b)
    (hk : IntervalIntegrable k volume a b)
    (hk0 : ∀ᵐ x ∂volume, x ∈ Ioc a b → 0 ≤ k x)
    (hd : ∀ᵐ x ∂volume, x ∈ Ioc a b → d x ≤ k x * f x) :
    ∀ x ∈ Icc a b, 0 < f x := by
  let K : ℝ := ∫ x in a..b, k x
  let z : ℝ := min (f b) (f b / Real.exp K) / 2
  have hexp := Real.exp_pos K
  have hz : 0 < z := by
    unfold z
    exact div_pos (lt_min hfb (div_pos hfb hexp)) (by norm_num)
  have hzb : z < f b := by
    have h := min_le_left (f b) (f b / Real.exp K)
    unfold z at hz ⊢
    linarith
  have hzK : z < f b / Real.exp K := by
    have h := min_le_right (f b) (f b / Real.exp K)
    unfold z at hz ⊢
    linarith
  intro x hx
  by_contra hn
  have hfx : f x ≤ 0 := le_of_not_gt hn
  let S : Set ℝ := Icc a b ∩ {t | f t = z}
  have hclosed : IsClosed {t : ℝ | f t = z} :=
    isClosed_eq p.continuous continuous_const
  have hcompact : IsCompact S :=
    isCompact_Icc.inter_right hclosed
  have hne : S.Nonempty := by
    have hm : z ∈ Icc (f x) (f b) :=
      ⟨hfx.trans hz.le, hzb.le⟩
    obtain ⟨t, ht, htz⟩ :=
      intermediate_value_Icc hx.2 p.continuous.continuousOn hm
    exact ⟨t, ⟨hx.1.trans ht.1, ht.2⟩, htz⟩
  obtain ⟨u, hu, hmax⟩ :=
    hcompact.exists_isMaxOn hne continuousOn_id
  have hua : a ≤ u := hu.1.1
  have hub : u ≤ b := hu.1.2
  have huz : f u = z := hu.2
  have hpos : ∀ t ∈ Icc u b, 0 < f t := by
    intro t ht
    by_contra hnt
    have hft : f t ≤ 0 := le_of_not_gt hnt
    have hut : u < t := by
      rcases ht.1.eq_or_lt with he | he
      · subst t
        linarith only [hft, huz, hz]
      · exact he
    have hm : z ∈ Icc (f t) (f b) :=
      ⟨hft.trans hz.le, hzb.le⟩
    obtain ⟨y, hy, hyz⟩ :=
      intermediate_value_Icc ht.2 p.continuous.continuousOn hm
    have hyS : y ∈ S :=
      ⟨⟨hua.trans (ht.1.trans hy.1), hy.2⟩, hyz⟩
    have hyu : y ≤ u := hmax hyS
    exact (not_lt_of_ge hyu) (hut.trans_le hy.1)
  have hk₁ := Interval.integrable_subinterval hk le_rfl hua hub
  have hk₂ := Interval.integrable_subinterval hk hua hub le_rfl
  have hd₂ : ∀ᵐ t ∂volume, t ∈ Ioc u b → d t ≤ k t * f t := by
    filter_upwards [hd] with t hdt
    intro ht
    exact hdt ⟨lt_of_le_of_lt hua ht.1, ht.2⟩
  have hleft : 0 ≤ ∫ t in a..u, k t := by
    apply Interval.integral_nonneg_ae hua
    filter_upwards [hk0] with t hkt
    intro ht
    exact hkt ⟨ht.1, ht.2.trans hub⟩
  have hK : (∫ t in u..b, k t) ≤ K := by
    unfold K
    rw [← intervalIntegral.integral_add_adjacent_intervals hk₁ hk₂]
    exact le_add_of_nonneg_left hleft
  have hflux := (p.restrict hua hub le_rfl).exp_upper hpos hk₂ hd₂
  have he : Real.exp (∫ t in u..b, k t) ≤ Real.exp K :=
    Real.exp_le_exp.mpr hK
  have hbound : f b ≤ Real.exp K * z := by
    rw [huz] at hflux
    exact hflux.trans (mul_le_mul_of_nonneg_right he hz.le)
  have hcontr : f b / Real.exp K ≤ z := by
    apply (div_le_iff₀ hexp).2
    rw [mul_comm]
    exact hbound
  exact (not_le.mpr hzK) hcontr

/-- On a positive component the lower differential inequality makes
the flux nondecreasing. A first crossing rules out loss of positivity. -/
theorem positive_forwards (p : PrimitiveOn f d a b)
    (hfa : 0 < f a)
    (hk0 : ∀ᵐ x ∂volume, x ∈ Ioc a b → 0 ≤ k x)
    (hd : ∀ᵐ x ∂volume, x ∈ Ioc a b → k x * f x ≤ d x) :
    ∀ x ∈ Icc a b, 0 < f x := by
  let z : ℝ := f a / 2
  have hz : 0 < z := by unfold z; linarith
  have hza : z < f a := by unfold z; linarith
  intro x hx
  by_contra hn
  have hfx : f x ≤ 0 := le_of_not_gt hn
  let S : Set ℝ := Icc a b ∩ {t | f t = z}
  have hclosed : IsClosed {t : ℝ | f t = z} :=
    isClosed_eq p.continuous continuous_const
  have hcompact : IsCompact S :=
    isCompact_Icc.inter_right hclosed
  have hne : S.Nonempty := by
    have hm : z ∈ Icc (f x) (f a) :=
      ⟨hfx.trans hz.le, hza.le⟩
    obtain ⟨t, ht, htz⟩ :=
      intermediate_value_Icc' hx.1 p.continuous.continuousOn hm
    exact ⟨t, ⟨ht.1, ht.2.trans hx.2⟩, htz⟩
  obtain ⟨u, hu, hmin⟩ :=
    hcompact.exists_isMinOn hne continuousOn_id
  have hua : a ≤ u := hu.1.1
  have hub : u ≤ b := hu.1.2
  have huz : f u = z := hu.2
  have hpos : ∀ t ∈ Icc a u, 0 < f t := by
    intro t ht
    by_contra hnt
    have hft : f t ≤ 0 := le_of_not_gt hnt
    have htu : t < u := by
      rcases ht.2.eq_or_lt with he | he
      · subst t
        linarith only [hft, huz, hz]
      · exact he
    have hm : z ∈ Icc (f t) (f a) :=
      ⟨hft.trans hz.le, hza.le⟩
    obtain ⟨y, hy, hyz⟩ :=
      intermediate_value_Icc' ht.1 p.continuous.continuousOn hm
    have hyS : y ∈ S :=
      ⟨⟨hy.1, hy.2.trans (ht.2.trans hub)⟩, hyz⟩
    have huy : u ≤ y := hmin hyS
    exact (not_lt_of_ge huy) (hy.2.trans_lt htu)
  have hder : 0 ≤ ∫ t in a..u, d t := by
    apply Interval.integral_nonneg_ae hua
    filter_upwards [hd, hk0] with t hdt hkt
    intro ht
    have ht' : t ∈ Ioc a b := ⟨ht.1, ht.2.trans hub⟩
    have hp := hpos t ⟨ht.1.le, ht.2⟩
    exact (mul_nonneg (hkt ht') hp.le).trans (hdt ht')
  rw [p.increment a u le_rfl hua hub, huz] at hder
  linarith only [hder, hza]

theorem upper_from_terminal (p : PrimitiveOn f d a b)
    (hfb : 0 < f b)
    (hk : IntervalIntegrable k volume a b)
    (hk0 : ∀ᵐ x ∂volume, x ∈ Ioc a b → 0 ≤ k x)
    (hd : ∀ᵐ x ∂volume, x ∈ Ioc a b → d x ≤ k x * f x) :
    (∀ x ∈ Icc a b, 0 < f x) ∧
      f b ≤ Real.exp (∫ x in a..b, k x) * f a := by
  have hp := p.positive_backwards hfb hk hk0 hd
  exact ⟨hp, p.exp_upper hp hk hd⟩

theorem lower_from_initial (p : PrimitiveOn f d a b)
    (hfa : 0 < f a)
    (hk : IntervalIntegrable k volume a b)
    (hk0 : ∀ᵐ x ∂volume, x ∈ Ioc a b → 0 ≤ k x)
    (hd : ∀ᵐ x ∂volume, x ∈ Ioc a b → k x * f x ≤ d x) :
    (∀ x ∈ Icc a b, 0 < f x) ∧
      Real.exp (∫ x in a..b, k x) * f a ≤ f b := by
  have hp := p.positive_forwards hfa hk0 hd
  exact ⟨hp, p.exp_lower hp hk hd⟩

end PrimitiveOn

/-! ## Rott transverse data and the unscaled loss estimate

`V` is a real Hilbert-space representation of transverse complex
gradient fields. The thermal gradient in the entropy test includes
the quarter-cycle phase rotation. This preserves its norm.

`entropyTest` is the real weak transverse entropy equation tested
against the axial velocity after multiplication by the inverse
frequency and the phase rotation. The axial advection pairing is
purely imaginary before taking the real part. In particular the test
retains its content when the axial temperature derivative vanishes.
-/

def rottRate (frequency prandtl gamma soundSpeed : ℝ) : ℝ :=
  2 * frequency * Real.sqrt (prandtl * (gamma - 1)) / soundSpeed

structure Slice (V : Type*) where
  prandtl : ℝ
  soundSpeed : ℝ
  viscosity : ℝ
  kappaT : ℝ
  velocityGradient : V
  rotatedThetaGradient : V
  entropyHeat : ℝ
  conductionHeat : ℝ

namespace Slice

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def dissipation (s : Slice V) : ℝ :=
  s.viscosity / 2 * ‖s.velocityGradient‖ ^ 2 +
    s.kappaT / 2 * ‖s.rotatedThetaGradient‖ ^ 2

def rate (s : Slice V) (frequency gamma : ℝ) : ℝ :=
  rottRate frequency s.prandtl gamma s.soundSpeed

structure Valid (s : Slice V) (frequency gamma : ℝ) : Prop where
  speed_pos : 0 < s.soundSpeed
  kappaT_nonneg : 0 ≤ s.kappaT
  material_nonneg : 0 ≤ s.prandtl * (gamma - 1)
  material_identity :
    s.viscosity * s.soundSpeed ^ 2 =
      s.kappaT * (s.prandtl * (gamma - 1))
  conduction_nonneg : 0 ≤ s.conductionHeat
  entropyTest :
    2 * frequency * s.entropyHeat =
      s.kappaT * ⟪s.velocityGradient, s.rotatedThetaGradient⟫_ℝ

namespace Valid

variable {s : Slice V} {frequency gamma : ℝ}

theorem rate_nonneg (h : Valid s frequency gamma)
    (hw : 0 < frequency) :
    0 ≤ s.rate frequency gamma := by
  have hc := h.speed_pos
  unfold rate rottRate
  positivity

theorem viscosity_identity (h : Valid s frequency gamma) :
    s.viscosity =
      s.kappaT *
        (Real.sqrt (s.prandtl * (gamma - 1)) / s.soundSpeed) ^ 2 := by
  rw [div_pow, Real.sq_sqrt h.material_nonneg, ← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero 2 h.speed_pos.ne')).2
  exact h.material_identity

/-- The estimate before multiplication by the axial logarithmic
gradient. This is the plateau-safe form of the Case B argument. -/
theorem unscaled_loss (h : Valid s frequency gamma)
    (hw : 0 < frequency) :
    s.rate frequency gamma * |s.entropyHeat| ≤ s.dissipation := by
  let r : ℝ :=
    Real.sqrt (s.prandtl * (gamma - 1)) / s.soundSpeed
  have hr : 0 ≤ r :=
    div_nonneg (Real.sqrt_nonneg _) h.speed_pos.le
  have hk := h.kappaT_nonneg
  have hc :
      |⟪s.velocityGradient, s.rotatedThetaGradient⟫_ℝ| ≤
        ‖s.velocityGradient‖ * ‖s.rotatedThetaGradient‖ := by
    have hi :
        ‖⟪s.velocityGradient, s.rotatedThetaGradient⟫_ℝ‖ ≤
          ‖s.velocityGradient‖ * ‖s.rotatedThetaGradient‖ :=
      norm_inner_le_norm _ _
    simpa only [Real.norm_eq_abs] using hi
  have hab :
      2 * frequency * |s.entropyHeat| =
        s.kappaT * |⟪s.velocityGradient, s.rotatedThetaGradient⟫_ℝ| := by
    calc
      2 * frequency * |s.entropyHeat| =
          |2 * frequency * s.entropyHeat| := by
        rw [abs_mul, abs_of_pos (show 0 < 2 * frequency by positivity)]
      _ = s.kappaT *
          |⟪s.velocityGradient, s.rotatedThetaGradient⟫_ℝ| := by
        rw [h.entropyTest, abs_mul, abs_of_nonneg hk]
  have hmu : s.viscosity = s.kappaT * r ^ 2 :=
    h.viscosity_identity
  calc
    s.rate frequency gamma * |s.entropyHeat| =
        r * (2 * frequency * |s.entropyHeat|) := by
      unfold rate rottRate
      dsimp [r]
      ring
    _ = r * (s.kappaT *
        |⟪s.velocityGradient, s.rotatedThetaGradient⟫_ℝ|) := by
      rw [hab]
    _ ≤ r * (s.kappaT *
        (‖s.velocityGradient‖ * ‖s.rotatedThetaGradient‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hk) hr
    _ ≤ s.dissipation := by
      unfold dissipation
      rw [hmu]
      have hs := mul_nonneg hk
        (sq_nonneg (r * ‖s.velocityGradient‖ -
          ‖s.rotatedThetaGradient‖))
      linarith only [hs]

end Valid
end Slice

/-- Scalar form of the two local flux inequalities. The same signed
acoustic balance proves both statements, including for either sign
of the entropy heat flux. -/
theorem local_cascade_inequalities
    {q c D g b d : ℝ}
    (hg : 0 ≤ g) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hloss : b * |q| ≤ D)
    (hbalance : d = -q * g - D) :
    d ≤ max (g - b) 0 * (c - q) ∧
      (g + b) * (q - c) ≤ -d := by
  have hq₁ : b * q ≤ D :=
    (mul_le_mul_of_nonneg_left (le_abs_self q) hb).trans hloss
  have hq₂ : b * (-q) ≤ D :=
    (mul_le_mul_of_nonneg_left (neg_le_abs q) hb).trans hloss
  have hmax : 0 ≤ max (g - b) 0 := le_max_right _ _
  have hle : max (g - b) 0 ≤ g + b :=
    max_le (by linarith) (by linarith)
  have hc₁ := mul_nonneg hmax hc
  have hc₂ := mul_nonneg (add_nonneg hg hb) hc
  constructor
  · by_cases hq : 0 ≤ q
    · have hm := mul_le_mul_of_nonneg_right hle hq
      linarith only [hm, hc₁, hq₁, hbalance]
    · have hn : 0 ≤ -q := neg_nonneg.mpr (le_of_not_ge hq)
      have hm := mul_le_mul_of_nonneg_right
        (le_max_left (g - b) (0 : ℝ)) hn
      linarith only [hm, hc₁, hq₂, hbalance]
  · linarith only [hc₂, hq₁, hbalance]

/-! ## Constant-enthalpy channel -/

structure Channel (V : Type*) (r : Baths) where
  length : ℝ
  frequency : ℝ
  gamma : ℝ
  enthalpy : ℝ
  temperature : ℝ → ℝ
  temperatureDerivative : ℝ → ℝ
  acousticPower : ℝ → ℝ
  powerDerivative : ℝ → ℝ
  sectionAt : ℝ → Slice V
  frequency_pos : 0 < frequency
  temperature_primitive :
    PrimitiveOn temperature temperatureDerivative 0 length
  power_primitive :
    PrimitiveOn acousticPower powerDerivative 0 length
  cold_temperature : temperature 0 = r.cold
  hot_temperature : temperature length = r.hot
  temperature_pos :
    ∀ x ∈ Icc 0 length, 0 < temperature x
  monotone_gradient :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 length → 0 ≤ temperatureDerivative x

namespace Channel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {r : Baths}

def gradient (c : Channel V r) (x : ℝ) : ℝ :=
  c.temperatureDerivative x / c.temperature x

def attenuation (c : Channel V r) (x : ℝ) : ℝ :=
  (c.sectionAt x).rate c.frequency c.gamma

def gain (c : Channel V r) (x : ℝ) : ℝ :=
  max (c.gradient x - c.attenuation x) 0

def cost (c : Channel V r) (x : ℝ) : ℝ :=
  c.gradient x + c.attenuation x

def F (c : Channel V r) (x : ℝ) : ℝ :=
  c.acousticPower x - c.enthalpy

def G (c : Channel V r) (x : ℝ) : ℝ :=
  c.enthalpy - c.acousticPower x

def gainIntegral (c : Channel V r) : ℝ :=
  ∫ x in (0 : ℝ)..c.length, c.gain x

def costIntegral (c : Channel V r) : ℝ :=
  ∫ x in (0 : ℝ)..c.length, c.cost x

def engineEfficiency (c : Channel V r) : ℝ :=
  (c.acousticPower c.length - c.acousticPower 0) / c.F c.length

def refrigeratorCOP (c : Channel V r) : ℝ :=
  c.G 0 / (c.acousticPower 0 - c.acousticPower c.length)

/-- The local energy equations prior to the cascade argument.
`enthalpy_flux` includes the steady axial conduction contribution. -/
structure Valid (c : Channel V r) : Prop where
  transverse :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length →
      (c.sectionAt x).Valid c.frequency c.gamma
  enthalpy_flux :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length →
      c.enthalpy = c.acousticPower x +
        (c.sectionAt x).entropyHeat - (c.sectionAt x).conductionHeat
  acoustic_balance :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length →
      c.powerDerivative x =
        -(c.sectionAt x).entropyHeat * c.gradient x -
          (c.sectionAt x).dissipation
  gain_integrable :
    IntervalIntegrable c.gain volume 0 c.length
  cost_integrable :
    IntervalIntegrable c.cost volume 0 c.length

/-- The finite lower bound on the essential infimum in H4.
The condition is imposed only where the gradient is positive.
At a plateau no quotient by the gradient is formed. -/
def LowerCoupling (c : Channel V r) (cmin : ℝ) : Prop :=
  ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length →
    0 < c.gradient x →
      cmin ≤ c.attenuation x / (2 * c.gradient x)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem length_nonneg (c : Channel V r) : 0 ≤ c.length :=
  c.temperature_primitive.ordered

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem F_primitive (c : Channel V r) :
    PrimitiveOn c.F c.powerDerivative 0 c.length :=
  c.power_primitive.sub_const c.enthalpy

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem G_primitive (c : Channel V r) :
    PrimitiveOn c.G (fun x => -c.powerDerivative x) 0 c.length :=
  c.power_primitive.const_sub c.enthalpy

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem gradient_nonneg (c : Channel V r) :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length → 0 ≤ c.gradient x := by
  filter_upwards [c.monotone_gradient] with x hx
  intro hmem
  exact div_nonneg (hx hmem)
    (c.temperature_pos x ⟨hmem.1.le, hmem.2⟩).le

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem gradient_integrable (c : Channel V r) :
    IntervalIntegrable c.gradient volume 0 c.length :=
  c.temperature_primitive.quotient_integrable c.temperature_pos

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem integral_gradient (c : Channel V r) :
    (∫ x in (0 : ℝ)..c.length, c.gradient x) =
      Real.log r.hot - Real.log r.cold := by
  unfold gradient
  rw [c.temperature_primitive.log_integral c.temperature_pos,
    c.cold_temperature, c.hot_temperature]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem gain_nonneg (c : Channel V r) (x : ℝ) :
    0 ≤ c.gain x :=
  le_max_right _ _

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem gainIntegral_nonneg (c : Channel V r) :
    0 ≤ c.gainIntegral := by
  apply Interval.integral_nonneg_ae c.length_nonneg
  exact Eventually.of_forall fun x _ => c.gain_nonneg x

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem F_difference (c : Channel V r) :
    c.acousticPower c.length - c.acousticPower 0 =
      c.F c.length - c.F 0 := by
  unfold F
  ring

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem G_difference (c : Channel V r) :
    c.acousticPower 0 - c.acousticPower c.length =
      c.G c.length - c.G 0 := by
  unfold G
  ring

namespace Valid

variable {c : Channel V r}

theorem attenuation_nonneg (h : Valid c) :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length → 0 ≤ c.attenuation x := by
  filter_upwards [h.transverse] with x hx
  intro hmem
  exact (hx hmem).rate_nonneg c.frequency_pos

theorem cost_nonneg (h : Valid c) :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length → 0 ≤ c.cost x := by
  filter_upwards [c.gradient_nonneg, h.attenuation_nonneg] with x hg hb
  intro hmem
  exact add_nonneg (hg hmem) (hb hmem)

theorem costIntegral_lower (h : Valid c) :
    Real.log r.hot - Real.log r.cold ≤ c.costIntegral := by
  rw [← c.integral_gradient]
  apply Interval.integral_le_ae c.length_nonneg
    c.gradient_integrable h.cost_integrable
  filter_upwards [h.attenuation_nonneg] with x hx
  intro hmem
  exact le_add_of_nonneg_right (hx hmem)

theorem costIntegral_pos (h : Valid c) :
    0 < c.costIntegral :=
  r.log_gap_pos.trans_le h.costIntegral_lower

theorem exp_cost_sub_one_pos (h : Valid c) :
    0 < Real.exp c.costIntegral - 1 := by
  apply sub_pos.mpr
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr h.costIntegral_pos

theorem flux_inequalities (h : Valid c) :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length →
      c.powerDerivative x ≤ c.gain x * c.F x ∧
      c.cost x * c.G x ≤ -c.powerDerivative x := by
  filter_upwards [h.transverse, h.enthalpy_flux, h.acoustic_balance,
    c.gradient_nonneg] with x hs he hd hg
  intro hmem
  have hsv := hs hmem
  have hF :
      c.F x = (c.sectionAt x).conductionHeat -
        (c.sectionAt x).entropyHeat := by
    unfold F
    linarith only [he hmem]
  have hG :
      c.G x = (c.sectionAt x).entropyHeat -
        (c.sectionAt x).conductionHeat := by
    unfold G
    linarith only [he hmem]
  rw [hF, hG]
  exact local_cascade_inequalities
    (hg hmem) (hsv.rate_nonneg c.frequency_pos)
    hsv.conduction_nonneg (hsv.unscaled_loss c.frequency_pos)
    (hd hmem)

theorem F_slope (h : Valid c) :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length →
      c.powerDerivative x ≤ c.gain x * c.F x := by
  filter_upwards [h.flux_inequalities] with x hx
  exact fun hmem => (hx hmem).1

theorem G_slope (h : Valid c) :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length →
      c.cost x * c.G x ≤ -c.powerDerivative x := by
  filter_upwards [h.flux_inequalities] with x hx
  exact fun hmem => (hx hmem).2

theorem engine_flux (h : Valid c) (hhot : 0 < c.F c.length) :
    (∀ x ∈ Icc 0 c.length, 0 < c.F x) ∧
    c.F c.length ≤ Real.exp c.gainIntegral * c.F 0 := by
  apply c.F_primitive.upper_from_terminal hhot h.gain_integrable
  · exact Eventually.of_forall fun x _ => c.gain_nonneg x
  · exact h.F_slope

theorem refrigerator_flux (h : Valid c) (hcold : 0 < c.G 0) :
    (∀ x ∈ Icc 0 c.length, 0 < c.G x) ∧
    Real.exp c.costIntegral * c.G 0 ≤ c.G c.length := by
  exact c.G_primitive.lower_from_initial hcold h.cost_integrable
    h.cost_nonneg h.G_slope

theorem engine_logarithmic_bound (h : Valid c)
    (hhot : 0 < c.F c.length) :
    Real.log (c.F c.length) - Real.log (c.F 0) ≤ c.gainIntegral := by
  exact c.F_primitive.log_upper (h.engine_flux hhot).1
    h.gain_integrable h.F_slope

theorem refrigerator_logarithmic_bound (h : Valid c)
    (hcold : 0 < c.G 0) :
    c.costIntegral ≤ Real.log (c.G c.length) - Real.log (c.G 0) := by
  exact c.G_primitive.log_lower (h.refrigerator_flux hcold).1
    h.cost_integrable h.G_slope

/-- The first inequality of equation casc_pm. -/
theorem engine_integral_ceiling (h : Valid c)
    (hhot : 0 < c.F c.length) :
    c.engineEfficiency ≤ 1 - Real.exp (-c.gainIntegral) := by
  have hf := (h.engine_flux hhot).2
  have he := Real.exp_pos c.gainIntegral
  have hdiv : c.F c.length / Real.exp c.gainIntegral ≤ c.F 0 := by
    apply (div_le_iff₀ he).2
    rw [mul_comm]
    exact hf
  unfold engineEfficiency
  rw [c.F_difference]
  apply (div_le_iff₀ hhot).2
  rw [Real.exp_neg]
  rw [div_eq_mul_inv] at hdiv
  linarith only [hdiv]

theorem input_work_lower (h : Valid c)
    (hcold : 0 < c.G 0) :
    c.G 0 * (Real.exp c.costIntegral - 1) ≤
      c.acousticPower 0 - c.acousticPower c.length := by
  rw [c.G_difference]
  linarith only [(h.refrigerator_flux hcold).2]

theorem input_work_pos (h : Valid c)
    (hcold : 0 < c.G 0) :
    0 < c.acousticPower 0 - c.acousticPower c.length :=
  (mul_pos hcold h.exp_cost_sub_one_pos).trans_le
    (h.input_work_lower hcold)

/-- The first inequality of equation casc_ref. -/
theorem refrigerator_integral_ceiling (h : Valid c)
    (hcold : 0 < c.G 0) :
    c.refrigeratorCOP ≤ 1 / (Real.exp c.costIntegral - 1) := by
  unfold refrigeratorCOP
  apply (div_le_div_iff₀ (h.input_work_pos hcold)
    h.exp_cost_sub_one_pos).2
  rw [one_mul]
  exact h.input_work_lower hcold

/-! ### Essential lower bound and finite-temperature powers -/

theorem attenuation_lower (h : Valid c) {cmin : ℝ}
    (hm : c.LowerCoupling cmin) :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length →
      2 * cmin * c.gradient x ≤ c.attenuation x := by
  filter_upwards [hm, c.gradient_nonneg, h.attenuation_nonneg]
    with x hx hg hb
  intro hmem
  rcases (hg hmem).eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]
    exact hb hmem
  · have hden : 0 < 2 * c.gradient x := by positivity
    have ht := (le_div_iff₀ hden).mp (hx hmem hpos)
    linarith only [ht]

theorem gain_pointwise_upper (h : Valid c) {cmin : ℝ}
    (hm : c.LowerCoupling cmin) (hm1 : 2 * cmin ≤ 1) :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length →
      c.gain x ≤ (1 - 2 * cmin) * c.gradient x := by
  filter_upwards [h.attenuation_lower hm, c.gradient_nonneg]
    with x hb hg
  intro hmem
  unfold gain
  apply max_le
  · linarith only [hb hmem]
  · exact mul_nonneg (sub_nonneg.mpr hm1) (hg hmem)

theorem cost_pointwise_lower (h : Valid c) {cmin : ℝ}
    (hm : c.LowerCoupling cmin) :
    ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length →
      (1 + 2 * cmin) * c.gradient x ≤ c.cost x := by
  filter_upwards [h.attenuation_lower hm] with x hb
  intro hmem
  unfold cost
  linarith only [hb hmem]

theorem gainIntegral_upper (h : Valid c) {cmin : ℝ}
    (hm : c.LowerCoupling cmin) (hm1 : 2 * cmin ≤ 1) :
    c.gainIntegral ≤
      (1 - 2 * cmin) * (Real.log r.hot - Real.log r.cold) := by
  rw [← c.integral_gradient, ← intervalIntegral.integral_const_mul]
  exact Interval.integral_le_ae c.length_nonneg h.gain_integrable
    (c.gradient_integrable.const_mul _)
    (h.gain_pointwise_upper hm hm1)

theorem costIntegral_lower_coupling (h : Valid c) {cmin : ℝ}
    (hm : c.LowerCoupling cmin) :
    (1 + 2 * cmin) * (Real.log r.hot - Real.log r.cold) ≤
      c.costIntegral := by
  rw [← c.integral_gradient, ← intervalIntegral.integral_const_mul]
  exact Interval.integral_le_ae c.length_nonneg
    (c.gradient_integrable.const_mul _) h.cost_integrable
    (h.cost_pointwise_lower hm)

theorem engine_exponential_ceiling (h : Valid c) {cmin : ℝ}
    (hm : c.LowerCoupling cmin) (hm1 : 2 * cmin ≤ 1) :
    1 - Real.exp (-c.gainIntegral) ≤
      1 - (r.cold / r.hot) ^ (1 - 2 * cmin) := by
  have hr := div_pos r.cold_pos r.hot_pos
  have hi := h.gainIntegral_upper hm hm1
  rw [Real.rpow_def_of_pos hr,
      Real.log_div r.cold_pos.ne' r.hot_pos.ne']
  apply sub_le_sub_left
  apply Real.exp_le_exp.mpr
  linarith only [hi]

theorem refrigerator_power_lower (h : Valid c) {cmin : ℝ}
    (hm : c.LowerCoupling cmin) :
    (r.hot / r.cold) ^ (1 + 2 * cmin) ≤
      Real.exp c.costIntegral := by
  have hr := div_pos r.hot_pos r.cold_pos
  have hi := h.costIntegral_lower_coupling hm
  rw [Real.rpow_def_of_pos hr,
      Real.log_div r.hot_pos.ne' r.cold_pos.ne']
  apply Real.exp_le_exp.mpr
  linarith only [hi]

theorem refrigerator_power_denominator_pos {cmin : ℝ}
    (r : Baths) (hm0 : 0 ≤ cmin) :
    0 < (r.hot / r.cold) ^ (1 + 2 * cmin) - 1 := by
  have hr := div_pos r.hot_pos r.cold_pos
  rw [Real.rpow_def_of_pos hr,
      Real.log_div r.hot_pos.ne' r.cold_pos.ne']
  apply sub_pos.mpr
  rw [← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  exact mul_pos r.log_gap_pos (by positivity)

theorem refrigerator_exponential_ceiling (h : Valid c) {cmin : ℝ}
    (hm : c.LowerCoupling cmin) (hm0 : 0 ≤ cmin) :
    1 / (Real.exp c.costIntegral - 1) ≤
      1 / ((r.hot / r.cold) ^ (1 + 2 * cmin) - 1) := by
  apply div_le_div_of_nonneg_left zero_le_one
    (refrigerator_power_denominator_pos r hm0)
  exact sub_le_sub_right (h.refrigerator_power_lower hm) _

/-- Both inequalities in casc_pm, with the backward positivity
conclusion included. -/
theorem cascade_engine (h : Valid c) {cmin : ℝ}
    (hhot : 0 < c.F c.length)
    (hm : c.LowerCoupling cmin) (hm1 : 2 * cmin ≤ 1) :
    (∀ x ∈ Icc 0 c.length, 0 < c.F x) ∧
    c.engineEfficiency ≤
      1 - Real.exp (-(∫ x in (0 : ℝ)..c.length,
        max (c.temperatureDerivative x / c.temperature x -
          2 * c.frequency *
            Real.sqrt ((c.sectionAt x).prandtl * (c.gamma - 1)) /
              (c.sectionAt x).soundSpeed) 0)) ∧
    1 - Real.exp (-(∫ x in (0 : ℝ)..c.length,
        max (c.temperatureDerivative x / c.temperature x -
          2 * c.frequency *
            Real.sqrt ((c.sectionAt x).prandtl * (c.gamma - 1)) /
              (c.sectionAt x).soundSpeed) 0)) ≤
      1 - (r.cold / r.hot) ^ (1 - 2 * cmin) := by
  exact ⟨(h.engine_flux hhot).1,
    h.engine_integral_ceiling hhot,
    h.engine_exponential_ceiling hm hm1⟩

/-- Both inequalities in casc_ref. The strict positivity of the
input work follows from the balances and T_H > T_C. -/
theorem cascade_refrigerator (h : Valid c) {cmin : ℝ}
    (hcold : 0 < c.G 0)
    (hm : c.LowerCoupling cmin) (hm0 : 0 ≤ cmin) :
    (∀ x ∈ Icc 0 c.length, 0 < c.G x) ∧
    0 < c.acousticPower 0 - c.acousticPower c.length ∧
    c.refrigeratorCOP ≤
      1 / (Real.exp (∫ x in (0 : ℝ)..c.length,
        c.temperatureDerivative x / c.temperature x +
          2 * c.frequency *
            Real.sqrt ((c.sectionAt x).prandtl * (c.gamma - 1)) /
              (c.sectionAt x).soundSpeed) - 1) ∧
    1 / (Real.exp (∫ x in (0 : ℝ)..c.length,
        c.temperatureDerivative x / c.temperature x +
          2 * c.frequency *
            Real.sqrt ((c.sectionAt x).prandtl * (c.gamma - 1)) /
              (c.sectionAt x).soundSpeed) - 1) ≤
      1 / ((r.hot / r.cold) ^ (1 + 2 * cmin) - 1) := by
  exact ⟨(h.refrigerator_flux hcold).1,
    h.input_work_pos hcold,
    h.refrigerator_integral_ceiling hcold,
    h.refrigerator_exponential_ceiling hm hm0⟩

theorem cascade_engine_power (h : Valid c) {cmin : ℝ}
    (hhot : 0 < c.F c.length)
    (hm : c.LowerCoupling cmin) (hm1 : 2 * cmin ≤ 1) :
    c.engineEfficiency ≤
      1 - (r.cold / r.hot) ^ (1 - 2 * cmin) :=
  (h.engine_integral_ceiling hhot).trans
    (h.engine_exponential_ceiling hm hm1)

theorem cascade_refrigerator_power (h : Valid c) {cmin : ℝ}
    (hcold : 0 < c.G 0)
    (hm : c.LowerCoupling cmin) (hm0 : 0 ≤ cmin) :
    c.refrigeratorCOP ≤
      1 / ((r.hot / r.cold) ^ (1 + 2 * cmin) - 1) :=
  (h.refrigerator_integral_ceiling hcold).trans
    (h.refrigerator_exponential_ceiling hm hm0)

end Valid
end Channel

/-!
The remaining analytic inputs are the weak PDE tests and trace
pairings in `Tests` and `Streaming`, the global drive inequality,
the bounds on the model residuals, and the transverse variational
data in `Slice.Valid` and `Channel.Valid`. The construction of those
data from a three-dimensional weak NSF solution and the justification
of a distinguished asymptotic family are outside this module.
-/

end Thermoviscous.Global
