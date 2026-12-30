-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Global
public import Thermoviscous.Balance
@[expose] public section
noncomputable section
namespace Thermoviscous.WeightedTests

open MeasureTheory Balance
open scoped BigOperators

set_option maxHeartbeats 2400000

/-!
## Weighted weak tests for Theorem 3.4, Part 1

The first-order input is `Balance.WeakSolution`, including its conormal
momentum formulation. The additional analytic inputs concern Sobolev
multipliers, measurable representatives and integrability.

The second-order input is the weak conservation law for the unsplit
total flux, with outward heat duties on isothermal ports, together
with the independent mass Green formula. Both accept arbitrary C¹
functions of the positive background temperature.

The volume is the measured disjoint union of the two phase interiors.
The interface pairing is evaluated by the weak thermal residual.
No interface normal density is introduced.
-/

abbrev Real3 := Axis → ℝ

def dot3 (u v : Real3) : ℝ :=
  ∑ i, u i * v i

/-! ### Integration over the two phase interiors -/

section Union

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem left_embedding :
    MeasurableEmbedding (Sum.inl : X → X ⊕ Y) := by
  constructor
  · intro x y h
    exact Sum.inl.inj h
  · intro t ht
    exact ht.1
  · intro t ht
    have hl :
        (Sum.inl : X → X ⊕ Y) ⁻¹' (Sum.inl '' t) = t := by
      ext x
      simp [Set.mem_image]
    have hr :
        (Sum.inr : Y → X ⊕ Y) ⁻¹' (Sum.inl '' t) = ∅ := by
      ext y
      simp
    change MeasurableSet
        ((Sum.inl : X → X ⊕ Y) ⁻¹' (Sum.inl '' t)) ∧
      MeasurableSet
        ((Sum.inr : Y → X ⊕ Y) ⁻¹' (Sum.inl '' t))
    rw [hl, hr]
    exact ⟨ht, MeasurableSet.empty⟩

theorem right_embedding :
    MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) := by
  constructor
  · intro x y h
    exact Sum.inr.inj h
  · intro t ht
    exact ht.2
  · intro t ht
    have hl :
        (Sum.inl : X → X ⊕ Y) ⁻¹' (Sum.inr '' t) = ∅ := by
      ext x
      simp
    have hr :
        (Sum.inr : Y → X ⊕ Y) ⁻¹' (Sum.inr '' t) = t := by
      ext y
      simp [Set.mem_image]
    change MeasurableSet
        ((Sum.inl : X → X ⊕ Y) ⁻¹' (Sum.inr '' t)) ∧
      MeasurableSet
        ((Sum.inr : Y → X ⊕ Y) ⁻¹' (Sum.inr '' t))
    rw [hl, hr]
    exact ⟨MeasurableSet.empty, ht⟩

def joined (μ : Measure X) (ν : Measure Y) : Measure (X ⊕ Y) :=
  μ.map Sum.inl + ν.map Sum.inr

theorem joined_ae {μ : Measure X} {ν : Measure Y}
    {P : X ⊕ Y → Prop}
    (hf : ∀ᵐ x ∂μ, P (Sum.inl x))
    (hs : ∀ᵐ y ∂ν, P (Sum.inr y)) :
    ∀ᵐ z ∂joined μ ν, P z := by
  have il : MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
    left_embedding
  have ir : MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
    right_embedding
  rw [ae_iff] at hf hs
  rw [ae_iff, joined, add_apply, il.map_apply, ir.map_apply]
  change μ {x | ¬ P (Sum.inl x)} +
    ν {y | ¬ P (Sum.inr y)} = 0
  rw [hf, hs, zero_add]

theorem joined_integral {μ : Measure X} {ν : Measure Y}
    (F : X ⊕ Y → ℝ) {f : X → ℝ} {k : Y → ℝ}
    (hf : Integrable f μ) (hk : Integrable k ν)
    (hl : (fun x => F (Sum.inl x)) =ᵐ[μ] f)
    (hr : (fun y => F (Sum.inr y)) =ᵐ[ν] k) :
    Integrable F (joined μ ν) ∧
    (∫ z, F z ∂joined μ ν) =
      (∫ x, f x ∂μ) + (∫ y, k y ∂ν) := by
  have il : MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
    left_embedding
  have ir : MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
    right_embedding
  have hi : Integrable F (μ.map Sum.inl) :=
    il.integrable_map_iff.mpr (hf.congr hl.symm)
  have hj : Integrable F (ν.map Sum.inr) :=
    ir.integrable_map_iff.mpr (hk.congr hr.symm)
  refine ⟨hi.add_measure hj, ?_⟩
  rw [joined, integral_add_measure hi hj, il.integral_map,
    ir.integral_map]
  exact congrArg₂ (fun a b : ℝ => a + b)
    (integral_congr_ae hl) (integral_congr_ae hr)

end Union

/-! ### Scalar multipliers and the velocity product rule -/

structure Profile where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  derivative : ∀ t : ℝ, 0 < t → HasDerivAt value (slope t) t
  continuous_slope : ∀ t : ℝ, 0 < t → ContinuousAt slope t

def unity : Profile where
  value _ := 1
  slope _ := 0
  derivative t _ := hasDerivAt_const t (1 : ℝ)
  continuous_slope _ _ := continuousAt_const

def reciprocal : Profile where
  value t := 1 / t
  slope t := -1 / t ^ 2
  derivative t ht := by
    convert (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id' t) ht.ne' using 1
    ring
  continuous_slope t ht := by
    exact continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 ht.ne')

def logarithm : Profile where
  value := Real.log
  slope t := 1 / t
  derivative t ht := (hasDerivAt_id' t).log ht.ne'
  continuous_slope _t ht :=
    continuousAt_const.div continuousAt_id ht.ne'

def productGradient (w : ℝ) (dw : Real3)
    (u : Vector3) (A : Tensor3) : Tensor3 :=
  fun i j => realScale w (A i j) + realScale (dw i) (u j)

theorem pair_product (z a b : ℂ) (w d : ℝ) :
    realPair z (realScale w a + realScale d b) =
      w * realPair z a + d * realPair z b := by
  simp [realPair, realScale]
  ring

theorem divergence_product (p : ℂ) (w : ℝ) (dw : Real3)
    (u : Vector3) (A : Tensor3) :
    realPair p (divergence (productGradient w dw u A)) =
      w * realPair p (divergence A) +
        ∑ i, dw i * realPair p (u i) := by
  unfold divergence
  rw [realPair_sum, realPair_sum]
  simp only [productGradient, pair_product, Finset.sum_add_distrib,
    Finset.mul_sum]

theorem strain_product (w : ℝ) (dw : Real3)
    (u : Vector3) (A : Tensor3) :
    (∑ i, ∑ j, realPair (strain A i j)
      (productGradient w dw u A i j)) =
      w * (∑ i, ∑ j, realPair (strain A i j) (A i j)) +
      ∑ i, dw i * (∑ j, realPair (strain A i j) (u j)) := by
  simp only [productGradient, pair_product, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- The i-th component of σ u*, after taking the real part. -/
def stressFlux (μ ζ : ℝ) (A : Tensor3) (u : Vector3) : Real3 :=
  fun i =>
    2 * μ * (∑ j, realPair (strain A i j) (u j)) +
      (ζ - 2 / 3 * μ) * realPair (divergence A) (u i)

/-- The time-averaged acoustic intensity. -/
def intensity (p : ℂ) (μ ζ : ℝ)
    (A : Tensor3) (u : Vector3) : Real3 :=
  fun i => (realPair p (u i) - stressFlux μ ζ A u i) / 2

/--
The extra contraction against ∇w is exactly the pressure flux
minus the Newtonian stress flux. The tensor index convention is
that of `Balance.VelocityField`.
-/
theorem momentum_product (p : ℂ) (μ ζ w : ℝ) (dw : Real3)
    (u : Vector3) (A : Tensor3) :
    realPair p (divergence (productGradient w dw u A)) / 2 -
      stressWork μ ζ A (productGradient w dw u A) =
    w * (realPair p (divergence A) / 2 - viscousDensity μ ζ A) +
      dot3 (intensity p μ ζ A u) dw := by
  rw [← stressWork_self μ ζ A]
  unfold stressWork
  rw [divergence_product, divergence_product, strain_product]
  simp only [dot3, intensity, stressFlux, Axis, Fin.sum_univ_succ]
  ring

/-! ### The double quotient in the joint thermal equation -/

theorem amplitude_eq (z : ℂ) :
    Global.amplitudeSq z = ampSq z := by
  simp only [Global.amplitudeSq, ampSq, realPair, pow_two]

/--
One coordinate of the real contraction of ∇T₁ with ∇(θ/T₀).
The reconstruction of ∇T₁ uses the first quotient derivative.
-/
theorem double_quotient_component (z dz : ℂ) (t dt : ℝ)
    (ht : t ≠ 0) :
    realPair dz
      (ratioDerivative (ratio z t)
        (ratioDerivative z dz t dt) t dt) =
      Global.thermalComponent t dt (ratio z t).re
        (ratioDerivative z dz t dt).re +
      Global.thermalComponent t dt (ratio z t).im
        (ratioDerivative z dz t dt).im := by
  let v := ratio z t
  let dv := ratioDerivative z dz t dt
  have hd : dz = realScale t dv + realScale dt v :=
    reconstruct_derivative z dz t dt ht
  change realPair dz (ratioDerivative v dv t dt) =
    Global.thermalComponent t dt v.re dv.re +
    Global.thermalComponent t dt v.im dv.im
  rw [hd]
  simp only [realPair, ratioDerivative, ratio, realScale,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Global.thermalComponent]
  field_simp [ht]

variable {X B W Y E : Type}
variable [MeasurableSpace X] [MeasurableSpace B]
variable [MeasurableSpace Y] [MeasurableSpace E]

def secondTest (a : Phase X B W) : ThermalField X B W :=
  a.theta.divide a.base

theorem secondTest_admissible {a : Phase X B W} (ha : a.Regular) :
    a.test (secondTest a) :=
  ha.divide_test a.theta ha.theta_test

theorem secondTest_matches {g : Gas X B W} {s : Phase Y E W}
    {C : Y → ℝ} (h : WeakSolution g s C) :
    (secondTest g.fluid).wall = (secondTest s).wall :=
  divide_wall_matches h.theta_continuous h.background_continuous

theorem joint_secondTest {g : Gas X B W} {s : Phase Y E W}
    {C : Y → ℝ} (h : WeakSolution g s C) :
    g.fluid.heatForm g.heat (secondTest g.fluid) +
      s.heatForm (solidSource g.ω s C) (secondTest s) = 0 :=
  h.thermal _ _ (secondTest_admissible h.fluid_regular)
    (secondTest_admissible h.solid_regular) (secondTest_matches h)

theorem second_source (a : Phase X B W) (f : X → ℂ) (x : X) :
    Phase.sourcePair f (secondTest a) x =
      Phase.sourcePair f a.theta x / a.base.value x := by
  change realPair (f x)
    (realScale (1 / a.base.value x) (a.theta.value x)) / 2 =
    realPair (f x) (a.theta.value x) / 2 / a.base.value x
  rw [realPair_scale_right]
  ring

theorem second_solid_zero (ω : ℝ) (s : Phase Y E W) (C : Y → ℝ) :
    s.load (solidSource ω s C) (secondTest s) = 0 := by
  have hz :
      Phase.sourcePair (solidSource ω s C) (secondTest s) =
        fun _ => (0 : ℝ) := by
    funext y
    rw [second_source]
    change realPair (rotate (ω * C y) (s.temp.value y))
      (ratio (s.temp.value y) (s.base.value y)) / 2 /
      s.base.value y = 0
    rw [rotate_ratio_self]
    ring
  unfold Phase.load
  rw [hz]
  simp

/-- The unweighted perturbation conduction condition on a port. -/
def VanishingExchange (a : Phase X B W) : Prop :=
  ∀ᵐ y ∂a.area, realPair (a.q₁ y) (a.temp.outer y) = 0

theorem closed_exchange {a : Phase X B W} (ha : a.ClosedBoundary) :
    VanishingExchange a := by
  filter_upwards [ha] with y hy
  rcases hy with ht | ⟨hq, _⟩
  · rw [ht, realPair_zero_right]
  · rw [hq, realPair_zero_left]

theorem second_exchange_zero {a : Phase X B W}
    (ha : VanishingExchange a) :
    (∫ y, a.exchange (secondTest a) y ∂a.area) = 0 := by
  calc
    (∫ y, a.exchange (secondTest a) y ∂a.area) =
        ∫ _y, (0 : ℝ) ∂a.area := by
          apply integral_congr_ae
          filter_upwards [ha] with y hy
          change realPair (a.q₁ y)
            (realScale (1 / a.base.outer y)
              (realScale (1 / a.base.outer y) (a.temp.outer y))) / 2 = 0
          rw [realPair_scale_right, realPair_scale_right, hy]
          ring
    _ = 0 := by simp

/--
The fluid residual gives the common interface conormal pairing.
Its opposite orientation in the solid follows from joint testing.
-/
def wallPairing (g : Gas X B W) : ℝ :=
  g.fluid.heatForm g.heat (secondTest g.fluid)

theorem fluid_green (g : Gas X B W) :
    g.fluid.load g.heat (secondTest g.fluid) =
      (∫ y, g.fluid.exchange (secondTest g.fluid) y ∂g.fluid.area) +
      wallPairing g -
      (∫ x, g.fluid.diffusion (secondTest g.fluid) x ∂g.fluid.vol) := by
  unfold wallPairing Phase.heatForm
  ring

theorem solid_green {g : Gas X B W} {s : Phase Y E W}
    {C : Y → ℝ} (h : WeakSolution g s C) :
    s.load (solidSource g.ω s C) (secondTest s) =
      (∫ y, s.exchange (secondTest s) y ∂s.area) -
      wallPairing g -
      (∫ y, s.diffusion (secondTest s) y ∂s.vol) := by
  have hj := joint_secondTest h
  unfold wallPairing
  unfold Phase.heatForm at hj ⊢
  linarith only [hj]

/-- Changing the fluid lift of the same test trace leaves the pairing fixed. -/
theorem wallPairing_independent {g : Gas X B W} {s : Phase Y E W}
    {C : Y → ℝ} (h : WeakSolution g s C)
    (v : ThermalField X B W) (hv : g.fluid.test v)
    (hw : v.wall = (secondTest g.fluid).wall) :
    g.fluid.heatForm g.heat v = wallPairing g := by
  have hj := h.thermal v (secondTest s) hv
    (secondTest_admissible h.solid_regular)
    (hw.trans (secondTest_matches h))
  unfold wallPairing
  linarith only [hj, joint_secondTest h]

/-! ### Identification of the cell densities -/

def phaseCell (a : Phase X B W) (fluid : Bool)
    (visc : ℝ) (x : X) : Global.Cell where
  fluid := fluid
  temperature := a.base.value x
  conductivity := a.conductivity x
  viscousDensity := visc
  theta := a.theta.value x
  gradTemperature := a.base.grad x
  gradTheta := a.theta.grad x

def viscous (g : Gas X B W) (x : X) : ℝ :=
  viscousDensity (g.μ x) (g.ζ x) (g.velocity.grad x)

def conduction (a : Phase X B W) (x : X) : ℝ :=
  a.conductivity x * (∑ i, a.base.grad x i ^ 2) /
    a.base.value x ^ 2

def state (g : Gas X B W) (s : Phase Y E W) : X ⊕ Y → Global.Cell :=
  Sum.elim
    (fun x => phaseCell g.fluid true (viscous g x) x)
    (fun y => phaseCell s false 0 y)

def domain (g : Gas X B W) (s : Phase Y E W) : Measure (X ⊕ Y) :=
  joined g.fluid.vol s.vol

theorem cell_thermal (a : Phase X B W) (b : Bool) (v : ℝ) (x : X) :
    (phaseCell a b v x).thermal = a.lossDensity x := by
  simp only [Global.Cell.thermal, Global.Cell.gradThetaSq,
    phaseCell, amplitude_eq, Phase.lossDensity, vectorSq]

theorem cell_conduction (a : Phase X B W) (b : Bool) (v : ℝ) (x : X) :
    (phaseCell a b v x).conduction = conduction a x := by
  rfl

theorem cell_thermal_test (a : Phase X B W) (b : Bool)
    (v : ℝ) (x : X) (ht : a.base.value x ≠ 0) :
    (phaseCell a b v x).thermalTest =
      a.diffusion (secondTest a) x := by
  unfold Global.Cell.thermalTest Phase.diffusion
  apply congrArg (fun z : ℝ => a.conductivity x / 2 * z)
  apply Finset.sum_congr rfl
  intro i _
  exact (double_quotient_component
    (a.temp.value x) (a.temp.grad x i)
    (a.base.value x) (a.base.grad x i) ht).symm

/-- The exact local weighted thermal correction, in the phase variables. -/
theorem phase_thermal_correction (a : Phase X B W) (x : X)
    (ht : 0 < a.base.value x) :
    a.diffusion (secondTest a) x =
      a.lossDensity x / a.base.value x -
        ampSq (a.theta.value x) / 2 * conduction a x := by
  rw [← cell_thermal_test a false 0 x ht.ne']
  have he := (phaseCell a false 0 x).thermalTest_eq ht
  rw [cell_thermal, cell_conduction, amplitude_eq] at he
  exact he

/-! ### Physical fluxes and their weak divergence actions -/

def profileGradient (a : Phase X B W) (w : Profile) (x : X) : Real3 :=
  fun i => w.slope (a.base.value x) * a.base.grad x i

def weightedVelocity (g : Gas X B W) (w : Profile) :
    VelocityField X B W where
  value x j :=
    realScale (w.value (g.fluid.base.value x)) (g.velocity.value x j)
  grad x :=
    productGradient (w.value (g.fluid.base.value x))
      (profileGradient g.fluid w x) (g.velocity.value x)
      (g.velocity.grad x)
  outer y j :=
    realScale (w.value (g.fluid.base.outer y)) (g.velocity.outer y j)
  wall y j :=
    realScale (w.value (g.fluid.base.wall y)) (g.velocity.wall y j)

theorem weighted_no_slip (g : Gas X B W)
    (h : g.velocity.wall = 0) (w : Profile) :
    (weightedVelocity g w).wall = 0 := by
  funext y j
  apply Complex.ext <;> simp [weightedVelocity, h, realScale]

theorem weighted_inertia (g : Gas X B W) (w : Profile) (x : X) :
    g.inertia (weightedVelocity g w) x = 0 := by
  simp [Gas.inertia, weightedVelocity, realPair_scale_right]

theorem weighted_port (g : Gas X B W) (w : Profile) (y : B) :
    g.portPair (weightedVelocity g w) y =
      w.value (g.fluid.base.outer y) * g.portPair g.velocity y := by
  simp only [Gas.portPair, vectorPair, weightedVelocity,
    realPair_scale_right, ← Finset.mul_sum]
  ring

def acousticFlux (g : Gas X B W) (x : X) : Real3 :=
  intensity (g.pressure x) (g.μ x) (g.ζ x)
    (g.velocity.grad x) (g.velocity.value x)

def entropyFlux (g : Gas X B W) (x : X) : Real3 :=
  fun i =>
    realPair
      (entropyAmplitude (g.capacity x) (g.fluid.temp.value x)
        (g.pressure x))
      (g.velocity.value x i) / 2

def conductiveFlux (a : Phase X B W) (x : X) : Real3 :=
  fun i => -(a.conductivity x * a.base.grad x i)

def fluidHeatFlux (g : Gas X B W) (x : X) : Real3 :=
  fun i => entropyFlux g x i + conductiveFlux g.fluid x i

def acousticTransport (g : Gas X B W) (w : Profile) (x : X) : ℝ :=
  dot3 (acousticFlux g x) (profileGradient g.fluid w x)

def fluidHeatTransport (g : Gas X B W) (w : Profile) (x : X) : ℝ :=
  dot3 (fluidHeatFlux g x) (profileGradient g.fluid w x)

def solidHeatTransport (s : Phase Y E W) (w : Profile) (y : Y) : ℝ :=
  dot3 (conductiveFlux s y) (profileGradient s w y)

def portAction (g : Gas X B W) (w : Profile) : ℝ :=
  ∫ y, w.value (g.fluid.base.outer y) * g.portPair g.velocity y
    ∂g.fluid.area

/-- The weak divergence action of the acoustic intensity. -/
def acousticAction (g : Gas X B W) (w : Profile) : ℝ :=
  portAction g w - (∫ x, acousticTransport g w x ∂g.fluid.vol)

def driveWeight (g : Gas X B W) (x : X) : ℝ :=
  g.driveDensity x / g.fluid.base.value x

def weightedDrive (g : Gas X B W) : ℝ :=
  ∫ x, driveWeight g x ∂g.fluid.vol

def viscousWeight (g : Gas X B W) (x : X) : ℝ :=
  viscous g x / g.fluid.base.value x

theorem weighted_momentum_density (g : Gas X B W)
    (w : Profile) (x : X) :
    g.pressurePair (weightedVelocity g w) x -
      g.stressPair (weightedVelocity g w) x =
    w.value (g.fluid.base.value x) *
      (g.pressurePair g.velocity x - viscous g x) +
      acousticTransport g w x := by
  exact momentum_product (g.pressure x) (g.μ x) (g.ζ x)
    (w.value (g.fluid.base.value x)) (profileGradient g.fluid w x)
    (g.velocity.value x) (g.velocity.grad x)

/--
Continuity and the entropy splitting apply to the unweighted
pressure contraction inside the velocity product rule.
-/
theorem weighted_split_ae {g : Gas X B W} {s : Phase Y E W}
    {C : Y → ℝ} (h : WeakSolution g s C) :
    (fun x => g.pressurePair (weightedVelocity g reciprocal) x -
      g.stressPair (weightedVelocity g reciprocal) x) =ᵐ[g.fluid.vol]
    (fun x =>
      (driveWeight g x +
        Phase.sourcePair g.heat (secondTest g.fluid) x -
        viscousWeight g x) + acousticTransport g reciprocal x) := by
  filter_upwards [h.pressure_split_ae] with x hx
  rw [weighted_momentum_density, hx, second_source]
  change (1 / g.fluid.base.value x) *
      (Phase.sourcePair g.heat g.fluid.theta x +
        g.driveDensity x - viscous g x) +
        acousticTransport g reciprocal x =
    (g.driveDensity x / g.fluid.base.value x +
      Phase.sourcePair g.heat g.fluid.theta x / g.fluid.base.value x -
      viscous g x / g.fluid.base.value x) +
      acousticTransport g reciprocal x
  ring

/-- The entropy part of the heat flux has the same weighted drive. -/
theorem entropy_transport (g : Gas X B W) (x : X) :
    dot3 (entropyFlux g x) (profileGradient g.fluid reciprocal x) =
      driveWeight g x := by
  unfold driveWeight
  rw [g.driveDensity_components x]
  simp only [dot3, entropyFlux, profileGradient, reciprocal,
    Axis, Fin.sum_univ_succ, div_eq_mul_inv, pow_two, mul_inv_rev]
  ring

theorem conductive_transport (a : Phase X B W) (x : X) :
    dot3 (conductiveFlux a x) (profileGradient a reciprocal x) =
      conduction a x := by
  simp only [dot3, conductiveFlux, profileGradient, reciprocal,
    conduction, Axis, Fin.sum_univ_succ, div_eq_mul_inv,
    pow_two, mul_inv_rev]
  ring

theorem fluid_heat_transport (g : Gas X B W) (x : X) :
    fluidHeatTransport g reciprocal x =
      driveWeight g x + conduction g.fluid x := by
  rw [← entropy_transport g x, ← conductive_transport g.fluid x]
  simp only [fluidHeatTransport, fluidHeatFlux, dot3, add_mul,
    Finset.sum_add_distrib]

theorem solid_heat_transport (s : Phase Y E W) (y : Y) :
    solidHeatTransport s reciprocal y = conduction s y :=
  conductive_transport s y

/-! ### Mean flow, ports and second-order conservation -/

/--
`mass` is the second-order mass flux in the fluid.
The two mass numbers are its outward port integrals.
The heat numbers exclude streaming and use prime-mover signs.
They include the steady conductive duty of both phases.
-/
structure Flow (X : Type) where
  mass : X → Real3
  hotMass : ℝ
  coldMass : ℝ
  hotHeat : ℝ
  coldHeat : ℝ

def powers (g : Gas X B W) (s : Phase Y E W)
    (d : Flow X) : Global.Powers where
  hotHeat := d.hotHeat
  coldHeat := d.coldHeat
  work := g.acousticWork
  drive := g.drive
  fluid := g.viscousLoss + g.fluid.thermalLoss
  solid := s.thermalLoss
  boundary := g.fluid.boundary + s.boundary

def heatPort (r : Global.Baths) (d : Flow X) (w : Profile) : ℝ :=
  d.coldHeat * w.value r.cold - d.hotHeat * w.value r.hot

/--
The weak divergence action of q_ent − κ∇T₀.
The wall terms cancel in the global action. The isothermal port
traces give `heatPort`, including the exterior solid duty.
-/
def heatAction (r : Global.Baths) (g : Gas X B W)
    (s : Phase Y E W) (d : Flow X) (w : Profile) : ℝ :=
  heatPort r d w -
    ((∫ x, fluidHeatTransport g w x ∂g.fluid.vol) +
      (∫ y, solidHeatTransport s w y ∂s.vol))

def massTransport (g : Gas X B W) (d : Flow X)
    (w : Profile) (x : X) : ℝ :=
  dot3 (d.mass x) (profileGradient g.fluid w x)

def massGradient (g : Gas X B W) (_s : Phase Y E W)
    (d : Flow X) : X ⊕ Y → ℝ :=
  Sum.elim
    (fun x => dot3 (d.mass x) (g.fluid.base.grad x))
    (fun _ => 0)

def totalFlux (g : Gas X B W) (d : Flow X) (x : X) : Real3 :=
  fun i => acousticFlux g x i + fluidHeatFlux g x i +
    g.cp * g.fluid.base.value x * d.mass x i

def totalTransport (g : Gas X B W) (d : Flow X)
    (w : Profile) (x : X) : ℝ :=
  dot3 (totalFlux g d x) (profileGradient g.fluid w x)

/--
The conormal weak form of the unsplit second-order conservation law.

At each bath the streaming enthalpy trace is cₚ T times the outward
mass integral. The acoustic exterior term uses the traction of the
same first-order solution.
-/
def totalResidual (r : Global.Baths) (g : Gas X B W)
    (s : Phase Y E W) (d : Flow X) (w : Profile) : ℝ :=
  portAction g w + heatPort r d w +
    g.cp * (r.hot * w.value r.hot * d.hotMass +
      r.cold * w.value r.cold * d.coldMass) -
    ((∫ x, totalTransport g d w x ∂g.fluid.vol) +
      (∫ y, solidHeatTransport s w y ∂s.vol))

def EnergyLaw (r : Global.Baths) (g : Gas X B W)
    (s : Phase Y E W) (d : Flow X) : Prop :=
  ∀ w : Profile, totalResidual r g s d w = 0

theorem log_mass_density (g : Gas X B W) (d : Flow X) (x : X) :
    Global.streamLogDensity g.cp (g.fluid.base.value x) 0
      (dot3 (d.mass x) (g.fluid.base.grad x)) =
      g.cp * massTransport g d logarithm x := by
  simp only [Global.streamLogDensity, massTransport, dot3,
    profileGradient, logarithm, Axis, Fin.sum_univ_succ]
  ring

/--
The reciprocal test of the total flux produces the negative
logarithmic mass contraction in the volume integral.
-/
theorem total_transport_split (g : Gas X B W) (d : Flow X)
    (x : X) (ht : 0 < g.fluid.base.value x) :
    totalTransport g d reciprocal x =
      acousticTransport g reciprocal x +
      fluidHeatTransport g reciprocal x -
      g.cp * massTransport g d logarithm x := by
  simp only [totalTransport, totalFlux, acousticTransport,
    fluidHeatTransport, massTransport, dot3, profileGradient,
    reciprocal, logarithm, Axis, Fin.sum_univ_succ]
  field_simp [ht.ne']
  ring

/-! ### Analytic inputs for the weighted tests -/

structure PhaseBounds (r : Global.Baths) (a : Phase X B W) : Prop where
  lower : ∀ᵐ x ∂a.vol, r.cold ≤ a.base.value x
  upper : ∀ᵐ x ∂a.vol, a.base.value x ≤ r.hot
  measurable : AEMeasurable a.base.value a.vol
  small : ∀ᵐ x ∂a.vol, ampSq (a.theta.value x) ≤ 2
  conduction_integrable : Integrable (conduction a) a.vol

theorem PhaseBounds.divide_integrable {r : Global.Baths}
    {a : Phase X B W} (ha : PhaseBounds r a)
    {f : X → ℝ} (hf : Integrable f a.vol) :
    Integrable (fun x => f x / a.base.value x) a.vol := by
  have hm : AEStronglyMeasurable
      (fun x => f x / a.base.value x) a.vol :=
    (hf.aestronglyMeasurable.aemeasurable.div
      ha.measurable).aestronglyMeasurable
  apply (hf.norm.mul_const r.cold⁻¹).mono' hm
  filter_upwards [ha.lower] with x hx
  change ‖f x / a.base.value x‖ ≤ ‖f x‖ * r.cold⁻¹
  have ht := r.cold_pos.trans_le hx
  rw [norm_div, Real.norm_eq_abs (a.base.value x), abs_of_pos ht,
    ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (norm_nonneg _) r.cold_pos hx

/--
The multiplier assumption is the H¹ velocity-space closure under
bounded C¹ functions of T₀. The mass Green formula is the independent
divergence-free mass equation for arbitrary temperature profiles.

No weighted momentum balance, thermal Green pairing, heat balance,
drive inequality or residual estimate is a field of this structure.
-/
structure Data (r : Global.Baths) (g : Gas X B W)
    (s : Phase Y E W) (C : Y → ℝ) (d : Flow X) : Prop where
  weak : WeakSolution g s C
  fluid_bounds : PhaseBounds r g.fluid
  solid_bounds : PhaseBounds r s
  velocity_multiplier :
    ∀ w : Profile, g.velocityTest (weightedVelocity g w)
  fluid_exchange : VanishingExchange g.fluid
  solid_closed : s.ClosedBoundary
  hot_zero : d.hotMass = 0
  cold_zero : d.coldMass = 0
  mass_integrable :
    ∀ w : Profile, Integrable (massTransport g d w) g.fluid.vol
  mass_green :
    ∀ w : Profile,
      (∫ x, massTransport g d w x ∂g.fluid.vol) =
        w.value r.hot * d.hotMass + w.value r.cold * d.coldMass

namespace Data

variable {r : Global.Baths} {g : Gas X B W}
variable {s : Phase Y E W} {C : Y → ℝ} {d : Flow X}

variable (h : Data r g s C d)

include h

theorem drive_integrable :
    Integrable (driveWeight g) g.fluid.vol :=
  h.fluid_bounds.divide_integrable h.weak.drive_integrable

theorem viscous_integrable :
    Integrable (viscousWeight g) g.fluid.vol :=
  h.fluid_bounds.divide_integrable h.weak.viscousLoss_integrable

theorem load_integrable :
    Integrable (Phase.sourcePair g.heat (secondTest g.fluid))
      g.fluid.vol :=
  h.weak.fluid_load_integrable _ (secondTest_admissible
    h.weak.fluid_regular)

theorem bulk_integrable :
    Integrable (fun x => driveWeight g x +
      Phase.sourcePair g.heat (secondTest g.fluid) x -
      viscousWeight g x) g.fluid.vol :=
  (h.drive_integrable.add h.load_integrable).sub h.viscous_integrable

/--
Integrability of the contracted acoustic intensity follows from
the actual momentum pairings and their pointwise product rule.
-/
theorem acoustic_transport_integrable :
    Integrable (acousticTransport g reciprocal) g.fluid.vol := by
  have hp := h.weak.pressure_integrable _
    (h.velocity_multiplier reciprocal)
  have hs := h.weak.stress_integrable _
    (h.velocity_multiplier reciprocal)
  apply ((hp.sub hs).sub h.bulk_integrable).congr
  filter_upwards [weighted_split_ae h.weak] with x hx
  change (g.pressurePair (weightedVelocity g reciprocal) x -
    g.stressPair (weightedVelocity g reciprocal) x) -
    (driveWeight g x + Phase.sourcePair g.heat (secondTest g.fluid) x -
      viscousWeight g x) = acousticTransport g reciprocal x
  rw [hx]
  ring

theorem integrated_split :
    (∫ x, g.pressurePair (weightedVelocity g reciprocal) x
      ∂g.fluid.vol) -
    (∫ x, g.stressPair (weightedVelocity g reciprocal) x
      ∂g.fluid.vol) =
      weightedDrive g + g.fluid.load g.heat (secondTest g.fluid) -
      (∫ x, viscousWeight g x ∂g.fluid.vol) +
      (∫ x, acousticTransport g reciprocal x ∂g.fluid.vol) := by
  have hp := h.weak.pressure_integrable _
    (h.velocity_multiplier reciprocal)
  have hs := h.weak.stress_integrable _
    (h.velocity_multiplier reciprocal)
  unfold weightedDrive Phase.load
  rw [← integral_sub hp hs,
    integral_congr_ae (weighted_split_ae h.weak),
    integral_add h.bulk_integrable h.acoustic_transport_integrable,
    integral_sub (f := fun x => driveWeight g x + Phase.sourcePair g.heat (secondTest g.fluid) x)
      (h.drive_integrable.add h.load_integrable)
      h.viscous_integrable,
    integral_add h.drive_integrable h.load_integrable]

/--
The weighted acoustic equation follows by testing momentum with u/T₀.
The exterior intensity and its interior gradient contraction are
retained separately until the product-rule terms have been collected.
-/
theorem acoustic_balance :
    acousticAction g reciprocal =
      weightedDrive g + g.fluid.load g.heat (secondTest g.fluid) -
        (∫ x, viscousWeight g x ∂g.fluid.vol) := by
  have hm := h.weak.momentum (weightedVelocity g reciprocal)
    (h.velocity_multiplier reciprocal)
    (weighted_no_slip g h.weak.no_slip reciprocal)
  have hi :
      (∫ x, g.inertia (weightedVelocity g reciprocal) x
        ∂g.fluid.vol) = 0 := by
    simp [weighted_inertia]
  have hp :
      (∫ y, g.portPair (weightedVelocity g reciprocal) y
        ∂g.fluid.area) = portAction g reciprocal := by
    unfold portAction
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y =>
      weighted_port g reciprocal y
  unfold Gas.momentumForm at hm
  rw [hi, hp] at hm
  unfold acousticAction
  linarith only [hm, h.integrated_split]

theorem fluid_heat_integrable :
    Integrable (fluidHeatTransport g reciprocal) g.fluid.vol := by
  apply (h.drive_integrable.add
    h.fluid_bounds.conduction_integrable).congr
  exact Filter.Eventually.of_forall fun x =>
    (fluid_heat_transport g x).symm

theorem solid_heat_integrable :
    Integrable (solidHeatTransport s reciprocal) s.vol := by
  apply h.solid_bounds.conduction_integrable.congr
  exact Filter.Eventually.of_forall fun y =>
    (solid_heat_transport s y).symm

theorem fluid_heat_integral :
    (∫ x, fluidHeatTransport g reciprocal x ∂g.fluid.vol) =
      weightedDrive g +
        (∫ x, conduction g.fluid x ∂g.fluid.vol) := by
  unfold weightedDrive
  calc
    _ = ∫ x, driveWeight g x + conduction g.fluid x ∂g.fluid.vol :=
      integral_congr_ae
        (Filter.Eventually.of_forall (fluid_heat_transport g))
    _ = _ := integral_add h.drive_integrable
      h.fluid_bounds.conduction_integrable

omit [MeasurableSpace X] [MeasurableSpace B] h in
theorem solid_heat_integral :
    (∫ y, solidHeatTransport s reciprocal y ∂s.vol) =
      ∫ y, conduction s y ∂s.vol := by
  exact integral_congr_ae
    (Filter.Eventually.of_forall (solid_heat_transport s))

/-- The boundary weights are fixed by the bath temperatures. -/
theorem heat_balance :
    heatAction r g s d reciprocal =
      (powers g s d).portEntropy r - weightedDrive g -
        ((∫ x, conduction g.fluid x ∂g.fluid.vol) +
          (∫ y, conduction s y ∂s.vol)) := by
  unfold heatAction
  rw [h.fluid_heat_integral, solid_heat_integral]
  change d.coldHeat * (1 / r.cold) - d.hotHeat * (1 / r.hot) -
      (weightedDrive g + (∫ x, conduction g.fluid x ∂g.fluid.vol) +
        (∫ y, conduction s y ∂s.vol)) =
    d.coldHeat / r.cold - d.hotHeat / r.hot - weightedDrive g -
      ((∫ x, conduction g.fluid x ∂g.fluid.vol) +
        (∫ y, conduction s y ∂s.vol))
  ring

/-! ### Assembly of the measured cell data -/

theorem admissible :
    ∀ᵐ z ∂domain g s, Global.Cell.Admissible r (state g s z) := by
  apply joined_ae
  · filter_upwards [h.fluid_bounds.lower, h.fluid_bounds.upper,
      h.weak.fluid_regular.conductivity_nonneg,
      h.weak.shear_nonneg, h.weak.bulk_nonneg,
      h.fluid_bounds.small] with x hl hu hk hμ hζ ha
    refine ⟨hl, hu, hk, viscousDensity_nonneg hμ hζ _, ?_⟩
    change Global.amplitudeSq (g.fluid.theta.value x) ≤ 2
    rw [amplitude_eq]
    exact ha
  · filter_upwards [h.solid_bounds.lower, h.solid_bounds.upper,
      h.weak.solid_regular.conductivity_nonneg,
      h.solid_bounds.small] with y hl hu hk ha
    refine ⟨hl, hu, hk, le_refl 0, ?_⟩
    change Global.amplitudeSq (s.theta.value y) ≤ 2
    rw [amplitude_eq]
    exact ha

theorem fluid_part :
    Integrable (fun z => (state g s z).fluidLoss) (domain g s) ∧
    (∫ z, (state g s z).fluidLoss ∂domain g s) =
      (powers g s d).fluid := by
  have hv : Integrable (viscous g) g.fluid.vol :=
    h.weak.viscousLoss_integrable
  have ht := h.weak.fluid_regular.loss_integrable
  have hi : Integrable
      (fun x => viscous g x + g.fluid.lossDensity x) g.fluid.vol :=
    hv.add ht
  have hz : Integrable (fun _ : Y => (0 : ℝ)) s.vol := by simp
  have hl :
      (fun x => (state g s (Sum.inl x)).fluidLoss) =ᵐ[g.fluid.vol]
      (fun x => viscous g x + g.fluid.lossDensity x) := by
    apply Filter.Eventually.of_forall
    intro x
    exact congrArg (fun t : ℝ => viscous g x + t)
      (cell_thermal g.fluid true (viscous g x) x)
  have hr :
      (fun y => (state g s (Sum.inr y)).fluidLoss) =ᵐ[s.vol]
      (fun _ => (0 : ℝ)) :=
    Filter.Eventually.of_forall fun _ => rfl
  have he := joined_integral
    (fun z => (state g s z).fluidLoss) hi hz hl hr
  rw [integral_add hv ht, integral_zero, add_zero] at he
  exact he

theorem solid_part :
    Integrable (fun z => (state g s z).solidLoss) (domain g s) ∧
    (∫ z, (state g s z).solidLoss ∂domain g s) =
      (powers g s d).solid := by
  have hz : Integrable (fun _ : X => (0 : ℝ)) g.fluid.vol := by simp
  have hl :
      (fun x => (state g s (Sum.inl x)).solidLoss) =ᵐ[g.fluid.vol]
      (fun _ => (0 : ℝ)) :=
    Filter.Eventually.of_forall fun _ => rfl
  have hr :
      (fun y => (state g s (Sum.inr y)).solidLoss) =ᵐ[s.vol]
      s.lossDensity :=
    Filter.Eventually.of_forall fun y => cell_thermal s false 0 y
  have he := joined_integral
    (fun z => (state g s z).solidLoss) hz
    h.weak.solid_regular.loss_integrable hl hr
  rw [integral_zero, zero_add] at he
  exact he

theorem viscous_part :
    Integrable (fun z => (state g s z).viscous /
      (state g s z).temperature) (domain g s) ∧
    (∫ z, (state g s z).viscous / (state g s z).temperature
      ∂domain g s) =
      ∫ x, viscousWeight g x ∂g.fluid.vol := by
  have hz : Integrable (fun _ : Y => (0 : ℝ)) s.vol := by simp
  have hl :
      (fun x => (state g s (Sum.inl x)).viscous /
        (state g s (Sum.inl x)).temperature) =ᵐ[g.fluid.vol]
      viscousWeight g :=
    Filter.Eventually.of_forall fun _ => rfl
  have hr :
      (fun y => (state g s (Sum.inr y)).viscous /
        (state g s (Sum.inr y)).temperature) =ᵐ[s.vol]
      (fun _ => (0 : ℝ)) := by
    apply Filter.Eventually.of_forall
    intro y
    exact zero_div (s.base.value y)
  have he := joined_integral
    (fun z => (state g s z).viscous / (state g s z).temperature)
    h.viscous_integrable hz hl hr
  rw [integral_zero, add_zero] at he
  exact he

theorem conduction_part :
    Integrable (fun z => (state g s z).conduction) (domain g s) ∧
    (∫ z, (state g s z).conduction ∂domain g s) =
      (∫ x, conduction g.fluid x ∂g.fluid.vol) +
      (∫ y, conduction s y ∂s.vol) := by
  exact joined_integral (fun z => (state g s z).conduction)
    h.fluid_bounds.conduction_integrable
    h.solid_bounds.conduction_integrable
    (Filter.Eventually.of_forall fun _ => rfl)
    (Filter.Eventually.of_forall fun _ => rfl)

/--
The two weak diffusion pairings are the single volume integral
of the thermal test from `Global.Cell`.
-/
theorem thermal_part :
    Integrable (fun z => (state g s z).thermalTest) (domain g s) ∧
    (∫ z, (state g s z).thermalTest ∂domain g s) =
      (∫ x, g.fluid.diffusion (secondTest g.fluid) x ∂g.fluid.vol) +
      (∫ y, s.diffusion (secondTest s) y ∂s.vol) := by
  have hf := h.weak.fluid_regular.diffusion_integrable _
    (secondTest_admissible h.weak.fluid_regular)
  have hs := h.weak.solid_regular.diffusion_integrable _
    (secondTest_admissible h.weak.solid_regular)
  refine joined_integral (fun z => (state g s z).thermalTest)
    hf hs ?_ ?_
  · filter_upwards [h.weak.fluid_regular.base_pos] with x hx
    exact cell_thermal_test g.fluid true (viscous g x) x hx.ne'
  · filter_upwards [h.weak.solid_regular.base_pos] with y hy
    exact cell_thermal_test s false 0 y hy.ne'

/-! ### Streaming from the independent mass equation -/

theorem log_part :
    Integrable (fun z => Global.streamLogDensity g.cp
      (state g s z).temperature 0 (massGradient g s d z))
      (domain g s) ∧
    (∫ z, Global.streamLogDensity g.cp
      (state g s z).temperature 0 (massGradient g s d z)
      ∂domain g s) =
      g.cp * (Real.log r.hot * d.hotMass +
        Real.log r.cold * d.coldMass) := by
  have hi : Integrable
      (fun x => g.cp * massTransport g d logarithm x) g.fluid.vol :=
    (h.mass_integrable logarithm).const_mul g.cp
  have hz : Integrable (fun _ : Y => (0 : ℝ)) s.vol := by simp
  have hl :
      (fun x => Global.streamLogDensity g.cp
        (state g s (Sum.inl x)).temperature 0
        (massGradient g s d (Sum.inl x))) =ᵐ[g.fluid.vol]
      (fun x => g.cp * massTransport g d logarithm x) :=
    Filter.Eventually.of_forall fun x => log_mass_density g d x
  have hr :
      (fun y => Global.streamLogDensity g.cp
        (state g s (Sum.inr y)).temperature 0
        (massGradient g s d (Sum.inr y))) =ᵐ[s.vol]
      (fun _ => (0 : ℝ)) := by
    apply Filter.Eventually.of_forall
    intro y
    change Global.streamLogDensity g.cp (s.base.value y) 0 0 = 0
    simp [Global.streamLogDensity]
  have he := joined_integral
    (fun z => Global.streamLogDensity g.cp
      (state g s z).temperature 0 (massGradient g s d z))
    hi hz hl hr
  rw [integral_zero, add_zero, integral_const_mul,
    h.mass_green logarithm] at he
  exact he

def streaming :
    Global.Streaming r (domain g s)
      (fun z => (state g s z).temperature) where
  cp := g.cp
  divMass := fun _ => 0
  massGrad := massGradient g s d
  hotMass := d.hotMass
  coldMass := d.coldMass
  divergence_free := Filter.Eventually.of_forall fun _ => rfl
  hot_zero := h.hot_zero
  cold_zero := h.cold_zero
  log_integrable := h.log_part.1
  green := h.log_part.2

/-! ### Construction of Global.Tests -/

def tests : Global.Tests r (domain g s) (powers g s d) where
  state := state g s
  admissible := h.admissible
  streaming := h.streaming
  fluid_integrable := h.fluid_part.1
  solid_integrable := h.solid_part.1
  viscous_integrable := h.viscous_part.1
  test_integrable := h.thermal_part.1
  conduction_integrable := h.conduction_part.1
  fluid_total := h.fluid_part.2.symm
  solid_total := h.solid_part.2.symm
  acousticTest := acousticAction g reciprocal
  heatTest := heatAction r g s d reciprocal
  weightedDrive := weightedDrive g
  sourceFluid := g.fluid.load g.heat (secondTest g.fluid)
  sourceSolid := s.load (solidSource g.ω s C) (secondTest s)
  testFluid :=
    ∫ x, g.fluid.diffusion (secondTest g.fluid) x ∂g.fluid.vol
  testSolid :=
    ∫ y, s.diffusion (secondTest s) y ∂s.vol
  interfacePairing := wallPairing g
  outerFluidPairing :=
    ∫ y, g.fluid.exchange (secondTest g.fluid) y ∂g.fluid.area
  outerSolidPairing :=
    ∫ y, s.exchange (secondTest s) y ∂s.area
  outerFluid_zero := second_exchange_zero h.fluid_exchange
  outerSolid_zero := second_exchange_zero (closed_exchange h.solid_closed)
  greenFluid := fluid_green g
  greenSolid := solid_green h.weak
  solid_equation := second_solid_zero g.ω s C
  test_split := h.thermal_part.2.symm
  acoustic_equation := by
    rw [h.viscous_part.2]
    exact h.acoustic_balance
  heat_green := by
    rw [h.conduction_part.2]
    exact h.heat_balance

/--
An immediate consequence of the constructed tests is the weighted
joint thermal identity, with no background equilibrium hypothesis.
-/
theorem weighted_thermal_balance :
    g.fluid.load g.heat (secondTest g.fluid) =
      -(∫ z, (state g s z).thermalTest ∂domain g s) :=
  h.tests.interface_cancellation

/-! ### The unsplit second-order law and its two specializations -/

theorem total_transport_integral :
    (∫ x, totalTransport g d reciprocal x ∂g.fluid.vol) =
      (∫ x, acousticTransport g reciprocal x ∂g.fluid.vol) +
      (∫ x, fluidHeatTransport g reciprocal x ∂g.fluid.vol) -
      g.cp * (∫ x, massTransport g d logarithm x ∂g.fluid.vol) := by
  have hi := h.acoustic_transport_integrable
  have hj := h.fluid_heat_integrable
  have hk : Integrable
      (fun x => g.cp * massTransport g d logarithm x) g.fluid.vol :=
    (h.mass_integrable logarithm).const_mul g.cp
  calc
    _ = ∫ x, acousticTransport g reciprocal x +
        fluidHeatTransport g reciprocal x -
        g.cp * massTransport g d logarithm x ∂g.fluid.vol := by
          apply integral_congr_ae
          filter_upwards [h.weak.fluid_regular.base_pos] with x hx
          exact total_transport_split g d x hx
    _ = _ := by
      rw [integral_sub (f := fun x => acousticTransport g reciprocal x +
        fluidHeatTransport g reciprocal x) (hi.add hj) hk, integral_add hi hj,
        integral_const_mul]

/--
This equality identifies the entropy residual of the constructed
tests with the reciprocal-temperature action of the physical total
flux. It holds before imposing second-order energy conservation.
-/
theorem entropyResidual_eq :
    h.tests.entropyResidual = totalResidual r g s d reciprocal := by
  change acousticAction g reciprocal + heatAction r g s d reciprocal +
    h.streaming.energy = totalResidual r g s d reciprocal
  rw [h.streaming.energy_zero]
  unfold totalResidual acousticAction heatAction
  rw [h.total_transport_integral, h.mass_green logarithm,
    h.hot_zero, h.cold_zero]
  ring

theorem first_law (he : EnergyLaw r g s d) :
    (powers g s d).coldHeat =
      (powers g s d).hotHeat - (powers g s d).work := by
  have hu := he unity
  simp [totalResidual, portAction, heatPort, unity,
    totalTransport, solidHeatTransport, profileGradient, dot3,
    h.hot_zero, h.cold_zero] at hu
  change d.coldHeat = d.hotHeat - g.acousticWork
  unfold Gas.acousticWork
  linarith only [hu]

theorem entropyResidual_zero (he : EnergyLaw r g s d) :
    h.tests.entropyResidual = 0 := by
  rw [h.entropyResidual_eq]
  exact he reciprocal

/--
The integrated Clausius identity with the full thermal correction
and the unsplit conservation residual still visible.
-/
theorem clausius_with_residual :
    (powers g s d).portEntropy r =
      (∫ z, (state g s z).production ∂domain g s) +
        totalResidual r g s d reciprocal := by
  rw [← h.entropyResidual_eq]
  exact h.tests.clausius_identity

theorem clausius_identity (he : EnergyLaw r g s d) :
    (powers g s d).portEntropy r =
      ∫ z, (state g s z).production ∂domain g s := by
  rw [h.clausius_with_residual, he reciprocal, add_zero]

theorem clausius_bound (he : EnergyLaw r g s d) :
    (powers g s d).total ≤
      r.hot * (powers g s d).portEntropy r := by
  rw [h.clausius_identity he]
  exact h.tests.total_le_hot_production

/-! ### Matching the acoustic remainder of Theorem 3.1 -/

def backgroundDivergence (g : Gas X B W) (s : Phase Y E W) :
    X ⊕ Y → ℝ :=
  Sum.elim g.fluid.divQ₀ s.divQ₀

omit h in
theorem remainder_density (a : Phase X B W) (x : X) :
    Global.amplitudeSq (a.theta.value x) * a.divQ₀ x =
      4 * a.backgroundSource a.weight x := by
  rw [amplitude_eq]
  change ampSq (a.theta.value x) * a.divQ₀ x =
    4 * (a.divQ₀ x * ampSq (a.theta.value x) / 4)
  ring

theorem remainder_part :
    Integrable (fun z => Global.amplitudeSq (state g s z).theta *
      backgroundDivergence g s z) (domain g s) ∧
    (∫ z, Global.amplitudeSq (state g s z).theta *
      backgroundDivergence g s z ∂domain g s) =
      4 * g.fluid.remainder + 4 * s.remainder := by
  have hf : Integrable
      (fun x => 4 * g.fluid.backgroundSource g.fluid.weight x)
      g.fluid.vol :=
    (h.weak.fluid_regular.source_integrable _
      h.weak.fluid_regular.weight_test).const_mul 4
  have hs : Integrable
      (fun y => 4 * s.backgroundSource s.weight y) s.vol :=
    (h.weak.solid_regular.source_integrable _
      h.weak.solid_regular.weight_test).const_mul 4
  have he := joined_integral
    (fun z => Global.amplitudeSq (state g s z).theta *
      backgroundDivergence g s z)
    hf hs
    (Filter.Eventually.of_forall fun x => remainder_density g.fluid x)
    (Filter.Eventually.of_forall fun y => remainder_density s y)
  rw [integral_const_mul, integral_const_mul] at he
  exact he

theorem meanRemainder_eq :
    Global.meanRemainder (domain g s)
      (fun z => (state g s z).theta) (backgroundDivergence g s) =
      g.fluid.remainder + s.remainder := by
  unfold Global.meanRemainder
  rw [h.remainder_part.2]
  ring

theorem workResidual_eq :
    (powers g s d).workResidual =
      Global.meanRemainder (domain g s)
        (fun z => (state g s z).theta) (backgroundDivergence g s) := by
  rw [h.meanRemainder_eq]
  change g.acousticWork -
    (g.drive - (g.viscousLoss + g.fluid.thermalLoss + s.thermalLoss) +
      (g.fluid.boundary + s.boundary)) =
    g.fluid.remainder + s.remainder
  rw [h.weak.integrated_balance]
  ring

theorem equilibrium_work
    (hf : ∀ᵐ x ∂g.fluid.vol, g.fluid.divQ₀ x = 0)
    (hs : ∀ᵐ y ∂s.vol, s.divQ₀ y = 0) :
    (powers g s d).work =
      (powers g s d).drive - (powers g s d).total +
        (powers g s d).boundary := by
  change g.acousticWork =
    g.drive - (g.viscousLoss + g.fluid.thermalLoss + s.thermalLoss) +
      (g.fluid.boundary + s.boundary)
  rw [h.weak.equilibrium_balance hf hs]
  ring

/--
The two amplitude-family assumptions control the very remainder
produced by the first-order weak solution.
-/
theorem workResidual_fourth_order {M N ε : ℝ}
    (hM : 0 ≤ M)
    (htheta : ∀ᵐ z ∂domain g s,
      Global.amplitudeSq (state g s z).theta ≤ M * ε ^ 2)
    (hi : Integrable
      (fun z => |backgroundDivergence g s z|) (domain g s))
    (hd : (∫ z, |backgroundDivergence g s z| ∂domain g s) ≤
      N * ε ^ 2) :
    |(powers g s d).workResidual| ≤ M * N / 4 * ε ^ 4 := by
  rw [h.workResidual_eq]
  exact Global.meanRemainder_fourth_order hM htheta
    h.remainder_part.1 hi hd

/--
The exact-case connection to the global comparison theorems.
The drive inequality is the separate conditional hypothesis of
Theorem 3.4. All three balance premises are discharged here.
-/
theorem exact_estimates {a : ℝ}
    (he : EnergyLaw r g s d)
    (hf : ∀ᵐ x ∂g.fluid.vol, g.fluid.divQ₀ x = 0)
    (hs : ∀ᵐ y ∂s.vol, s.divQ₀ y = 0)
    (hd : a * |g.drive| ≤ g.viscousLoss + g.fluid.thermalLoss) :
    Global.Estimates r (powers g s d) a 0 := by
  apply h.tests.exact_estimates
  · exact h.first_law he
  · exact h.entropyResidual_zero he
  · exact h.equilibrium_work hf hs
  · exact hd

end Data

/-!
The remaining analytic boundary is the realization of the indicated
Sobolev test spaces and conormal traces, including the velocity
multiplier, and the independent second-order conservation and mass
laws. The global drive inequality and the amplitude-family bounds
remain separate physical hypotheses. The weighted acoustic and thermal
pairings above require neither a drive estimate nor a sign assumption
on the modified thermal boundary flux.
-/

end Thermoviscous.WeightedTests
