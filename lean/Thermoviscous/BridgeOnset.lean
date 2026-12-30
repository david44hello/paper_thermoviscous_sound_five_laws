-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Balance
public import Thermoviscous.Marginal

@[expose] public section
noncomputable section
namespace Thermoviscous.BridgeOnset

open MeasureTheory Filter Real
open Thermoviscous.Balance
open scoped RealInnerProductSpace ENNReal

set_option maxHeartbeats 2400000

/-!
## Common realization of the fractional balance and the onset bound

Coordinates are rotated so that the prescribed affine temperature
gradient is along coordinate zero. The sign of its scalar component
is retained.

The outside inputs are the variational solution of `Balance`, ordinary
Sobolev test-space closure and integrability, and a realified L²
representation of the weak derivatives of `Korn`. In particular the
representation specifies the action of multiplication by √ζ on fields.

The fluid entropy equation and background Green identity used by `Korn`
are obtained by zero extension of tests in the joint phase equations.
The mechanical identifications use the L² square formula, including
polarization for pressure work.
-/

abbrev Space := EuclideanSpace ℝ Axis
abbrev ScalarJet := Korn.Jet Space

section Coordinates

def coords (f : Axis → ℝ) : Space :=
  WithLp.toLp 2 f

theorem coords_apply (f : Axis → ℝ) (j : Axis) :
    coords f j = f j := rfl

theorem dot_coords (v w : Space) :
    ⟪v, w⟫ = ∑ j : Axis, v j * w j := by
  change (∑ j : Axis, ⟪v j, w j⟫) = _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

def jetR (z : ℂ) (v : Vector3) : ScalarJet :=
  ⟨z.re, coords fun j => (v j).re⟩

def jetI (z : ℂ) (v : Vector3) : ScalarJet :=
  ⟨z.im, coords fun j => (v j).im⟩

theorem jet_square (z : ℂ) (v : Vector3) :
    Korn.normSq (jetR z v).grad + Korn.normSq (jetI z v).grad =
      vectorSq v := by
  unfold Korn.normSq
  rw [dot_coords, dot_coords, ← Finset.sum_add_distrib]
  rfl

theorem scale_square (a : ℝ) (z : ℂ) :
    ampSq (realScale a z) = a ^ 2 * ampSq z := by
  unfold ampSq
  rw [realPair_scale_left, realPair_scale_right]
  ring

theorem half_pair_polarization (z w : ℂ) :
    realPair z w / 2 =
      (1 / 4 : ℝ) * (ampSq (z + w) - ampSq z - ampSq w) := by
  simp [ampSq, realPair]
  ring

end Coordinates

section IntegralTools

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

theorem integrate_family {ι : Type*} (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i, Integrable (f i) m) :
    Integrable (fun x => ∑ i ∈ s, f i x) m ∧
    (∫ x, ∑ i ∈ s, f i x ∂m) =
      ∑ i ∈ s, ∫ x, f i x ∂m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hf i).add ih.1, ?_⟩
    rw [integral_add (hf i) ih.1, ih.2]

end IntegralTools

section PhysicalFields

variable {X B W : Type}
variable [MeasurableSpace X] [MeasurableSpace B]

def baseJet (b : RealField X B W) (x : X) : ScalarJet :=
  ⟨b.value x, coords (b.grad x)⟩

def thermalR (v : ThermalField X B W) (x : X) : ScalarJet :=
  jetR (v.value x) (v.grad x)

def thermalI (v : ThermalField X B W) (x : X) : ScalarJet :=
  jetI (v.value x) (v.grad x)

def velocityR (v : VelocityField X B W) (i : Axis) (x : X) :
    ScalarJet :=
  jetR (v.value x i) (fun j => v.grad x j i)

def velocityI (v : VelocityField X B W) (i : Axis) (x : X) :
    ScalarJet :=
  jetI (v.value x i) (fun j => v.grad x j i)

def weightedEntropy (g : Gas X B W) (x : X) : ℂ :=
  entropyAmplitude (g.capacity x) (g.fluid.temp.value x) (g.pressure x)

/-- All the scalar data are read from the same gas and its quotient field. -/
def point (g : Gas X B W) (a : ℝ) (x : X) : Korn.PointData Space where
  T := baseJet g.fluid.base x
  a := a
  κ := g.fluid.conductivity x
  μ := g.μ x
  ρ := g.density x
  uR := velocityR g.velocity 0 x
  uI := velocityI g.velocity 0 x
  θR := thermalR g.fluid.theta x
  θI := thermalI g.fluid.theta x
  sR := (weightedEntropy g x).re
  sI := (weightedEntropy g x).im

def AxialBackground (g : Gas X B W) (a : ℝ) : Prop :=
  ∀ᵐ x ∂g.fluid.vol, ∀ j : Axis,
    g.fluid.base.grad x j = if j = 0 then a else 0

theorem advection_axial (g : Gas X B W) (a : ℝ) (x : X)
    (hx : ∀ j : Axis,
      g.fluid.base.grad x j = if j = 0 then a else 0) :
    g.advection x = realScale a (g.velocity.value x 0) := by
  simp [Gas.advection, advectiveDerivative, hx, Axis, Fin.sum_univ_succ]

theorem entropy_components (g : Gas X B W) (a : ℝ) (x : X) :
    (point g a x).sR =
        g.capacity x * (g.fluid.temp.value x).re - (g.pressure x).re ∧
    (point g a x).sI =
        g.capacity x * (g.fluid.temp.value x).im - (g.pressure x).im := by
  exact ⟨rfl, rfl⟩

theorem drive_density (g : Gas X B W) (a : ℝ) (x : X)
    (hx : ∀ j : Axis,
      g.fluid.base.grad x j = if j = 0 then a else 0) :
    g.driveDensity x = -(point g a x).entropyPair / 2 := by
  unfold Gas.driveDensity driveTerm
  rw [advection_axial g a x hx]
  unfold ratio
  rw [realPair_scale_right, realPair_scale_right]
  unfold Korn.PointData.entropyPair
  rw [Korn.PointData.logTestR_val, Korn.PointData.logTestI_val]
  simp only [Korn.PointData.logSlope, point, baseJet, weightedEntropy,
    velocityR, velocityI, jetR, jetI, realPair]
  ring

theorem drive_eq (g : Gas X B W) (a : ℝ)
    (ha : AxialBackground g a) :
    g.drive = Korn.drive g.fluid.vol (point g a) := by
  unfold Gas.drive Korn.drive
  calc
    _ = ∫ x, (-(1 / 2 : ℝ)) * (point g a x).entropyPair
          ∂g.fluid.vol := by
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      rw [drive_density g a x hx]
      ring
    _ = _ := by
      rw [integral_const_mul]
      ring

theorem thermal_density (g : Gas X B W) (a : ℝ) (x : X) :
    (point g a x).thermal = 2 * g.fluid.lossDensity x := by
  change g.fluid.conductivity x * g.fluid.base.value x *
      (Korn.normSq
          (jetR (g.fluid.theta.value x) (g.fluid.theta.grad x)).grad +
        Korn.normSq
          (jetI (g.fluid.theta.value x) (g.fluid.theta.grad x)).grad) =
    2 * (g.fluid.conductivity x * g.fluid.base.value x / 2 *
      vectorSq (g.fluid.theta.grad x))
  rw [jet_square]
  ring

theorem thermal_eq (g : Gas X B W) (a : ℝ) :
    g.fluid.thermalLoss = Korn.thermalLoss g.fluid.vol (point g a) := by
  unfold Phase.thermalLoss Korn.thermalLoss
  simp only [thermal_density]
  rw [integral_const_mul]
  ring

theorem thermal_integrable (g : Gas X B W) (a : ℝ)
    (h : g.fluid.Regular) :
    Integrable (fun x => (point g a x).thermal) g.fluid.vol := by
  apply (h.loss_integrable.const_mul 2).congr
  exact Eventually.of_forall fun x => (thermal_density g a x).symm

/-- Recovery of the two real components of the original temperature
gradient from the fractional-temperature jets. -/
theorem temperature_gradient (g : Gas X B W) (a : ℝ) (x : X)
    (ht : g.fluid.base.value x ≠ 0) (j : Axis) :
    (point g a x).temperatureR.grad j =
        (g.fluid.temp.grad x j).re ∧
    (point g a x).temperatureI.grad j =
        (g.fluid.temp.grad x j).im := by
  have h := reconstruct_derivative (g.fluid.temp.value x)
    (g.fluid.temp.grad x j) (g.fluid.base.value x)
    (g.fluid.base.grad x j) ht
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  change (g.fluid.temp.grad x j).re =
    g.fluid.base.value x * (g.fluid.theta.grad x j).re +
      g.fluid.base.grad x j * (g.fluid.theta.value x).re at hr
  change (g.fluid.temp.grad x j).im =
    g.fluid.base.value x * (g.fluid.theta.grad x j).im +
      g.fluid.base.grad x j * (g.fluid.theta.value x).im at hi
  constructor
  · change g.fluid.base.value x * (g.fluid.theta.grad x j).re +
        (g.fluid.theta.value x).re * g.fluid.base.grad x j =
      (g.fluid.temp.grad x j).re
    rw [mul_comm (g.fluid.theta.value x).re]
    exact hr.symm
  · change g.fluid.base.value x * (g.fluid.theta.grad x j).im +
        (g.fluid.theta.value x).im * g.fluid.base.grad x j =
      (g.fluid.temp.grad x j).im
    rw [mul_comm (g.fluid.theta.value x).im]
    exact hi.symm

end PhysicalFields

section TestFields

variable {X B W : Type}

def scalarLift (f : X → ScalarJet) (o : B → ℝ) (w : W → ℝ) :
    ThermalField X B W where
  value x := ⟨(f x).val, 0⟩
  grad x j := ⟨(f x).grad j, 0⟩
  outer y := ⟨o y, 0⟩
  wall y := ⟨w y, 0⟩

def pairTest (r i : X → ScalarJet) : ThermalField X B W where
  value x := ⟨(r x).val, (i x).val⟩
  grad x j := ⟨(r x).grad j, (i x).grad j⟩
  outer _ := 0
  wall _ := 0

def productTest (f : X → ScalarJet) : RealField X B W where
  value x := (f x).val
  grad x j := (f x).grad j
  outer _ := 0
  wall _ := 0

def zeroThermal : ThermalField X B W where
  value _ := 0
  grad _ _ := 0
  outer _ := 0
  wall _ := 0

theorem traceField_ext {A : Type} {v w : TraceField X B W A}
    (hv : ∀ x, v.value x = w.value x)
    (hg : ∀ x j, v.grad x j = w.grad x j)
    (ho : ∀ y, v.outer y = w.outer y)
    (hw : ∀ y, v.wall y = w.wall y) :
    v = w := by
  have h₁ : v.value = w.value := funext hv
  have h₂ : v.grad = w.grad := funext fun x => funext (hg x)
  have h₃ : v.outer = w.outer := funext ho
  have h₄ : v.wall = w.wall := funext hw
  cases v
  cases w
  simp only [TraceField.mk.injEq]
  exact ⟨h₁, h₂, h₃, h₄⟩

theorem scalar_product (f k : X → ScalarJet)
    (o : B → ℝ) (w : W → ℝ) :
    (scalarLift f o w).realProduct (scalarLift k 0 0) =
      productTest (fun x => (f x).product (k x)) := by
  apply traceField_ext
  · intro x
    change (f x).val * (k x).val + 0 * 0 =
      (f x).val * (k x).val
    ring
  · intro x j
    change ((f x).grad j * (k x).val + 0 * 0) +
        ((f x).val * (k x).grad j + 0 * 0) =
      (f x).val * (k x).grad j + (k x).val * (f x).grad j
    ring
  · intro y
    change o y * 0 + 0 * 0 = 0
    ring
  · intro y
    change w y * 0 + 0 * 0 = 0
    ring

theorem scalar_divide (f : X → ScalarJet) (b : RealField X B W) :
    (scalarLift f 0 0).divide b =
      scalarLift (fun x => (f x).quotientBy (baseJet b x)) 0 0 := by
  apply traceField_ext
  · intro x
    apply Complex.ext
    · change 1 / b.value x * (f x).val = (f x).val / b.value x
      ring
    · change 1 / b.value x * 0 = 0
      ring
  · intro x j
    apply Complex.ext
    · change 1 / b.value x *
          ((f x).grad j - b.grad x j * (1 / b.value x * (f x).val)) =
        1 / b.value x * (f x).grad j -
          ((f x).val / b.value x / b.value x) * b.grad x j
      ring
    · change 1 / b.value x * (0 - b.grad x j * (1 / b.value x * 0)) = 0
      ring
  · intro y
    exact ratio_zero_left _
  · intro y
    exact ratio_zero_left _

variable [MeasurableSpace X] [MeasurableSpace B]

def RegularJet (b : Phase X B W) (f : X → ScalarJet) : Prop :=
  ∃ (o : B → ℝ) (w : W → ℝ), b.test (scalarLift f o w)

def WallJet (b : Phase X B W) (f : X → ScalarJet) : Prop :=
  b.test (scalarLift f 0 0)

def GreenJet (b : Phase X B W) (f : X → ScalarJet) : Prop :=
  b.greenTest (productTest f)

theorem wall_regular {b : Phase X B W} {f : X → ScalarJet}
    (h : WallJet b f) : RegularJet b f :=
  ⟨0, 0, h⟩

theorem wall_product {b : Phase X B W} (hb : b.Regular)
    {f k : X → ScalarJet}
    (hf : RegularJet b f) (hk : WallJet b k) :
    GreenJet b (fun x => (f x).product (k x)) := by
  obtain ⟨o, w, hf⟩ := hf
  have h := hb.product_test (scalarLift f o w) (scalarLift k 0 0) hf hk
  rw [scalar_product] at h
  exact h

theorem wall_divide {b : Phase X B W} (hb : b.Regular)
    {f : X → ScalarJet} (hf : WallJet b f) :
    WallJet b (fun x => (f x).quotientBy (baseJet b.base x)) := by
  have h := hb.divide_test (scalarLift f 0 0) hf
  rw [scalar_divide] at h
  exact h

theorem zero_heatForm (b : Phase X B W) (h : X → ℂ) :
    b.heatForm h zeroThermal = 0 := by
  simp [Phase.heatForm, Phase.load, Phase.sourcePair,
    Phase.diffusion, Phase.exchange, zeroThermal]

theorem zero_greenForm (b : Phase X B W) :
    b.greenForm
      ((zeroThermal : ThermalField X B W).realProduct zeroThermal) = 0 := by
  simp [Phase.greenForm, Phase.backgroundTransport,
    Phase.backgroundSource, Phase.backgroundTrace,
    TraceField.realProduct, pairDerivative, zeroThermal]

end TestFields

section WeakIdentification

variable {X B W : Type}
variable [MeasurableSpace X] [MeasurableSpace B]

/-- The source contraction before the advective cancellation. -/
theorem source_pair_identity (g : Gas X B W) (a : ℝ)
    (r i : X → ScalarJet) (x : X)
    (hx : ∀ j : Axis,
      g.fluid.base.grad x j = if j = 0 then a else 0) :
    g.ω * (point g a x).rate (r x) (i x) +
      (point g a x).advection g.cp (r x) (i x) =
    2 * Phase.sourcePair g.heat
      (pairTest (B := B) (W := W) r i) x := by
  unfold Phase.sourcePair Gas.heat
  rw [advection_axial g a x hx]
  simp only [entropySource, Korn.PointData.rate,
    Korn.PointData.advection, point, weightedEntropy,
    velocityR, velocityI, jetR, jetI, Gas.capacity,
    pairTest, realPair, rotate, realScale,
    Complex.add_re, Complex.add_im]
  ring

/-- The factor two removes the time-average convention of `Balance`. -/
theorem diffusion_pair_identity (g : Gas X B W) (a : ℝ)
    (r i : X → ScalarJet) (x : X)
    (ht : g.fluid.base.value x ≠ 0) :
    (point g a x).conduction (r x) (i x) =
      2 * g.fluid.diffusion (pairTest r i) x := by
  unfold Korn.PointData.conduction
  rw [dot_coords, dot_coords, ← Finset.sum_add_distrib]
  have hsum :
      (∑ j : Axis,
        ((point g a x).temperatureR.grad j * (r x).grad j +
         (point g a x).temperatureI.grad j * (i x).grad j)) =
      ∑ j : Axis, realPair (g.fluid.temp.grad x j)
        ((pairTest (B := B) (W := W) r i).grad x j) := by
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨hr, hi⟩ := temperature_gradient g a x ht j
    rw [hr, hi]
    rfl
  rw [hsum]
  change g.fluid.conductivity x *
      (∑ j : Axis, realPair (g.fluid.temp.grad x j)
        ((pairTest (B := B) (W := W) r i).grad x j)) =
    2 * (g.fluid.conductivity x / 2 *
      (∑ j : Axis, realPair (g.fluid.temp.grad x j)
        ((pairTest (B := B) (W := W) r i).grad x j)))
  ring

theorem background_pair_identity (g : Gas X B W) (a : ℝ)
    (f : X → ScalarJet) (x : X) :
    (point g a x).drift (f x) =
      4 * g.fluid.backgroundTransport (productTest f) x := by
  unfold Korn.PointData.drift
  rw [dot_coords]
  change g.fluid.conductivity x *
      (∑ j : Axis, g.fluid.base.grad x j * (f x).grad j) =
    4 * (g.fluid.conductivity x / 4 *
      (∑ j : Axis, g.fluid.base.grad x j * (f x).grad j))
  ring

end WeakIdentification

section ClosedProblem

variable {X B W Y U : Type}
variable [MeasurableSpace X] [MeasurableSpace B]
variable [MeasurableSpace Y] [MeasurableSpace U]

/--
Analytic realization of admissible scalar tests.

`split` and `combine` are the realification and complexification
properties of the scalar Sobolev space. The velocity components have
zero trace on the closed fluid boundary. `weighted` is the usual L∞
multiplier property for the indicated background coefficient.

No weak equation or integral cancellation is included in these data.
-/
structure TestRealization (g : Gas X B W) (a : ℝ) : Prop where
  scale : ∀ (f : X → ScalarJet) (c : ℝ), WallJet g.fluid f →
    WallJet g.fluid (fun x => (f x).scale c)
  split : ∀ v, g.fluid.test v →
    RegularJet g.fluid (thermalR v) ∧
    RegularJet g.fluid (thermalI v)
  combine : ∀ r i, WallJet g.fluid r → WallJet g.fluid i →
    g.fluid.test (pairTest r i)
  velocity_components : ∀ v, g.velocityTest v → v.wall = 0 →
    ∀ j : Axis, WallJet g.fluid (velocityR v j) ∧
      WallJet g.fluid (velocityI v j)
  gradient_integrable : ∀ f, WallJet g.fluid f →
    Integrable (fun x => Korn.normSq (f x).grad) g.fluid.vol
  entropy_products : ∀ f, WallJet g.fluid f →
    Integrable (fun x => (weightedEntropy g x).re * (f x).val)
      g.fluid.vol ∧
    Integrable (fun x => (weightedEntropy g x).im * (f x).val)
      g.fluid.vol
  weighted : ∀ f : X → ℝ, Integrable f g.fluid.vol →
    Integrable (fun x =>
      g.fluid.conductivity x * g.fluid.base.value x *
        (a / g.fluid.base.value x) ^ 2 * f x) g.fluid.vol

/--
Case A1 with the boundary and equilibrium conditions stated in the
variables of the integrated balance. The proof also permits any
positive conductivity for which these hypotheses hold.
-/
structure Resonator (g : Gas X B W) (s : Phase Y U W)
    (C : Y → ℝ) (a μ : ℝ) : Prop where
  solution : WeakSolution g s C
  tests : TestRealization g a
  solid_zero : s.test zeroThermal
  no_ports : g.fluid.area = 0
  fluid_equilibrium : ∀ᵐ x ∂g.fluid.vol, g.fluid.divQ₀ x = 0
  solid_equilibrium : ∀ᵐ y ∂s.vol, s.divQ₀ y = 0
  solid_boundary : s.ClosedBoundary
  direction : AxialBackground g a
  viscosity : ∀ᵐ x ∂g.fluid.vol, g.μ x = μ
  viscosity_pos : 0 < μ
  conductivity_pos : ∀ᵐ x ∂g.fluid.vol, 0 < g.fluid.conductivity x

namespace Resonator

variable {g : Gas X B W} {s : Phase Y U W} {C : Y → ℝ}
variable {a μ : ℝ}
variable (A : Resonator g s C a μ)
include A

theorem cp_pos : 0 < g.cp :=
  lt_trans A.solution.gas_constant_pos A.solution.cp_gt

theorem positive :
    ∀ᵐ x ∂g.fluid.vol,
      0 < (point g a x).T.val ∧
      0 < (point g a x).κ ∧ 0 < (point g a x).μ := by
  filter_upwards [A.solution.fluid_regular.base_pos,
    A.conductivity_pos, A.viscosity] with x ht hk hm
  exact ⟨ht, hk, show 0 < g.μ x by rw [hm]; exact A.viscosity_pos⟩

theorem wall_neg (f : X → ScalarJet) (hf : WallJet g.fluid f) :
    WallJet g.fluid (fun x => (f x).neg) := by
  have h := A.tests.scale f (-1) hf
  have e : (fun x => (f x).scale (-1)) =
      (fun x => (f x).neg) := by
    funext x
    simp [Korn.Jet.scale, Korn.Jet.neg]
  rw [e] at h
  exact h

theorem wall_multiplier (f : X → ScalarJet) (hf : WallJet g.fluid f) :
    WallJet g.fluid
      (fun x => (point g a x).T.logTest (point g a x).a (f x)) :=
  wall_divide A.solution.fluid_regular (A.tests.scale f a hf)

theorem velocity_real :
    WallJet g.fluid (fun x => (point g a x).uR) :=
  (A.tests.velocity_components g.velocity
    A.solution.velocity_test A.solution.no_slip 0).1

theorem velocity_imag :
    WallJet g.fluid (fun x => (point g a x).uI) :=
  (A.tests.velocity_components g.velocity
    A.solution.velocity_test A.solution.no_slip 0).2

theorem theta_real :
    RegularJet g.fluid (fun x => (point g a x).θR) :=
  (A.tests.split g.fluid.theta A.solution.fluid_regular.theta_test).1

theorem theta_imag :
    RegularJet g.fluid (fun x => (point g a x).θI) :=
  (A.tests.split g.fluid.theta A.solution.fluid_regular.theta_test).2

theorem test_real :
    WallJet g.fluid (fun x => (point g a x).wR) :=
  A.wall_multiplier _ A.velocity_real

theorem test_imag :
    WallJet g.fluid (fun x => (point g a x).wI) :=
  A.wall_multiplier _ A.velocity_imag

/-- Restriction of the joint weak thermal equation to a zero extension. -/
theorem restricted_heat (r i : X → ScalarJet)
    (hr : WallJet g.fluid r) (hi : WallJet g.fluid i) :
    (∫ x, Phase.sourcePair g.heat
        (pairTest (B := B) (W := W) r i) x ∂g.fluid.vol) +
      (∫ x, g.fluid.diffusion (pairTest r i) x ∂g.fluid.vol) = 0 := by
  have ht := A.solution.thermal (pairTest r i) zeroThermal
    (A.tests.combine r i hr hi) A.solid_zero rfl
  rw [zero_heatForm, add_zero] at ht
  unfold Phase.heatForm Phase.load at ht
  have he :
      (∫ y, g.fluid.exchange (pairTest r i) y ∂g.fluid.area) = 0 := by
    simp [A.no_ports]
  rw [he, sub_zero] at ht
  exact ht

/--
The three separate integrability assertions and the real weak entropy
equation follow from the same complex source and diffusion pairings.
-/
theorem entropy (r i : X → ScalarJet)
    (hr : WallJet g.fluid r) (hi : WallJet g.fluid i) :
    Korn.EntropyEquation g.fluid.vol (point g a) g.ω g.cp r i := by
  let v : ThermalField X B W := pairTest r i
  have hv : g.fluid.test v := A.tests.combine r i hr hi
  have ir : Integrable
      (fun x => (point g a x).rate (r x) (i x)) g.fluid.vol := by
    exact (A.tests.entropy_products i hi).1.sub
      (A.tests.entropy_products r hr).2
  have isrc := A.solution.fluid_load_integrable v hv
  have idiff := A.solution.fluid_regular.diffusion_integrable v hv
  have esrc :
      (fun x => g.ω * (point g a x).rate (r x) (i x) +
        (point g a x).advection g.cp (r x) (i x)) =ᵐ[g.fluid.vol]
      (fun x => 2 * Phase.sourcePair g.heat v x) := by
    filter_upwards [A.direction] with x hx
    exact source_pair_identity g a r i x hx
  have ediff :
      (fun x => (point g a x).conduction (r x) (i x)) =ᵐ[g.fluid.vol]
      (fun x => 2 * g.fluid.diffusion v x) := by
    filter_upwards [A.solution.fluid_regular.base_pos] with x hx
    exact diffusion_pair_identity g a r i x hx.ne'
  have ia : Integrable
      (fun x => (point g a x).advection g.cp (r x) (i x))
        g.fluid.vol := by
    apply ((isrc.const_mul 2).sub (ir.const_mul g.ω)).congr
    filter_upwards [esrc] with x hx
    change 2 * Phase.sourcePair g.heat v x -
        g.ω * (point g a x).rate (r x) (i x) =
      (point g a x).advection g.cp (r x) (i x)
    linarith only [hx]
  have ic : Integrable
      (fun x => (point g a x).conduction (r x) (i x))
        g.fluid.vol :=
    (idiff.const_mul 2).congr ediff.symm
  have hs := integral_congr_ae esrc
  rw [integral_add (ir.const_mul g.ω) ia,
    integral_const_mul, integral_const_mul] at hs
  have hd := integral_congr_ae ediff
  rw [integral_const_mul] at hd
  have he :
      (∫ x, Phase.sourcePair g.heat v x ∂g.fluid.vol) +
      (∫ x, g.fluid.diffusion v x ∂g.fluid.vol) = 0 :=
    A.restricted_heat r i hr hi
  refine ⟨ir, ia, ic, ?_⟩
  rw [hs, hd]
  linarith only [he]

/-- Restriction of the independent background Green formula.
The product test need only belong to the real Green test space. -/
theorem drift_zero (f : X → ScalarJet) (hf : GreenJet g.fluid f) :
    Integrable (fun x => (point g a x).drift (f x)) g.fluid.vol ∧
      (∫ x, (point g a x).drift (f x) ∂g.fluid.vol) = 0 := by
  let z : ThermalField Y U W := zeroThermal
  have hz : s.greenTest (z.realProduct z) :=
    A.solution.solid_regular.product_test z z A.solid_zero A.solid_zero
  have hg := A.solution.background_green (productTest f)
    (z.realProduct z) hf hz (by
      funext y
      simp [productTest, z, zeroThermal, TraceField.realProduct])
  have hs : s.greenForm (z.realProduct z) = 0 :=
    zero_greenForm s
  rw [hs, add_zero] at hg
  have hsource :
      (∫ x, g.fluid.backgroundSource (productTest f) x
        ∂g.fluid.vol) = 0 := by
    calc
      _ = ∫ _x, (0 : ℝ) ∂g.fluid.vol := by
        apply integral_congr_ae
        filter_upwards [A.fluid_equilibrium] with x hx
        simp [Phase.backgroundSource, hx]
      _ = 0 := by simp
  have htrace :
      (∫ y, g.fluid.backgroundTrace (productTest f) y
        ∂g.fluid.area) = 0 := by
    simp [A.no_ports]
  unfold Phase.greenForm at hg
  rw [hsource, htrace, add_zero, sub_zero] at hg
  have it := A.solution.fluid_regular.transport_integrable
    (productTest f) hf
  have he :
      (fun x => (point g a x).drift (f x)) =
        (fun x => 4 * g.fluid.backgroundTransport (productTest f) x) :=
    funext (background_pair_identity g a f)
  rw [he]
  refine ⟨it.const_mul 4, ?_⟩
  rw [integral_const_mul, hg, mul_zero]

theorem product_drift {f k : X → ScalarJet}
    (hf : RegularJet g.fluid f) (hk : WallJet g.fluid k) :
    Integrable (fun x =>
      (point g a x).drift ((f x).product (k x))) g.fluid.vol ∧
    (∫ x, (point g a x).drift ((f x).product (k x))
      ∂g.fluid.vol) = 0 :=
  A.drift_zero _ (wall_product A.solution.fluid_regular hf hk)

theorem speed_integrable :
    Integrable (fun x => (point g a x).speed) g.fluid.vol :=
  (A.tests.gradient_integrable _ A.velocity_real).add
    (A.tests.gradient_integrable _ A.velocity_imag)

theorem axial_integrable :
    Integrable (fun x => (point g a x).axial) g.fluid.vol := by
  apply (A.speed_integrable.const_mul μ).congr
  filter_upwards [A.viscosity] with x hx
  change μ * (point g a x).speed = g.μ x * (point g a x).speed
  rw [hx]

theorem target_integrable :
    Integrable (fun x => (point g a x).target) g.fluid.vol :=
  A.tests.weighted _ A.speed_integrable

/-- The fractional pairing is integrable by the first-order product
expansion, with the two background transports treated separately. -/
theorem fractional_integrable :
    Integrable (fun x => (point g a x).fractional) g.fluid.vol := by
  have hc := (A.entropy
    (fun x => (point g a x).wI.neg)
    (fun x => (point g a x).wR)
    (A.wall_neg _ A.test_imag) A.test_real).2.2.1
  have hi := (A.product_drift A.theta_imag A.test_real).1
  have hr := (A.product_drift A.theta_real A.test_imag).1
  apply ((hc.sub hi).add hr).congr
  filter_upwards [A.positive] with x hx
  change (point g a x).conduction
        (point g a x).wI.neg (point g a x).wR -
      (point g a x).drift
        ((point g a x).θI.product (point g a x).wR) +
      (point g a x).drift
        ((point g a x).θR.product (point g a x).wI) =
    (point g a x).fractional
  rw [Korn.PointData.conduction_quadrature,
    Korn.PointData.fractional_expansion _ hx.1.ne']
  ring

/-- Integrability of the transformed square follows from the curvature
expansion without an independent weighted-derivative estimate. -/
theorem transformed_integrable :
    Integrable (fun x => (point g a x).transformed) g.fluid.vol := by
  have ir := (A.product_drift (wall_regular A.test_real) A.test_real).1
  have ii := (A.product_drift (wall_regular A.test_imag) A.test_imag).1
  apply (A.target_integrable.sub ((ir.add ii).const_mul 2)).congr
  filter_upwards [A.positive] with x hx
  exact ((point g a x).curvature_expansion hx.1.ne').symm

/-- The actual `Korn.WeakFluid` associated with the two-phase solution. -/
def weakFluid :
    Korn.WeakFluid g.fluid.vol (point g a) g.ω g.cp where
  regular := RegularJet g.fluid
  wall := WallJet g.fluid
  productWall := GreenJet g.fluid
  wall_regular := fun _ hf => wall_regular hf
  wall_neg := A.wall_neg
  wall_multiplier := A.wall_multiplier
  product_admissible := fun _ _ hf hk =>
    wall_product A.solution.fluid_regular hf hk
  velocityR := A.velocity_real
  velocityI := A.velocity_imag
  thetaR := A.theta_real
  thetaI := A.theta_imag
  positive := A.positive
  entropy := A.entropy
  intThermal := thermal_integrable g a A.solution.fluid_regular
  intFractional := A.fractional_integrable
  intTransformed := A.transformed_integrable
  intTarget := A.target_integrable
  intAxial := A.axial_integrable

theorem backgroundGreen : A.weakFluid.BackgroundGreen := by
  intro f hf
  exact A.drift_zero f hf

theorem fractional_drive :
    2 * g.ω * g.drive =
      ∫ x, (point g a x).fractional ∂g.fluid.vol := by
  rw [drive_eq g a A.direction]
  exact A.weakFluid.fractional_ibp A.backgroundGreen

theorem curvature_cancellation :
    (∫ x, (point g a x).transformed ∂g.fluid.vol) =
      ∫ x, (point g a x).target ∂g.fluid.vol :=
  A.weakFluid.curvature_integral A.backgroundGreen

end Resonator

end ClosedProblem

section RealifiedL2

variable {X H : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/--
An L² realization by complex representatives. `square` is the
ordinary realified L² norm formula for an arbitrary represented field.
A representative may be changed on a null set.
-/
structure L2Representation (m : Measure X) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  rep : H → (X → ℂ) → Prop
  zero : rep 0 (fun _ => 0)
  add : ∀ {v w : H} {f k : X → ℂ}, rep v f → rep w k →
    rep (v + w) (fun x => f x + k x)
  scale : ∀ (a : ℝ) {v : H} {f : X → ℂ}, rep v f →
    rep (a • v) (fun x => realScale a (f x))
  congr : ∀ {v : H} {f k : X → ℂ}, rep v f → f =ᵐ[m] k → rep v k
  unique : ∀ {v : H} {f k : X → ℂ}, rep v f → rep v k → f =ᵐ[m] k
  square : ∀ {v : H} {f : X → ℂ}, rep v f →
    Integrable (fun x => ampSq (f x)) m ∧
      (∫ x, ampSq (f x) ∂m) = Korn.normSq v

namespace L2Representation

variable {m : Measure X}
variable (L : L2Representation m H)

theorem rep_sum {ι : Type*} (s : Finset ι)
    (v : ι → H) (f : ι → X → ℂ)
    (hf : ∀ i, L.rep (v i) (f i)) :
    L.rep (∑ i ∈ s, v i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact L.add (hf i) ih

theorem squares {ι : Type*} [Fintype ι]
    (v : ι → H) (f : ι → X → ℂ)
    (hf : ∀ i, L.rep (v i) (f i)) :
    Integrable (fun x => ∑ i, ampSq (f i x)) m ∧
    (∫ x, ∑ i, ampSq (f i x) ∂m) =
      ∑ i, Korn.normSq (v i) := by
  have h := integrate_family (m := m) Finset.univ
    (fun i x => ampSq (f i x)) (fun i => (L.square (hf i)).1)
  refine ⟨h.1, h.2.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  exact (L.square (hf i)).2

theorem zero_ae {v : H} {f : X → ℂ}
    (hf : L.rep v f) (hv : v = 0) :
    ∀ᵐ x ∂m, f x = 0 := by
  subst v
  exact L.unique hf L.zero

/-- Polarization recovers the half real pairing, including its
normalization, solely from the square representation. -/
theorem half_pair {v w : H} {f k : X → ℂ}
    (hf : L.rep v f) (hk : L.rep w k) :
    (∫ x, realPair (f x) (k x) / 2 ∂m) = ⟪v, w⟫ / 2 := by
  obtain ⟨if₁, ef⟩ := L.square hf
  obtain ⟨ik₁, ek⟩ := L.square hk
  obtain ⟨isum, esum⟩ := L.square (L.add hf hk)
  calc
    _ = ∫ x, (1 / 4 : ℝ) *
        (ampSq (f x + k x) - ampSq (f x) - ampSq (k x)) ∂m := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => half_pair_polarization _ _
    _ = (1 / 4 : ℝ) *
        (Korn.normSq (v + w) - Korn.normSq v - Korn.normSq w) := by
      rw [integral_const_mul, integral_sub (f := fun x => ampSq (f x + k x) - ampSq (f x)) (isum.sub if₁) ik₁,
        integral_sub isum if₁, esum, ef, ek]
    _ = _ := by
      simp only [Korn.normSq, inner_add_left, inner_add_right]
      rw [real_inner_comm w v]
      ring

end L2Representation

def pressureWork (p : H) : H →ₗ[ℝ] ℝ where
  toFun v := ⟪p, v⟫ / 2
  map_add' v w := by
    rw [inner_add_right]
    ring
  map_smul' a v := by
    change ⟪p, a • v⟫ / 2 = a * (⟪p, v⟫ / 2)
    rw [real_inner_smul_right]
    ring

theorem pressureWork_apply (p v : H) :
    pressureWork p v = ⟪p, v⟫ / 2 := rfl

end RealifiedL2

section DerivativeRepresentation

variable {X B W : Type}
variable [MeasurableSpace X] [MeasurableSpace B]
variable {V H S : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/--
Field data for the mechanical realization.

The first index of `g.velocity.grad` is the differentiation coordinate.
The index of `u` is the velocity component. The bulk operator is
specified on arbitrary representatives by pointwise multiplication.

There is no stress, pressure-work, divergence-norm or Korn identity
among the assumptions.
-/
structure Mechanics (g : Gas X B W)
    (D : Korn.WeakPartials V H S) (u : Axis → V) where
  L : L2Representation g.fluid.vol H
  value : V → X → ℂ
  grad : V → X → Vector3
  value_rep : ∀ v, L.rep (D.value v) (value v)
  grad_rep : ∀ v j, L.rep (D.d j v) (fun x => grad v x j)
  represents : ∀ᵐ x ∂g.fluid.vol, ∀ i : Axis,
    value (u i) x = g.velocity.value x i ∧
    ∀ j : Axis, grad (u i) x j = g.velocity.grad x j i
  P : H
  pressure_rep : L.rep P g.pressure
  Z : H →ₗ[ℝ] H
  bulk_rep : ∀ {v : H} {f : X → ℂ}, L.rep v f →
    L.rep (Z v) (fun x => realScale (√(g.ζ x)) (f x))

namespace Mechanics

variable {g : Gas X B W} {D : Korn.WeakPartials V H S}
variable {u : Axis → V}
variable (M : Mechanics g D u)
include M

theorem component_rep (i : Axis) :
    M.L.rep (D.value (u i)) (fun x => g.velocity.value x i) := by
  apply M.L.congr (M.value_rep (u i))
  filter_upwards [M.represents] with x hx
  exact (hx i).1

theorem entry_rep (j i : Axis) :
    M.L.rep (D.d j (u i)) (fun x => g.velocity.grad x j i) := by
  apply M.L.congr (M.grad_rep (u i) j)
  filter_upwards [M.represents] with x hx
  exact (hx i).2 j

theorem divergence_rep :
    M.L.rep (D.divergence u)
      (fun x => Balance.divergence (g.velocity.grad x)) := by
  exact M.L.rep_sum Finset.univ
    (fun i : Axis => D.d i (u i))
    (fun i x => g.velocity.grad x i i)
    (fun i => M.entry_rep i i)

theorem strain_rep (i j : Axis) :
    M.L.rep ((1 / 2 : ℝ) • (D.d j (u i) + D.d i (u j)))
      (fun x => strain (g.velocity.grad x) i j) := by
  rw [add_comm (D.d j (u i)) (D.d i (u j))]
  exact M.L.scale (1 / 2) (M.L.add (M.entry_rep i j) (M.entry_rep j i))

theorem row_square (v : V) :
    Integrable (fun x => vectorSq (M.grad v x)) g.fluid.vol ∧
      (∫ x, vectorSq (M.grad v x) ∂g.fluid.vol) = D.rowEnergy v := by
  exact M.L.squares (fun j : Axis => D.d j v)
    (fun j x => M.grad v x j) (fun j => M.grad_rep v j)

/-- The isometry required by the imported Korn theorem is a consequence
of the three scalar derivative representations. -/
def realization : Korn.VelocityRealization g.fluid.vol D Space where
  realPart v x := jetR (M.value v x) (M.grad v x)
  imagPart v x := jetI (M.value v x) (M.grad v x)
  integrable v := by
    simp only [jet_square]
    exact (M.row_square v).1
  isometry v := by
    simp only [jet_square]
    exact (M.row_square v).2

theorem aligned (a : ℝ) :
    M.realization.Aligned (point g a) u := by
  filter_upwards [M.represents] with x hx
  have hv := (hx 0).1
  have hd : M.grad (u 0) x =
      (fun j => g.velocity.grad x j 0) :=
    funext (hx 0).2
  change jetR (g.velocity.value x 0)
        (fun j => g.velocity.grad x j 0) =
      jetR (M.value (u 0) x) (M.grad (u 0) x) ∧
    jetI (g.velocity.value x 0)
        (fun j => g.velocity.grad x j 0) =
      jetI (M.value (u 0) x) (M.grad (u 0) x)
  rw [hv, hd]
  exact ⟨rfl, rfl⟩

theorem axial_eq (a μ : ℝ)
    (hμ : ∀ᵐ x ∂g.fluid.vol, g.μ x = μ) :
    Korn.axialEnergy g.fluid.vol (point g a) =
      μ * D.rowEnergy (u 0) :=
  M.realization.axialEnergy_eq (M.aligned a) hμ

theorem gradient_square :
    Integrable (fun x => tensorSq (g.velocity.grad x)) g.fluid.vol ∧
      (∫ x, tensorSq (g.velocity.grad x) ∂g.fluid.vol) =
        D.gradientEnergy u := by
  have row (i : Axis) :
      Integrable (fun x => ∑ j : Axis,
        ampSq (g.velocity.grad x j i)) g.fluid.vol ∧
      (∫ x, ∑ j : Axis, ampSq (g.velocity.grad x j i)
        ∂g.fluid.vol) = D.rowEnergy (u i) := by
    exact M.L.squares (fun j : Axis => D.d j (u i))
      (fun j x => g.velocity.grad x j i) (fun j => M.entry_rep j i)
  have h := integrate_family (m := g.fluid.vol) Finset.univ
    (fun i : Axis => fun x =>
      ∑ j : Axis, ampSq (g.velocity.grad x j i))
    (fun i => (row i).1)
  have he :
      (fun x => tensorSq (g.velocity.grad x)) =
      (fun x => ∑ i : Axis, ∑ j : Axis,
        ampSq (g.velocity.grad x j i)) := by
    funext x
    unfold tensorSq
    exact Finset.sum_comm
  rw [he]
  refine ⟨h.1, h.2.trans ?_⟩
  unfold Korn.WeakPartials.gradientEnergy
  apply Finset.sum_congr rfl
  intro i _
  exact (row i).2

theorem axial_square :
    Integrable (fun x => ∑ j : Axis,
      ampSq (g.velocity.grad x j 0)) g.fluid.vol ∧
    (∫ x, ∑ j : Axis, ampSq (g.velocity.grad x j 0)
      ∂g.fluid.vol) = D.rowEnergy (u 0) := by
  exact M.L.squares (fun j : Axis => D.d j (u 0))
    (fun j x => g.velocity.grad x j 0) (fun j => M.entry_rep j 0)

/-- This includes the convention for a vanishing axial gradient. -/
theorem tortuosity_eq :
    D.tortuosity u =
      if (∫ x, ∑ j : Axis, ampSq (g.velocity.grad x j 0)
          ∂g.fluid.vol) = 0 then 1
      else (∫ x, tensorSq (g.velocity.grad x) ∂g.fluid.vol) /
        (∫ x, ∑ j : Axis, ampSq (g.velocity.grad x j 0)
          ∂g.fluid.vol) := by
  rw [M.axial_square.2, M.gradient_square.2]
  rfl

theorem strain_square :
    Integrable (fun x => tensorSq (strain (g.velocity.grad x)))
        g.fluid.vol ∧
    (∫ x, tensorSq (strain (g.velocity.grad x)) ∂g.fluid.vol) =
      D.strainEnergy u := by
  have row (i : Axis) :
      Integrable (fun x => ∑ j : Axis,
        ampSq (strain (g.velocity.grad x) i j)) g.fluid.vol ∧
      (∫ x, ∑ j : Axis, ampSq (strain (g.velocity.grad x) i j)
        ∂g.fluid.vol) =
      ∑ j : Axis,
        Korn.normSq ((1 / 2 : ℝ) • (D.d j (u i) + D.d i (u j))) := by
    exact M.L.squares
      (fun j : Axis => (1 / 2 : ℝ) • (D.d j (u i) + D.d i (u j)))
      (fun j x => strain (g.velocity.grad x) i j)
      (fun j => M.strain_rep i j)
  have h := integrate_family (m := g.fluid.vol) Finset.univ
    (fun i : Axis => fun x =>
      ∑ j : Axis, ampSq (strain (g.velocity.grad x) i j))
    (fun i => (row i).1)
  refine ⟨h.1, h.2.trans ?_⟩
  unfold Korn.WeakPartials.strainEnergy
  apply Finset.sum_congr rfl
  intro i _
  exact (row i).2

theorem divergence_square :
    Integrable
      (fun x => ampSq (Balance.divergence (g.velocity.grad x)))
      g.fluid.vol ∧
    (∫ x, ampSq (Balance.divergence (g.velocity.grad x))
      ∂g.fluid.vol) = Korn.normSq (D.divergence u) :=
  M.L.square M.divergence_rep

/-- Variable bulk viscosity is allowed, including its zero set. -/
theorem bulk_square
    (hζ : ∀ᵐ x ∂g.fluid.vol, 0 ≤ g.ζ x) :
    Integrable
      (fun x => g.ζ x * ampSq (Balance.divergence (g.velocity.grad x)))
      g.fluid.vol ∧
    (∫ x, g.ζ x * ampSq (Balance.divergence (g.velocity.grad x))
      ∂g.fluid.vol) = Korn.normSq (M.Z (D.divergence u)) := by
  obtain ⟨hi, he⟩ := M.L.square (M.bulk_rep M.divergence_rep)
  have h :
      (fun x => ampSq
        (realScale (√(g.ζ x)) (Balance.divergence (g.velocity.grad x))))
        =ᵐ[g.fluid.vol]
      (fun x => g.ζ x *
        ampSq (Balance.divergence (g.velocity.grad x))) := by
    filter_upwards [hζ] with x hx
    rw [scale_square, Real.sq_sqrt hx]
  exact ⟨hi.congr h, (integral_congr_ae h.symm).trans he⟩

theorem pressure_eq :
    g.pressurePower = pressureWork M.P (D.divergence u) := by
  exact M.L.half_pair M.pressure_rep M.divergence_rep

/--
Identification of the full Newtonian stress work. This is done before
using the compressible Korn identity. In particular no pointwise
replacement of a symmetric-gradient square by a full-gradient square
is made.
-/
theorem viscous_eq (μ : ℝ)
    (hμ : ∀ᵐ x ∂g.fluid.vol, g.μ x = μ)
    (hζ : ∀ᵐ x ∂g.fluid.vol, 0 ≤ g.ζ x) :
    g.viscousLoss = D.viscousLoss u μ M.Z := by
  obtain ⟨is, es⟩ := M.strain_square
  obtain ⟨id, ed⟩ := M.divergence_square
  obtain ⟨ib, eb⟩ := M.bulk_square hζ
  have he :
      (fun x => viscousDensity (g.μ x) (g.ζ x) (g.velocity.grad x))
        =ᵐ[g.fluid.vol]
      (fun x => μ * tensorSq (strain (g.velocity.grad x)) +
        (1 / 2 : ℝ) *
          (g.ζ x * ampSq (Balance.divergence (g.velocity.grad x)) -
           (2 * μ / 3) *
             ampSq (Balance.divergence (g.velocity.grad x)))) := by
    filter_upwards [hμ] with x hx
    rw [hx]
    unfold viscousDensity
    ring
  unfold Gas.viscousLoss
  rw [integral_congr_ae he]
  have hi : Integrable (fun x => g.ζ x * ampSq (Balance.divergence (g.velocity.grad x)) -
      (2 * μ / 3) * ampSq (Balance.divergence (g.velocity.grad x))) g.fluid.vol :=
    ib.sub (id.const_mul (2 * μ / 3))
  rw [integral_add (is.const_mul μ) (hi.const_mul (1 / 2))]
  rw [integral_const_mul, integral_const_mul]
  rw [integral_sub ib (id.const_mul (2 * μ / 3))]
  rw [integral_const_mul, es, eb, ed]
  unfold Korn.WeakPartials.viscousLoss
  ring

/-- The integrated identity in the original field variables. -/
theorem physical_korn_identity (μ : ℝ)
    (hμ : ∀ᵐ x ∂g.fluid.vol, g.μ x = μ)
    (hζ : ∀ᵐ x ∂g.fluid.vol, 0 ≤ g.ζ x) :
    g.viscousLoss =
      μ / 2 * (∫ x, tensorSq (g.velocity.grad x) ∂g.fluid.vol) +
      ((∫ x, g.ζ x * ampSq (Balance.divergence (g.velocity.grad x))
          ∂g.fluid.vol) +
        μ / 3 * (∫ x, ampSq (Balance.divergence (g.velocity.grad x))
          ∂g.fluid.vol)) / 2 := by
  rw [M.viscous_eq μ hμ hζ, D.viscous_identity,
    M.gradient_square.2, (M.bulk_square hζ).2, M.divergence_square.2]

theorem physical_korn_lower (a μ : ℝ)
    (hconst : ∀ᵐ x ∂g.fluid.vol, g.μ x = μ)
    (hμ : 0 ≤ μ)
    (hζ : ∀ᵐ x ∂g.fluid.vol, 0 ≤ g.ζ x) :
    D.tortuosity u / 2 * Korn.axialEnergy g.fluid.vol (point g a) +
      μ / 6 * (∫ x, ampSq (Balance.divergence (g.velocity.grad x))
        ∂g.fluid.vol) ≤ g.viscousLoss := by
  rw [M.axial_eq a μ hconst, M.divergence_square.2,
    M.viscous_eq μ hconst hζ]
  exact D.korn_lower_with_divergence u hμ M.Z

theorem divergence_zero (a μ : ℝ)
    (hconst : ∀ᵐ x ∂g.fluid.vol, g.μ x = μ)
    (hμ : 0 < μ)
    (hζ : ∀ᵐ x ∂g.fluid.vol, 0 ≤ g.ζ x)
    (he : g.viscousLoss =
      D.tortuosity u / 2 * Korn.axialEnergy g.fluid.vol (point g a)) :
    D.divergence u = 0 ∧
      ∀ᵐ x ∂g.fluid.vol, Balance.divergence (g.velocity.grad x) = 0 := by
  rw [M.viscous_eq μ hconst hζ, M.axial_eq a μ hconst] at he
  have hz := D.divergence_eq_zero_of_korn_eq u hμ M.Z he
  exact ⟨hz, M.L.zero_ae M.divergence_rep hz⟩

end Mechanics

end DerivativeRepresentation

section CommonBalance

variable {X B W Y U : Type}
variable [MeasurableSpace X] [MeasurableSpace B]
variable [MeasurableSpace Y] [MeasurableSpace U]
variable {V H S : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {g : Gas X B W} {s : Phase Y U W} {C : Y → ℝ}
variable {D : Korn.WeakPartials V H S} {u : Axis → V}
variable {a μ : ℝ}

/--
Theorem 3.1 expressed in the same quantities as the mechanical
drive estimate. The exterior fluxes and the background remainder
have not yet been discarded.
-/
theorem common_balance (h : WeakSolution g s C)
    (M : Mechanics g D u)
    (ha : AxialBackground g a)
    (hμ : ∀ᵐ x ∂g.fluid.vol, g.μ x = μ) :
    g.acousticWork =
        pressureWork M.P (D.divergence u) - D.viscousLoss u μ M.Z ∧
    g.acousticWork =
        Korn.drive g.fluid.vol (point g a) - D.viscousLoss u μ M.Z -
        Korn.thermalLoss g.fluid.vol (point g a) - s.thermalLoss +
        (g.fluid.boundary + s.boundary) +
        (g.fluid.remainder + s.remainder) := by
  constructor
  · rw [h.momentum_balance, M.pressure_eq,
      M.viscous_eq μ hμ h.bulk_nonneg]
  · rw [h.integrated_balance, drive_eq g a ha,
      M.viscous_eq μ hμ h.bulk_nonneg, thermal_eq g a]

namespace Resonator

variable (A : Resonator g s C a μ)
include A

theorem represented_momentum (M : Mechanics g D u) :
    pressureWork M.P (D.divergence u) = D.viscousLoss u μ M.Z := by
  have hm := (common_balance A.solution M A.direction A.viscosity).1
  rw [g.acousticWork_zero A.no_ports] at hm
  exact sub_eq_zero.mp hm.symm

theorem represented_balance (M : Mechanics g D u) :
    Korn.drive g.fluid.vol (point g a) =
      D.viscousLoss u μ M.Z +
      Korn.thermalLoss g.fluid.vol (point g a) + s.thermalLoss := by
  have h := A.solution.closed_resonator A.no_ports
    A.fluid_equilibrium A.solid_equilibrium A.solid_boundary
  rw [drive_eq g a A.direction,
    M.viscous_eq μ A.viscosity A.solution.bulk_nonneg,
    thermal_eq g a] at h
  exact h

theorem pressure_heat_split (M : Mechanics g D u) :
    pressureWork M.P (D.divergence u) =
      Korn.drive g.fluid.vol (point g a) -
        Korn.thermalLoss g.fluid.vol (point g a) - s.thermalLoss := by
  rw [A.represented_momentum M, A.represented_balance M]
  ring

/--
Equality in the mechanical estimate forces vanishing physical
dilatation. The pressure-work identity then removes all possible
positive viscous loss in a closed resonator.
-/
theorem equality_obstruction (M : Mechanics g D u)
    (he : g.viscousLoss =
      D.tortuosity u / 2 * Korn.axialEnergy g.fluid.vol (point g a)) :
    D.divergence u = 0 ∧
    (∀ᵐ x ∂g.fluid.vol, Balance.divergence (g.velocity.grad x) = 0) ∧
    g.pressurePower = 0 ∧
    g.acousticWork = -g.viscousLoss ∧
    g.viscousLoss = 0 := by
  obtain ⟨hd, hae⟩ := M.divergence_zero a μ A.viscosity
    A.viscosity_pos A.solution.bulk_nonneg he
  have hp : g.pressurePower = 0 := by
    rw [M.pressure_eq, hd, map_zero]
  have hw : g.acousticWork = -g.viscousLoss := by
    rw [A.solution.momentum_balance, hp, zero_sub]
  have hz : g.viscousLoss = 0 := by
    linarith only [hw, g.acousticWork_zero A.no_ports]
  exact ⟨hd, hae, hp, hw, hz⟩

/-- An explicit field-level equality obstruction at a nontrivial
closed mode. The reduced axial estimate suffices for the contradiction. -/
theorem strict_mechanical_gap (M : Mechanics g D u)
    (hmode : 0 < g.fluid.thermalLoss + g.viscousLoss)
    (hω : 0 < g.ω)
    {γ c : ℝ} (hγ : 1 < γ) (hc : 0 < c)
    (hl : Korn.CouplingLower g.fluid.vol (point g a) g.ω γ g.cp c) :
    D.tortuosity u / 2 * Korn.axialEnergy g.fluid.vol (point g a) <
      g.viscousLoss := by
  have hk := M.realization.korn_integral (M.aligned a)
    A.viscosity A.viscosity_pos.le M.Z
  rw [← M.viscous_eq μ A.viscosity A.solution.bulk_nonneg] at hk
  apply lt_of_le_of_ne hk
  intro he
  have hz := (A.equality_obstruction M he.symm).2.2.2.2
  have hb := Korn.drive_dissipation_3d A.weakFluid A.backgroundGreen
    M.realization (M.aligned a) A.viscosity A.viscosity_pos M.Z
    hω hγ A.cp_pos hc hl
  have hsq := hb.squared
  rw [← M.viscous_eq μ A.viscosity A.solution.bulk_nonneg,
    ← thermal_eq g a, ← drive_eq g a A.direction, hz, mul_zero] at hsq
  have hbal := A.solution.closed_resonator A.no_ports
    A.fluid_equilibrium A.solid_equilibrium A.solid_boundary
  have hsolid := A.solution.solid_regular.thermalLoss_nonneg
  have hq : 0 < g.drive := by
    linarith only [hbal, hsolid, hmode]
  have ht : 0 < D.tortuosity u :=
    lt_of_lt_of_le zero_lt_one (D.tortuosity_ge_one u)
  exact (not_lt_of_ge hsq) (by positivity)

end Resonator

end CommonBalance

section GradientSupremum

variable {X E : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : Measure X} {p : X → Korn.PointData E}
variable {ω γ cp c : ℝ}

/-- The dimensional expression inside the essential supremum.
It vanishes at zero logarithmic slope. -/
def gradientFactor (q : Korn.PointData E) (ω γ cp : ℝ) : ℝ :=
  q.soundSpeed γ cp * |q.logSlope| /
    (ω * √(q.prandtl cp * (γ - 1)))

def gradientSup (m : Measure X) (G : X → ℝ) : ℝ≥0∞ :=
  essSup (fun x => ENNReal.ofReal (G x)) m

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem gradientFactor_nonneg (q : Korn.PointData E)
    (hω : 0 < ω) :
    0 ≤ gradientFactor q ω γ cp := by
  unfold gradientFactor Korn.PointData.soundSpeed
  positivity

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem gradientFactor_zero (q : Korn.PointData E)
    (hz : q.logSlope = 0) :
    gradientFactor q ω γ cp = 0 := by
  simp [gradientFactor, hz]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem gradientFactor_reciprocal (q : Korn.PointData E)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp)
    (hT : 0 < q.T.val) (hκ : 0 < q.κ) (hμ : 0 < q.μ)
    (hg : q.logSlope ≠ 0) :
    gradientFactor q ω γ cp * q.coupling ω γ cp = 1 := by
  have hs := q.soundSpeed_pos hγ hcp hT
  have hp : 0 < q.prandtl cp * (γ - 1) :=
    mul_pos (q.prandtl_pos hcp hμ hκ) (sub_pos.mpr hγ)
  have hn : 0 < q.soundSpeed γ cp * |q.logSlope| :=
    mul_pos hs (abs_pos.mpr hg)
  have hd : 0 < ω * √(q.prandtl cp * (γ - 1)) :=
    mul_pos hω (Real.sqrt_pos.mpr hp)
  unfold gradientFactor Korn.PointData.coupling
  field_simp [hn.ne', hd.ne']

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/--
Finite lower bounds on the extended coupling are exactly upper bounds
on its reciprocal. At a zero gradient every positive finite lower
bound is admissible.
-/
theorem point_lower_iff (q : Korn.PointData E)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp) (hc : 0 < c)
    (hT : 0 < q.T.val) (hκ : 0 < q.κ) (hμ : 0 < q.μ) :
    (q.logSlope ≠ 0 → c ≤ q.coupling ω γ cp) ↔
      gradientFactor q ω γ cp ≤ 1 / c := by
  by_cases hg : q.logSlope = 0
  · constructor
    · intro _
      rw [gradientFactor_zero q hg]
      exact (one_div_pos.mpr hc).le
    · intro _ hne
      exact (hne hg).elim
  · have hs := q.soundSpeed_pos hγ hcp hT
    have hp : 0 < q.prandtl cp * (γ - 1) :=
      mul_pos (q.prandtl_pos hcp hμ hκ) (sub_pos.mpr hγ)
    have hn : 0 < q.soundSpeed γ cp * |q.logSlope| :=
      mul_pos hs (abs_pos.mpr hg)
    have hd : 0 < ω * √(q.prandtl cp * (γ - 1)) :=
      mul_pos hω (Real.sqrt_pos.mpr hp)
    have hiff :
        gradientFactor q ω γ cp ≤ 1 / c ↔
          c * (q.soundSpeed γ cp * |q.logSlope|) ≤
            ω * √(q.prandtl cp * (γ - 1)) := by
      unfold gradientFactor
      rw [div_le_div_iff₀ hd hc, one_mul,
        mul_comm (q.soundSpeed γ cp * |q.logSlope|) c]
    rw [hiff]
    constructor
    · intro h
      exact (le_div_iff₀ hn).mp (h hg)
    · intro h _
      exact (le_div_iff₀ hn).mpr h

theorem gradientSup_le_iff {G : X → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    gradientSup m G ≤ ENNReal.ofReal t ↔
      ∀ᵐ x ∂m, G x ≤ t := by
  constructor
  · intro h
    have ha :
        ∀ᵐ x ∂m, ENNReal.ofReal (G x) ≤ gradientSup m G := by
      unfold gradientSup
      exact ENNReal.ae_le_essSup _
    filter_upwards [ha] with x hx
    exact (ENNReal.ofReal_le_ofReal_iff ht).mp (hx.trans h)
  · intro h
    unfold gradientSup
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h] with x hx
    exact ENNReal.ofReal_le_ofReal hx

theorem couplingLower_iff_gradientSup
    (d : Korn.WeakFluid m p ω cp)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp) (hc : 0 < c)
    {G : X → ℝ}
    (hG : ∀ᵐ x ∂m, G x = gradientFactor (p x) ω γ cp) :
    Korn.CouplingLower m p ω γ cp c ↔
      gradientSup m G ≤ ENNReal.ofReal (1 / c) := by
  rw [gradientSup_le_iff (one_div_pos.mpr hc).le]
  constructor
  · intro hl
    filter_upwards [d.positive, hl, hG] with x hx hlow he
    rw [he]
    exact (point_lower_iff (p x) hω hγ hcp hc
      hx.1 hx.2.1 hx.2.2).mp hlow
  · intro hu
    filter_upwards [d.positive, hu, hG] with x hx hupp he
    rw [he] at hupp
    exact (point_lower_iff (p x) hω hγ hcp hc
      hx.1 hx.2.1 hx.2.2).mpr hupp

theorem couplingLower_at_threshold
    (d : Korn.WeakFluid m p ω cp)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp)
    {G : X → ℝ}
    (hG : ∀ᵐ x ∂m, G x = gradientFactor (p x) ω γ cp)
    {t : ℝ} (ht : 0 < t) :
    Korn.CouplingLower m p ω γ cp (1 / t) ↔
      gradientSup m G ≤ ENNReal.ofReal t := by
  rw [couplingLower_iff_gradientSup d hω hγ hcp
    (one_div_pos.mpr ht) hG, one_div_one_div]

/-- When the reciprocal essential supremum is finite and positive,
its reciprocal is the greatest finite coupling lower bound. -/
theorem greatest_coupling_lower
    (d : Korn.WeakFluid m p ω cp)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp)
    {G : X → ℝ}
    (hG : ∀ᵐ x ∂m, G x = gradientFactor (p x) ω γ cp)
    {M : ℝ} (hM : 0 < M)
    (hpeak : gradientSup m G = ENNReal.ofReal M) :
    Korn.CouplingLower m p ω γ cp (1 / M) ∧
    ∀ b : ℝ, 0 < b → Korn.CouplingLower m p ω γ cp b → b ≤ 1 / M := by
  constructor
  · exact (couplingLower_at_threshold d hω hγ hcp hG hM).mpr hpeak.le
  · intro b hb hl
    have h := (couplingLower_iff_gradientSup d hω hγ hcp hb hG).mp hl
    rw [hpeak] at h
    have h₁ : M ≤ 1 / b :=
      (ENNReal.ofReal_le_ofReal_iff (one_div_pos.mpr hb).le).mp h
    apply (le_div_iff₀ hM).mpr
    rw [mul_comm]
    exact (le_div_iff₀ hb).mp h₁

theorem zero_gradient
    (hz : ∀ᵐ x ∂m, (p x).logSlope = 0) :
    gradientSup m (fun x => gradientFactor (p x) ω γ cp) = 0 ∧
    Korn.drive m p = 0 ∧
    ∀ b : ℝ, Korn.CouplingLower m p ω γ cp b := by
  constructor
  · apply le_antisymm _ bot_le
    have h :
        gradientSup m (fun x => gradientFactor (p x) ω γ cp) ≤
          ENNReal.ofReal 0 := by
      apply (gradientSup_le_iff le_rfl).mpr
      filter_upwards [hz] with x hx
      exact (gradientFactor_zero (p x) hx).le
    simpa using h
  · constructor
    · have he : (fun x => (p x).entropyPair) =ᵐ[m]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [hz] with x hx
        unfold Korn.PointData.entropyPair
        rw [Korn.PointData.logTestR_val,
          Korn.PointData.logTestI_val, hx]
        ring
      unfold Korn.drive
      rw [integral_congr_ae he, integral_zero]
      ring
    · intro b
      filter_upwards [hz] with x hx
      intro hn
      exact (hn hx).elim

/--
A strict scalar threshold valid at every finite coupling lower bound
implies the strict physical essential-supremum threshold. This argument
also covers an infinite essential supremum.
-/
theorem strict_gradient_of_lower
    (d : Korn.WeakFluid m p ω cp)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp)
    {G : X → ℝ}
    (hG : ∀ᵐ x ∂m, G x = gradientFactor (p x) ω γ cp)
    {t : ℝ} (ht : 0 < t)
    (hstrict : ∀ b : ℝ, 0 < b →
      Korn.CouplingLower m p ω γ cp b → t < 1 / b) :
    ENNReal.ofReal t < gradientSup m G := by
  by_contra! h
  have hl := (couplingLower_at_threshold d hω hγ hcp hG ht).mpr h
  have he := hstrict (1 / t) (one_div_pos.mpr ht) hl
  rw [one_div_one_div] at he
  exact (lt_irrefl t) he

/-- The analogous non-strict statement requires testing at intermediate
positive real thresholds when the putative supremum is too small. -/
theorem weak_gradient_of_lower
    (d : Korn.WeakFluid m p ω cp)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp)
    {G : X → ℝ}
    (hG : ∀ᵐ x ∂m, G x = gradientFactor (p x) ω γ cp)
    {t : ℝ}
    (hweak : ∀ b : ℝ, 0 < b →
      Korn.CouplingLower m p ω γ cp b → t ≤ 1 / b) :
    ENNReal.ofReal t ≤ gradientSup m G := by
  by_contra! hlt
  have hfin : gradientSup m G ≠ ⊤ :=
    (lt_of_lt_of_le hlt le_top).ne
  have hsmall : (gradientSup m G).toReal < t := by
    by_contra! hge
    have h := ENNReal.ofReal_le_ofReal hge
    rw [ENNReal.ofReal_toReal hfin] at h
    exact (not_le_of_gt hlt) h
  obtain ⟨r, hr₁, hr₂⟩ := exists_between hsmall
  have hr : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hr₁
  have hbound : gradientSup m G ≤ ENNReal.ofReal r := by
    calc
      _ = ENNReal.ofReal (gradientSup m G).toReal :=
        (ENNReal.ofReal_toReal hfin).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hr₁.le
  have hl := (couplingLower_at_threshold d hω hγ hcp hG hr).mpr hbound
  have he := hweak (1 / r) (one_div_pos.mpr hr) hl
  rw [one_div_one_div] at he
  exact (not_le_of_gt hr₂) he

end GradientSupremum

section PhysicalGradient

variable {X B W Y U : Type}
variable [MeasurableSpace X] [MeasurableSpace B]
variable [MeasurableSpace Y] [MeasurableSpace U]

def gasGamma (g : Gas X B W) : ℝ :=
  g.cp / (g.cp - g.R)

def logGradientNorm (g : Gas X B W) (x : X) : ℝ :=
  √(∑ j : Axis,
    (g.fluid.base.grad x j / g.fluid.base.value x) ^ 2)

/-- The dimensional gradient expression of Theorem 3.2. -/
def physicalGradient (g : Gas X B W) (x : X) : ℝ :=
  √(g.soundSq x) * logGradientNorm g x /
    (g.ω * √((g.μ x * g.cp / g.fluid.conductivity x) *
      (gasGamma g - 1)))

def physicalPeak (g : Gas X B W) : ℝ≥0∞ :=
  gradientSup g.fluid.vol (physicalGradient g)

theorem gamma_gt_one (g : Gas X B W)
    (hR : 0 < g.R) (hcp : g.R < g.cp) :
    1 < gasGamma g := by
  unfold gasGamma
  rw [lt_div_iff₀ (sub_pos.mpr hcp)]
  linarith

theorem soundSq_eq (g : Gas X B W)
    (hcp : g.R < g.cp) (x : X) :
    g.soundSq x = (gasGamma g - 1) * g.cp * g.fluid.base.value x := by
  unfold Gas.soundSq gasGamma
  have hd := (sub_pos.mpr hcp).ne'
  field_simp [hd]
  ring

theorem logGradientNorm_axial (g : Gas X B W) (a : ℝ) (x : X)
    (hx : ∀ j : Axis,
      g.fluid.base.grad x j = if j = 0 then a else 0) :
    logGradientNorm g x = |(point g a x).logSlope| := by
  have hsum :
      (∑ j : Axis,
        (g.fluid.base.grad x j / g.fluid.base.value x) ^ 2) =
        (a / g.fluid.base.value x) ^ 2 := by
    simp [hx, Axis, Fin.sum_univ_succ]
  unfold logGradientNorm
  rw [hsum, Real.sqrt_sq_eq_abs]
  rfl

theorem physicalGradient_eq (g : Gas X B W) (a : ℝ)
    (hcp : g.R < g.cp) (ha : AxialBackground g a) :
    ∀ᵐ x ∂g.fluid.vol,
      physicalGradient g x =
        gradientFactor (point g a x) g.ω (gasGamma g) g.cp := by
  filter_upwards [ha] with x hx
  unfold physicalGradient
  rw [soundSq_eq g hcp x, logGradientNorm_axial g a x hx]
  rfl

namespace Resonator

variable {g : Gas X B W} {s : Phase Y U W} {C : Y → ℝ}
variable {a μ : ℝ}
variable (A : Resonator g s C a μ)
include A

theorem gamma_pos : 1 < gasGamma g :=
  gamma_gt_one g A.solution.gas_constant_pos A.solution.cp_gt

theorem physical_lower_iff {c : ℝ} (hc : 0 < c) :
    Korn.CouplingLower g.fluid.vol (point g a)
      g.ω (gasGamma g) g.cp c ↔
    physicalPeak g ≤ ENNReal.ofReal (1 / c) := by
  exact couplingLower_iff_gradientSup A.weakFluid
    A.solution.frequency_pos A.gamma_pos A.cp_pos hc
    (physicalGradient_eq g a A.solution.cp_gt A.direction)

theorem physical_lower_at_threshold {t : ℝ} (ht : 0 < t) :
    Korn.CouplingLower g.fluid.vol (point g a)
      g.ω (gasGamma g) g.cp (1 / t) ↔
    physicalPeak g ≤ ENNReal.ofReal t := by
  rw [A.physical_lower_iff (one_div_pos.mpr ht), one_div_one_div]

theorem finite_cmin {M : ℝ} (hM : 0 < M)
    (hpeak : physicalPeak g = ENNReal.ofReal M) :
    Korn.CouplingLower g.fluid.vol (point g a)
        g.ω (gasGamma g) g.cp (1 / M) ∧
    ∀ c : ℝ, 0 < c →
      Korn.CouplingLower g.fluid.vol (point g a)
        g.ω (gasGamma g) g.cp c → c ≤ 1 / M :=
  greatest_coupling_lower A.weakFluid A.solution.frequency_pos
    A.gamma_pos A.cp_pos
    (physicalGradient_eq g a A.solution.cp_gt A.direction) hM hpeak

end Resonator

end PhysicalGradient

section MainTheorems

variable {X B W Y U : Type}
variable [MeasurableSpace X] [MeasurableSpace B]
variable [MeasurableSpace Y] [MeasurableSpace U]
variable {V H S : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {g : Gas X B W} {s : Phase Y U W} {C : Y → ℝ}
variable {D : Korn.WeakPartials V H S} {u : Axis → V}
variable {a μ : ℝ}

theorem twice_sqrt_ge_two {τ : ℝ} (hτ : 1 ≤ τ) :
    2 ≤ 2 * √τ := by
  have ht : 0 ≤ τ := le_trans zero_le_one hτ
  have hs : 1 ≤ √τ := by
    nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg τ]
  linarith

namespace Resonator

variable (A : Resonator g s C a μ)
include A

/-- The drive and both fluid losses in this estimate are precisely
the integral quantities in the original fractional balance. -/
theorem drive_bound (M : Mechanics g D u)
    {c : ℝ} (hc : 0 < c)
    (hl : Korn.CouplingLower g.fluid.vol (point g a)
      g.ω (gasGamma g) g.cp c) :
    Korn.DriveBound g.drive g.fluid.thermalLoss g.viscousLoss
      (D.tortuosity u) c := by
  rw [drive_eq g a A.direction, thermal_eq g a,
    M.viscous_eq μ A.viscosity A.solution.bulk_nonneg]
  exact Korn.drive_dissipation_3d A.weakFluid A.backgroundGreen
    M.realization (M.aligned a) A.viscosity A.viscosity_pos M.Z
    A.solution.frequency_pos A.gamma_pos A.cp_pos hc hl

theorem drive_bound_of_peak (M : Mechanics g D u)
    {t : ℝ} (ht : 0 < t)
    (hpeak : physicalPeak g ≤ ENNReal.ofReal t) :
    Korn.DriveBound g.drive g.fluid.thermalLoss g.viscousLoss
      (D.tortuosity u) (1 / t) :=
  A.drive_bound M (one_div_pos.mpr ht)
    ((A.physical_lower_at_threshold ht).mpr hpeak)

/--
Application of the imported marginal theorem.

Both the momentum premise and the full balance premise are obtained
from the same variational solution. The solid loss is the actual
fractional-temperature integral of the solid phase.
-/
theorem marginal_lower (M : Mechanics g D u)
    (hmode : 0 < g.fluid.thermalLoss + g.viscousLoss)
    {c : ℝ} (hc : 0 < c)
    (hl : Korn.CouplingLower g.fluid.vol (point g a)
      g.ω (gasGamma g) g.cp c) :
    1 / c > 2 * √(D.tortuosity u) ∧
      2 ≤ 2 * √(D.tortuosity u) := by
  have hmode' :
      0 < Korn.thermalLoss g.fluid.vol (point g a) +
        D.viscousLoss u μ M.Z := by
    rw [← thermal_eq g a,
      ← M.viscous_eq μ A.viscosity A.solution.bulk_nonneg]
    exact hmode
  exact Korn.marginal_onset A.weakFluid A.backgroundGreen
    M.realization (M.aligned a) A.viscosity A.viscosity_pos M.Z
    A.solution.frequency_pos A.gamma_pos A.cp_pos hc hl
    (pressureWork M.P) (A.represented_momentum M)
    s.thermalLoss A.solution.solid_regular.thermalLoss_nonneg
    (A.represented_balance M) hmode'

/-- Case A1, with the strict gradient floor stated directly as an
essential supremum. No finite positive essential infimum is assumed. -/
theorem marginal_gradient (M : Mechanics g D u)
    (hmode : 0 < g.fluid.thermalLoss + g.viscousLoss) :
    ENNReal.ofReal (2 * √(D.tortuosity u)) < physicalPeak g ∧
      2 ≤ 2 * √(D.tortuosity u) := by
  have ht := twice_sqrt_ge_two (D.tortuosity_ge_one u)
  have htpos : 0 < 2 * √(D.tortuosity u) := by linarith
  refine ⟨?_, ht⟩
  apply strict_gradient_of_lower A.weakFluid
    A.solution.frequency_pos A.gamma_pos A.cp_pos
    (physicalGradient_eq g a A.solution.cp_gt A.direction) htpos
  intro b hb hl
  exact (A.marginal_lower M hmode hb hl).1

theorem marginal_gradient_explicit (M : Mechanics g D u)
    (hmode : 0 < g.fluid.thermalLoss + g.viscousLoss) :
    ENNReal.ofReal (2 * √(D.tortuosity u)) <
      essSup (fun x => ENNReal.ofReal
        (√(g.soundSq x) *
          √(∑ j : Axis,
            (g.fluid.base.grad x j / g.fluid.base.value x) ^ 2) /
          (g.ω * √((g.μ x * g.cp / g.fluid.conductivity x) *
            (g.cp / (g.cp - g.R) - 1))))) g.fluid.vol ∧
      2 ≤ 2 * √(D.tortuosity u) := by
  exact A.marginal_gradient M hmode

/-- The finite c_min formulation, including the comparison with 1/2. -/
theorem marginal_cmin (M : Mechanics g D u)
    (hmode : 0 < g.fluid.thermalLoss + g.viscousLoss)
    {r : ℝ} (hr : 0 < r)
    (hpeak : physicalPeak g = ENNReal.ofReal r) :
    1 / r < 1 / (2 * √(D.tortuosity u)) ∧
      1 / (2 * √(D.tortuosity u)) ≤ 1 / 2 := by
  have hl := (A.finite_cmin hr hpeak).1
  obtain ⟨hstrict, ht⟩ :=
    A.marginal_lower M hmode (one_div_pos.mpr hr) hl
  rw [one_div_one_div] at hstrict
  have htpos : 0 < 2 * √(D.tortuosity u) := by linarith
  constructor
  · rw [div_lt_div_iff₀ hr htpos]
    linarith
  · rw [div_le_div_iff₀ htpos (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- The zero-gradient convention excludes a nontrivial closed
harmonic mode with positive total fluid loss. -/
theorem zero_gradient_exclusion
    (hz : ∀ᵐ x ∂g.fluid.vol, (point g a x).logSlope = 0) :
    g.drive = 0 ∧ g.viscousLoss = 0 ∧
      g.fluid.thermalLoss = 0 ∧ s.thermalLoss = 0 := by
  have hq : g.drive = 0 := by
    rw [drive_eq g a A.direction]
    exact (zero_gradient (ω := g.ω) (γ := gasGamma g) (cp := g.cp)
      hz).2.1
  have hbal := A.solution.closed_resonator A.no_ports
    A.fluid_equilibrium A.solid_equilibrium A.solid_boundary
  obtain ⟨hv, hf, hs⟩ := A.solution.losses_nonnegative
  exact ⟨hq, by linarith, by linarith, by linarith⟩

end Resonator

end MainTheorems

section ReducedModels

/-!
The reduced models retain their own acoustic work equation. The
following scalar assembly uses only its indicated inequality, which
allows a nonnegative solid loss. No pressure-dilatation obstruction
is imposed on a reduced model.
-/

theorem reduced_conclusions {Q W K V τ c : ℝ}
    (hc : 0 < c) (h : Korn.DriveBound Q K V τ c)
    (hbal : W ≤ Q - K - V) :
    (0 < W → 0 < Q ∧ 2 * √τ < 1 / c ∧
      W / Q ≤ 1 - 2 * c * √τ) ∧
    (W = 0 → 0 < K + V → 2 * √τ ≤ 1 / c) ∧
    (Q < 0 → W < 0 ∧ (-Q) / (-W) ≤ 1 / (1 + 2 * c * √τ)) := by
  have ht : 0 < τ := lt_of_lt_of_le zero_lt_one h.tau_ge_one
  have hs : (c * √τ * |Q|) ^ 2 ≤ K * V := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ht.le, sq_abs]
    exact h.squared
  have ho := Onset.conclusions hc h.tau_ge_one
    h.thermal_nonneg h.viscous_nonneg (le_refl V) hbal hs
  refine ⟨ho.2.2.1, ?_, ho.2.2.2.2.1⟩
  intro hw hp
  have hq : 0 < Q := by linarith
  have hd : 0 < 2 * c * √τ := by positivity
  have hsum := h.sum_bound
  rw [abs_of_pos hq, div_mul_eq_mul_div, one_mul,
    le_div_iff₀ hd] at hsum
  have hmul : 2 * c * √τ ≤ 1 := by
    by_contra! hn
    have hbad := mul_lt_mul_of_pos_left hn hq
    linarith only [hbad, hsum, hbal, hw]
  rw [le_div_iff₀ hc]
  linarith only [hmul]

variable {X E : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : Measure X} {p : X → Korn.PointData E}
variable {ω γ cp : ℝ}

/-- The two gradient conclusions common to the reduced models. -/
theorem reduced_gradient
    (d : Korn.WeakFluid m p ω cp)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp)
    {G : X → ℝ}
    (hG : ∀ᵐ x ∂m, G x = gradientFactor (p x) ω γ cp)
    {V τ W : ℝ} (ht : 1 ≤ τ)
    (hbal : W ≤ Korn.drive m p - Korn.thermalLoss m p - V)
    (bound : ∀ c : ℝ, 0 < c → Korn.CouplingLower m p ω γ cp c →
      Korn.DriveBound (Korn.drive m p) (Korn.thermalLoss m p) V τ c) :
    (0 < W → ENNReal.ofReal (2 * √τ) < gradientSup m G) ∧
    (W = 0 → 0 < Korn.thermalLoss m p + V →
      ENNReal.ofReal (2 * √τ) ≤ gradientSup m G) := by
  have ht₂ := twice_sqrt_ge_two ht
  have htpos : 0 < 2 * √τ := by linarith
  constructor
  · intro hw
    apply strict_gradient_of_lower d hω hγ hcp hG htpos
    intro b hb hl
    exact ((reduced_conclusions hb (bound b hb hl) hbal).1 hw).2.1
  · intro hw hp
    apply weak_gradient_of_lower d hω hγ hcp hG
    intro b hb hl
    exact (reduced_conclusions hb (bound b hb hl) hbal).2.1 hw hp

/-- Case B, conditional on the reduced work equation. The mechanical
loss is the transverse gradient integral defined in `Korn`. -/
theorem transverse_gradient
    (d : Korn.WeakFluid m p ω cp)
    (hfrozen : ∀ᵐ x ∂m, (p x).T.grad = 0)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp)
    {W : ℝ}
    (hwork : W = Korn.drive m p -
      Korn.transverseLoss m p - Korn.thermalLoss m p) :
    (0 < W → ENNReal.ofReal 2 <
      gradientSup m (fun x => gradientFactor (p x) ω γ cp)) ∧
    (W = 0 → 0 < Korn.thermalLoss m p + Korn.transverseLoss m p →
      ENNReal.ofReal 2 ≤
        gradientSup m (fun x => gradientFactor (p x) ω γ cp)) := by
  have hb : W ≤ Korn.drive m p - Korn.thermalLoss m p -
      Korn.transverseLoss m p := by
    linarith only [hwork]
  have h := reduced_gradient d hω hγ hcp
    (G := fun x => gradientFactor (p x) ω γ cp)
    (Eventually.of_forall fun _ => rfl)
    (τ := 1) le_rfl hb
    (fun _ hc hl => Korn.drive_dissipation_transverse
      d hfrozen hω hγ hcp hc hl)
  simpa using h

/-- Case A2 with its stipulated cell balance and the full compressible
Korn loss. The non-strict marginal conclusion requires no assumption
about equality in the Korn bound. -/
theorem frozen_cell_gradient
    {V H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Korn.WeakPartials V H S} {u : Axis → V}
    (d : Korn.WeakFluid m p ω cp)
    (hfrozen : ∀ᵐ x ∂m, (p x).T.grad = 0)
    (R : Korn.VelocityRealization m D E)
    (halign : R.Aligned p u)
    {μ : ℝ} (hconst : ∀ᵐ x ∂m, (p x).μ = μ)
    (hμ : 0 < μ) (Z : H →ₗ[ℝ] H)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp)
    {W solid : ℝ} (hs : 0 ≤ solid)
    (hwork : W = Korn.drive m p - D.viscousLoss u μ Z -
      Korn.thermalLoss m p - solid) :
    (0 < W → ENNReal.ofReal (2 * √(D.tortuosity u)) <
      gradientSup m (fun x => gradientFactor (p x) ω γ cp)) ∧
    (W = 0 → 0 < Korn.thermalLoss m p + D.viscousLoss u μ Z →
      ENNReal.ofReal (2 * √(D.tortuosity u)) ≤
        gradientSup m (fun x => gradientFactor (p x) ω γ cp)) := by
  have hb : W ≤ Korn.drive m p - Korn.thermalLoss m p -
      D.viscousLoss u μ Z := by
    linarith only [hwork, hs]
  exact reduced_gradient d hω hγ hcp
    (G := fun x => gradientFactor (p x) ω γ cp)
    (Eventually.of_forall fun _ => rfl)
    (D.tortuosity_ge_one u) hb
    (fun _ hc hl => Korn.drive_dissipation_frozen_cell
      d hfrozen R halign hconst hμ Z hω hγ hcp hc hl)

end ReducedModels

/-!
The remaining analytic boundary is construction of the Sobolev and
L² realization data on a particular domain. The reduced channel
power derivative and physical sharpness sequences are separate
problems. The closed-resonator result uses neither of those inputs.
-/

end Thermoviscous.BridgeOnset
