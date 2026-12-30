-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Balance
@[expose] public section
noncomputable section
namespace Thermoviscous.OpenPorts

open Balance MeasureTheory Filter
open scoped Topology

set_option maxHeartbeats 2000000

/-!
## Theorem 3.1. Weak conormals and open acoustic ports

This module uses the fields, derivatives, traces, measures, constitutive
laws and integrals of Balance throughout.

The analytical boundary consists of the Sobolev test spaces and their
trace representatives, Phase.Regular, the L² multiplication and trace
facts in VelocityAnalysis, density in PortDensity, and the background
Green formula on matching tests. The model inputs are continuity,
interior momentum, the specified weak traction on a trace core, and
the joint heat equation. No separate pressure gradient or stress
divergence is required.

The weak traction is specified using one extension of each core trace.
Independence of that extension and the passage to general zero-wall
tests are proved below.

For a discontinuous background the two joint equations determine
functionals on attainable differences of interface traces. Their
construction uses no interface normal density. The final surface
integral specialization uses the ordinary density representation of
these conormals.

The ideal-wall construction uses zero solid measures and retains the
original fluid Gas, including both exterior conductive fluxes.
-/

variable {X B W Y E : Type}
variable [MeasurableSpace X] [MeasurableSpace B]
variable [MeasurableSpace Y] [MeasurableSpace E]

/-! ### Subtraction of fields with their actual derivatives and traces -/

def difference {A : Type} [Sub A]
    (u v : TraceField X B W A) : TraceField X B W A where
  value := u.value - v.value
  grad := u.grad - v.grad
  outer := u.outer - v.outer
  wall := u.wall - v.wall

def SubClosed {A : Type} [Sub A]
    (P : TraceField X B W A → Prop) : Prop :=
  ∀ u v, P u → P v → P (difference u v)

theorem pair_sub_right (a b c : ℂ) :
    realPair a (b - c) = realPair a b - realPair a c := by
  simp [realPair]
  ring

/-! ### The physical total stress and its distributional divergence -/

/-- The differentiation coordinate is the first tensor index.
The tensor is symmetric. Its outward normal contraction is
the traction stipulated in H3. -/
def momentumFlux (g : Gas X B W) (x : X) : Tensor3 :=
  fun i j =>
    (if i = j then
      g.pressure x -
        realScale (g.ζ x - 2 / 3 * g.μ x)
          (divergence (g.velocity.grad x))
    else 0) -
    realScale (2 * g.μ x) (strain (g.velocity.grad x) i j)

/-- The momentum equation gives div(momentumFlux) = -acceleration. -/
def acceleration (g : Gas X B W) (x : X) : Vector3 :=
  fun i => rotate (g.ω * g.density x) (g.velocity.value x i)

def tensorHalf (F : X → Tensor3)
    (v : VelocityField X B W) (x : X) : ℝ :=
  (∑ i, ∑ j, realPair (F x i j) (v.grad x i j)) / 2

def vectorHalf {Z : Type} (a b : Z → Vector3) (z : Z) : ℝ :=
  vectorPair (a z) (b z) / 2

/-- Half the real Green pairing for a tensor F with divergence -d. -/
def normalVolume (m : Measure X) (F : X → Tensor3)
    (d : X → Vector3) (v : VelocityField X B W) : ℝ :=
  (∫ x, tensorHalf F v x ∂m) -
    (∫ x, vectorHalf d v.value x ∂m)

/-- The identical time-average normalization on the trace space. -/
def normalSurface (σ : Measure B) (t φ : B → Vector3) : ℝ :=
  ∫ y, vectorHalf t φ y ∂σ

def interiorForm (g : Gas X B W) (v : VelocityField X B W) : ℝ :=
  (∫ x, g.inertia v x ∂g.fluid.vol) -
  (∫ x, g.pressurePair v x ∂g.fluid.vol) +
  (∫ x, g.stressPair v x ∂g.fluid.vol)

/-- Contraction with the full test gradient, including the diagonal
bulk-viscosity correction and the pressure term. -/
theorem tensorHalf_eq (g : Gas X B W) (v : VelocityField X B W)
    (x : X) :
    tensorHalf (momentumFlux g) v x =
      g.pressurePair v x - g.stressPair v x := by
  simp [tensorHalf, momentumFlux, Gas.pressurePair, Gas.stressPair,
    stressWork, divergence, realPair, realScale, Axis, Fin.sum_univ_succ]
  ring

theorem acceleration_pair (g : Gas X B W) (v : VelocityField X B W) :
    vectorHalf (acceleration g) v.value = g.inertia v := by
  rfl

theorem traction_pair (g : Gas X B W) (v : VelocityField X B W) :
    vectorHalf g.traction v.outer = g.portPair v := by
  rfl

/-! ### Generic velocity-space inputs -/

/-- These multiplication facts quantify over arbitrary L² coefficients.
They follow from the H¹ value, gradient and trace bounds and Hölder.
No Green identity enters this structure. -/
structure VelocityAnalysis (g : Gas X B W) : Prop where
  subtract : SubClosed g.velocityTest
  values : ∀ d : X → Vector3, MemLp d 2 g.fluid.vol →
    ∀ v, g.velocityTest v →
      Integrable (vectorHalf d v.value) g.fluid.vol
  gradients : ∀ F : X → Tensor3, MemLp F 2 g.fluid.vol →
    ∀ v, g.velocityTest v →
      Integrable (tensorHalf F v) g.fluid.vol
  divergences : ∀ p : X → ℂ, MemLp p 2 g.fluid.vol →
    ∀ v, g.velocityTest v →
      Integrable
        (fun x => realPair (p x) (divergence (v.grad x)) / 2)
        g.fluid.vol
  traces : ∀ t : B → Vector3, MemLp t 2 g.fluid.area →
    ∀ v, g.velocityTest v →
      Integrable (vectorHalf t v.outer) g.fluid.area

/--
A trace core sufficiently dense for Green testing.

For example, strong H¹ approximation in the zero-wall space, with
convergence of the port traces in L², supplies these conclusions.
The same sequence works for every fixed L² coefficient. There is no
relation imposed between a volume coefficient and a surface coefficient.
-/
def PortDensity (g : Gas X B W)
    (D : (B → Vector3) → Prop) : Prop :=
  ∀ v, g.velocityTest v → v.wall = 0 →
    ∃ u : ℕ → VelocityField X B W,
      (∀ n, g.velocityTest (u n) ∧ (u n).wall = 0 ∧ D (u n).outer) ∧
      (∀ (F : X → Tensor3) (d : X → Vector3),
        MemLp F 2 g.fluid.vol → MemLp d 2 g.fluid.vol →
        Tendsto (fun n => normalVolume g.fluid.vol F d (u n))
          atTop (𝓝 (normalVolume g.fluid.vol F d v))) ∧
      (∀ t : B → Vector3, MemLp t 2 g.fluid.area →
        Tendsto (fun n => normalSurface g.fluid.area t (u n).outer)
          atTop (𝓝 (normalSurface g.fluid.area t v.outer)))

/--
H3 on the kernel of the exterior trace. The L² facts for the total
stress and acceleration use bounded coefficients, p ∈ L² and u ∈ H¹.
-/
structure Interior (g : Gas X B W) : Prop where
  space : VelocityAnalysis g
  pressure_L2 : MemLp g.pressure 2 g.fluid.vol
  flux_L2 : MemLp (momentumFlux g) 2 g.fluid.vol
  acceleration_L2 : MemLp (acceleration g) 2 g.fluid.vol
  equation : ∀ v, g.velocityTest v → v.wall = 0 → v.outer = 0 →
    interiorForm g v = 0

/--
The weak definition of the specified port traction on core traces.

Only one admissible extension is needed for each trace. In particular
this hypothesis does not quantify over all extensions of a trace.
The volume expression uses the tensor pI - σ and the divergence
prescribed by the momentum PDE.
-/
structure WeakTraction (g : Gas X B W)
    (D : (B → Vector3) → Prop) : Prop where
  square : MemLp g.traction 2 g.fluid.area
  represents : ∀ φ, D φ →
    ∃ w, g.velocityTest w ∧ w.wall = 0 ∧ w.outer = φ ∧
      normalVolume g.fluid.vol (momentumFlux g) (acceleration g) w =
        normalSurface g.fluid.area g.traction φ

variable {g : Gas X B W} {s : Phase Y E W} {C : Y → ℝ}

namespace Interior

theorem inertia_int (h : Interior g) (v : VelocityField X B W)
    (hv : g.velocityTest v) :
    Integrable (g.inertia v) g.fluid.vol :=
  h.space.values (acceleration g) h.acceleration_L2 v hv

theorem pressure_int (h : Interior g) (v : VelocityField X B W)
    (hv : g.velocityTest v) :
    Integrable (g.pressurePair v) g.fluid.vol :=
  h.space.divergences g.pressure h.pressure_L2 v hv

theorem stress_int (h : Interior g) (v : VelocityField X B W)
    (hv : g.velocityTest v) :
    Integrable (g.stressPair v) g.fluid.vol := by
  have ht := h.space.gradients (momentumFlux g) h.flux_L2 v hv
  apply ((h.pressure_int v hv).sub ht).congr
  filter_upwards with x
  change g.pressurePair v x - tensorHalf (momentumFlux g) v x =
    g.stressPair v x
  rw [tensorHalf_eq]
  ring

theorem volume_eq (h : Interior g) (v : VelocityField X B W)
    (hv : g.velocityTest v) :
    normalVolume g.fluid.vol (momentumFlux g) (acceleration g) v =
      -interiorForm g v := by
  have ht : tensorHalf (momentumFlux g) v =
      fun x => g.pressurePair v x - g.stressPair v x :=
    funext (tensorHalf_eq g v)
  unfold normalVolume interiorForm
  rw [ht, acceleration_pair,
    integral_sub (h.pressure_int v hv) (h.stress_int v hv)]
  ring

/-- Linearity in the extension follows inside the actual integrals. -/
theorem volume_difference (h : Interior g)
    (u v : VelocityField X B W)
    (hu : g.velocityTest u) (hv : g.velocityTest v) :
    normalVolume g.fluid.vol (momentumFlux g) (acceleration g)
        (difference u v) =
      normalVolume g.fluid.vol (momentumFlux g) (acceleration g) u -
      normalVolume g.fluid.vol (momentumFlux g) (acceleration g) v := by
  have ht : tensorHalf (momentumFlux g) (difference u v) =
      fun x => tensorHalf (momentumFlux g) u x -
        tensorHalf (momentumFlux g) v x := by
    funext x
    simp only [tensorHalf, difference, Pi.sub_apply, pair_sub_right,
      Finset.sum_sub_distrib, sub_div]
  have hd : vectorHalf (acceleration g) (difference u v).value =
      fun x => vectorHalf (acceleration g) u.value x -
        vectorHalf (acceleration g) v.value x := by
    funext x
    simp only [vectorHalf, vectorPair, difference, Pi.sub_apply,
      pair_sub_right, Finset.sum_sub_distrib, sub_div]
  have it := h.space.gradients (momentumFlux g) h.flux_L2
  have id := h.space.values (acceleration g) h.acceleration_L2
  unfold normalVolume
  rw [ht, hd, integral_sub (it u hu) (it v hv),
    integral_sub (id u hu) (id v hv)]
  ring

/-- H3 kills the difference of any two zero-wall extensions of the
same port trace. This is the well-definedness of the weak conormal. -/
theorem same_trace (h : Interior g)
    (u v : VelocityField X B W)
    (hu : g.velocityTest u) (hv : g.velocityTest v)
    (huw : u.wall = 0) (hvw : v.wall = 0)
    (he : u.outer = v.outer) :
    normalVolume g.fluid.vol (momentumFlux g) (acceleration g) u =
      normalVolume g.fluid.vol (momentumFlux g) (acceleration g) v := by
  have hd := h.space.subtract u v hu hv
  have hw : (difference u v).wall = 0 := by
    change u.wall - v.wall = 0
    rw [huw, hvw, sub_self]
  have hp : (difference u v).outer = 0 := by
    change u.outer - v.outer = 0
    exact sub_eq_zero.mpr he
  have hz := h.volume_eq (difference u v) hd
  rw [h.equation _ hd hw hp, neg_zero,
    h.volume_difference u v hu hv] at hz
  exact sub_eq_zero.mp hz

/-- Extension from H3 to all zero-wall velocity tests. -/
theorem momentum (h : Interior g) {D : (B → Vector3) → Prop}
    (dense : PortDensity g D) (t : WeakTraction g D)
    (v : VelocityField X B W) (hv : g.velocityTest v)
    (hw : v.wall = 0) :
    g.momentumForm v = 0 := by
  obtain ⟨u, hu, hvol, hsurf⟩ := dense v hv hw
  have he :
      (fun n => normalVolume g.fluid.vol
        (momentumFlux g) (acceleration g) (u n)) =
      (fun n => normalSurface g.fluid.area g.traction (u n).outer) := by
    funext n
    obtain ⟨w, hwt, hww, hwe, hrep⟩ :=
      t.represents _ (hu n).2.2
    exact (h.same_trace (u n) w (hu n).1 hwt
      (hu n).2.1 hww hwe.symm).trans hrep
  have hl := hvol (momentumFlux g) (acceleration g)
    h.flux_L2 h.acceleration_L2
  rw [he] at hl
  have hn := tendsto_nhds_unique hl (hsurf g.traction t.square)
  rw [h.volume_eq v hv] at hn
  change interiorForm g v +
    normalSurface g.fluid.area g.traction v.outer = 0
  linarith only [hn]

end Interior

/-! ### Unscaled thermal equations and the background Green formula -/

def heatAction (a : Phase X B W) (f : X → ℂ)
    (v : ThermalField X B W) : ℝ :=
  (∫ x, realPair (f x) (v.value x) ∂a.vol) +
  (∫ x, a.conductivity x *
    (∑ i, realPair (a.temp.grad x i) (v.grad x i)) ∂a.vol) -
  (∫ y, realPair (a.q₁ y) (v.outer y) ∂a.area)

def baseAction (a : Phase X B W) (r : RealField X B W) : ℝ :=
  (∫ x, a.conductivity x *
    (∑ i, a.base.grad x i * r.grad x i) ∂a.vol) +
  (∫ x, a.divQ₀ x * r.value x ∂a.vol) -
  (∫ y, a.q₀ y * r.outer y ∂a.area)

theorem heat_scale (a : Phase X B W) (f : X → ℂ)
    (v : ThermalField X B W) :
    heatAction a f v = 2 * a.heatForm f v := by
  have h₁ (r : ℝ) : 2 * (r / 2) = r := by ring
  have h₂ (r t : ℝ) : 2 * (r / 2 * t) = r * t := by ring
  simp only [heatAction, Phase.heatForm, Phase.load, mul_sub, mul_add,
    ← integral_const_mul, Phase.sourcePair, Phase.diffusion,
    Phase.exchange, h₁, h₂]

theorem base_scale (a : Phase X B W) (r : RealField X B W) :
    baseAction a r = 4 * a.greenForm r := by
  have h₁ (u : ℝ) : 4 * (u / 4) = u := by ring
  have h₂ (u t : ℝ) : 4 * (u / 4 * t) = u * t := by ring
  simp only [baseAction, Phase.greenForm, mul_sub, mul_add,
    ← integral_const_mul, Phase.backgroundTransport,
    Phase.backgroundSource, Phase.backgroundTrace, h₁, h₂]

def LoadRegular (a : Phase X B W) (f : X → ℂ) : Prop :=
  ∀ v, a.test v → Integrable (Phase.sourcePair f v) a.vol

/--
H1 and the fluid part of H3. Phase.Regular supplies the ordinary
Sobolev quotient and product rules for arbitrary phase tests and
the associated multiplication and trace integrability facts.

The continuity equation is the unnormalized mass residual of Balance.
The fluid heat source is fixed by the entropy equation in Gas.heat.
-/
structure FluidData (g : Gas X B W) : Prop where
  regular : g.fluid.Regular
  frequency : 0 < g.ω
  pressure : 0 < g.p₀
  gasConstant : 0 < g.R
  specificHeat : g.R < g.cp
  shear : ∀ᵐ x ∂g.fluid.vol, 0 ≤ g.μ x
  bulk : ∀ᵐ x ∂g.fluid.vol, 0 ≤ g.ζ x
  velocity : g.velocityTest g.velocity
  wall : g.velocity.wall = 0
  mass : ∀ᵐ x ∂g.fluid.vol, g.mass x = 0
  interior : Interior g
  ports : ∃ D, PortDensity g D ∧ WeakTraction g D
  load : LoadRegular g.fluid g.heat

/--
The phase restrictions of the global thermal equation and of the
background Green formula. Each is tested on every matching pair.
The background may have nonzero volume divergence and different
temperature traces on its two sides.
-/
structure Joint (g : Gas X B W) (s : Phase Y E W)
    (C : Y → ℝ) : Prop where
  regular : s.Regular
  capacity : ∀ᵐ y ∂s.vol, 0 < C y
  temperature : g.fluid.temp.wall = s.temp.wall
  load : LoadRegular s (solidSource g.ω s C)
  heat : ∀ v w, g.fluid.test v → s.test w → v.wall = w.wall →
    heatAction g.fluid g.heat v +
      heatAction s (solidSource g.ω s C) w = 0
  green : ∀ r t, g.fluid.greenTest r → s.greenTest t →
    r.wall = t.wall →
    baseAction g.fluid r + baseAction s t = 0

namespace FluidData

theorem momentum (h : FluidData g) (v : VelocityField X B W)
    (hv : g.velocityTest v) (hw : v.wall = 0) :
    g.momentumForm v = 0 := by
  obtain ⟨D, hd, ht⟩ := h.ports
  exact h.interior.momentum hd ht v hv hw

theorem port_int (h : FluidData g) (v : VelocityField X B W)
    (hv : g.velocityTest v) :
    Integrable (g.portPair v) g.fluid.area := by
  obtain ⟨D, _, ht⟩ := h.ports
  exact h.interior.space.traces g.traction ht.square v hv

theorem pressure_split_ae (h : FluidData g) :
    g.pressurePair g.velocity =ᵐ[g.fluid.vol]
      fun x => Phase.sourcePair g.heat g.fluid.theta x +
        g.driveDensity x := by
  filter_upwards [h.regular.base_pos, h.mass] with x ht hm
  have hρ : 0 < g.density x :=
    div_pos h.pressure (mul_pos h.gasConstant ht)
  exact pressure_entropy_split g.ω g.p₀ (g.fluid.base.value x)
    (g.capacity x) (g.pressure x) (g.fluid.temp.value x)
    (g.advection x) (divergence (g.velocity.grad x))
    (expansion_of_mass hρ.ne' hm)

/-- The drive is integrable by the proved pressure splitting. -/
theorem drive_int (h : FluidData g) :
    Integrable g.driveDensity g.fluid.vol := by
  have ip := h.interior.pressure_int g.velocity h.velocity
  have il := h.load g.fluid.theta h.regular.theta_test
  apply (ip.sub il).congr
  filter_upwards [h.pressure_split_ae] with x hx
  change g.pressurePair g.velocity x -
    Phase.sourcePair g.heat g.fluid.theta x = g.driveDensity x
  rw [hx]
  ring

/-- Steps 1–3 remain valid without continuity of the background
temperature across the wall. -/
theorem mechanical (h : FluidData g) :
    g.acousticWork =
      g.drive - g.viscousLoss + g.fluid.load g.heat g.fluid.theta := by
  have hp : g.pressurePower =
      g.fluid.load g.heat g.fluid.theta + g.drive := by
    unfold Gas.pressurePower Phase.load Gas.drive
    exact (integral_congr_ae h.pressure_split_ae).trans
      (integral_add (h.load _ h.regular.theta_test) h.drive_int)
  have hm := h.momentum g.velocity h.velocity h.wall
  have hi : (∫ x, g.inertia g.velocity x ∂g.fluid.vol) = 0 := by
    simp [Gas.inertia_self]
  have hs :
      (∫ x, g.stressPair g.velocity x ∂g.fluid.vol) =
        g.viscousLoss := by
    unfold Gas.viscousLoss
    exact integral_congr_ae
      (Eventually.of_forall fun x => g.stress_self x)
  unfold Gas.momentumForm at hm
  rw [hi, hs] at hm
  change 0 - g.pressurePower + g.viscousLoss + g.acousticWork = 0 at hm
  linarith only [hp, hm]

end FluidData

/-! ### Realization of the existing coupled weak solution -/

theorem realize (h : FluidData g) (j : Joint g s C)
    (hb : g.fluid.base.wall = s.base.wall) :
    WeakSolution g s C where
  fluid_regular := h.regular
  solid_regular := j.regular
  frequency_pos := h.frequency
  pressure_pos := h.pressure
  gas_constant_pos := h.gasConstant
  cp_gt := h.specificHeat
  shear_nonneg := h.shear
  bulk_nonneg := h.bulk
  solid_capacity_pos := j.capacity
  background_continuous := hb
  temperature_continuous := j.temperature
  velocity_test := h.velocity
  no_slip := h.wall
  continuity := h.mass
  momentum := h.momentum
  thermal := by
    intro v w hv hw he
    have ht := j.heat v w hv hw he
    rw [heat_scale, heat_scale] at ht
    linarith only [ht]
  background_green := by
    intro r t hr ht he
    have hg := j.green r t hr ht he
    rw [base_scale, base_scale] at hg
    linarith only [hg]
  inertia_integrable := h.interior.inertia_int
  pressure_integrable := h.interior.pressure_int
  stress_integrable := h.interior.stress_int
  port_integrable := h.port_int
  fluid_load_integrable := h.load
  solid_load_integrable := j.load
  drive_integrable := h.drive_int

/-- The actual quotient and squared-modulus tests match in the
transmission space. Both weak equations apply to these fields. -/
theorem fractional_tests (h : FluidData g) (j : Joint g s C)
    (hb : g.fluid.base.wall = s.base.wall) :
    g.fluid.test g.fluid.theta ∧ s.test s.theta ∧
    g.fluid.greenTest g.fluid.weight ∧ s.greenTest s.weight ∧
    heatAction g.fluid g.heat g.fluid.theta +
      heatAction s (solidSource g.ω s C) s.theta = 0 ∧
    baseAction g.fluid g.fluid.weight + baseAction s s.weight = 0 := by
  have ht : g.fluid.theta.wall = s.theta.wall :=
    divide_wall_matches j.temperature hb
  have hw : g.fluid.weight.wall = s.weight.wall :=
    product_wall_matches ht ht
  exact ⟨h.regular.theta_test, j.regular.theta_test,
    h.regular.weight_test, j.regular.weight_test,
    j.heat _ _ h.regular.theta_test j.regular.theta_test ht,
    j.green _ _ h.regular.weight_test j.regular.weight_test hw⟩

theorem integrated_balance (h : FluidData g) (j : Joint g s C)
    (hb : g.fluid.base.wall = s.base.wall) :
    g.acousticWork =
      g.drive - g.viscousLoss -
      g.fluid.thermalLoss - s.thermalLoss +
      (g.fluid.boundary + s.boundary) +
      (g.fluid.remainder + s.remainder) :=
  (realize h j hb).integrated_balance

theorem losses_nonnegative (h : FluidData g) (j : Joint g s C)
    (hb : g.fluid.base.wall = s.base.wall) :
    0 ≤ g.viscousLoss ∧ 0 ≤ g.fluid.thermalLoss ∧
      0 ≤ s.thermalLoss :=
  (realize h j hb).losses_nonnegative

/-! ### Ideal isothermal wall with no solid volume -/

/--
A zero-measure phase on the existing carriers avoids additional
measurable-space choices. Its background wall trace is copied solely
for matching. Its admissible wall traces vanish.
-/
def absentPhase (a : Phase X B W) : Phase X B W where
  vol := 0
  area := 0
  base := a.base
  temp := ⟨0, 0, 0, 0⟩
  conductivity := 0
  divQ₀ := 0
  q₀ := 0
  q₁ := 0
  test v := v.wall = 0
  greenTest r := r.wall = 0

theorem absent_regular (a : Phase X B W) :
    (absentPhase a).Regular := by
  refine
    { base_pos := by simp [absentPhase]
      conductivity_nonneg := by simp [absentPhase]
      temp_test := rfl
      divide_test := ?_
      product_test := ?_
      diffusion_integrable := fun _ _ => by simp [absentPhase]
      exchange_integrable := fun _ _ => by simp [absentPhase]
      transport_integrable := fun _ _ => by simp [absentPhase]
      source_integrable := fun _ _ => by simp [absentPhase]
      trace_integrable := fun _ _ => by simp [absentPhase] }
  · intro v hv
    change v.wall = 0 at hv
    change (v.divide a.base).wall = 0
    funext w
    simp [TraceField.divide, hv]
  · intro v u hv _
    change v.wall = 0 at hv
    change (v.realProduct u).wall = 0
    funext w
    simp [TraceField.realProduct, hv]

/-- Fluid-only equations with isothermal wall tests. -/
structure IdealWall (g : Gas X B W) : Prop where
  temperature : g.fluid.temp.wall = 0
  heat : ∀ v, g.fluid.test v → v.wall = 0 →
    heatAction g.fluid g.heat v = 0
  green : ∀ r, g.fluid.greenTest r → r.wall = 0 →
    baseAction g.fluid r = 0

theorem ideal_joint (d : IdealWall g) :
    Joint g (absentPhase g.fluid) (fun _ => 1) where
  regular := absent_regular _
  capacity := by simp
  temperature := d.temperature
  load := by
    intro v _
    simp [absentPhase]
  heat := by
    intro v w hv hw he
    change w.wall = 0 at hw
    rw [d.heat v hv (he.trans hw)]
    simp [heatAction, absentPhase]
  green := by
    intro r t hr ht he
    change t.wall = 0 at ht
    rw [d.green r hr (he.trans ht)]
    simp [baseAction, absentPhase]

theorem ideal_solution (h : FluidData g) (d : IdealWall g) :
    WeakSolution g (absentPhase g.fluid) (fun _ => 1) :=
  realize h (ideal_joint d) rfl

theorem ideal_wall_flux (d : IdealWall g) (w : W)
    (q₁ : ℂ) (q₀ : ℝ) :
    modifiedFlux (g.fluid.theta.wall w) q₁ q₀ = 0 := by
  change modifiedFlux
    (ratio (g.fluid.temp.wall w) (g.fluid.base.wall w)) q₁ q₀ = 0
  rw [d.temperature]
  simp [modifiedFlux_isothermal]

theorem ideal_balance (h : FluidData g) (d : IdealWall g) :
    g.acousticWork =
      g.drive - g.viscousLoss - g.fluid.thermalLoss +
        g.fluid.boundary + g.fluid.remainder := by
  have he := (ideal_solution h d).integrated_balance
  simpa [Phase.thermalLoss, Phase.boundary, Phase.remainder,
    absentPhase] using he

/-! ### Weak interface conormals for a discontinuous background -/

/--
A functional on attainable jumps of test traces. Values outside the
attainable jump space have no physical significance.
-/
def FactorsThroughJump {A : Type} [AddCommGroup A]
    (P : TraceField X B W A → Prop)
    (Q : TraceField Y E W A → Prop)
    (F : TraceField X B W A → ℝ)
    (G : TraceField Y E W A → ℝ)
    (L : (W → A) → ℝ) : Prop :=
  ∀ v w, P v → Q w → L (v.wall - w.wall) = F v + G w

omit [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Y] [MeasurableSpace E] in
/--
The kernel of the jump map consists precisely of matching pairs.
Subtracting two realizations proves independence of the realization.
No right inverse of an individual phase trace is needed.
-/
theorem factor_jump {A : Type} [AddCommGroup A]
    {P : TraceField X B W A → Prop}
    {Q : TraceField Y E W A → Prop}
    (F : TraceField X B W A → ℝ)
    (G : TraceField Y E W A → ℝ)
    (sp : SubClosed P) (sq : SubClosed Q)
    (sf : ∀ u v, P u → P v → F (difference u v) = F u - F v)
    (sg : ∀ u v, Q u → Q v → G (difference u v) = G u - G v)
    (hz : ∀ v w, P v → Q w → v.wall = w.wall → F v + G w = 0) :
    ∃ L, FactorsThroughJump P Q F G L := by
  classical
  let R (φ : W → A) (z : ℝ) : Prop :=
    ∃ v w, P v ∧ Q w ∧ v.wall - w.wall = φ ∧ z = F v + G w
  refine ⟨fun φ =>
    if h : ∃ z, R φ z then Classical.choose h else 0, ?_⟩
  intro v w hv hw
  have h : ∃ z, R (v.wall - w.wall) z :=
    ⟨F v + G w, v, w, hv, hw, rfl, rfl⟩
  simp only [dite_eq_left h]
  obtain ⟨u, t, hu, ht, he, hr⟩ := Classical.choose_spec h
  have hm : (difference u v).wall = (difference t w).wall := by
    change u.wall - v.wall = t.wall - w.wall
    calc
      _ = (u.wall - t.wall) - (v.wall - w.wall) +
          (t.wall - w.wall) := by abel
      _ = _ := by rw [he, sub_self, zero_add]
  have hk := hz _ _ (sp u v hu hv) (sq t w ht hw) hm
  rw [sf u v hu hv, sg t w ht hw] at hk
  rw [hr]
  linarith only [hk]

theorem heat_difference {a : Phase X B W} {f : X → ℂ}
    (ha : a.Regular) (hl : LoadRegular a f)
    (v w : ThermalField X B W) (hv : a.test v) (hw : a.test w) :
    heatAction a f (difference v w) =
      heatAction a f v - heatAction a f w := by
  have hp : Phase.sourcePair f (difference v w) =
      fun x => Phase.sourcePair f v x - Phase.sourcePair f w x := by
    funext x
    simp only [Phase.sourcePair, difference, Pi.sub_apply,
      pair_sub_right, sub_div]
  have hd : a.diffusion (difference v w) =
      fun x => a.diffusion v x - a.diffusion w x := by
    funext x
    simp only [Phase.diffusion, difference, Pi.sub_apply,
      pair_sub_right, Finset.sum_sub_distrib, mul_sub]
  have he : a.exchange (difference v w) =
      fun x => a.exchange v x - a.exchange w x := by
    funext x
    simp only [Phase.exchange, difference, Pi.sub_apply,
      pair_sub_right, sub_div]
  simp only [heat_scale, Phase.heatForm, Phase.load, hp, hd, he]
  rw [integral_sub (hl v hv) (hl w hw),
    integral_sub (ha.diffusion_integrable v hv)
      (ha.diffusion_integrable w hw),
    integral_sub (ha.exchange_integrable v hv)
      (ha.exchange_integrable w hw)]
  ring

theorem base_difference {a : Phase X B W} (ha : a.Regular)
    (v w : RealField X B W) (hv : a.greenTest v) (hw : a.greenTest w) :
    baseAction a (difference v w) =
      baseAction a v - baseAction a w := by
  have ht : a.backgroundTransport (difference v w) =
      fun x => a.backgroundTransport v x - a.backgroundTransport w x := by
    funext x
    simp only [Phase.backgroundTransport, difference, Pi.sub_apply,
      mul_sub, Finset.sum_sub_distrib]
  have hs : a.backgroundSource (difference v w) =
      fun x => a.backgroundSource v x - a.backgroundSource w x := by
    funext x
    simp only [Phase.backgroundSource, difference, Pi.sub_apply,
      mul_sub, sub_div]
  have hb : a.backgroundTrace (difference v w) =
      fun x => a.backgroundTrace v x - a.backgroundTrace w x := by
    funext x
    simp only [Phase.backgroundTrace, difference, Pi.sub_apply,
      mul_sub, sub_div]
  simp only [base_scale, Phase.greenForm, ht, hs, hb]
  rw [integral_sub (ha.transport_integrable v hv)
      (ha.transport_integrable w hw),
    integral_sub (ha.source_integrable v hv)
      (ha.source_integrable w hw),
    integral_sub (ha.trace_integrable v hv)
      (ha.trace_integrable w hw)]
  ring

/-- Ordinary vector-space closure for the two phase test classes. -/
structure PhaseSubtraction (a : Phase X B W) : Prop where
  thermal : SubClosed a.test
  background : SubClosed a.greenTest

/-- Both conormals use the fluid outward orientation and the
unscaled Green actions. -/
def WallNormals (g : Gas X B W) (s : Phase Y E W) (C : Y → ℝ)
    (N : (W → ℂ) → ℝ) (M : (W → ℝ) → ℝ) : Prop :=
  FactorsThroughJump g.fluid.test s.test
    (heatAction g.fluid g.heat)
    (heatAction s (solidSource g.ω s C)) N ∧
  FactorsThroughJump g.fluid.greenTest s.greenTest
    (baseAction g.fluid) (baseAction s) M

/-- The two interface actions are obtained from the transmission
equations themselves. -/
theorem wall_normals_exist (h : FluidData g) (j : Joint g s C)
    (hf : PhaseSubtraction g.fluid) (hs : PhaseSubtraction s) :
    ∃ N M, WallNormals g s C N M := by
  obtain ⟨N, hn⟩ := factor_jump
    (heatAction g.fluid g.heat)
    (heatAction s (solidSource g.ω s C))
    hf.thermal hs.thermal
    (heat_difference h.regular h.load)
    (heat_difference j.regular j.load) j.heat
  obtain ⟨M, hm⟩ := factor_jump
    (baseAction g.fluid) (baseAction s)
    hf.background hs.background
    (base_difference h.regular) (base_difference j.regular) j.green
  exact ⟨N, M, hn, hm⟩

/-- The interface arguments use the common perturbation trace T_w. -/
def jumpOne (a : Phase X B W) (s : Phase Y E W) (w : W) : ℂ :=
  realScale (1 / a.base.wall w - 1 / s.base.wall w) (a.temp.wall w)

def jumpZero (a : Phase X B W) (s : Phase Y E W) (w : W) : ℝ :=
  ampSq (a.temp.wall w) *
    ((1 / a.base.wall w) ^ 2 - (1 / s.base.wall w) ^ 2)

theorem fractional_jumps (a : Phase X B W) (s : Phase Y E W)
    (ht : a.temp.wall = s.temp.wall) :
    a.theta.wall - s.theta.wall = jumpOne a s ∧
    a.weight.wall - s.weight.wall = jumpZero a s := by
  constructor
  · funext w
    apply Complex.ext <;>
      simp [Phase.theta, TraceField.divide, jumpOne, ← ht,
        ratio, realScale] <;> ring
  · funext w
    simp [Phase.weight, Phase.theta, TraceField.realProduct,
      TraceField.divide, jumpZero, ← ht, ampSq, realPair,
      ratio, realScale]
    ring

def exteriorBalance (g : Gas X B W) (s : Phase Y E W) : ℝ :=
  g.drive - g.viscousLoss - g.fluid.thermalLoss - s.thermalLoss +
    (g.fluid.boundary + s.boundary) +
    (g.fluid.remainder + s.remainder)

/--
The quotient tests are used separately in the two phases.
Their mismatch is evaluated by the weak conormals. The sign of the
background contribution follows from subtraction of the Green form.
-/
theorem balance_of_normals (h : FluidData g) (j : Joint g s C)
    {N : (W → ℂ) → ℝ} {M : (W → ℝ) → ℝ}
    (hn : WallNormals g s C N M) :
    g.acousticWork = exteriorBalance g s +
      N (jumpOne g.fluid s) / 2 - M (jumpZero g.fluid s) / 4 := by
  obtain ⟨e₁, e₀⟩ := fractional_jumps g.fluid s j.temperature
  have h₁ := hn.1 g.fluid.theta s.theta
    h.regular.theta_test j.regular.theta_test
  have h₀ := hn.2 g.fluid.weight s.weight
    h.regular.weight_test j.regular.weight_test
  rw [e₁, heat_scale, heat_scale] at h₁
  rw [e₀, base_scale, base_scale] at h₀
  have ff := h.regular.fractional_test g.heat
  have fs := j.regular.fractional_test (solidSource g.ω s C)
  rw [solid_storage_zero] at fs
  unfold exteriorBalance
  linarith only [h.mechanical, ff, fs, h₁, h₀]

/-- Integrated weak-trace version with no postulated interface action. -/
theorem weak_jump_balance (h : FluidData g) (j : Joint g s C)
    (hf : PhaseSubtraction g.fluid) (hs : PhaseSubtraction s) :
    ∃ N M, WallNormals g s C N M ∧
      g.acousticWork = exteriorBalance g s +
        N (jumpOne g.fluid s) / 2 - M (jumpZero g.fluid s) / 4 := by
  obtain ⟨N, M, hn⟩ := wall_normals_exist h j hf hs
  exact ⟨N, M, hn, balance_of_normals h j hn⟩

/-- Each attainable interface pairing is independent of the chosen
extension of the conormal functional beyond its trace domain. -/
theorem jump_independent (h : FluidData g) (j : Joint g s C)
    {N N' : (W → ℂ) → ℝ} {M M' : (W → ℝ) → ℝ}
    (hn : WallNormals g s C N M) (hn' : WallNormals g s C N' M') :
    N (jumpOne g.fluid s) = N' (jumpOne g.fluid s) ∧
    M (jumpZero g.fluid s) = M' (jumpZero g.fluid s) := by
  obtain ⟨e₁, e₀⟩ := fractional_jumps g.fluid s j.temperature
  rw [← e₁, ← e₀]
  exact ⟨(hn.1 _ _ h.regular.theta_test j.regular.theta_test).trans
      (hn'.1 _ _ h.regular.theta_test j.regular.theta_test).symm,
    (hn.2 _ _ h.regular.weight_test j.regular.weight_test).trans
      (hn'.2 _ _ h.regular.weight_test j.regular.weight_test).symm⟩

/-! ### Surface-density representation of the weak residual -/

/--
This additional analytical premise is used only for the ordinary
surface-integral notation of the jump formula. It represents the
unscaled conormals on all attainable test differences, with the
fluid normal used for both densities.
-/
structure SurfaceNormals [MeasurableSpace W]
    (g : Gas X B W) (s : Phase Y E W) (C : Y → ℝ)
    (σ : Measure W) (q₁ : W → ℂ) (q₀ : W → ℝ) : Prop where
  heat : ∀ v w, g.fluid.test v → s.test w →
    Integrable (fun z => realPair (q₁ z) ((v.wall - w.wall) z)) σ ∧
    (∫ z, realPair (q₁ z) ((v.wall - w.wall) z) ∂σ) =
      heatAction g.fluid g.heat v +
        heatAction s (solidSource g.ω s C) w
  background : ∀ r t, g.fluid.greenTest r → s.greenTest t →
    Integrable (fun z => q₀ z * ((r.wall - t.wall) z)) σ ∧
    (∫ z, q₀ z * ((r.wall - t.wall) z) ∂σ) =
      baseAction g.fluid r + baseAction s t

theorem surface_jump_balance [MeasurableSpace W]
    (h : FluidData g) (j : Joint g s C)
    (σ : Measure W) (q₁ : W → ℂ) (q₀ : W → ℝ)
    (d : SurfaceNormals g s C σ q₁ q₀) :
    g.acousticWork = exteriorBalance g s +
      (∫ w, realPair (q₁ w) (g.fluid.temp.wall w) *
        (1 / g.fluid.base.wall w - 1 / s.base.wall w) ∂σ) / 2 -
      (∫ w, ampSq (g.fluid.temp.wall w) * q₀ w *
        ((1 / g.fluid.base.wall w) ^ 2 -
          (1 / s.base.wall w) ^ 2) ∂σ) / 4 := by
  have hn : WallNormals g s C
      (fun φ => ∫ z, realPair (q₁ z) (φ z) ∂σ)
      (fun φ => ∫ z, q₀ z * φ z ∂σ) := by
    constructor
    · intro v w hv hw
      exact (d.heat v w hv hw).2
    · intro r t hr ht
      exact (d.background r t hr ht).2
  have he := balance_of_normals h j hn
  have e₁ :
      (∫ w, realPair (q₁ w) (jumpOne g.fluid s w) ∂σ) =
      ∫ w, realPair (q₁ w) (g.fluid.temp.wall w) *
        (1 / g.fluid.base.wall w - 1 / s.base.wall w) ∂σ := by
    apply integral_congr_ae
    filter_upwards with w
    unfold jumpOne
    rw [realPair_scale_right, mul_comm]
  have e₀ :
      (∫ w, q₀ w * jumpZero g.fluid s w ∂σ) =
      ∫ w, ampSq (g.fluid.temp.wall w) * q₀ w *
        ((1 / g.fluid.base.wall w) ^ 2 -
          (1 / s.base.wall w) ^ 2) ∂σ := by
    apply integral_congr_ae
    filter_upwards with w
    unfold jumpZero
    ring
  rw [← e₁, ← e₀]
  exact he

end Thermoviscous.OpenPorts
