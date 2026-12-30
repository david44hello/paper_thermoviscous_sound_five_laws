-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Balance
public import Thermoviscous.Global
public import Thermoviscous.Onset
public import Thermoviscous.WeightedTests
@[expose] public section
noncomputable section
namespace Thermoviscous.ClausiusLink

open MeasureTheory Filter
open Balance WeightedTests
open scoped Topology

set_option maxHeartbeats 2400000

/-!
## Theorem 3.4, Part 1 — From the weighted fields to the global ceilings

The analytic input is `WeightedTests.Data`, including the first-order
weak solution, the admissible multipliers, the thermal boundary data
and the independent mass Green formula.

The second-order balance input is either `EnergyLaw` or bounds on
two actions of its unsplit total flux. The drive inequality remains
the conditional physical hypothesis of Theorem 3.4.

The acoustic work remainder is obtained from the first-order weak
solution and the amplitude and background-divergence estimates.
The Clausius inequality and the global estimates are deductions.

The two asymptotic results use fixed bath temperatures and fixed
underlying measurable spaces. The fields, phase measures, heat duties,
solid capacity and drive parameters may all vary with ε.
-/

variable {X B W Y E : Type}
variable [MeasurableSpace X] [MeasurableSpace B]
variable [MeasurableSpace Y] [MeasurableSpace E]

section Fields

variable {r : Global.Baths}
variable {g : Gas X B W} {s : Phase Y E W}
variable {C : Y → ℝ} {d : WeightedTests.Flow X}

/-! ### Identification of the unweighted residual and boundary -/

/-- The constant test of the unsplit flux gives the signed first-law
residual, including its normalization and the acoustic port work. -/
theorem energyResidual_eq (h : WeightedTests.Data r g s C d) :
    (powers g s d).energyResidual =
      totalResidual r g s d unity := by
  change d.coldHeat - (d.hotHeat - g.acousticWork) =
    totalResidual r g s d unity
  simp [totalResidual, portAction, heatPort, unity,
    totalTransport, solidHeatTransport, profileGradient, dot3,
    Gas.acousticWork, h.hot_zero, h.cold_zero]
  ring

/-- The closed solid exterior contributes zero modified flux. -/
theorem boundary_eq (h : WeightedTests.Data r g s C d) :
    (powers g s d).boundary = g.fluid.boundary := by
  change g.fluid.boundary + s.boundary = g.fluid.boundary
  rw [s.boundary_zero h.solid_closed, add_zero]

/-- Vanishing perturbation exchange still leaves the background
drift in the modified thermal boundary flux. Its sign must be
accounted for in the operating-mode hypotheses. -/
theorem boundary_drift (h : WeightedTests.Data r g s C d) :
    (powers g s d).boundary =
      -(∫ y, g.fluid.backgroundTrace g.fluid.weight y
        ∂g.fluid.area) := by
  have hz :
      (∫ y, g.fluid.exchange g.fluid.theta y ∂g.fluid.area) = 0 := by
    calc
      _ = ∫ _y, (0 : ℝ) ∂g.fluid.area := by
        apply integral_congr_ae
        filter_upwards [h.fluid_exchange] with y hy
        change realPair (g.fluid.q₁ y)
          (realScale (1 / g.fluid.base.outer y)
            (g.fluid.temp.outer y)) / 2 = 0
        rw [realPair_scale_right, hy]
        ring
      _ = 0 := by simp
  rw [boundary_eq h, h.weak.fluid_regular.boundary_expansion,
    hz, zero_sub]

/-- Both phase remainders occur with the same sign in the work
residual used by the global comparison. -/
theorem workResidual_phases (h : WeightedTests.Data r g s C d) :
    (powers g s d).workResidual =
      g.fluid.remainder + s.remainder :=
  h.workResidual_eq.trans h.meanRemainder_eq

/-! ### The integrated Clausius identity in the phase fields -/

/-- The first term in the Clausius production density. -/
def lossOverT (z : Global.Cell) : ℝ :=
  (z.fluidLoss + z.solidLoss) / z.temperature

/-- The complete mean-conduction correction, including the
fractional-temperature amplitude factor. -/
def correction (z : Global.Cell) : ℝ :=
  (1 - Global.amplitudeSq z.theta / 2) * z.conduction

/-- The two weighted loss integrals in equation `clausius_int`. -/
def weightedLoss (g : Gas X B W) (s : Phase Y E W) : ℝ :=
  (∫ x, (viscous g x + g.fluid.lossDensity x) /
    g.fluid.base.value x ∂g.fluid.vol) +
  (∫ y, s.lossDensity y / s.base.value y ∂s.vol)

/-- Identify the loss density on the joined measure with the
actual viscous and thermal losses on the two interiors. -/
theorem weightedLoss_part (h : WeightedTests.Data r g s C d) :
    Integrable (fun z => lossOverT (state g s z)) (domain g s) ∧
    (∫ z, lossOverT (state g s z) ∂domain g s) =
      weightedLoss g s := by
  have hv : Integrable (viscous g) g.fluid.vol :=
    h.weak.viscousLoss_integrable
  have hl : Integrable
      (fun x => viscous g x + g.fluid.lossDensity x) g.fluid.vol :=
    hv.add h.weak.fluid_regular.loss_integrable
  have hf := h.fluid_bounds.divide_integrable hl
  have hs := h.solid_bounds.divide_integrable
    h.weak.solid_regular.loss_integrable
  unfold weightedLoss
  refine joined_integral (fun z => lossOverT (state g s z))
    hf hs ?_ ?_
  · apply Filter.Eventually.of_forall
    intro x
    change (viscous g x +
        (phaseCell g.fluid true (viscous g x) x).thermal + 0) /
          g.fluid.base.value x =
      (viscous g x + g.fluid.lossDensity x) / g.fluid.base.value x
    rw [add_zero, cell_thermal]
  · apply Filter.Eventually.of_forall
    intro y
    change (0 + (phaseCell s false 0 y).thermal) / s.base.value y =
      s.lossDensity y / s.base.value y
    rw [zero_add, cell_thermal]

/-- Integrability of the correction follows from the constructed
production test and the weighted phase losses. -/
theorem correction_integrable (h : WeightedTests.Data r g s C d) :
    Integrable (fun z => correction (state g s z)) (domain g s) := by
  have hp : Integrable
      (fun z => (state g s z).production) (domain g s) :=
    h.tests.production_integrable
  apply (hp.sub (weightedLoss_part h).1).congr
  apply Filter.Eventually.of_forall
  intro z
  change lossOverT (state g s z) + correction (state g s z) -
    lossOverT (state g s z) = correction (state g s z)
  ring

/-- The small-amplitude condition makes the correction nonnegative
without imposing harmonicity of the background. -/
theorem correction_nonneg (h : WeightedTests.Data r g s C d) :
    0 ≤ ∫ z, correction (state g s z) ∂domain g s := by
  apply integral_nonneg_of_ae
  filter_upwards [h.admissible] with z hz
  change 0 ≤ (1 - Global.amplitudeSq (state g s z).theta / 2) *
    (state g s z).conduction
  exact mul_nonneg (by linarith only [hz.small_amplitude])
    hz.conduction_nonneg

/-- The signed residual is the reciprocal-temperature action of the
same unsplit second-order flux as in the constant test. -/
theorem clausius_split (h : WeightedTests.Data r g s C d) :
    (powers g s d).portEntropy r =
      weightedLoss g s +
        (∫ z, correction (state g s z) ∂domain g s) +
        totalResidual r g s d reciprocal := by
  have hl := weightedLoss_part h
  have hp :
      (∫ z, (state g s z).production ∂domain g s) =
        (∫ z, lossOverT (state g s z) ∂domain g s) +
        (∫ z, correction (state g s z) ∂domain g s) :=
    integral_add hl.1 (correction_integrable h)
  rw [h.clausius_with_residual, hp, hl.2]

/-- The weighted integral inequality with an entropy-scale allowance. -/
theorem clausius_lower (h : WeightedTests.Data r g s C d)
    {δ : ℝ}
    (hw : |totalResidual r g s d reciprocal| ≤ δ) :
    weightedLoss g s ≤
      d.coldHeat / r.cold - d.hotHeat / r.hot + δ := by
  change weightedLoss g s ≤ (powers g s d).portEntropy r + δ
  rw [clausius_split h]
  linarith only [correction_nonneg h, (abs_le.mp hw).1]

/-- Exact `clausius_int` and its hot-temperature consequence.
The solid loss is retained throughout. -/
theorem clausius (h : WeightedTests.Data r g s C d)
    (he : EnergyLaw r g s d) :
    d.coldHeat / r.cold - d.hotHeat / r.hot =
      weightedLoss g s +
        (∫ z, correction (state g s z) ∂domain g s) ∧
    weightedLoss g s ≤ d.coldHeat / r.cold - d.hotHeat / r.hot ∧
    g.viscousLoss + g.fluid.thermalLoss + s.thermalLoss ≤
      r.hot * (d.coldHeat / r.cold - d.hotHeat / r.hot) := by
  have hp := clausius_split h
  rw [he reciprocal, add_zero] at hp
  refine ⟨hp, ?_, h.clausius_bound he⟩
  change weightedLoss g s ≤ (powers g s d).portEntropy r
  rw [hp]
  exact le_add_of_nonneg_right (correction_nonneg h)

/-! ### Fourth-order acoustic work error from the two phases -/

/-- Physical small-amplitude and mean-divergence bounds on the
separate phase interiors. The divergence estimate is in L¹. -/
structure Scaling (g : Gas X B W) (s : Phase Y E W)
    (M N ε : ℝ) : Prop where
  fluid_amplitude :
    ∀ᵐ x ∂g.fluid.vol, ampSq (g.fluid.theta.value x) ≤ M * ε ^ 2
  solid_amplitude :
    ∀ᵐ y ∂s.vol, ampSq (s.theta.value y) ≤ M * ε ^ 2
  fluid_div_integrable :
    Integrable (fun x => |g.fluid.divQ₀ x|) g.fluid.vol
  solid_div_integrable :
    Integrable (fun y => |s.divQ₀ y|) s.vol
  divergence :
    (∫ x, |g.fluid.divQ₀ x| ∂g.fluid.vol) +
      (∫ y, |s.divQ₀ y| ∂s.vol) ≤ N * ε ^ 2

/-- The work error has coefficient M N / 4. This estimate applies
to the actual acoustic work, drive, losses and modified boundary
flux from the weak solution. -/
theorem work_bound (h : WeightedTests.Data r g s C d)
    {M N ε : ℝ} (hM : 0 ≤ M) (u : Scaling g s M N ε) :
    |(powers g s d).workResidual| ≤ M * N / 4 * ε ^ 4 := by
  have ht :
      ∀ᵐ z ∂domain g s,
        Global.amplitudeSq (state g s z).theta ≤ M * ε ^ 2 := by
    apply joined_ae
    · filter_upwards [u.fluid_amplitude] with x hx
      change Global.amplitudeSq (g.fluid.theta.value x) ≤ M * ε ^ 2
      rw [amplitude_eq]
      exact hx
    · filter_upwards [u.solid_amplitude] with y hy
      change Global.amplitudeSq (s.theta.value y) ≤ M * ε ^ 2
      rw [amplitude_eq]
      exact hy
  have hi := joined_integral
    (fun z => |WeightedTests.Data.backgroundDivergence g s z|)
    u.fluid_div_integrable u.solid_div_integrable
    (Filter.Eventually.of_forall fun _ => rfl)
    (Filter.Eventually.of_forall fun _ => rfl)
  exact h.workResidual_fourth_order hM ht hi.1
    (hi.2.le.trans u.divergence)

/-- The same estimate stated in the original phase remainder notation. -/
theorem phase_remainder_bound (h : WeightedTests.Data r g s C d)
    {M N ε : ℝ} (hM : 0 ≤ M) (u : Scaling g s M N ε) :
    |g.fluid.remainder + s.remainder| ≤ M * N / 4 * ε ^ 4 := by
  rw [← workResidual_phases h]
  exact work_bound h hM u

/-! ### The conditional drive input and finite global estimates -/

/-- Convert the geometric drive inequality with additive error ξ
in its multiplicative normalization into the arithmetic loss bound.
The two nonnegativity premises of AM–GM come from the weak solution. -/
theorem drive_loss (h : WeightedTests.Data r g s C d)
    {c τ ξ : ℝ}
    (hd : c * Real.sqrt τ * |g.drive| ≤
      Real.sqrt (g.fluid.thermalLoss * g.viscousLoss) + ξ) :
    Global.globalLoss c τ * |g.drive| ≤
      g.viscousLoss + g.fluid.thermalLoss + 2 * ξ := by
  have ham := Onset.amgm h.weak.fluid_regular.thermalLoss_nonneg
    h.weak.viscousLoss_nonneg
  unfold Global.globalLoss
  linarith only [hd, ham]

/-- General finite package with an arbitrary common energy allowance.
The two external balance bounds concern the unsplit physical flux.
The acoustic estimate is derived from `Scaling`. -/
theorem finite_estimates (h : WeightedTests.Data r g s C d)
    {a δ M N ε : ℝ}
    (hM : 0 ≤ M) (u : Scaling g s M N ε)
    (he : |totalResidual r g s d unity| ≤ δ)
    (ht : r.hot * |totalResidual r g s d reciprocal| ≤ δ)
    (hw : M * N / 4 * ε ^ 4 ≤ δ)
    (hd : a * |g.drive| ≤
      g.viscousLoss + g.fluid.thermalLoss + δ) :
    Global.Estimates r (powers g s d) a δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans he
  apply h.tests.estimates hδ
  · rw [energyResidual_eq h]
    exact he
  · rw [h.entropyResidual_eq]
    exact ht
  · exact (work_bound h hM u).trans hw
  · exact hd

/-- Uniform coefficients of the external estimates. `thetaSq` bounds
the squared fractional amplitude after division by ε². `divL1` bounds
the sum of the two absolute divergence integrals after division by ε².
`weighted` is measured in entropy units. -/
structure Bounds where
  thetaSq : ℝ
  divL1 : ℝ
  energy : ℝ
  weighted : ℝ
  drive : ℝ
  thetaSq_nonneg : 0 ≤ thetaSq
  divL1_nonneg : 0 ≤ divL1
  energy_nonneg : 0 ≤ energy
  weighted_nonneg : 0 ≤ weighted
  drive_nonneg : 0 ≤ drive

/-- The common fourth-order coefficient in energy units. -/
def Bounds.coefficient (b : Bounds) (r : Global.Baths) : ℝ :=
  max (max b.energy (r.hot * b.weighted))
    (max (b.thetaSq * b.divL1 / 4) (2 * b.drive))

theorem Bounds.coefficient_nonneg (b : Bounds) (r : Global.Baths) :
    0 ≤ b.coefficient r := by
  have hu : max b.energy (r.hot * b.weighted) ≤ b.coefficient r :=
    le_max_left _ _
  exact b.energy_nonneg.trans ((le_max_left _ _).trans hu)

/-- The outside fourth-order model at a single amplitude.

The drive error is controlled after multiplication by c√τ.
This normalization makes the uniformity requirement explicit when
c and τ vary. The unweighted and reciprocal tests use one total flux.
-/
structure FourthOrder (r : Global.Baths) (g : Gas X B W)
    (s : Phase Y E W) (C : Y → ℝ) (d : WeightedTests.Flow X)
    (b : Bounds) (c τ ε : ℝ) : Prop where
  data : WeightedTests.Data r g s C d
  scaling : Scaling g s b.thetaSq b.divL1 ε
  energy : |totalResidual r g s d unity| ≤ b.energy * ε ^ 4
  weighted :
    |totalResidual r g s d reciprocal| ≤ b.weighted * ε ^ 4
  drive :
    c * Real.sqrt τ * |g.drive| ≤
      Real.sqrt (g.fluid.thermalLoss * g.viscousLoss) +
        b.drive * ε ^ 4

variable {b : Bounds} {c τ ε : ℝ}

/-- Exact second-order conservation discharges both balance errors
even for a background with nonzero conductive divergence. -/
theorem FourthOrder.of_energyLaw
    (h : WeightedTests.Data r g s C d)
    (he : EnergyLaw r g s d)
    (u : Scaling g s b.thetaSq b.divL1 ε)
    (hd : c * Real.sqrt τ * |g.drive| ≤
      Real.sqrt (g.fluid.thermalLoss * g.viscousLoss) +
        b.drive * ε ^ 4) :
    FourthOrder r g s C d b c τ ε := by
  refine ⟨h, u, ?_, ?_, hd⟩
  · rw [he unity, abs_zero]
    exact mul_nonneg b.energy_nonneg (by positivity)
  · rw [he reciprocal, abs_zero]
    exact mul_nonneg b.weighted_nonneg (by positivity)

/-- Construct the precise `Global.Estimates` instance consumed by
both global asymptotic theorems, with a single explicit coefficient. -/
theorem FourthOrder.estimates
    (H : FourthOrder r g s C d b c τ ε) :
    Global.Estimates r (powers g s d) (Global.globalLoss c τ)
      (b.coefficient r * ε ^ 4) := by
  have hε : 0 ≤ ε ^ 4 := by positivity
  have h₁ : max b.energy (r.hot * b.weighted) ≤ b.coefficient r :=
    le_max_left _ _
  have h₂ : max (b.thetaSq * b.divL1 / 4) (2 * b.drive) ≤
      b.coefficient r :=
    le_max_right _ _
  refine finite_estimates H.data b.thetaSq_nonneg H.scaling
    ?_ ?_ ?_ ?_
  · exact H.energy.trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h₁) hε)
  · calc
      _ ≤ r.hot * (b.weighted * ε ^ 4) :=
        mul_le_mul_of_nonneg_left H.weighted r.hot_pos.le
      _ = (r.hot * b.weighted) * ε ^ 4 := (mul_assoc _ _ _).symm
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h₁) hε
  · exact mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans h₂) hε
  · have hd : 2 * (b.drive * ε ^ 4) ≤ b.coefficient r * ε ^ 4 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans h₂) hε
    exact (drive_loss H.data H.drive).trans
      (add_le_add (le_refl _) hd)

/-- The finite engine ceiling in the original field and duty variables. -/
theorem FourthOrder.engine_finite
    (H : FourthOrder r g s C d b c τ ε)
    (hc : 0 ≤ c) (ha : Global.globalLoss c τ < 1)
    (hb : g.fluid.boundary ≤ 0) (hq : 0 < d.hotHeat) :
    g.acousticWork / d.hotHeat / r.etaC ≤
      Global.engineCeiling r (Global.globalLoss c τ) +
        (4 / r.ratio) * (b.coefficient r * ε ^ 4) /
          (r.etaC * d.hotHeat) :=
  H.estimates.engine_finite_error
    (Global.globalLoss_nonneg hc) ha.le
    ((boundary_eq H.data).le.trans hb) hq

/-- The finite refrigerator ceiling uses the same losses and the
prime-mover sign convention for both measured duties. -/
theorem FourthOrder.refrigerator_finite
    (H : FourthOrder r g s C d b c τ ε)
    (hc : 0 ≤ c) (hb : g.fluid.boundary = 0)
    (hw : 0 < -g.acousticWork) :
    (-d.coldHeat) / (-g.acousticWork) / r.copC ≤
      Global.refrigeratorCeiling (Global.globalLoss c τ) +
        3 * (b.coefficient r * ε ^ 4) / (-g.acousticWork) :=
  H.estimates.refrigerator_finite_error
    (Global.globalLoss_nonneg hc)
    ((boundary_eq H.data).trans hb) hw

/-! ### Exact conductive equilibrium -/

/-- The exact geometric drive hypothesis in the quotient form
printed in `drive_diss` gives both zero-error global ceilings.
The operating-mode assumptions are separated by implication. -/
theorem equilibrium_ceilings
    (h : WeightedTests.Data r g s C d)
    (he : EnergyLaw r g s d)
    (hf : ∀ᵐ x ∂g.fluid.vol, g.fluid.divQ₀ x = 0)
    (hs : ∀ᵐ y ∂s.vol, s.divQ₀ y = 0)
    (hc : 0 < c) (hτ : 1 ≤ τ)
    (hd : |g.drive| ≤ 1 / (c * Real.sqrt τ) *
      Real.sqrt (g.fluid.thermalLoss * g.viscousLoss)) :
    (Global.globalLoss c τ < 1 →
      g.fluid.boundary ≤ 0 →
      0 < g.acousticWork →
      g.acousticWork / d.hotHeat / r.etaC ≤
        Global.engineCeiling r (Global.globalLoss c τ)) ∧
    (g.fluid.boundary = 0 →
      0 < -d.coldHeat →
      (-d.coldHeat) / (-g.acousticWork) / r.copC ≤
        Global.refrigeratorCeiling (Global.globalLoss c τ)) := by
  have ht : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  have hp : 0 < c * Real.sqrt τ :=
    mul_pos hc (Real.sqrt_pos.mpr ht)
  have hgeom :
      c * Real.sqrt τ * |g.drive| ≤
        Real.sqrt (g.fluid.thermalLoss * g.viscousLoss) + 0 := by
    rw [add_zero, mul_comm (c * Real.sqrt τ)]
    apply (le_div_iff₀ hp).mp
    calc
      |g.drive| ≤ 1 / (c * Real.sqrt τ) *
          Real.sqrt (g.fluid.thermalLoss * g.viscousLoss) := hd
      _ = _ := by ring
  have hsum := drive_loss h hgeom
  rw [mul_zero, add_zero] at hsum
  have H := h.exact_estimates he hf hs hsum
  constructor
  · intro ha hb hw
    exact Global.global_engine H hc.le ha
      ((boundary_eq h).le.trans hb) hw
  · intro hb hq
    exact Global.global_refrigerator H hc.le
      ((boundary_eq h).trans hb) hq

end Fields

/-! ### Parameter families and the two global asymptotic conclusions -/

section Families

variable {r : Global.Baths} {b : Bounds} {m : ℝ}
variable {g : ℝ → Gas X B W} {s : ℝ → Phase Y E W}
variable {C : ℝ → Y → ℝ} {d : ℝ → WeightedTests.Flow X}
variable {c τ : ℝ → ℝ}

/-- Supply the global engine theorem directly with the weighted
fields at each ε. Its denominator estimate follows from the work
nondegeneracy and the constructed global comparisons. -/
theorem engine_asymptotic (hm : 0 < m)
    (H : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      FourthOrder r (g ε) (s ε) (C ε) (d ε) b (c ε) (τ ε) ε ∧
      0 ≤ c ε ∧
      Global.globalLoss (c ε) (τ ε) < 1 ∧
      (g ε).fluid.boundary ≤ 0 ∧
      m * ε ^ 2 ≤ (g ε).acousticWork) :
    Global.UpperToSecondOrder
      (fun ε => (g ε).acousticWork / (d ε).hotHeat / r.etaC)
      (fun ε =>
        (1 - 2 * c ε * Real.sqrt (τ ε)) /
          (1 - r.etaC * (2 * c ε * Real.sqrt (τ ε)))) := by
  refine Global.global_engine_asymptotic r
    (fun ε => powers (g ε) (s ε) (d ε))
    (fun ε => Global.globalLoss (c ε) (τ ε))
    (b.coefficient_nonneg r) hm ?_
  filter_upwards [H] with ε hε
  obtain ⟨hu, hc, ha, hb, hw⟩ := hε
  exact ⟨hu.estimates, Global.globalLoss_nonneg hc, ha,
    (boundary_eq hu.data).le.trans hb, hw⟩

/-- Supply the global refrigerator theorem with the same construction.
The nondegenerate quantity is the extracted cold heat. The solid
thermal loss remains in the Clausius and acoustic inequalities. -/
theorem refrigerator_asymptotic (hm : 0 < m)
    (H : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      FourthOrder r (g ε) (s ε) (C ε) (d ε) b (c ε) (τ ε) ε ∧
      0 ≤ c ε ∧
      (g ε).fluid.boundary = 0 ∧
      m * ε ^ 2 ≤ -(d ε).coldHeat) :
    Global.UpperToSecondOrder
      (fun ε =>
        (-(d ε).coldHeat) / (-(g ε).acousticWork) / r.copC)
      (fun ε => 1 / (1 + 2 * c ε * Real.sqrt (τ ε))) := by
  refine Global.global_refrigerator_asymptotic r
    (fun ε => powers (g ε) (s ε) (d ε))
    (fun ε => Global.globalLoss (c ε) (τ ε))
    (b.coefficient_nonneg r) hm ?_
  filter_upwards [H] with ε hε
  obtain ⟨hu, hc, hb, hq⟩ := hε
  exact ⟨hu.estimates, Global.globalLoss_nonneg hc,
    (boundary_eq hu.data).trans hb, hq⟩

end Families


end Thermoviscous.ClausiusLink
