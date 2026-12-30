-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Balance
public import Thermoviscous.Korn
@[expose] public section
noncomputable section
namespace Thermoviscous.Curvature

open Balance MeasureTheory Filter Real
open scoped Topology

set_option maxHeartbeats 2000000

/-!
Remark 3.3. The fields, entropy source, drive, thermal loss and Newtonian
viscous loss are those of Balance. The differentiation index comes first
in a velocity gradient.

The analytic boundary consists of the weak entropy equation on zero-wall
tests, harmonic background Green, the Sobolev multiplier, quotient and
trace rules, integrability, smooth density and weak differentiation,
and the ordinary scalar Dirichlet or periodic-wall Rayleigh inequality.
The realization of these inputs on a Lipschitz domain is external.

The field b represents ∇T₀ with its weak derivative and traces. Its
derivative is the Hessian. The complex test numerator contains the
factor i so that realPair extracts the required imaginary part.

All quadratic thermal densities below include the time-average factor
1/2. The curvature trace therefore includes κ/2 times the trace in
the unweighted curvature identity of the paper.
-/

variable {X B W S : Type} [MeasurableSpace X] [MeasurableSpace B]

abbrev R3 := Axis → ℝ
abbrev Frame (X B W : Type) := TraceField X B W R3

def component (u : VelocityField X B W) (i : Axis) :
    ThermalField X B W where
  value x := u.value x i
  grad x j := u.grad x j i
  outer y := u.outer y i
  wall y := u.wall y i

/-- The full weak product rule for i(b · u), including both traces. -/
def probe (b : Frame X B W) (u : VelocityField X B W) :
    ThermalField X B W where
  value x := rotate 1 (advectiveDerivative (b.value x) (u.value x))
  grad x j := rotate 1
    (advectiveDerivative (b.value x) (u.grad x j) +
      advectiveDerivative (b.grad x j) (u.value x))
  outer y := rotate 1 (advectiveDerivative (b.outer y) (u.outer y))
  wall y := rotate 1 (advectiveDerivative (b.wall y) (u.wall y))

def testField (g : Gas X B W) (b : Frame X B W) :=
  (probe b g.velocity).divide g.fluid.base

def mixed (a : Phase X B W) (w : ThermalField X B W) (x : X) :=
  a.conductivity x * a.base.value x ^ 2 / 2 *
    vectorPair (a.theta.grad x) ((w.divide a.base).grad x)

def transformed (a : Phase X B W) (w : ThermalField X B W) (x : X) :=
  a.conductivity x * a.base.value x ^ 3 / 2 *
    vectorSq ((w.divide a.base).grad x)

def ordinary (a : Phase X B W) (v : ThermalField X B W) (x : X) :=
  a.conductivity x / (2 * a.base.value x) * vectorSq (v.grad x)

def axialTrace (a : Phase X B W) (w : ThermalField X B W) (y : B) :=
  a.exchange w y - 2 * a.backgroundTrace (a.theta.realProduct w) y

def curvatureTrace (a : Phase X B W) (w : ThermalField X B W) (y : B) :=
  -4 * a.backgroundTrace (w.realProduct w) y

/-- The thermal PDE is the restriction to tests extended by zero in
the solid. The Green formula allows the weaker product test space. -/
structure Model (g : Gas X B W) (b : Frame X B W) where
  κ : ℝ
  μ : ℝ
  κpos : 0 < κ
  μpos : 0 < μ
  frequency : 0 < g.ω
  cpPos : 0 < g.cp
  conductivity : ∀ᵐ x ∂g.fluid.vol, g.fluid.conductivity x = κ
  shear : ∀ᵐ x ∂g.fluid.vol, g.μ x = μ
  bulk : ∀ᵐ x ∂g.fluid.vol, 0 ≤ g.ζ x
  regular : g.fluid.Regular
  velocity : g.velocityTest g.velocity
  wall : g.velocity.wall = 0
  gradient : b.value = g.fluid.base.grad
  lipschitz : Frame X B W → Prop
  baseGradient : lipschitz b
  projection : ∀ u, g.velocityTest u → ∀ i,
    g.fluid.test (component u i)
  multiplier : ∀ f u, lipschitz f → g.velocityTest u →
    g.fluid.test (probe f u)
  weightedInt : ∀ v, g.fluid.test v →
    Integrable (ordinary g.fluid v) g.fluid.vol
  entropy : ∀ v, g.fluid.test v → v.wall = 0 →
    g.fluid.heatForm g.heat v = 0
  green : ∀ r, g.fluid.greenTest r → r.wall = 0 →
    (∫ x, g.fluid.backgroundTransport r x ∂g.fluid.vol) =
      ∫ y, g.fluid.backgroundTrace r y ∂g.fluid.area

variable {g : Gas X B W} {b : Frame X B W}

theorem Model.probe_test (d : Model g b) :
    g.fluid.test (probe b g.velocity) :=
  d.multiplier _ _ d.baseGradient d.velocity

theorem Model.admissible (d : Model g b) :
    g.fluid.test (testField g b) :=
  d.regular.divide_test _ d.probe_test

theorem Model.test_wall (d : Model g b) :
    (testField g b).wall = 0 := by
  funext y
  apply Complex.ext <;>
    simp [testField, TraceField.divide, probe, d.wall, advectiveDerivative,
      Axis, Fin.sum_univ_succ, rotate, ratio, realScale]

theorem Model.product_green (d : Model g b) (v : ThermalField X B W)
    (hv : g.fluid.test v) :
    (∫ x, g.fluid.backgroundTransport
      (v.realProduct (testField g b)) x ∂g.fluid.vol) =
      ∫ y, g.fluid.backgroundTrace
        (v.realProduct (testField g b)) y ∂g.fluid.area := by
  apply d.green _ (d.regular.product_test _ _ hv d.admissible)
  funext y
  simp [TraceField.realProduct, d.test_wall]

/-- The advective self-pairing vanishes before integration. -/
theorem entropy_rotation (ω c t : ℝ) (z p v : ℂ) :
    realPair (entropySource ω c z p v) (ratio (rotate 1 v) t) / 2 =
      -ω * driveTerm c t z p v := by
  simp [entropySource, entropyAmplitude, driveTerm, realPair,
    rotate, ratio, realScale]
  ring

theorem Model.tested_load (d : Model g b) :
    g.fluid.load g.heat (testField g b) = -g.ω * g.drive := by
  unfold Phase.load Gas.drive
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Phase.sourcePair, Gas.heat, Gas.driveDensity, Gas.advection,
    testField, TraceField.divide, probe, d.gradient]
  exact entropy_rotation _ _ _ _ _ _

/-- First Green residual, with θ = T₁/T and w an arbitrary test. -/
theorem mixed_expansion (a : Phase X B W) (w : ThermalField X B W)
    (x : X) (ht : a.base.value x ≠ 0) :
    a.diffusion w x -
        2 * a.backgroundTransport (a.theta.realProduct w) x =
      mixed a w x := by
  simp only [Phase.diffusion, Phase.backgroundTransport, Phase.theta,
    TraceField.realProduct, TraceField.divide, mixed, vectorPair,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pairDerivative, ratioDerivative, ratio, realScale, realPair,
    Complex.sub_re, Complex.sub_im]
  field_simp [ht]
  ring

/-- Second Green residual. This identity permits an arbitrary numerator. -/
theorem curvature_expansion (a : Phase X B W) (v : ThermalField X B W)
    (x : X) (ht : a.base.value x ≠ 0) :
    transformed a (v.divide a.base) x =
      ordinary a v x -
        4 * a.backgroundTransport
          ((v.divide a.base).realProduct (v.divide a.base)) x := by
  simp only [transformed, ordinary, Phase.backgroundTransport,
    TraceField.realProduct, TraceField.divide, vectorSq, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ampSq, pairDerivative, ratioDerivative, ratio, realScale,
    realPair, Complex.sub_re, Complex.sub_im]
  field_simp [ht]
  ring

theorem Model.fractional_ibp (d : Model g b) :
    Integrable (mixed g.fluid (testField g b)) g.fluid.vol ∧
    g.ω * g.drive +
        (∫ y, axialTrace g.fluid (testField g b) y ∂g.fluid.area) =
      ∫ x, mixed g.fluid (testField g b) x ∂g.fluid.vol := by
  let w := testField g b
  let r := g.fluid.theta.realProduct w
  have hr : g.fluid.greenTest r :=
    d.regular.product_test _ _ d.regular.theta_test d.admissible
  have idf := d.regular.diffusion_integrable w d.admissible
  have itr := d.regular.transport_integrable r hr
  have ie := d.regular.exchange_integrable w d.admissible
  have ib := d.regular.trace_integrable r hr
  have he : (fun x => g.fluid.diffusion w x -
      2 * g.fluid.backgroundTransport r x) =ᵐ[g.fluid.vol]
      mixed g.fluid w := by
    filter_upwards [d.regular.base_pos] with x hx
    exact mixed_expansion _ _ _ hx.ne'
  refine ⟨(idf.sub (itr.const_mul 2)).congr he, ?_⟩
  have hp := d.entropy w d.admissible d.test_wall
  unfold Phase.heatForm at hp
  rw [d.tested_load] at hp
  change g.ω * g.drive +
    (∫ y, g.fluid.exchange w y - 2 * g.fluid.backgroundTrace r y
      ∂g.fluid.area) = ∫ x, mixed g.fluid w x ∂g.fluid.vol
  rw [integral_congr_ae he.symm, integral_sub idf (itr.const_mul 2),
    integral_sub ie (ib.const_mul 2), integral_const_mul, integral_const_mul]
  have hg := d.product_green _ d.regular.theta_test
  change (∫ x, g.fluid.backgroundTransport r x ∂g.fluid.vol) =
    ∫ y, g.fluid.backgroundTrace r y ∂g.fluid.area at hg
  rw [hg]
  linarith only [hp]

theorem Model.curvature_integral (d : Model g b) :
    Integrable (transformed g.fluid (testField g b)) g.fluid.vol ∧
    (∫ x, transformed g.fluid (testField g b) x ∂g.fluid.vol) =
      (∫ x, ordinary g.fluid (probe b g.velocity) x ∂g.fluid.vol) +
      (∫ y, curvatureTrace g.fluid (testField g b) y ∂g.fluid.area) := by
  let w := testField g b
  let r := w.realProduct w
  have hr : g.fluid.greenTest r :=
    d.regular.product_test _ _ d.admissible d.admissible
  have io := d.weightedInt _ d.probe_test
  have it := d.regular.transport_integrable r hr
  have he : transformed g.fluid w =ᵐ[g.fluid.vol]
      (fun x => ordinary g.fluid (probe b g.velocity) x -
        4 * g.fluid.backgroundTransport r x) := by
    filter_upwards [d.regular.base_pos] with x hx
    exact curvature_expansion _ _ _ hx.ne'
  refine ⟨(io.sub (it.const_mul 4)).congr he.symm, ?_⟩
  change (∫ x, transformed g.fluid w x ∂g.fluid.vol) =
    (∫ x, ordinary g.fluid (probe b g.velocity) x ∂g.fluid.vol) +
    (∫ y, -4 * g.fluid.backgroundTrace r y ∂g.fluid.area)
  rw [integral_congr_ae he, integral_sub io (it.const_mul 4),
    integral_const_mul, integral_const_mul]
  have hg := d.product_green w d.admissible
  change (∫ x, g.fluid.backgroundTransport r x ∂g.fluid.vol) =
    ∫ y, g.fluid.backgroundTrace r y ∂g.fluid.area at hg
  rw [hg]
  ring

theorem thermal_square (a : Phase X B W) (w : ThermalField X B W)
    (x : X) (ht : 0 ≤ a.base.value x) (hk : 0 ≤ a.conductivity x)
    (r s : ℝ) :
    0 ≤ r ^ 2 * a.lossDensity x - 2 * r * s * mixed a w x +
      s ^ 2 * transformed a w x := by
  simp only [Phase.lossDensity, mixed, transformed, vectorPair, vectorSq,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  have h := mul_nonneg (div_nonneg (mul_nonneg hk ht) (by norm_num : (0:ℝ) ≤ 2))
    (ampSq_nonneg (realScale r (a.theta.grad x i) -
      realScale (s * a.base.value x) ((w.divide a.base).grad x i)))
  convert h using 1
  simp only [ampSq, realPair, realScale, Complex.sub_re, Complex.sub_im]
  ring

/-- Both open-boundary terms are retained in the Cauchy estimate. -/
theorem Model.port_estimate (d : Model g b) :
    (g.ω * g.drive +
      (∫ y, axialTrace g.fluid (testField g b) y ∂g.fluid.area)) ^ 2 ≤
    g.fluid.thermalLoss *
      ((∫ x, ordinary g.fluid (probe b g.velocity) x ∂g.fluid.vol) +
       (∫ y, curvatureTrace g.fluid (testField g b) y ∂g.fluid.area)) := by
  obtain ⟨im, em⟩ := d.fractional_ibp
  obtain ⟨it, et⟩ := d.curvature_integral
  rw [em, ← et]
  apply Korn.integral_cauchy_of_quadratic
    d.regular.loss_integrable im it d.regular.loss_nonneg_ae
  · filter_upwards [d.regular.base_pos, d.regular.conductivity_nonneg]
      with x ht hk
    exact mul_nonneg (div_nonneg (mul_nonneg hk (pow_nonneg ht.le 3))
      (by norm_num)) (vectorSq_nonneg _)
  · filter_upwards [d.regular.base_pos, d.regular.conductivity_nonneg]
      with x ht hk
    exact thermal_square _ _ _ ht.le hk

/-! Cartesian estimates. The Hessian norm below is the Euclidean
operator norm, characterized by its action on real vectors. -/

def lengthSq (v : R3) := ∑ i, v i ^ 2
def contraction (a v : R3) := ∑ i, a i * v i

theorem lengthSq_nonneg (v : R3) : 0 ≤ lengthSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem contraction_bound (a v : R3) :
    contraction a v ^ 2 ≤ lengthSq a * lengthSq v := by
  apply Korn.quadratic_discriminant (lengthSq_nonneg _) (lengthSq_nonneg _)
  intro r s
  simp only [lengthSq, contraction, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  nlinarith only [sq_nonneg (r * a i - s * v i)]

theorem split_vector (v : Vector3) :
    vectorSq v = lengthSq (fun i => (v i).re) +
      lengthSq (fun i => (v i).im) := by
  simp only [vectorSq, lengthSq, ampSq, realPair, pow_two,
    ← Finset.sum_add_distrib]

theorem directional_bound (a : R3) (v : Vector3) :
    ampSq (advectiveDerivative a v) ≤ lengthSq a * vectorSq v := by
  rw [split_vector, mul_add]
  convert add_le_add
    (contraction_bound a (fun i => (v i).re))
    (contraction_bound a (fun i => (v i).im)) using 1
  simp [ampSq, realPair, advectiveDerivative, contraction, realScale,
    Axis, Fin.sum_univ_succ, pow_two]

theorem operator_bound (A : Axis → R3) (v : Vector3) (q : ℝ)
    (h : ∀ z : R3, lengthSq (fun i => contraction (A i) z) ≤
      q * lengthSq z) :
    vectorSq (fun i => advectiveDerivative (A i) v) ≤ q * vectorSq v := by
  rw [split_vector, split_vector, mul_add]
  convert add_le_add (h (fun i => (v i).re)) (h (fun i => (v i).im)) using 1
  simp [lengthSq, advectiveDerivative, contraction, realScale,
    Axis, Fin.sum_univ_succ]

theorem vector_triangle (v w : Vector3) {a h : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hv : vectorSq v ≤ a ^ 2) (hw : vectorSq w ≤ h ^ 2) :
    vectorSq (fun i => rotate 1 (v i + w i)) ≤ (a + h) ^ 2 := by
  have hp : vectorPair v w ^ 2 ≤ vectorSq v * vectorSq w := by
    apply Korn.quadratic_discriminant (vectorSq_nonneg _) (vectorSq_nonneg _)
    intro r s
    simp only [vectorSq, vectorPair, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    have ht := ampSq_nonneg (realScale r (v i) - realScale s (w i))
    convert ht using 1
    simp only [ampSq, realPair, realScale, Complex.sub_re, Complex.sub_im]
    ring
  have hc : vectorPair v w ≤ a * h := by
    apply Korn.compare_squares (mul_nonneg ha hh)
    rw [mul_pow]
    exact hp.trans (mul_le_mul hv hw (vectorSq_nonneg _) (sq_nonneg _))
  have he : vectorSq (fun i => rotate 1 (v i + w i)) =
      vectorSq v + 2 * vectorPair v w + vectorSq w := by
    simp [vectorSq, vectorPair, ampSq, realPair, rotate,
      Axis, Fin.sum_univ_succ]
    ring
  rw [he]
  nlinarith only [hv, hw, hc]

/-- Least essential squared bounds. Set t = T₀ for the weighted norms
and t = 1 for the unweighted norms. G > 0 is needed by the ratio. -/
structure Sizes (m : Measure X) (b : Frame X B W) (t : X → ℝ)
    (G H : ℝ) : Prop where
  gradPos : 0 < G
  hessNonneg : 0 ≤ H
  grad : IsLeast {q : ℝ | 0 ≤ q ∧
    ∀ᵐ x ∂m, lengthSq (b.value x) ≤ q * t x} (G ^ 2)
  hess : IsLeast {q : ℝ | 0 ≤ q ∧
    ∀ᵐ x ∂m, ∀ z : R3,
      lengthSq (fun i => contraction (b.grad x i) z) ≤
        q * t x * lengthSq z} (H ^ 2)

variable {G H G₀ H₀ L : ℝ}

theorem weighted_point (a : R3) (A : Axis → R3)
    (u : Vector3) (D : Tensor3) {t k : ℝ}
    (ht : 0 < t) (hk : 0 ≤ k) (hg : 0 ≤ G) (hh : 0 ≤ H)
    (ha : lengthSq a ≤ G ^ 2 * t)
    (hA : ∀ z : R3, lengthSq (fun i => contraction (A i) z) ≤
      H ^ 2 * t * lengthSq z) :
    k / (2 * t) * vectorSq (fun i => rotate 1
      (advectiveDerivative a (D i) + advectiveDerivative (A i) u)) ≤
      k / 2 * (G * √(tensorSq D) + H * √(vectorSq u)) ^ 2 := by
  have hd : vectorSq (fun i => advectiveDerivative a (D i)) ≤
      (G * √t * √(tensorSq D)) ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (tensorSq_nonneg D)]
    unfold vectorSq tensorSq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact (directional_bound a (D i)).trans
      (mul_le_mul_of_nonneg_right ha (vectorSq_nonneg _))
  have hu : vectorSq (fun i => advectiveDerivative (A i) u) ≤
      (H * √t * √(vectorSq u)) ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (vectorSq_nonneg u)]
    exact operator_bound A u _ hA
  have hs := vector_triangle _ _ (by positivity) (by positivity) hd hu
  calc
    _ ≤ k / (2 * t) *
        (G * √t * √(tensorSq D) + H * √t * √(vectorSq u)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [show G * √t * √(tensorSq D) + H * √t * √(vectorSq u) =
        √t * (G * √(tensorSq D) + H * √(vectorSq u)) by ring,
        mul_pow, Real.sq_sqrt ht.le]
      field_simp [ht.ne']

/-- Integral Minkowski, proved by expanding the square and controlling
the mixed integral. D and U are squared pointwise norms. -/
theorem minkowski {m : Measure X} {D U F : X → ℝ} {k : ℝ}
    (iD : Integrable D m) (iU : Integrable U m) (iF : Integrable F m)
    (hD : ∀ x, 0 ≤ D x) (hU : ∀ x, 0 ≤ U x)
    (hk : 0 ≤ k) (hg : 0 ≤ G) (hh : 0 ≤ H)
    (hp : ∀ᵐ x ∂m, F x ≤ k * (G * √(D x) + H * √(U x)) ^ 2) :
    (∫ x, F x ∂m) ≤
      k * (G * √(∫ x, D x ∂m) + H * √(∫ x, U x ∂m)) ^ 2 := by
  let M := fun x => √(D x) * √(U x)
  have iM : Integrable M m := by
    refine Integrable.mono' (iD.add iU) ?_ ?_
    · exact ((Real.continuous_sqrt.measurable.comp_aemeasurable
        iD.aemeasurable).mul
        (Real.continuous_sqrt.measurable.comp_aemeasurable
          iU.aemeasurable)).aestronglyMeasurable
    · filter_upwards with x
      change ‖√(D x) * √(U x)‖ ≤ D x + U x
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith only [hD x, hU x, Real.sq_sqrt (hD x),
        Real.sq_sqrt (hU x), sq_nonneg (√(D x) - √(U x))]
  have hcs : (∫ x, M x ∂m) ≤
      √(∫ x, D x ∂m) * √(∫ x, U x ∂m) := by
    apply Korn.compare_squares (by positivity)
    rw [mul_pow, Real.sq_sqrt (integral_nonneg hD),
      Real.sq_sqrt (integral_nonneg hU)]
    apply Korn.integral_cauchy_of_quadratic iD iM iU
      (Eventually.of_forall hD) (Eventually.of_forall hU)
    filter_upwards with x
    intro r s
    convert sq_nonneg (r * √(D x) - s * √(U x)) using 1
    simp only [M, sub_sq, mul_pow, Real.sq_sqrt (hD x), Real.sq_sqrt (hU x)]
    ring
  have ia := iD.const_mul (G ^ 2)
  have ib := iM.const_mul (2 * G * H)
  have ic := iU.const_mul (H ^ 2)
  have iab : Integrable (fun x => G^2*D x + 2*G*H*M x) m := ia.add ib
  calc
    _ ≤ ∫ x, k * (G ^ 2 * D x + 2 * G * H * M x + H ^ 2 * U x) ∂m := by
      apply integral_mono_ae iF (((ia.add ib).add ic).const_mul k)
      filter_upwards [hp] with x hx
      refine hx.trans (le_of_eq ?_)
      simp only [Pi.add_apply, M, add_sq, mul_pow, Real.sq_sqrt (hD x), Real.sq_sqrt (hU x)]
      ring
    _ = k * (G ^ 2 * (∫ x, D x ∂m) + 2 * G * H * (∫ x, M x ∂m) +
        H ^ 2 * (∫ x, U x ∂m)) := by
      rw [integral_const_mul, integral_add iab ic, integral_add ia ib]
      simp only [integral_const_mul]
    _ ≤ k * (G ^ 2 * (∫ x, D x ∂m) +
        2 * G * H * (√(∫ x, D x ∂m) * √(∫ x, U x ∂m)) +
        H ^ 2 * (∫ x, U x ∂m)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hcs (by positivity))) le_rfl) hk
    _ = _ := by
      simp only [add_sq, mul_pow, Real.sq_sqrt (integral_nonneg hD),
        Real.sq_sqrt (integral_nonneg hU)]
      ring

/-! Scalar Rayleigh input and its use on the actual velocity. -/

def ScalarGap (a : Phase X B W) (L : ℝ) : Prop :=
  ∀ v, a.test v → v.wall = 0 →
    Integrable (fun x => ampSq (v.value x)) a.vol ∧
    Integrable (fun x => vectorSq (v.grad x)) a.vol ∧
    L * (∫ x, ampSq (v.value x) ∂a.vol) ≤
      ∫ x, vectorSq (v.grad x) ∂a.vol

def speedSq (u : VelocityField X B W) (x : X) := vectorSq (u.value x)
def gradientSq (u : VelocityField X B W) (x : X) := tensorSq (u.grad x)

theorem integrate_three {m : Measure X} (f : Axis → X → ℝ)
    (hi : ∀ i, Integrable (f i) m) :
    Integrable (fun x => ∑ i, f i x) m ∧
    (∫ x, ∑ i, f i x ∂m) = ∑ i, ∫ x, f i x ∂m := by
  simp [Axis, Fin.sum_univ_succ]
  have hs : Integrable (fun x => f 1 x + f 2 x) m := (hi 1).add (hi 2)
  exact ⟨(hi 0).add hs,
    by rw [integral_add (hi 0) hs,
      integral_add (hi 1) (hi 2)]⟩

theorem Model.poincare (d : Model g b) (gap : ScalarGap g.fluid L) :
    Integrable (speedSq g.velocity) g.fluid.vol ∧
    Integrable (gradientSq g.velocity) g.fluid.vol ∧
    L * (∫ x, speedSq g.velocity x ∂g.fluid.vol) ≤
      ∫ x, gradientSq g.velocity x ∂g.fluid.vol := by
  have hp (i : Axis) := gap (component g.velocity i)
    (d.projection _ d.velocity i) (by
      funext y
      simp [component, d.wall])
  let f := fun (i : Axis) x => ampSq ((component g.velocity i).value x)
  let h := fun (i : Axis) x => vectorSq ((component g.velocity i).grad x)
  obtain ⟨ifv, ef⟩ := integrate_three f (fun i => (hp i).1)
  obtain ⟨ihv, eh⟩ := integrate_three h (fun i => (hp i).2.1)
  have e : (fun x => ∑ i, h i x) = gradientSq g.velocity := by
    funext x
    simp only [h, gradientSq, tensorSq, vectorSq, component]
    rw [Finset.sum_comm]
  rw [e] at ihv eh
  refine ⟨ifv, ihv, ?_⟩
  change L * (∫ x, ∑ i, f i x ∂g.fluid.vol) ≤ _
  rw [ef, eh, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (hp i).2.2

def penalty (G H L : ℝ) := 1 + H / (G * √L)

theorem Model.hessian_estimate (d : Model g b)
    (p : Sizes g.fluid.vol b g.fluid.base.value G H)
    (hL : 0 < L) (gap : ScalarGap g.fluid L) :
    (∫ x, ordinary g.fluid (probe b g.velocity) x ∂g.fluid.vol) ≤
      d.κ / 2 * ((G * penalty G H L) ^ 2 *
        (∫ x, gradientSq g.velocity x ∂g.fluid.vol)) := by
  obtain ⟨iu, idg, hp⟩ := d.poincare gap
  have hd (x : X) : 0 ≤ gradientSq g.velocity x := tensorSq_nonneg _
  have hu (x : X) : 0 ≤ speedSq g.velocity x := vectorSq_nonneg _
  have hk := d.κpos
  have hg := p.gradPos
  have hh := p.hessNonneg
  have hm := minkowski (G := G) (H := H) (k := d.κ / 2)
    idg iu (d.weightedInt _ d.probe_test) hd hu
    (by positivity) hg.le hh (by
      filter_upwards [d.regular.base_pos, d.conductivity,
        p.grad.1.2, p.hess.1.2] with x ht hc ha hA
      unfold ordinary
      rw [hc]
      exact weighted_point _ _ _ _ ht hk.le hg.le hh ha hA)
  have hs : √(∫ x, speedSq g.velocity x ∂g.fluid.vol) ≤
      √(∫ x, gradientSq g.velocity x ∂g.fluid.vol) / √L := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hL)).mpr
    apply Korn.compare_squares (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt (integral_nonneg hu),
      Real.sq_sqrt hL.le, Real.sq_sqrt (integral_nonneg hd), mul_comm]
    exact hp
  refine hm.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (G * √(∫ x, gradientSq g.velocity x ∂g.fluid.vol) +
        H * (√(∫ x, gradientSq g.velocity x ∂g.fluid.vol) / √L)) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hh)) 2
    _ = (G * penalty G H L *
        √(∫ x, gradientSq g.velocity x ∂g.fluid.vol)) ^ 2 := by
      congr 1
      unfold penalty
      field_simp [hg.ne', (Real.sqrt_pos.mpr hL).ne']
    _ = _ := by rw [mul_pow, Real.sq_sqrt (integral_nonneg hd)]

/-! Weak Korn with flat ports. For each off-diagonal minor one can
put a transverse component in the zero-trace slot. Only the smooth
approximants are differentiated twice. -/

def minorTerm (A : Tensor3) (i j : Axis) :=
  realPair (A j i) (A i j) - realPair (A i i) (A j j)

theorem stress_expansion (μ ζ : ℝ) (A : Tensor3) :
    viscousDensity μ ζ A =
      μ / 2 * tensorSq A +
      μ * (minorTerm A 1 0 + minorTerm A 2 0 + minorTerm A 2 1) +
      (ζ + μ / 3) / 2 * ampSq (divergence A) := by
  simp [viscousDensity, tensorSq, strain, divergence, minorTerm,
    ampSq, realPair, realScale, Axis, Fin.sum_univ_succ]
  ring

structure Core (g : Gas X B W) (S : Type) where
  D : S → Axis → X → ℂ
  DD : S → Axis → Axis → X → ℂ
  commute : ∀ φ i j, DD φ i j = DD φ j i
  green : ∀ u, g.velocityTest u → u.wall = 0 → ∀ i,
    (∀ᵐ y ∂g.fluid.area, u.outer y i = 0) → ∀ j k φ,
    (∫ x, realPair (u.grad x j i) (D φ k x) ∂g.fluid.vol) =
      -(∫ x, realPair (u.value x i) (DD φ j k x) ∂g.fluid.vol)
  dense : ∀ u, g.velocityTest u → ∀ k, ∃ φ : ℕ → S,
    ∀ v, g.velocityTest v → ∀ i j l,
    Tendsto (fun n => ∫ x, realPair (v.grad x j i)
      (D (φ n) l x) ∂g.fluid.vol) atTop
      (𝓝 (∫ x, realPair (v.grad x j i) (u.grad x l k) ∂g.fluid.vol))
  pairs : ∀ u, g.velocityTest u → ∀ i j k l,
    Integrable (fun x => realPair (u.grad x j i)
      (u.grad x l k)) g.fluid.vol
  gradInt : ∀ u, g.velocityTest u →
    Integrable (gradientSq u) g.fluid.vol
  stressInt : ∀ u, g.velocityTest u →
    Integrable (fun x => viscousDensity (g.μ x) (g.ζ x)
      (u.grad x)) g.fluid.vol

def TransverseZero (g : Gas X B W) : Prop :=
  ∀ i : Axis, i ≠ 0 → ∀ᵐ y ∂g.fluid.area, g.velocity.outer y i = 0

theorem Core.cancel (C : Core g S) (d : Model g b) (i j : Axis)
    (hz : ∀ᵐ y ∂g.fluid.area, g.velocity.outer y i = 0) :
    Integrable (fun x => minorTerm (g.velocity.grad x) i j) g.fluid.vol ∧
    (∫ x, minorTerm (g.velocity.grad x) i j ∂g.fluid.vol) = 0 := by
  obtain ⟨φ, hφ⟩ := C.dense _ d.velocity j
  have h := hφ _ d.velocity i j i
  have he :
      (fun n => ∫ x, realPair (g.velocity.grad x j i)
        (C.D (φ n) i x) ∂g.fluid.vol) =
      (fun n => ∫ x, realPair (g.velocity.grad x i i)
        (C.D (φ n) j x) ∂g.fluid.vol) := by
    funext n
    rw [C.green _ d.velocity d.wall i hz j i (φ n),
      C.green _ d.velocity d.wall i hz i j (φ n), C.commute (φ n) j i]
  rw [he] at h
  have e := tendsto_nhds_unique h (hφ _ d.velocity i i j)
  have ia := C.pairs _ d.velocity i j j i
  have ib := C.pairs _ d.velocity i i j j
  refine ⟨ia.sub ib, ?_⟩
  unfold minorTerm
  rw [integral_sub ia ib, e, sub_self]

theorem Core.korn (C : Core g S) (d : Model g b)
    (hz : TransverseZero g) :
    1 / 2 * (d.μ * (∫ x, gradientSq g.velocity x ∂g.fluid.vol)) ≤
      g.viscousLoss := by
  obtain ⟨ia, ea⟩ := C.cancel d 1 0 (hz 1 (by decide))
  obtain ⟨ib, eb⟩ := C.cancel d 2 0 (hz 2 (by decide))
  obtain ⟨ic, ec⟩ := C.cancel d 2 1 (hz 2 (by decide))
  have ig := C.gradInt _ d.velocity
  have iab : Integrable (fun x => minorTerm (g.velocity.grad x) 1 0 +
      minorTerm (g.velocity.grad x) 2 0) g.fluid.vol := ia.add ib
  have hi : Integrable (fun x => minorTerm (g.velocity.grad x) 1 0 +
      minorTerm (g.velocity.grad x) 2 0 + minorTerm (g.velocity.grad x) 2 1)
      g.fluid.vol := iab.add ic
  calc
    _ = ∫ x, d.μ / 2 * gradientSq g.velocity x +
        d.μ * (minorTerm (g.velocity.grad x) 1 0 +
          minorTerm (g.velocity.grad x) 2 0 +
          minorTerm (g.velocity.grad x) 2 1) ∂g.fluid.vol := by
      rw [integral_add (ig.const_mul (d.μ / 2)) (hi.const_mul d.μ),
        integral_const_mul, integral_const_mul, integral_add iab ic,
        integral_add ia ib, ea, eb, ec]
      ring
    _ ≤ g.viscousLoss := by
      apply integral_mono_ae
        ((ig.const_mul (d.μ / 2)).add (hi.const_mul d.μ))
        (C.stressInt _ d.velocity)
      filter_upwards [d.shear, d.bulk] with x hm hz'
      rw [hm, stress_expansion]
      exact le_add_of_nonneg_right
        (mul_nonneg (div_nonneg
          (add_nonneg hz' (div_nonneg d.μpos.le (by norm_num)))
          (by norm_num)) (ampSq_nonneg _))

/-! The local H4 coefficient and the essential bounds. No restriction
on a finite coupling floor is imposed at a zero gradient. -/

def CouplingFloor (d : Model g b) (γ c : ℝ) : Prop :=
  ∀ᵐ x ∂g.fluid.vol, lengthSq (g.fluid.base.grad x) ≠ 0 →
    c ≤ g.ω * √(d.μ * g.cp / d.κ * (γ - 1)) /
      (√((γ - 1) * g.cp * g.fluid.base.value x) *
        (√(lengthSq (g.fluid.base.grad x)) / g.fluid.base.value x))

theorem local_coefficient {μ κ cp γ ω c t r : ℝ}
    (hm : 0 < μ) (hk : 0 < κ) (hp : 0 < cp) (hγ : 1 < γ)
    (hc : 0 < c) (ht : 0 < t) (hr : 0 ≤ r)
    (hl : r ≠ 0 → c ≤ ω * √(μ * cp / κ * (γ - 1)) /
      (√((γ - 1) * cp * t) * (√r / t))) :
    c ^ 2 * κ * r ≤ ω ^ 2 * μ * t := by
  by_cases he : r = 0
  · rw [he, mul_zero]
    positivity
  have hrp := lt_of_le_of_ne hr (Ne.symm he)
  have hγp := sub_pos.mpr hγ
  have hs : 0 < (γ - 1) * cp * t := by positivity
  have hpr : 0 < μ * cp / κ * (γ - 1) := by positivity
  have hd : 0 < √((γ - 1) * cp * t) * (√r / t) := by positivity
  have h := pow_le_pow_left₀
    (mul_nonneg hc.le hd.le) ((le_div_iff₀ hd).mp (hl he)) 2
  simp only [mul_pow, div_pow, Real.sq_sqrt hs.le,
    Real.sq_sqrt hpr.le, Real.sq_sqrt hr] at h
  apply le_of_mul_le_mul_left _
    (show 0 < (γ - 1) * cp / (κ * t) by positivity)
  convert h using 1 <;> field_simp [hk.ne', ht.ne']

theorem Model.coefficient (d : Model g b)
    (p : Sizes g.fluid.vol b g.fluid.base.value G H)
    {γ c : ℝ} (hγ : 1 < γ) (hc : 0 < c)
    (hl : CouplingFloor d γ c) :
    c ^ 2 * d.κ * G ^ 2 ≤ g.ω ^ 2 * d.μ := by
  have hk := d.κpos
  have hm := d.μpos
  have h : G ^ 2 ≤ g.ω ^ 2 * d.μ / (c ^ 2 * d.κ) := by
    apply p.grad.2
    refine ⟨by positivity, ?_⟩
    filter_upwards [d.regular.base_pos, hl] with x ht hx
    rw [d.gradient, div_mul_eq_mul_div,
      le_div_iff₀ (show 0 < c ^ 2 * d.κ by positivity), mul_comm]
    exact local_coefficient hm hk d.cpPos hγ hc ht (lengthSq_nonneg _) hx
  rw [mul_comm]
  exact (le_div_iff₀ (show 0 < c ^ 2 * d.κ by positivity)).mp h

omit [MeasurableSpace B] in
theorem penalty_comparison {m : Measure X} {t : X → ℝ} {lo hi : ℝ}
    (p : Sizes m b t G H) (q : Sizes m b (fun _ => 1) G₀ H₀)
    (hl : 0 < lo) (hu : 0 < hi)
    (ht : ∀ᵐ x ∂m, lo ≤ t x ∧ t x ≤ hi) (hL : 0 < L) :
    penalty G H L ≤ 1 + √(hi / lo) * (H₀ / (G₀ * √L)) := by
  have hg := p.gradPos
  have hg₀ := q.gradPos
  have hh := p.hessNonneg
  have hh₀ := q.hessNonneg
  have eg : G₀ ≤ G * √hi := by
    apply Korn.compare_squares (by positivity)
    rw [mul_pow, Real.sq_sqrt hu.le]
    apply q.grad.2
    refine ⟨by positivity, ?_⟩
    filter_upwards [p.grad.1.2, ht] with x hx htx
    rw [mul_one]
    exact hx.trans (mul_le_mul_of_nonneg_left htx.2 (sq_nonneg _))
  have eh : H ≤ H₀ / √lo := by
    apply Korn.compare_squares (by positivity)
    rw [div_pow, Real.sq_sqrt hl.le]
    apply p.hess.2
    refine ⟨by positivity, ?_⟩
    filter_upwards [q.hess.1.2, ht] with x hx htx
    intro z
    have hz := hx z
    rw [mul_one] at hz
    refine hz.trans (mul_le_mul_of_nonneg_right ?_ (lengthSq_nonneg z))
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    exact mul_le_mul_of_nonneg_left htx.1 (sq_nonneg _)
  have hprod := mul_le_mul eh eg hg₀.le (by positivity)
  unfold penalty
  apply add_le_add le_rfl
  rw [Real.sqrt_div hu.le, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg L) using 1 <;> ring

/-- Closed or periodic case, with periodic faces identified in the
volume space. The effective reciprocal coupling is penalty / c.
Any positive H4 lower bound works, in particular c_min. -/
theorem curved_drive (d : Model g b) (C : Core g S)
    (closed : g.fluid.area = 0)
    (p : Sizes g.fluid.vol b g.fluid.base.value G H)
    (hL : 0 < L) (gap : ScalarGap g.fluid L)
    {γ c : ℝ} (hγ : 1 < γ) (hc : 0 < c)
    (hl : CouplingFloor d γ c) :
    |g.drive| ≤ penalty G H L / c *
        √(g.fluid.thermalLoss * g.viscousLoss) ∧
    penalty G H L / c * √(g.fluid.thermalLoss * g.viscousLoss) ≤
      penalty G H L / (2 * c) * (g.fluid.thermalLoss + g.viscousLoss) := by
  let R := penalty G H L
  let J := ∫ x, gradientSq g.velocity x ∂g.fluid.vol
  let F := ∫ x, ordinary g.fluid (probe b g.velocity) x ∂g.fluid.vol
  have hg := p.gradPos
  have hh := p.hessNonneg
  have hr : 0 < R := by unfold R penalty; positivity
  have hj : 0 ≤ J := integral_nonneg fun _ => tensorSq_nonneg _
  have hm := d.μpos
  have hz : TransverseZero g := by
    intro i _
    simp [closed]
  have hk := C.korn d hz
  have hcs : (g.ω * g.drive) ^ 2 ≤ g.fluid.thermalLoss * F := by
    simpa [closed, F] using d.port_estimate
  have hf : F ≤ d.κ / 2 * ((G * R) ^ 2 * J) :=
    d.hessian_estimate p hL gap
  have hw : (c / R) ^ 2 * (2 * F) ≤ g.ω ^ 2 * (d.μ * J) := by
    calc
      _ ≤ (c / R) ^ 2 * (2 * (d.κ / 2 * ((G * R) ^ 2 * J))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hf (by norm_num)) (sq_nonneg _)
      _ = c ^ 2 * d.κ * G ^ 2 * J := by
        field_simp [hr.ne']
      _ ≤ g.ω ^ 2 * d.μ * J :=
        mul_le_mul_of_nonneg_right (d.coefficient p hγ hc hl) hj
      _ = _ := by ring
  have hcs' : (2 * g.ω * g.drive) ^ 2 ≤
      2 * g.fluid.thermalLoss * (2 * F) := by
    linear_combination 4 * hcs
  have h := Korn.assemble_drive_bound d.frequency (div_pos hc hr)
    (le_refl (1 : ℝ)) d.regular.thermalLoss_nonneg
    (mul_nonneg hm.le hj) hcs' hw hk
  have e₁ : 1 / (c / R * √1) = R / c := by
    rw [Real.sqrt_one]
    field_simp [hc.ne', hr.ne']
  have e₂ : 1 / (2 * (c / R) * √1) = R / (2 * c) := by
    rw [Real.sqrt_one]
    field_simp [hc.ne', hr.ne']
  have h₁ := h.geometric
  have h₂ := h.arithmetic
  rw [e₁] at h₁
  rw [e₁, e₂] at h₂
  exact ⟨h₁, h₂⟩

/-! Open ports. The conductive normal fluxes q₀ and q₁ are outward.
The extra thermal trace is subtracted from the bulk drive. -/

theorem Model.open_drive (d : Model g b) :
    g.drive =
      (∫ x, mixed g.fluid (testField g b) x ∂g.fluid.vol) / g.ω -
      (∫ y, axialTrace g.fluid (testField g b) y ∂g.fluid.area) / g.ω := by
  rw [← sub_div, eq_div_iff d.frequency.ne']
  linarith only [d.fractional_ibp.2]

theorem axial_formula (a : Phase X B W) (w : ThermalField X B W)
    (y : B) :
    axialTrace a w y =
      realPair (a.q₁ y - realScale (a.q₀ y) (a.theta.outer y))
        (w.outer y) / 2 := by
  simp [axialTrace, Phase.exchange, Phase.backgroundTrace,
    TraceField.realProduct, realPair, realScale]
  ring

/-- The normal quotient rule, expressed in terms of conormal data. -/
def normalTheta (a : Phase X B W) (κ : ℝ) (y : B) :=
  ratio (a.q₁ y - realScale (a.q₀ y) (a.theta.outer y))
    (κ * a.base.outer y)

theorem axial_normal (a : Phase X B W) (w : ThermalField X B W)
    (κ : ℝ) (y : B) (ht : κ * a.base.outer y ≠ 0) :
    axialTrace a w y = κ * a.base.outer y / 2 *
      realPair (normalTheta a κ y) (w.outer y) := by
  rw [axial_formula]
  unfold normalTheta
  rw [ratio, realPair_scale_left]
  have hκ := left_ne_zero_of_mul ht
  have hy := right_ne_zero_of_mul ht
  field_simp

theorem axial_vanishes (a : Phase X B W) (w : ThermalField X B W)
    (κ : ℝ) (ht : ∀ᵐ y ∂a.area, κ * a.base.outer y ≠ 0)
    (hn : ∀ᵐ y ∂a.area, normalTheta a κ y = 0) :
    (∫ y, axialTrace a w y ∂a.area) = 0 := by
  calc
    _ = ∫ _y, (0 : ℝ) ∂a.area := by
      apply integral_congr_ae
      filter_upwards [ht, hn] with y hy hn'
      rw [axial_normal a w κ y hy, hn', realPair_zero_left, mul_zero]
    _ = 0 := integral_zero _ _

/-- Zero T₁ trace alone leaves the q₁ pairing unrestricted. -/
theorem axial_isothermal (a : Phase X B W) (w : ThermalField X B W)
    (y : B) (hz : a.temp.outer y = 0) :
    axialTrace a w y = realPair (a.q₁ y) (w.outer y) / 2 := by
  rw [axial_formula]
  simp [Phase.theta, TraceField.divide, hz, realPair, realScale]

theorem isothermal_trace_example :
    realPair Complex.I (rotate 1 1) / 2 = (1 : ℝ) / 2 := by
  norm_num [realPair, rotate]

/-- On one flat face n is the signed axial normal, +1 or -1.
The measure σ can be the restriction of port area to that face. -/
def FlatFace (g : Gas X B W) (b : Frame X B W)
    (σ : Measure B) (κ a n : ℝ) : Prop :=
  ∀ᵐ y ∂σ, b.outer y = ![a, 0, 0] ∧ g.fluid.q₀ y = n * κ * a

def axialMass (g : Gas X B W) (σ : Measure B) :=
  ∫ y, ampSq (g.velocity.outer y 0) / g.fluid.base.outer y ^ 2 ∂σ

theorem flat_curvature {σ : Measure B} {κ a n : ℝ}
    (hf : FlatFace g b σ κ a n) :
    (∫ y, curvatureTrace g.fluid (testField g b) y ∂σ) =
      -n * κ * a ^ 3 * axialMass g σ := by
  unfold axialMass
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf] with y hy
  have hv : advectiveDerivative ![a, 0, 0] (g.velocity.outer y) =
      realScale a (g.velocity.outer y 0) := by
    simp [advectiveDerivative, Axis, Fin.sum_univ_succ]
  simp only [curvatureTrace, Phase.backgroundTrace, TraceField.realProduct,
    testField, TraceField.divide, probe, hy.1, hy.2, hv, ampSq, realPair,
    ratio, realScale, rotate, div_eq_mul_inv, ← inv_pow]
  ring

theorem hot_cold_signs {hot cold : Measure B} {κ a : ℝ}
    (hk : 0 < κ) (ha : 0 < a)
    (hh : FlatFace g b hot κ a 1) (hc : FlatFace g b cold κ a (-1)) :
    (∫ y, curvatureTrace g.fluid (testField g b) y ∂hot) ≤ 0 ∧
    0 ≤ (∫ y, curvatureTrace g.fluid (testField g b) y ∂cold) := by
  have hn (σ : Measure B) : 0 ≤ axialMass g σ :=
    integral_nonneg fun _ => div_nonneg (ampSq_nonneg _) (sq_nonneg _)
  rw [flat_curvature hh, flat_curvature hc]
  constructor
  · have h := mul_nonneg (mul_nonneg hk.le (pow_nonneg ha.le 3)) (hn hot)
    linarith only [h]
  · have h := mul_nonneg (mul_nonneg hk.le (pow_nonneg ha.le 3)) (hn cold)
    linarith only [h]

/-- In the paper's curvature normalization the two coefficients are
-2a³ and +2a³. The cold contribution is retained. -/
theorem unweighted_port_terms {hot cold : Measure B} {κ a : ℝ}
    (hk : 0 < κ)
    (hh : FlatFace g b hot κ a 1) (hc : FlatFace g b cold κ a (-1)) :
    2 / κ * (∫ y, curvatureTrace g.fluid (testField g b) y ∂hot) =
        -2 * a ^ 3 * axialMass g hot ∧
    2 / κ * (∫ y, curvatureTrace g.fluid (testField g b) y ∂cold) =
        2 * a ^ 3 * axialMass g cold := by
  rw [flat_curvature hh, flat_curvature hc]
  constructor <;> field_simp [hk.ne']

end Thermoviscous.Curvature
