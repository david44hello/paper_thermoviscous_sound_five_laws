-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis
@[expose] public section
noncomputable section
namespace Thermoviscous.Balance

open MeasureTheory
open scoped BigOperators ComplexConjugate

set_option maxHeartbeats 1600000

/-!
## Integrated fractional-temperature balance

The weak formulation uses three Cartesian components, complex amplitudes,
ordinary real Bochner integrals, and spaces of admissible fields specified
by predicates on values, weak derivatives and traces.

The analytic inputs are the admissibility of the Sobolev quotient and
product, integrability of the indicated pairings, the weak background
Green formula, and the conormal formulation of momentum. The latter
includes the prescribed outward traction on the ports. The two thermal
equations are imposed jointly on matching tests.

No interface normal density is required in the weak formulation.
The separate interface lemmas also cover the regular trace case.

The admissible test spaces and Green formula are analytic inputs. A particular Lipschitz domain needs an instance of those inputs.
-/

abbrev Axis := Fin 3
abbrev Vector3 := Axis → ℂ
abbrev Tensor3 := Axis → Axis → ℂ

/-! ### Real contractions of complex amplitudes -/

def realPair (z w : ℂ) : ℝ :=
  z.re * w.re + z.im * w.im

def ampSq (z : ℂ) : ℝ :=
  realPair z z

def realScale (a : ℝ) (z : ℂ) : ℂ :=
  ⟨a * z.re, a * z.im⟩

def rotate (ω : ℝ) (z : ℂ) : ℂ :=
  ⟨-(ω * z.im), ω * z.re⟩

def ratio (z : ℂ) (t : ℝ) : ℂ :=
  realScale (1 / t) z

theorem realPair_eq_re (z w : ℂ) :
    realPair z w = (z * conj w).re := by
  simp [realPair, Complex.mul_re]

theorem realScale_eq_mul (a : ℝ) (z : ℂ) :
    realScale a z = (a : ℂ) * z := by
  apply Complex.ext <;>
    simp [realScale, Complex.mul_re, Complex.mul_im]

theorem rotate_eq_mul (ω : ℝ) (z : ℂ) :
    rotate ω z = Complex.I * (ω : ℂ) * z := by
  apply Complex.ext <;>
    simp [rotate, Complex.mul_re, Complex.mul_im]

theorem realPair_comm (z w : ℂ) :
    realPair z w = realPair w z := by
  unfold realPair
  ring

theorem ampSq_nonneg (z : ℂ) : 0 ≤ ampSq z := by
  unfold ampSq realPair
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

@[simp] theorem realScale_zero (z : ℂ) :
    realScale 0 z = 0 := by
  apply Complex.ext <;> simp [realScale]

@[simp] theorem realScale_one (z : ℂ) :
    realScale 1 z = z := by
  apply Complex.ext <;> simp [realScale]

@[simp] theorem ratio_one (z : ℂ) :
    ratio z 1 = z := by
  simp [ratio]

@[simp] theorem ratio_zero_left (t : ℝ) :
    ratio 0 t = 0 := by
  apply Complex.ext <;> simp [ratio, realScale]

@[simp] theorem realPair_zero_left (z : ℂ) :
    realPair 0 z = 0 := by
  simp [realPair]

@[simp] theorem realPair_zero_right (z : ℂ) :
    realPair z 0 = 0 := by
  simp [realPair]

@[simp] theorem ampSq_zero : ampSq 0 = 0 := by
  simp [ampSq]

theorem realScale_ratio (z : ℂ) {t : ℝ} (ht : t ≠ 0) :
    realScale t (ratio z t) = z := by
  apply Complex.ext <;>
    simp [realScale, ratio] <;>
    field_simp

theorem realScale_eq_zero {a : ℝ} (ha : a ≠ 0)
    {z : ℂ} (h : realScale a z = 0) : z = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  change a * z.re = 0 at hr
  change a * z.im = 0 at hi
  apply Complex.ext
  · exact (mul_eq_zero.mp hr).resolve_left ha
  · exact (mul_eq_zero.mp hi).resolve_left ha

@[simp] theorem rotate_self (ω : ℝ) (z : ℂ) :
    realPair (rotate ω z) z = 0 := by
  simp [realPair, rotate]
  ring

theorem rotate_ratio_self (ω t : ℝ) (z : ℂ) :
    realPair (rotate ω z) (ratio z t) = 0 := by
  simp [realPair, rotate, ratio, realScale]
  ring

theorem realPair_scale_right (a : ℝ) (z w : ℂ) :
    realPair z (realScale a w) = a * realPair z w := by
  simp [realPair, realScale]
  ring

theorem realPair_scale_left (a : ℝ) (z w : ℂ) :
    realPair (realScale a z) w = a * realPair z w := by
  simp [realPair, realScale]
  ring

theorem realPair_sum (z : ℂ) (v : Vector3) :
    realPair z (∑ i, v i) = ∑ i, realPair z (v i) := by
  simp [realPair, Axis, Fin.sum_univ_succ]
  ring

def vectorPair (u v : Vector3) : ℝ :=
  ∑ i, realPair (u i) (v i)

def vectorSq (v : Vector3) : ℝ :=
  ∑ i, ampSq (v i)

theorem vectorSq_nonneg (v : Vector3) :
    0 ≤ vectorSq v :=
  Finset.sum_nonneg fun i _ => ampSq_nonneg (v i)

/-! ### The Newtonian stress and its contraction -/

def divergence (A : Tensor3) : ℂ :=
  ∑ i, A i i

def strain (A : Tensor3) : Tensor3 :=
  fun i j => realScale (1 / 2) (A i j + A j i)

def deviator (A : Tensor3) : Tensor3 :=
  fun i j =>
    if i = j then
      strain A i j - realScale (1 / 3) (divergence A)
    else
      strain A i j

def tensorSq (A : Tensor3) : ℝ :=
  ∑ i, ∑ j, ampSq (A i j)

theorem tensorSq_nonneg (A : Tensor3) :
    0 ≤ tensorSq A := by
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ampSq_nonneg (A i j)

theorem strain_symmetric (A : Tensor3) (i j : Axis) :
    strain A i j = strain A j i := by
  simp only [strain, add_comm]

/-- The antisymmetric part of the test gradient does no stress work. -/
theorem strain_contraction (A B : Tensor3) :
    (∑ i, ∑ j, realPair (strain A i j) (B i j)) =
      ∑ i, ∑ j, realPair (strain A i j) (strain B i j) := by
  let f : Axis → Axis → ℝ :=
    fun i j => realPair (strain A i j) (B i j)
  have hp (i j : Axis) :
      realPair (strain A i j) (strain B i j) =
        (f i j + f j i) * (1 / 2) := by
    unfold f
    rw [strain_symmetric A j i]
    simp [strain, realScale, realPair]
    ring
  have hflip :
      (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j :=
    Finset.sum_comm
  change (∑ i, ∑ j, f i j) =
    ∑ i, ∑ j, realPair (strain A i j) (strain B i j)
  simp only [hp, ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [hflip]
  ring

/-- The three-dimensional trace decomposition of the symmetric gradient. -/
theorem strain_trace_decomposition (A : Tensor3) :
    tensorSq (strain A) =
      tensorSq (deviator A) + ampSq (divergence A) / 3 := by
  simp [tensorSq, deviator, strain, divergence, ampSq, realPair,
    realScale, Axis, Fin.sum_univ_succ]
  ring

/--
Half of the real contraction of the Newtonian stress of `A`
with the full test gradient `B`.
-/
def stressWork (μ ζ : ℝ) (A B : Tensor3) : ℝ :=
  (2 * μ * (∑ i, ∑ j, realPair (strain A i j) (B i j)) +
    (ζ - 2 / 3 * μ) * realPair (divergence A) (divergence B)) / 2

def viscousDensity (μ ζ : ℝ) (A : Tensor3) : ℝ :=
  (2 * μ * tensorSq (strain A) +
    (ζ - 2 / 3 * μ) * ampSq (divergence A)) / 2

theorem stressWork_self (μ ζ : ℝ) (A : Tensor3) :
    stressWork μ ζ A A = viscousDensity μ ζ A := by
  unfold stressWork
  rw [strain_contraction]
  rfl

theorem viscousDensity_deviator (μ ζ : ℝ) (A : Tensor3) :
    viscousDensity μ ζ A =
      μ * tensorSq (deviator A) + ζ * ampSq (divergence A) / 2 := by
  unfold viscousDensity
  rw [strain_trace_decomposition]
  ring

theorem viscousDensity_nonneg {μ ζ : ℝ}
    (hμ : 0 ≤ μ) (hζ : 0 ≤ ζ) (A : Tensor3) :
    0 ≤ viscousDensity μ ζ A := by
  rw [viscousDensity_deviator]
  exact add_nonneg (mul_nonneg hμ (tensorSq_nonneg _))
    (div_nonneg (mul_nonneg hζ (ampSq_nonneg _)) (by norm_num))

/-! ### Continuity, the ideal gas law and entropy -/

/-- The factor `ρ₀ T₀ s₁`, with `c = ρ₀ cₚ`. -/
def entropyAmplitude (c : ℝ) (z p : ℂ) : ℂ :=
  realScale c z - p

/-- The fluid thermal source, with `a = u₁ · ∇T₀`. -/
def entropySource (ω c : ℝ) (z p a : ℂ) : ℂ :=
  rotate ω (entropyAmplitude c z p) + realScale c a

/--
Continuity before normalization. The last two terms are the product
rule for `div (ρ₀ u₁)`, using `∇ρ₀ = -(ρ₀/T₀) ∇T₀`.
The density perturbation is given by the ideal gas law.
-/
def massResidual (ρ ω p₀ t : ℝ) (p z a d : ℂ) : ℂ :=
  rotate ω (realScale ρ (ratio p p₀ - ratio z t)) +
    (realScale ρ d - realScale (ρ / t) a)

def expansion (ω p₀ t : ℝ) (p z a : ℂ) : ℂ :=
  ratio a t - rotate ω (ratio p p₀ - ratio z t)

theorem expansion_of_mass {ρ ω p₀ t : ℝ} {p z a d : ℂ}
    (hρ : ρ ≠ 0) (h : massResidual ρ ω p₀ t p z a d = 0) :
    d = expansion ω p₀ t p z a := by
  apply sub_eq_zero.mp
  apply realScale_eq_zero hρ
  calc
    realScale ρ (d - expansion ω p₀ t p z a) =
        massResidual ρ ω p₀ t p z a d := by
          apply Complex.ext <;>
            simp [massResidual, expansion, realScale, rotate, ratio,
              div_eq_mul_inv] <;> ring
    _ = 0 := h

/-- Elimination of the convective term by the entropy equation. -/
theorem expansion_from_heat (ω p₀ t c : ℝ) (p z a : ℂ)
    (hp : p₀ ≠ 0) (ht : t ≠ 0) (hc : c ≠ 0) :
    expansion ω p₀ t p z a =
      ratio (entropySource ω c z p a) (c * t) -
        rotate ω (realScale (1 / p₀ - 1 / (c * t)) p) := by
  apply Complex.ext <;>
    simp [expansion, entropySource, entropyAmplitude,
      ratio, realScale, rotate] <;>
    field_simp <;> ring

theorem inverse_bulk_modulus (p₀ R cp t : ℝ)
    (hp : p₀ ≠ 0) (hR : R ≠ 0) (hcp : cp ≠ 0)
    (ht : t ≠ 0) (hcv : cp - R ≠ 0) :
    1 / p₀ - 1 / ((p₀ / (R * t)) * cp * t) =
      1 / ((p₀ / (R * t)) * (cp / (cp - R) * R * t)) := by
  field_simp

/--
The exact dilatation formula with squared sound speed
`cp / (cp - R) * R * t`.
-/
theorem ideal_gas_dilatation (ω p₀ R cp t : ℝ) (p z a d : ℂ)
    (hp : 0 < p₀) (hR : 0 < R) (hcp : R < cp) (ht : 0 < t)
    (hm : massResidual (p₀ / (R * t)) ω p₀ t p z a d = 0) :
    d =
      ratio (entropySource ω ((p₀ / (R * t)) * cp) z p a)
        ((p₀ / (R * t)) * cp * t) -
      rotate ω (ratio p ((p₀ / (R * t)) * (cp / (cp - R) * R * t))) := by
  have hρ : 0 < p₀ / (R * t) :=
    div_pos hp (mul_pos hR ht)
  have hc : 0 < cp := lt_trans hR hcp
  have hcv : 0 < cp - R := sub_pos.mpr hcp
  rw [expansion_of_mass hρ.ne' hm]
  rw [expansion_from_heat ω p₀ t ((p₀ / (R * t)) * cp) p z a
    hp.ne' ht.ne' (mul_pos hρ hc).ne']
  rw [inverse_bulk_modulus p₀ R cp t hp.ne' hR.ne' hc.ne' ht.ne' hcv.ne']
  rfl

/-- The density `-q_ent · ∇ log T₀`. -/
def driveTerm (c t : ℝ) (z p a : ℂ) : ℝ :=
  -(realPair (entropyAmplitude c z p) (ratio a t)) / 2

def advectiveDerivative (b : Axis → ℝ) (u : Vector3) : ℂ :=
  ∑ i, realScale (b i) (u i)

theorem driveTerm_components (c t : ℝ) (z p : ℂ)
    (b : Axis → ℝ) (u : Vector3) :
    driveTerm c t z p (advectiveDerivative b u) =
      ∑ i, -(realPair (entropyAmplitude c z p) (u i) / 2) * (b i / t) := by
  unfold driveTerm ratio advectiveDerivative
  rw [realPair_scale_right, realPair_sum]
  simp only [realPair_scale_right, Axis, Fin.sum_univ_succ]
  simp [div_eq_mul_inv]
  ring

/--
The pressure contraction follows directly from normalized continuity.
The two purely imaginary self-contractions disappear in this calculation.
-/
theorem pressure_entropy_split (ω p₀ t c : ℝ) (p z a d : ℂ)
    (hd : d = expansion ω p₀ t p z a) :
    realPair p d / 2 =
      realPair (entropySource ω c z p a) (ratio z t) / 2 +
        driveTerm c t z p a := by
  rw [hd]
  simp [expansion, driveTerm, entropySource, entropyAmplitude,
    realPair, rotate, ratio, realScale, div_eq_mul_inv]
  ring

/-! ### The quotient derivative and its fractional contraction -/

/-- The weak derivative of `z / b` in one coordinate. -/
def ratioDerivative (z dz : ℂ) (b db : ℝ) : ℂ :=
  ratio (dz - realScale db (ratio z b)) b

theorem reconstruct_derivative (z dz : ℂ) (b db : ℝ)
    (hb : b ≠ 0) :
    dz = realScale b (ratioDerivative z dz b db) +
      realScale db (ratio z b) := by
  unfold ratioDerivative
  rw [realScale_ratio _ hb, sub_add_cancel]

/-- The product rule for the real pairing of two complex fields. -/
def pairDerivative (v w dv dw : ℂ) : ℝ :=
  realPair dv w + realPair v dw

theorem square_derivative (v dv : ℂ) :
    pairDerivative v v dv dv = 2 * realPair v dv := by
  unfold pairDerivative
  rw [realPair_comm dv v]
  ring

/--
The factor `1/4` comes from the derivative of the squared modulus
and the harmonic time average.
-/
theorem fractional_component (k b db : ℝ) (z dz : ℂ)
    (hb : b ≠ 0) :
    k / 2 * realPair dz (ratioDerivative z dz b db) =
      k * b / 2 * ampSq (ratioDerivative z dz b db) +
      k / 4 * (db * pairDerivative (ratio z b) (ratio z b)
        (ratioDerivative z dz b db) (ratioDerivative z dz b db)) := by
  let v := ratio z b
  let dv := ratioDerivative z dz b db
  have hd : dz = realScale b dv + realScale db v :=
    reconstruct_derivative z dz b db hb
  change k / 2 * realPair dz dv =
    k * b / 2 * ampSq dv + k / 4 * (db * pairDerivative v v dv dv)
  rw [hd]
  simp [realPair, ampSq, realScale, pairDerivative]
  ring

theorem fractional_contraction (k b : ℝ) (z : ℂ)
    (dz : Vector3) (db : Axis → ℝ) (hb : b ≠ 0) :
    k / 2 * (∑ i, realPair (dz i) (ratioDerivative z (dz i) b (db i))) =
      k * b / 2 * (∑ i, ampSq (ratioDerivative z (dz i) b (db i))) +
      k / 4 * (∑ i, db i * pairDerivative (ratio z b) (ratio z b)
        (ratioDerivative z (dz i) b (db i))
        (ratioDerivative z (dz i) b (db i))) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact fractional_component k b (db i) z (dz i) hb

/-! ### Normal thermal flux and interface transmission -/

def modifiedFlux (θ q₁ : ℂ) (q₀ : ℝ) : ℝ :=
  realPair q₁ θ / 2 - q₀ * ampSq θ / 4

theorem modifiedFlux_isothermal (q₁ : ℂ) (q₀ : ℝ) :
    modifiedFlux 0 q₁ q₀ = 0 := by
  simp [modifiedFlux]

theorem modifiedFlux_adiabatic (θ : ℂ) :
    modifiedFlux θ 0 0 = 0 := by
  simp [modifiedFlux]

theorem modifiedFlux_no_perturbation_flux (θ : ℂ) (q₀ : ℝ) :
    modifiedFlux θ 0 q₀ = -(q₀ * ampSq θ / 4) := by
  simp [modifiedFlux]

theorem modifiedFlux_opposite (θ q₁ : ℂ) (q₀ : ℝ) :
    modifiedFlux θ (-q₁) (-q₀) = -modifiedFlux θ q₁ q₀ := by
  simp [modifiedFlux, realPair, ampSq]
  ring

theorem interface_cancellation (w q₁ : ℂ) (b q₀ : ℝ) :
    modifiedFlux (ratio w b) q₁ q₀ +
      modifiedFlux (ratio w b) (-q₁) (-q₀) = 0 := by
  rw [modifiedFlux_opposite]
  ring

/--
The two normal fluxes are expressed using the fluid outward normal.
The solid outward normal has the opposite sign.
-/
theorem interface_jump (w q₁ : ℂ) (bf bs q₀ : ℝ) :
    modifiedFlux (ratio w bf) q₁ q₀ +
      modifiedFlux (ratio w bs) (-q₁) (-q₀) =
      realPair q₁ w / 2 * (1 / bf - 1 / bs) -
        ampSq w * q₀ / 4 * ((1 / bf) ^ 2 - (1 / bs) ^ 2) := by
  simp [modifiedFlux, ratio, realScale, ampSq, realPair]
  ring

/-! ### Fields and admissible weak tests -/

/--
`X` is a phase interior, `B` its exterior boundary, and `W` the
common wall. The gradient index is the differentiation coordinate.
The last two fields are trace representatives.
-/
structure TraceField (X B W A : Type) where
  value : X → A
  grad : X → Axis → A
  outer : B → A
  wall : W → A

abbrev ThermalField (X B W : Type) := TraceField X B W ℂ
abbrev RealField (X B W : Type) := TraceField X B W ℝ
abbrev VelocityField (X B W : Type) := TraceField X B W Vector3

variable {X B W Y E : Type}

def TraceField.divide (v : ThermalField X B W)
    (b : RealField X B W) : ThermalField X B W where
  value x := ratio (v.value x) (b.value x)
  grad x i := ratioDerivative (v.value x) (v.grad x i)
    (b.value x) (b.grad x i)
  outer y := ratio (v.outer y) (b.outer y)
  wall y := ratio (v.wall y) (b.wall y)

def TraceField.realProduct (v w : ThermalField X B W) :
    RealField X B W where
  value x := realPair (v.value x) (w.value x)
  grad x i := pairDerivative (v.value x) (w.value x)
    (v.grad x i) (w.grad x i)
  outer y := realPair (v.outer y) (w.outer y)
  wall y := realPair (v.wall y) (w.wall y)

theorem divide_wall_matches
    {vf : ThermalField X B W} {vs : ThermalField Y E W}
    {bf : RealField X B W} {bs : RealField Y E W}
    (hv : vf.wall = vs.wall) (hb : bf.wall = bs.wall) :
    (vf.divide bf).wall = (vs.divide bs).wall := by
  funext w
  change ratio (vf.wall w) (bf.wall w) =
    ratio (vs.wall w) (bs.wall w)
  rw [hv, hb]

theorem product_wall_matches
    {vf wf : ThermalField X B W} {vs ws : ThermalField Y E W}
    (hv : vf.wall = vs.wall) (hw : wf.wall = ws.wall) :
    (vf.realProduct wf).wall = (vs.realProduct ws).wall := by
  funext w
  change realPair (vf.wall w) (wf.wall w) =
    realPair (vs.wall w) (ws.wall w)
  rw [hv, hw]

/--
The actual wall flux may be a functional on traces. Equality of the
two test traces suffices for cancellation of opposite functionals.
-/
theorem opposite_wall_functionals {A : Type}
    (L : (W → A) → ℝ) {f g : W → A} (h : f = g) :
    L f + (-L g) = 0 := by
  rw [h]
  ring

variable [MeasurableSpace X] [MeasurableSpace B]
variable [MeasurableSpace Y] [MeasurableSpace E]

/--
The predicate `test` represents the complex phase test space.
`greenTest` represents the real product space for background Green
integration, which need not be the same Sobolev space.

`q₁` and `q₀` are exterior outward conductive normal fluxes.
`divQ₀` is the volume divergence of the background conductive flux.
-/
structure Phase (X B W : Type) [MeasurableSpace X] [MeasurableSpace B] where
  vol : Measure X
  area : Measure B
  base : RealField X B W
  temp : ThermalField X B W
  conductivity : X → ℝ
  divQ₀ : X → ℝ
  q₀ : B → ℝ
  q₁ : B → ℂ
  test : ThermalField X B W → Prop
  greenTest : RealField X B W → Prop

namespace Phase

variable (a : Phase X B W)

def theta : ThermalField X B W :=
  a.temp.divide a.base

def weight : RealField X B W :=
  a.theta.realProduct a.theta

def sourcePair (h : X → ℂ) (v : ThermalField X B W) (x : X) : ℝ :=
  realPair (h x) (v.value x) / 2

def load (h : X → ℂ) (v : ThermalField X B W) : ℝ :=
  ∫ x, sourcePair h v x ∂a.vol

def diffusion (v : ThermalField X B W) (x : X) : ℝ :=
  a.conductivity x / 2 *
    (∑ i, realPair (a.temp.grad x i) (v.grad x i))

def exchange (v : ThermalField X B W) (y : B) : ℝ :=
  realPair (a.q₁ y) (v.outer y) / 2

/-- The weak heat equation residual in one phase. -/
def heatForm (h : X → ℂ) (v : ThermalField X B W) : ℝ :=
  a.load h v +
    (∫ x, a.diffusion v x ∂a.vol) -
    (∫ y, a.exchange v y ∂a.area)

def backgroundTransport (r : RealField X B W) (x : X) : ℝ :=
  a.conductivity x / 4 *
    (∑ i, a.base.grad x i * r.grad x i)

def backgroundSource (r : RealField X B W) (x : X) : ℝ :=
  a.divQ₀ x * r.value x / 4

def backgroundTrace (r : RealField X B W) (y : B) : ℝ :=
  a.q₀ y * r.outer y / 4

/-- One quarter of the weak Green residual for `κ ∇T₀`. -/
def greenForm (r : RealField X B W) : ℝ :=
  (∫ x, a.backgroundTransport r x ∂a.vol) +
    (∫ x, a.backgroundSource r x ∂a.vol) -
    (∫ y, a.backgroundTrace r y ∂a.area)

def lossDensity (x : X) : ℝ :=
  a.conductivity x * a.base.value x / 2 * vectorSq (a.theta.grad x)

def thermalLoss : ℝ :=
  ∫ x, a.lossDensity x ∂a.vol

def remainder : ℝ :=
  ∫ x, a.backgroundSource a.weight x ∂a.vol

def boundary : ℝ :=
  ∫ y, modifiedFlux (a.theta.outer y) (a.q₁ y) (a.q₀ y) ∂a.area

/--
Analytic hypotheses on the phase. The closure assumptions apply
to arbitrary admissible tests. Their derivative and trace data are
specified by `divide` and `realProduct` above.
-/
structure Regular (a : Phase X B W) : Prop where
  base_pos : ∀ᵐ x ∂a.vol, 0 < a.base.value x
  conductivity_nonneg : ∀ᵐ x ∂a.vol, 0 ≤ a.conductivity x
  temp_test : a.test a.temp
  divide_test : ∀ v, a.test v → a.test (v.divide a.base)
  product_test : ∀ v w, a.test v → a.test w →
    a.greenTest (v.realProduct w)
  diffusion_integrable : ∀ v, a.test v →
    Integrable (a.diffusion v) a.vol
  exchange_integrable : ∀ v, a.test v →
    Integrable (a.exchange v) a.area
  transport_integrable : ∀ r, a.greenTest r →
    Integrable (a.backgroundTransport r) a.vol
  source_integrable : ∀ r, a.greenTest r →
    Integrable (a.backgroundSource r) a.vol
  trace_integrable : ∀ r, a.greenTest r →
    Integrable (a.backgroundTrace r) a.area

variable {a}

theorem Regular.theta_test (ha : a.Regular) :
    a.test a.theta :=
  ha.divide_test a.temp ha.temp_test

theorem Regular.weight_test (ha : a.Regular) :
    a.greenTest a.weight :=
  ha.product_test a.theta a.theta ha.theta_test ha.theta_test

theorem fractional_density (a : Phase X B W) (x : X)
    (hx : a.base.value x ≠ 0) :
    a.diffusion a.theta x =
      a.lossDensity x + a.backgroundTransport a.weight x := by
  exact fractional_contraction (a.conductivity x) (a.base.value x)
    (a.temp.value x) (a.temp.grad x) (a.base.grad x) hx

theorem Regular.fractional_density_ae (ha : a.Regular) :
    a.diffusion a.theta =ᵐ[a.vol]
      fun x => a.lossDensity x + a.backgroundTransport a.weight x := by
  filter_upwards [ha.base_pos] with x hx
  exact fractional_density a x hx.ne'

/-- Integrability of the positive loss follows from the two weak pairings. -/
theorem Regular.loss_integrable (ha : a.Regular) :
    Integrable a.lossDensity a.vol := by
  have hd := ha.diffusion_integrable a.theta ha.theta_test
  have ht := ha.transport_integrable a.weight ha.weight_test
  apply (hd.sub ht).congr
  filter_upwards [ha.fractional_density_ae] with x hx
  change a.diffusion a.theta x - a.backgroundTransport a.weight x =
    a.lossDensity x
  rw [hx]
  ring

theorem Regular.loss_nonneg_ae (ha : a.Regular) :
    ∀ᵐ x ∂a.vol, 0 ≤ a.lossDensity x := by
  filter_upwards [ha.base_pos, ha.conductivity_nonneg] with x ht hk
  exact mul_nonneg
    (div_nonneg (mul_nonneg hk ht.le) (by norm_num))
    (vectorSq_nonneg _)

theorem Regular.thermalLoss_nonneg (ha : a.Regular) :
    0 ≤ a.thermalLoss :=
  integral_nonneg_of_ae ha.loss_nonneg_ae

theorem Regular.integral_fractional_contraction (ha : a.Regular) :
    (∫ x, a.diffusion a.theta x ∂a.vol) =
      a.thermalLoss + (∫ x, a.backgroundTransport a.weight x ∂a.vol) := by
  calc
    (∫ x, a.diffusion a.theta x ∂a.vol) =
        ∫ x, a.lossDensity x + a.backgroundTransport a.weight x ∂a.vol :=
      integral_congr_ae ha.fractional_density_ae
    _ = a.thermalLoss +
        (∫ x, a.backgroundTransport a.weight x ∂a.vol) :=
      integral_add ha.loss_integrable
        (ha.transport_integrable a.weight ha.weight_test)

theorem Regular.boundary_expansion (ha : a.Regular) :
    a.boundary =
      (∫ y, a.exchange a.theta y ∂a.area) -
      (∫ y, a.backgroundTrace a.weight y ∂a.area) := by
  change (∫ y, a.exchange a.theta y -
      a.backgroundTrace a.weight y ∂a.area) = _
  exact integral_sub (ha.exchange_integrable a.theta ha.theta_test)
    (ha.trace_integrable a.weight ha.weight_test)

/--
The fractional contraction has now been proved inside the genuine
volume integral. Subtraction of the background Green form produces
both the modified exterior flux and the divergence remainder.
-/
theorem Regular.fractional_test (ha : a.Regular) (h : X → ℂ) :
    a.heatForm h a.theta - a.greenForm a.weight =
      a.load h a.theta + a.thermalLoss - a.boundary - a.remainder := by
  unfold heatForm greenForm
  rw [ha.integral_fractional_contraction, ha.boundary_expansion]
  unfold remainder
  ring

theorem remainder_eq (a : Phase X B W) :
    a.remainder =
      ∫ x, a.divQ₀ x * ampSq (ratio (a.temp.value x) (a.base.value x)) / 4
        ∂a.vol := by
  rfl

theorem remainder_zero (a : Phase X B W)
    (h : ∀ᵐ x ∂a.vol, a.divQ₀ x = 0) :
    a.remainder = 0 := by
  unfold remainder
  calc
    (∫ x, a.backgroundSource a.weight x ∂a.vol) =
        ∫ _x, (0 : ℝ) ∂a.vol := by
          apply integral_congr_ae
          filter_upwards [h] with x hx
          simp [backgroundSource, hx]
    _ = 0 := by simp

/-- Mixed adiabatic and isothermal pieces may occur on one boundary. -/
def ClosedBoundary (a : Phase X B W) : Prop :=
  ∀ᵐ y ∂a.area,
    a.temp.outer y = 0 ∨ (a.q₁ y = 0 ∧ a.q₀ y = 0)

theorem boundary_zero (a : Phase X B W) (h : a.ClosedBoundary) :
    a.boundary = 0 := by
  unfold boundary
  calc
    (∫ y, modifiedFlux (a.theta.outer y) (a.q₁ y) (a.q₀ y) ∂a.area) =
        ∫ _y, (0 : ℝ) ∂a.area := by
          apply integral_congr_ae
          filter_upwards [h] with y hy
          change modifiedFlux (ratio (a.temp.outer y) (a.base.outer y))
            (a.q₁ y) (a.q₀ y) = 0
          rcases hy with ht | ⟨h₁, h₀⟩
          · rw [ht, ratio_zero_left, modifiedFlux_isothermal]
          · rw [h₁, h₀, modifiedFlux_adiabatic]
    _ = 0 := by simp

/--
A periodic identification preserves the surface integral.
Temperature traces agree and outward conductive fluxes reverse.
-/
theorem periodic_boundary_zero (a : Phase X B W) (τ : B → B)
    (hchange : ∀ f : B → ℝ,
      (∫ y, f (τ y) ∂a.area) = ∫ y, f y ∂a.area)
    (ht : ∀ᵐ y ∂a.area, a.temp.outer (τ y) = a.temp.outer y)
    (hb : ∀ᵐ y ∂a.area, a.base.outer (τ y) = a.base.outer y)
    (h₁ : ∀ᵐ y ∂a.area, a.q₁ (τ y) = -a.q₁ y)
    (h₀ : ∀ᵐ y ∂a.area, a.q₀ (τ y) = -a.q₀ y) :
    a.boundary = 0 := by
  let f : B → ℝ := fun y =>
    modifiedFlux (ratio (a.temp.outer y) (a.base.outer y))
      (a.q₁ y) (a.q₀ y)
  have hneg : (∫ y, f (τ y) ∂a.area) = -(∫ y, f y ∂a.area) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ht, hb, h₁, h₀] with y hty hby h1y h0y
    unfold f
    rw [hty, hby, h1y, h0y, modifiedFlux_opposite]
  change (∫ y, f y ∂a.area) = 0
  linarith only [hchange f, hneg]

end Phase

/-! ### Fluid variables and weak momentum -/

structure Gas (X B W : Type) [MeasurableSpace X] [MeasurableSpace B] where
  fluid : Phase X B W
  ω : ℝ
  p₀ : ℝ
  R : ℝ
  cp : ℝ
  pressure : X → ℂ
  velocity : VelocityField X B W
  μ : X → ℝ
  ζ : X → ℝ
  traction : B → Vector3
  velocityTest : VelocityField X B W → Prop

namespace Gas

variable (g : Gas X B W)

def density (x : X) : ℝ :=
  g.p₀ / (g.R * g.fluid.base.value x)

def soundSq (x : X) : ℝ :=
  g.cp / (g.cp - g.R) * g.R * g.fluid.base.value x

def capacity (x : X) : ℝ :=
  g.density x * g.cp

def advection (x : X) : ℂ :=
  advectiveDerivative (g.fluid.base.grad x) (g.velocity.value x)

def mass (x : X) : ℂ :=
  massResidual (g.density x) g.ω g.p₀ (g.fluid.base.value x)
    (g.pressure x) (g.fluid.temp.value x) (g.advection x)
    (divergence (g.velocity.grad x))

def heat (x : X) : ℂ :=
  entropySource g.ω (g.capacity x) (g.fluid.temp.value x)
    (g.pressure x) (g.advection x)

def driveDensity (x : X) : ℝ :=
  driveTerm (g.capacity x) (g.fluid.base.value x)
    (g.fluid.temp.value x) (g.pressure x) (g.advection x)

def drive : ℝ :=
  ∫ x, g.driveDensity x ∂g.fluid.vol

theorem driveDensity_components (x : X) :
    g.driveDensity x =
      ∑ i, -(realPair
        (entropyAmplitude (g.capacity x) (g.fluid.temp.value x) (g.pressure x))
        (g.velocity.value x i) / 2) *
        (g.fluid.base.grad x i / g.fluid.base.value x) := by
  exact driveTerm_components (g.capacity x) (g.fluid.base.value x)
    (g.fluid.temp.value x) (g.pressure x)
    (g.fluid.base.grad x) (g.velocity.value x)

def inertia (v : VelocityField X B W) (x : X) : ℝ :=
  (∑ i, realPair
    (rotate (g.ω * g.density x) (g.velocity.value x i))
    (v.value x i)) / 2

def pressurePair (v : VelocityField X B W) (x : X) : ℝ :=
  realPair (g.pressure x) (divergence (v.grad x)) / 2

def stressPair (v : VelocityField X B W) (x : X) : ℝ :=
  stressWork (g.μ x) (g.ζ x) (g.velocity.grad x) (v.grad x)

/-- The outward traction is `(p₁ I - σ₁)n`. -/
def portPair (v : VelocityField X B W) (y : B) : ℝ :=
  vectorPair (g.traction y) (v.outer y) / 2

/--
The conormal weak momentum residual. Its test argument is arbitrary.
On tests of zero exterior trace the port term is identically zero.
-/
def momentumForm (v : VelocityField X B W) : ℝ :=
  (∫ x, g.inertia v x ∂g.fluid.vol) -
  (∫ x, g.pressurePair v x ∂g.fluid.vol) +
  (∫ x, g.stressPair v x ∂g.fluid.vol) +
  (∫ y, g.portPair v y ∂g.fluid.area)

def pressurePower : ℝ :=
  ∫ x, g.pressurePair g.velocity x ∂g.fluid.vol

def viscousLoss : ℝ :=
  ∫ x, viscousDensity (g.μ x) (g.ζ x) (g.velocity.grad x) ∂g.fluid.vol

def acousticWork : ℝ :=
  ∫ y, g.portPair g.velocity y ∂g.fluid.area

theorem inertia_self (x : X) :
    g.inertia g.velocity x = 0 := by
  simp [inertia]

theorem stress_self (x : X) :
    g.stressPair g.velocity x =
      viscousDensity (g.μ x) (g.ζ x) (g.velocity.grad x) :=
  stressWork_self _ _ _

theorem portPair_zero (v : VelocityField X B W) (hv : v.outer = 0) :
    g.portPair v = 0 := by
  funext y
  simp [portPair, vectorPair, hv]

theorem acousticWork_zero (h : g.fluid.area = 0) :
    g.acousticWork = 0 := by
  simp [acousticWork, h]

end Gas

/-- The solid storage source in the harmonic heat equation. -/
def solidSource (ω : ℝ) (s : Phase Y E W) (C : Y → ℝ) (y : Y) : ℂ :=
  rotate (ω * C y) (s.temp.value y)

theorem solid_storage_zero (ω : ℝ) (s : Phase Y E W) (C : Y → ℝ) :
    s.load (solidSource ω s C) s.theta = 0 := by
  have h : Phase.sourcePair (solidSource ω s C) s.theta = 0 := by
    funext y
    change realPair (rotate (ω * C y) (s.temp.value y))
      (ratio (s.temp.value y) (s.base.value y)) / 2 = 0
    rw [rotate_ratio_self]
    norm_num
  unfold Phase.load
  rw [h]
  simp

/-! ### The coupled weak LNSF problem -/

/--
The two transmission conditions for temperatures are trace equalities.
The two flux transmission conditions are encoded by global weak forms
on *all* compatible test pairs.

In particular, the background Green formula is independent of the
oscillatory heat equation. It allows nonzero `divQ₀`.

The momentum hypothesis is the weak momentum equation with its
conormal trace. It extends the interior equation on zero-port tests.
No smoothness of the separate pressure gradient or stress divergence
is used.
-/
structure WeakSolution (g : Gas X B W) (s : Phase Y E W)
    (C : Y → ℝ) : Prop where
  fluid_regular : g.fluid.Regular
  solid_regular : s.Regular
  frequency_pos : 0 < g.ω
  pressure_pos : 0 < g.p₀
  gas_constant_pos : 0 < g.R
  cp_gt : g.R < g.cp
  shear_nonneg : ∀ᵐ x ∂g.fluid.vol, 0 ≤ g.μ x
  bulk_nonneg : ∀ᵐ x ∂g.fluid.vol, 0 ≤ g.ζ x
  solid_capacity_pos : ∀ᵐ y ∂s.vol, 0 < C y
  background_continuous : g.fluid.base.wall = s.base.wall
  temperature_continuous : g.fluid.temp.wall = s.temp.wall
  velocity_test : g.velocityTest g.velocity
  no_slip : g.velocity.wall = 0
  continuity : ∀ᵐ x ∂g.fluid.vol, g.mass x = 0
  momentum : ∀ v, g.velocityTest v → v.wall = 0 →
    g.momentumForm v = 0
  thermal : ∀ vf vs, g.fluid.test vf → s.test vs →
    vf.wall = vs.wall →
    g.fluid.heatForm g.heat vf +
      s.heatForm (solidSource g.ω s C) vs = 0
  background_green : ∀ rf rs,
    g.fluid.greenTest rf → s.greenTest rs →
    rf.wall = rs.wall →
    g.fluid.greenForm rf + s.greenForm rs = 0
  inertia_integrable : ∀ v, g.velocityTest v →
    Integrable (g.inertia v) g.fluid.vol
  pressure_integrable : ∀ v, g.velocityTest v →
    Integrable (g.pressurePair v) g.fluid.vol
  stress_integrable : ∀ v, g.velocityTest v →
    Integrable (g.stressPair v) g.fluid.vol
  port_integrable : ∀ v, g.velocityTest v →
    Integrable (g.portPair v) g.fluid.area
  fluid_load_integrable : ∀ v, g.fluid.test v →
    Integrable (Phase.sourcePair g.heat v) g.fluid.vol
  solid_load_integrable : ∀ v, s.test v →
    Integrable (Phase.sourcePair (solidSource g.ω s C) v) s.vol
  drive_integrable : Integrable g.driveDensity g.fluid.vol

namespace WeakSolution

variable {g : Gas X B W} {s : Phase Y E W} {C : Y → ℝ}
variable (h : WeakSolution g s C)
include h

theorem density_pos :
    ∀ᵐ x ∂g.fluid.vol, 0 < g.density x := by
  filter_upwards [h.fluid_regular.base_pos] with x hx
  exact div_pos h.pressure_pos (mul_pos h.gas_constant_pos hx)

/-- Step 1, before the entropy equation is used. -/
theorem normalized_continuity :
    ∀ᵐ x ∂g.fluid.vol,
      divergence (g.velocity.grad x) =
        expansion g.ω g.p₀ (g.fluid.base.value x)
          (g.pressure x) (g.fluid.temp.value x) (g.advection x) := by
  filter_upwards [h.density_pos, h.continuity] with x hρ hm
  exact expansion_of_mass hρ.ne' hm

/-- Step 1 in the form involving the fluid thermal source. -/
theorem exact_dilatation :
    ∀ᵐ x ∂g.fluid.vol,
      divergence (g.velocity.grad x) =
        ratio (g.heat x) (g.capacity x * g.fluid.base.value x) -
          rotate g.ω (ratio (g.pressure x) (g.density x * g.soundSq x)) := by
  filter_upwards [h.fluid_regular.base_pos, h.continuity] with x ht hm
  exact ideal_gas_dilatation g.ω g.p₀ g.R g.cp (g.fluid.base.value x)
    (g.pressure x) (g.fluid.temp.value x) (g.advection x)
    (divergence (g.velocity.grad x))
    h.pressure_pos h.gas_constant_pos h.cp_gt ht hm

/-- The usual interior weak equation is recovered on zero-port tests. -/
theorem interior_momentum (v : VelocityField X B W)
    (hv : g.velocityTest v) (hw : v.wall = 0) (hp : v.outer = 0) :
    (∫ x, g.inertia v x ∂g.fluid.vol) -
    (∫ x, g.pressurePair v x ∂g.fluid.vol) +
    (∫ x, g.stressPair v x ∂g.fluid.vol) = 0 := by
  have hm := h.momentum v hv hw
  unfold Gas.momentumForm at hm
  rw [g.portPair_zero v hp] at hm
  simpa using hm

theorem viscousLoss_integrable :
    Integrable
      (fun x => viscousDensity (g.μ x) (g.ζ x) (g.velocity.grad x))
      g.fluid.vol := by
  apply (h.stress_integrable g.velocity h.velocity_test).congr
  exact Filter.Eventually.of_forall fun x => g.stress_self x

theorem viscousLoss_nonneg : 0 ≤ g.viscousLoss := by
  apply integral_nonneg_of_ae
  filter_upwards [h.shear_nonneg, h.bulk_nonneg] with x hμ hζ
  exact viscousDensity_nonneg hμ hζ _

/--
Step 2. The velocity is an admissible test by no slip.
The inertia term vanishes pointwise. The remaining boundary integral
is precisely the exported acoustic work.
-/
theorem momentum_balance :
    g.acousticWork = g.pressurePower - g.viscousLoss := by
  have hm := h.momentum g.velocity h.velocity_test h.no_slip
  have hi : (∫ x, g.inertia g.velocity x ∂g.fluid.vol) = 0 := by
    simp [Gas.inertia_self]
  have hs :
      (∫ x, g.stressPair g.velocity x ∂g.fluid.vol) =
        g.viscousLoss := by
    unfold Gas.viscousLoss
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => g.stress_self x
  unfold Gas.momentumForm at hm
  rw [hi, hs] at hm
  unfold Gas.acousticWork Gas.pressurePower
  linarith only [hm]

/-- Step 3, pointwise almost everywhere in the fluid. -/
theorem pressure_split_ae :
    g.pressurePair g.velocity =ᵐ[g.fluid.vol]
      fun x => Phase.sourcePair g.heat g.fluid.theta x +
        g.driveDensity x := by
  filter_upwards [h.normalized_continuity] with x hd
  exact pressure_entropy_split g.ω g.p₀ (g.fluid.base.value x)
    (g.capacity x) (g.pressure x) (g.fluid.temp.value x)
    (g.advection x) (divergence (g.velocity.grad x)) hd

theorem pressure_split :
    g.pressurePower = g.fluid.load g.heat g.fluid.theta + g.drive := by
  unfold Gas.pressurePower Phase.load Gas.drive
  calc
    (∫ x, g.pressurePair g.velocity x ∂g.fluid.vol) =
        ∫ x, Phase.sourcePair g.heat g.fluid.theta x +
          g.driveDensity x ∂g.fluid.vol :=
      integral_congr_ae h.pressure_split_ae
    _ = (∫ x, Phase.sourcePair g.heat g.fluid.theta x ∂g.fluid.vol) +
        (∫ x, g.driveDensity x ∂g.fluid.vol) :=
      integral_add
        (h.fluid_load_integrable g.fluid.theta h.fluid_regular.theta_test)
        h.drive_integrable

/-- Both temperature transmission conditions enter this trace equality. -/
theorem theta_continuous :
    g.fluid.theta.wall = s.theta.wall :=
  divide_wall_matches h.temperature_continuous h.background_continuous

theorem weight_continuous :
    g.fluid.weight.wall = s.weight.wall :=
  product_wall_matches h.theta_continuous h.theta_continuous

theorem perturbation_wall_cancellation (L : (W → ℂ) → ℝ) :
    L g.fluid.theta.wall + (-L s.theta.wall) = 0 :=
  opposite_wall_functionals L h.theta_continuous

theorem background_wall_cancellation (L : (W → ℝ) → ℝ) :
    L g.fluid.weight.wall + (-L s.weight.wall) = 0 :=
  opposite_wall_functionals L h.weight_continuous

/--
The quotient tests are admissible and match on the wall. This is the
application of the joint weak heat equation, before any contraction
or background integration by parts.
-/
theorem heat_at_theta :
    g.fluid.heatForm g.heat g.fluid.theta +
      s.heatForm (solidSource g.ω s C) s.theta = 0 :=
  h.thermal g.fluid.theta s.theta
    h.fluid_regular.theta_test h.solid_regular.theta_test
    h.theta_continuous

/-- The independent background Green formula is tested on the product. -/
theorem green_at_weight :
    g.fluid.greenForm g.fluid.weight + s.greenForm s.weight = 0 :=
  h.background_green g.fluid.weight s.weight
    h.fluid_regular.weight_test h.solid_regular.weight_test
    h.weight_continuous

/--
Steps 4 and 5. The solid storage contraction vanishes. The two
background transport terms are removed using the joint Green formula.
-/
theorem thermal_balance :
    g.fluid.load g.heat g.fluid.theta =
      -g.fluid.thermalLoss - s.thermalLoss +
      (g.fluid.boundary + s.boundary) +
      (g.fluid.remainder + s.remainder) := by
  have hf := h.fluid_regular.fractional_test g.heat
  have hs := h.solid_regular.fractional_test (solidSource g.ω s C)
  rw [solid_storage_zero] at hs
  linarith only [hf, hs, h.heat_at_theta, h.green_at_weight]

/--
The integrated fractional-temperature energy balance.

The exterior fluid integral is over the acoustic ports.
The exterior solid integral is over the non-interface solid boundary.
No background equilibrium is needed.
-/
theorem integrated_balance :
    g.acousticWork =
      g.drive - g.viscousLoss -
      g.fluid.thermalLoss - s.thermalLoss +
      (g.fluid.boundary + s.boundary) +
      (g.fluid.remainder + s.remainder) := by
  rw [h.momentum_balance, h.pressure_split, h.thermal_balance]
  ring

/-- All three integrated losses are nonnegative. -/
theorem losses_nonnegative :
    0 ≤ g.viscousLoss ∧
    0 ≤ g.fluid.thermalLoss ∧
    0 ≤ s.thermalLoss :=
  ⟨h.viscousLoss_nonneg,
    h.fluid_regular.thermalLoss_nonneg,
    h.solid_regular.thermalLoss_nonneg⟩

/-- The formula under steady conductive equilibrium. -/
theorem equilibrium_balance
    (hf : ∀ᵐ x ∂g.fluid.vol, g.fluid.divQ₀ x = 0)
    (hs : ∀ᵐ y ∂s.vol, s.divQ₀ y = 0) :
    g.acousticWork =
      g.drive - g.viscousLoss -
      g.fluid.thermalLoss - s.thermalLoss +
      (g.fluid.boundary + s.boundary) := by
  rw [h.integrated_balance, g.fluid.remainder_zero hf,
    s.remainder_zero hs]
  ring

/--
With a thermally closed outer solid, the modified fluid port flux
remains in the balance.
-/
theorem closed_solid_balance
    (hf : ∀ᵐ x ∂g.fluid.vol, g.fluid.divQ₀ x = 0)
    (hs : ∀ᵐ y ∂s.vol, s.divQ₀ y = 0)
    (hout : s.ClosedBoundary) :
    g.acousticWork =
      g.drive - g.viscousLoss -
      g.fluid.thermalLoss - s.thermalLoss +
      g.fluid.boundary := by
  rw [h.equilibrium_balance hf hs, s.boundary_zero hout]
  ring

theorem insulated_balance
    (hf : ∀ᵐ x ∂g.fluid.vol, g.fluid.divQ₀ x = 0)
    (hs : ∀ᵐ y ∂s.vol, s.divQ₀ y = 0)
    (hport : g.fluid.ClosedBoundary)
    (hout : s.ClosedBoundary) :
    g.acousticWork =
      g.drive - g.viscousLoss - g.fluid.thermalLoss - s.thermalLoss := by
  rw [h.closed_solid_balance hf hs hout, g.fluid.boundary_zero hport]
  ring

/-- The zero port measure eliminates both fluid port contributions. -/
theorem closed_resonator
    (hport : g.fluid.area = 0)
    (hf : ∀ᵐ x ∂g.fluid.vol, g.fluid.divQ₀ x = 0)
    (hs : ∀ᵐ y ∂s.vol, s.divQ₀ y = 0)
    (hout : s.ClosedBoundary) :
    g.drive = g.viscousLoss + g.fluid.thermalLoss + s.thermalLoss := by
  have hb := h.closed_solid_balance hf hs hout
  have hw := g.acousticWork_zero hport
  have ht : g.fluid.boundary = 0 := by
    simp [Phase.boundary, hport]
  linarith only [hb, hw, ht]

end WeakSolution

/-! ### A two-phase modal example

There is one unit-length slab in each phase, with a common wall.
The local coordinate on either slab runs from the wall to its exterior
face. Scalar test functions are affine with two arbitrary complex
endpoint amplitudes. Velocity tests are affine, vanish at the wall,
and have three arbitrary complex exterior amplitudes.

The volume quadrature has unit weight at the midpoint. Boundary
quadrature has unit weight at the exterior face. These are genuine
Dirac-measure integrals on a finite-dimensional variational model.

The parameters are
`T₀ = p₀ = R = κ_f = κ_s = C_s = 1`, `cp = 2`, `ω = 4`,
`μ = 3/2`, `ζ = 0`.

The common temperature amplitude is `1 + i`. The two exterior
temperature amplitudes are `1 + 3i` and `1 - i`. Both exterior
conductive fluxes are zero.

The example verifies the entire weak problem for arbitrary modal
tests, including the interface coupling, before using the theorem.
-/

namespace TwoSlabs

abbrev Scalar := ThermalField ℝ ℝ ℝ
abbrev RealScalar := RealField ℝ ℝ ℝ
abbrev Velocity := VelocityField ℝ ℝ ℝ

def flatBase : RealScalar where
  value _ := 1
  grad _ _ := 0
  outer _ := 1
  wall _ := 1

def affine (w e : ℂ) : Scalar where
  value _ := realScale (1 / 2) (w + e)
  grad _ i := if i = 0 then e - w else 0
  outer _ := e
  wall _ := w

def axial (z : ℂ) : Vector3 :=
  fun i => if i = 0 then z else 0

def velocityMode (u : Vector3) : Velocity where
  value _ i := realScale (1 / 2) (u i)
  grad _ i j := if i = 0 then u j else 0
  outer _ := u
  wall _ := 0

def slab (w e : ℂ) : Phase ℝ ℝ ℝ where
  vol := Measure.dirac 0
  area := Measure.dirac 0
  base := flatBase
  temp := affine w e
  conductivity _ := 1
  divQ₀ _ := 0
  q₀ _ := 0
  q₁ _ := 0
  test v := ∃ a b : ℂ, v = affine a b
  greenTest _ := True

def gas : Gas ℝ ℝ ℝ where
  fluid := slab ⟨1, 1⟩ ⟨1, 3⟩
  ω := 4
  p₀ := 1
  R := 1
  cp := 2
  pressure _ := ⟨3, 4⟩
  velocity := velocityMode (axial ⟨8, -8⟩)
  μ _ := 3 / 2
  ζ _ := 0
  traction _ := axial ⟨-21, 12⟩
  velocityTest v := ∃ u : Vector3, v = velocityMode u

def solid : Phase ℝ ℝ ℝ :=
  slab ⟨1, 1⟩ ⟨1, -1⟩

def solidCapacity : ℝ → ℝ :=
  fun _ => 1

theorem sample_integrable (f : ℝ → ℝ) :
    Integrable f (Measure.dirac (0 : ℝ)) := by
  have hc :
      Integrable (fun _ : ℝ => f 0) (Measure.dirac (0 : ℝ)) :=
    integrable_const _
  apply hc.congr
  simp [Filter.EventuallyEq]

theorem divide_flat (v : Scalar) :
    v.divide flatBase = v := by
  cases v
  simp [TraceField.divide, flatBase, ratioDerivative]

theorem slab_regular (w e : ℂ) :
    (slab w e).Regular := by
  refine
    { base_pos := ?_
      conductivity_nonneg := ?_
      temp_test := ⟨w, e, rfl⟩
      divide_test := ?_
      product_test := ?_
      diffusion_integrable := fun v _ => sample_integrable _
      exchange_integrable := fun v _ => sample_integrable _
      transport_integrable := fun r _ => sample_integrable _
      source_integrable := fun r _ => sample_integrable _
      trace_integrable := fun r _ => sample_integrable _ }
  · exact Filter.Eventually.of_forall fun _ => by
      norm_num [slab, flatBase]
  · exact Filter.Eventually.of_forall fun _ => by
      norm_num [slab]
  · intro v hv
    change (slab w e).test (v.divide flatBase)
    rw [divide_flat]
    exact hv
  · intro v u _ _
    trivial

theorem slab_green (w e : ℂ) (r : RealScalar) :
    (slab w e).greenForm r = 0 := by
  simp [Phase.greenForm, Phase.backgroundTransport,
    Phase.backgroundSource, Phase.backgroundTrace, slab, flatBase]

theorem slab_equilibrium (w e : ℂ) :
    ∀ᵐ x ∂(slab w e).vol, (slab w e).divQ₀ x = 0 :=
  Filter.Eventually.of_forall fun _ => rfl

theorem slab_closed (w e : ℂ) :
    (slab w e).ClosedBoundary :=
  Filter.Eventually.of_forall fun _ => Or.inr ⟨rfl, rfl⟩

theorem sample_continuity (x : ℝ) :
    gas.mass x = 0 := by
  apply Complex.ext <;>
    norm_num [Gas.mass, Gas.density, Gas.advection, massResidual,
      advectiveDerivative, divergence, gas, slab, flatBase,
      affine, velocityMode, axial, ratio, realScale, rotate,
      Axis, Fin.sum_univ_succ]

/-- The momentum equation holds for every vector of modal coefficients. -/
theorem sample_momentum (u : Vector3) :
    gas.momentumForm (velocityMode u) = 0 := by
  norm_num [Gas.momentumForm, Gas.inertia, Gas.pressurePair,
    Gas.stressPair, Gas.portPair, Gas.density, gas, slab,
    flatBase, velocityMode, axial, stressWork, strain, divergence,
    vectorPair, realPair, realScale, rotate, Axis,
    Fin.sum_univ_succ, integral_dirac]
  ring

/--
The common test amplitude `w` is arbitrary. The independent exterior
test amplitudes `f` and `s` are arbitrary as well. The wall terms
cancel when the two phase equations are added.
-/
theorem sample_thermal (w f s : ℂ) :
    gas.fluid.heatForm gas.heat (affine w f) +
      solid.heatForm (solidSource gas.ω solid solidCapacity)
        (affine w s) = 0 := by
  norm_num [Phase.heatForm, Phase.load, Phase.sourcePair,
    Phase.diffusion, Phase.exchange, Gas.heat, Gas.capacity,
    Gas.density, Gas.advection, entropySource, entropyAmplitude,
    solidSource, solidCapacity, advectiveDerivative, gas, solid,
    slab, flatBase, affine, velocityMode, axial, realPair,
    realScale, rotate, Axis, Fin.sum_univ_succ, integral_dirac]
  ring

theorem solution : WeakSolution gas solid solidCapacity := by
  refine
    { fluid_regular := slab_regular _ _
      solid_regular := slab_regular _ _
      frequency_pos := by norm_num [gas]
      pressure_pos := by norm_num [gas]
      gas_constant_pos := by norm_num [gas]
      cp_gt := by norm_num [gas]
      shear_nonneg := ?_
      bulk_nonneg := ?_
      solid_capacity_pos := ?_
      background_continuous := rfl
      temperature_continuous := rfl
      velocity_test := ⟨axial ⟨8, -8⟩, rfl⟩
      no_slip := rfl
      continuity := Filter.Eventually.of_forall sample_continuity
      momentum := ?_
      thermal := ?_
      background_green := ?_
      inertia_integrable := fun v _ => sample_integrable _
      pressure_integrable := fun v _ => sample_integrable _
      stress_integrable := fun v _ => sample_integrable _
      port_integrable := fun v _ => sample_integrable _
      fluid_load_integrable := fun v _ => sample_integrable _
      solid_load_integrable := fun v _ => sample_integrable _
      drive_integrable := sample_integrable _ }
  · exact Filter.Eventually.of_forall fun _ => by norm_num [gas]
  · exact Filter.Eventually.of_forall fun _ => by norm_num [gas]
  · exact Filter.Eventually.of_forall fun _ => by norm_num [solidCapacity]
  · intro v hv _
    change ∃ u : Vector3, v = velocityMode u at hv
    obtain ⟨u, rfl⟩ := hv
    exact sample_momentum u
  · intro vf vs hf hs hw
    change ∃ a b : ℂ, vf = affine a b at hf
    change ∃ a b : ℂ, vs = affine a b at hs
    obtain ⟨a, b, rfl⟩ := hf
    obtain ⟨c, d, rfl⟩ := hs
    have hac : a = c := congrFun hw (0 : ℝ)
    subst c
    exact sample_thermal a b d
  · intro rf rs _ _ _
    change (slab ⟨1, 1⟩ ⟨1, 3⟩).greenForm rf +
      (slab ⟨1, 1⟩ ⟨1, -1⟩).greenForm rs = 0
    rw [slab_green, slab_green]
    norm_num

theorem sample_drive : gas.drive = 0 := by
  norm_num [Gas.drive, Gas.driveDensity, Gas.advection,
    Gas.capacity, Gas.density, driveTerm, entropyAmplitude,
    advectiveDerivative, gas, slab, flatBase, velocityMode,
    affine, axial, realPair, realScale, ratio, Axis,
    Fin.sum_univ_succ, integral_dirac]

theorem sample_pressurePower : gas.pressurePower = -4 := by
  norm_num [Gas.pressurePower, Gas.pressurePair, gas,
    slab, velocityMode, axial, divergence, realPair,
    Axis, Fin.sum_univ_succ, integral_dirac]

theorem sample_viscousLoss : gas.viscousLoss = 128 := by
  norm_num [Gas.viscousLoss, viscousDensity, tensorSq, strain,
    divergence, ampSq, realPair, realScale, gas, slab,
    velocityMode, axial, Axis, Fin.sum_univ_succ, integral_dirac]

theorem slab_thermalLoss (w e : ℂ) :
    (slab w e).thermalLoss = ampSq (e - w) / 2 := by
  have ht : (slab w e).theta = affine w e :=
    divide_flat (affine w e)
  unfold Phase.thermalLoss Phase.lossDensity
  rw [ht]
  norm_num [slab, flatBase, affine, vectorSq, ampSq, realPair,
    Axis, Fin.sum_univ_succ, integral_dirac]
  ring

theorem sample_fluidLoss : gas.fluid.thermalLoss = 2 := by
  change (slab ⟨1, 1⟩ ⟨1, 3⟩).thermalLoss = 2
  rw [slab_thermalLoss]
  norm_num [ampSq, realPair]

theorem sample_solidLoss : solid.thermalLoss = 2 := by
  unfold solid
  rw [slab_thermalLoss]
  norm_num [ampSq, realPair]

/-- Direct evaluation of the outward acoustic port pairing. -/
theorem sample_port_integral : gas.acousticWork = -132 := by
  norm_num [Gas.acousticWork, Gas.portPair, gas, slab,
    velocityMode, axial, vectorPair, realPair, Axis,
    Fin.sum_univ_succ, integral_dirac]

/--
The same nonzero port work is recovered from the proved energy law.
The negative sign denotes acoustic power entering the two slabs.
-/
theorem worked_balance :
    gas.drive = 0 ∧
    gas.pressurePower = -4 ∧
    gas.viscousLoss = 128 ∧
    gas.fluid.thermalLoss = 2 ∧
    solid.thermalLoss = 2 ∧
    gas.acousticWork = -132 := by
  have hb := solution.insulated_balance
    (slab_equilibrium _ _) (slab_equilibrium _ _)
    (slab_closed _ _) (slab_closed _ _)
  rw [sample_drive, sample_viscousLoss, sample_fluidLoss,
    sample_solidLoss] at hb
  refine ⟨sample_drive, sample_pressurePower, sample_viscousLoss,
    sample_fluidLoss, sample_solidLoss, ?_⟩
  linarith only [hb]

end TwoSlabs

/-! ### Further checks with a nonconstant background -/

/--
A nonzero background derivative gives a nonzero cross term.
The fractional loss in this component is `5/4`, and the additional
background transport contribution is `3/4`.
-/
theorem nonflat_fractional_example :
    let z : ℂ := ⟨2, 2⟩
    let dz : ℂ := ⟨3, 2⟩
    let dθ := ratioDerivative z dz 2 1
    1 / 2 * realPair dz dθ = 2 ∧
    1 * 2 / 2 * ampSq dθ = 5 / 4 ∧
    1 / 4 * (1 * pairDerivative (ratio z 2) (ratio z 2) dθ dθ) =
      3 / 4 := by
  norm_num [ratioDerivative, ratio, realScale, realPair,
    ampSq, pairDerivative]

/-- A zero perturbation flux can leave a nonzero boundary drift. -/
theorem boundary_drift_example :
    modifiedFlux ⟨2, 1⟩ 0 4 = -5 := by
  norm_num [modifiedFlux, realPair, ampSq]

/-- Unequal background traces leave the predicted interface residual. -/
theorem interface_jump_example :
    modifiedFlux (ratio ⟨2, 0⟩ 1) ⟨3, 0⟩ 2 +
      modifiedFlux (ratio ⟨2, 0⟩ 2) (-⟨3, 0⟩) (-2) = 0 := by
  rw [interface_jump]
  norm_num [realPair, ampSq]

/-- The residual need not vanish when the background trace jumps. -/
theorem nonzero_interface_jump_example :
    modifiedFlux (ratio ⟨2, 0⟩ 1) ⟨4, 0⟩ 2 +
      modifiedFlux (ratio ⟨2, 0⟩ 2) (-⟨4, 0⟩) (-2) = 1 / 2 := by
  rw [interface_jump]
  norm_num [realPair, ampSq]

end Thermoviscous.Balance
