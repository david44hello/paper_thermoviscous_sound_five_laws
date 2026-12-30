-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis
@[expose] public section
noncomputable section
namespace Thermoviscous.Korn

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
Theorem 3.2, through the drive--dissipation inequality.

A complex field is represented by its two real components. The real Hilbert
inner products below are the real parts of the corresponding complex L²
pairings. The time convention is exp(iωt).

The analytic inputs are the weak fluid entropy equation, admissibility of
Sobolev products and multipliers, the background Green formula, integrability,
and a smooth test core for weak partial derivatives. The realization of these
inputs on a particular Lipschitz domain is left outside this module.

-/

set_option maxHeartbeats 800000

section InnerProducts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def normSq (x : H) : ℝ := ⟪x, x⟫

theorem normSq_nonneg (x : H) : 0 ≤ normSq x := by
  rw [normSq, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem normSq_eq_zero_iff (x : H) : normSq x = 0 ↔ x = 0 := by
  rw [normSq, real_inner_self_eq_norm_sq]
  simp

theorem inner_flip (x y : H) : ⟪x, y⟫ = ⟪y, x⟫ := by
  rw [real_inner_comm]

theorem normSq_smul (a : ℝ) (x : H) :
    normSq (a • x) = a ^ 2 * normSq x := by
  simp only [normSq, real_inner_smul_left, real_inner_smul_right]
  ring

theorem twice_symmetrized_normSq (x y : H) :
    2 * normSq ((1 / 2 : ℝ) • (x + y)) =
      (1 / 2 : ℝ) * normSq x + (1 / 2 : ℝ) * normSq y + ⟪x, y⟫ := by
  simp only [normSq, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right]
  rw [inner_flip y x]
  ring

end InnerProducts

/-!
First-order scalar jets.

In the full problem E can be EuclideanSpace ℝ (Fin 3). In the transverse
problem E can be EuclideanSpace ℝ (Fin 2). The value and gradient are
representatives of a Sobolev function and its weak gradient.
-/

structure Jet (E : Type*) where
  val : ℝ
  grad : E

namespace Jet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def neg (f : Jet E) : Jet E :=
  ⟨-f.val, -f.grad⟩

def scale (f : Jet E) (a : ℝ) : Jet E :=
  ⟨a * f.val, a • f.grad⟩

def product (f g : Jet E) : Jet E :=
  ⟨f.val * g.val, f.val • g.grad + g.val • f.grad⟩

def quotientBy (f T : Jet E) : Jet E :=
  ⟨f.val / T.val,
    (1 / T.val) • f.grad - ((f.val / T.val) / T.val) • T.grad⟩

/--
The axial coordinate is chosen along the background gradient.
The signed slope a has zero derivative in the active differentiation
variables. In 3D it is constant. In the transverse problem it depends
only on the axial coordinate.
-/
def logTest (T : Jet E) (a : ℝ) (u : Jet E) : Jet E :=
  (u.scale a).quotientBy T

theorem logTest_val (T : Jet E) (a : ℝ) (u : Jet E) :
    (T.logTest a u).val = a * u.val / T.val := by
  rfl

theorem quotient_grad_recovery (T v : Jet E) :
    (v.quotientBy T).grad +
        ((v.quotientBy T).val / T.val) • T.grad =
      (1 / T.val) • v.grad := by
  simp only [quotientBy, sub_add_cancel]

theorem logTest_grad_recovery (T : Jet E) (a : ℝ) (u : Jet E) :
    (T.logTest a u).grad +
        ((T.logTest a u).val / T.val) • T.grad =
      (a / T.val) • u.grad := by
  unfold logTest
  rw [quotient_grad_recovery]
  change (1 / T.val) • (a • u.grad) = _
  rw [smul_smul, show 1 / T.val * a = a / T.val by ring]

/--
Pointwise product expansion behind the fractional integration by parts.
Here T₁ = T θ and w = v/T. The last term is the background Green
pairing with θw.
-/
theorem fractional_product (T θ w : Jet E) (κ : ℝ)
    (hT : T.val ≠ 0) :
    κ * ⟪(T.product θ).grad, w.grad⟫ =
      κ * T.val ^ 2 * ⟪θ.grad, (w.quotientBy T).grad⟫ +
        κ * ⟪T.grad, (θ.product w).grad⟫ := by
  simp only [product, quotientBy, inner_add_left, inner_add_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [inner_flip θ.grad T.grad]
  field_simp [hT]
  ring

/--
The curvature identity in first-order form. The correction is
-2κ ∇T · ∇(w²). Applying the ordinary product rule for divergence
recovers the divergence term and the Laplacian term in the paper.
-/
theorem curvature (T w : Jet E) (κ : ℝ) (hT : T.val ≠ 0) :
    κ * T.val ^ 3 * normSq (w.quotientBy T).grad =
      κ * T.val *
          normSq (w.grad + (w.val / T.val) • T.grad) -
        2 * (κ * ⟪T.grad, (w.product w).grad⟫) := by
  simp only [normSq, quotientBy, product, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [inner_flip w.grad T.grad]
  field_simp [hT]
  ring

/-- The same identity with an arbitrary numerator v. -/
theorem curvature_numerator (T v : Jet E) (κ : ℝ)
    (hT : T.val ≠ 0) :
    κ * T.val ^ 3 * normSq ((v.quotientBy T).quotientBy T).grad =
      κ / T.val * normSq v.grad -
        2 * (κ * ⟪T.grad,
          ((v.quotientBy T).product (v.quotientBy T)).grad⟫) := by
  rw [curvature T (v.quotientBy T) κ hT,
    quotient_grad_recovery, normSq_smul]
  field_simp [hT]

/-- Specialization to v = a u∥. -/
theorem curvature_logTest (T : Jet E) (a : ℝ) (u : Jet E)
    (κ : ℝ) (hT : T.val ≠ 0) :
    κ * T.val ^ 3 * normSq ((T.logTest a u).quotientBy T).grad =
      κ * T.val * (a / T.val) ^ 2 * normSq u.grad -
        2 * (κ * ⟪T.grad,
          ((T.logTest a u).product (T.logTest a u)).grad⟫) := by
  rw [curvature T (T.logTest a u) κ hT,
    logTest_grad_recovery, normSq_smul]
  ring

end Jet

/-!
The pointwise fluid data use the following conventions.

* T is the background temperature jet.
* a is the axial background temperature slope.
* uR and uI are the components of u∥.
* θR and θI are the components of T₁/T.
* sR and sI are the components of ρ₀ T₀ s₁, including the weight.
* ρ is the background density.

In a frozen cell or a transverse section the active gradient of T vanishes
even when the prescribed macroscopic slope a is nonzero.
-/

structure PointData (E : Type*) where
  T : Jet E
  a : ℝ
  κ : ℝ
  μ : ℝ
  ρ : ℝ
  uR : Jet E
  uI : Jet E
  θR : Jet E
  θI : Jet E
  sR : ℝ
  sI : ℝ

namespace PointData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def logSlope (p : PointData E) : ℝ :=
  p.a / p.T.val

def wR (p : PointData E) : Jet E :=
  p.T.logTest p.a p.uR

def wI (p : PointData E) : Jet E :=
  p.T.logTest p.a p.uI

def zR (p : PointData E) : Jet E :=
  p.wR.quotientBy p.T

def zI (p : PointData E) : Jet E :=
  p.wI.quotientBy p.T

def temperatureR (p : PointData E) : Jet E :=
  p.T.product p.θR

def temperatureI (p : PointData E) : Jet E :=
  p.T.product p.θI

/-- Real part of i(ρ₀T₀s₁) times the conjugate test. -/
def rate (p : PointData E) (r i : Jet E) : ℝ :=
  p.sR * i.val - p.sI * r.val

/-- Real part of ρ₀ cₚ a u∥ times the conjugate test. -/
def advection (p : PointData E) (cp : ℝ) (r i : Jet E) : ℝ :=
  p.ρ * cp * p.a * (p.uR.val * r.val + p.uI.val * i.val)

/-- The unsigned Dirichlet form for the temperature perturbation. -/
def conduction (p : PointData E) (r i : Jet E) : ℝ :=
  p.κ * (⟪p.temperatureR.grad, r.grad⟫ +
    ⟪p.temperatureI.grad, i.grad⟫)

/-- The entropy pairing whose negative half is the drive. -/
def entropyPair (p : PointData E) : ℝ :=
  p.sR * p.wR.val + p.sI * p.wI.val

/-- The conduction pairing after the quadrature test. -/
def testedFlux (p : PointData E) : ℝ :=
  p.κ * (⟪p.temperatureI.grad, p.wR.grad⟫ -
    ⟪p.temperatureR.grad, p.wI.grad⟫)

/-- The background conduction form on a scalar test. -/
def drift (p : PointData E) (f : Jet E) : ℝ :=
  p.κ * ⟪p.T.grad, f.grad⟫

/-- The imaginary part of κ T² ∇θ · ∇(conj v / T²). -/
def fractional (p : PointData E) : ℝ :=
  p.κ * p.T.val ^ 2 *
    (⟪p.θI.grad, p.zR.grad⟫ -
      ⟪p.θR.grad, p.zI.grad⟫)

/-- Twice the fractional-temperature thermal dissipation density. -/
def thermal (p : PointData E) : ℝ :=
  p.κ * p.T.val * (normSq p.θR.grad + normSq p.θI.grad)

/-- The second squared norm in the weighted Cauchy--Schwarz inequality. -/
def transformed (p : PointData E) : ℝ :=
  p.κ * p.T.val ^ 3 * (normSq p.zR.grad + normSq p.zI.grad)

def speed (p : PointData E) : ℝ :=
  normSq p.uR.grad + normSq p.uI.grad

/-- The curvature-free weighted axial gradient density. -/
def target (p : PointData E) : ℝ :=
  p.κ * p.T.val * p.logSlope ^ 2 * p.speed

/-- The viscosity-weighted axial gradient density. -/
def axial (p : PointData E) : ℝ :=
  p.μ * p.speed

theorem logTestR_val (p : PointData E) :
    p.wR.val = p.logSlope * p.uR.val := by
  simp only [wR, Jet.logTest_val, logSlope]
  ring

theorem logTestI_val (p : PointData E) :
    p.wI.val = p.logSlope * p.uI.val := by
  simp only [wI, Jet.logTest_val, logSlope]
  ring

/-! Step 1. The complex test is i w, represented by (-wI,wR). -/

theorem rate_quadrature (p : PointData E) :
    p.rate p.wI.neg p.wR = p.entropyPair := by
  simp only [rate, Jet.neg, entropyPair]
  ring

theorem advection_quadrature (p : PointData E) (cp : ℝ) :
    p.advection cp p.wI.neg p.wR = 0 := by
  simp only [advection, Jet.neg, logTestR_val, logTestI_val]
  ring

theorem conduction_quadrature (p : PointData E) :
    p.conduction p.wI.neg p.wR = p.testedFlux := by
  simp only [conduction, testedFlux, Jet.neg, inner_neg_right]
  ring

/-! Step 2. This is the exact residual before applying background Green. -/

theorem fractional_expansion (p : PointData E) (hT : p.T.val ≠ 0) :
    p.testedFlux =
      p.fractional + p.drift (p.θI.product p.wR) -
        p.drift (p.θR.product p.wI) := by
  have hi := Jet.fractional_product p.T p.θI p.wR p.κ hT
  have hr := Jet.fractional_product p.T p.θR p.wI p.κ hT
  unfold testedFlux fractional drift temperatureI temperatureR zR zI
  linear_combination hi - hr

/-! Step 3. Both real components contribute to the curvature correction. -/

theorem curvature_expansion (p : PointData E) (hT : p.T.val ≠ 0) :
    p.transformed =
      p.target -
        2 * (p.drift (p.wR.product p.wR) +
          p.drift (p.wI.product p.wI)) := by
  have hr := Jet.curvature_logTest p.T p.a p.uR p.κ hT
  have hi := Jet.curvature_logTest p.T p.a p.uI p.κ hT
  unfold transformed target speed drift zR zI logSlope wR wI
  linear_combination hr + hi

theorem speed_nonneg (p : PointData E) :
    0 ≤ p.speed :=
  add_nonneg (normSq_nonneg _) (normSq_nonneg _)

theorem thermal_nonneg (p : PointData E)
    (hT : 0 ≤ p.T.val) (hκ : 0 ≤ p.κ) :
    0 ≤ p.thermal :=
  mul_nonneg (mul_nonneg hκ hT)
    (add_nonneg (normSq_nonneg _) (normSq_nonneg _))

theorem transformed_nonneg (p : PointData E)
    (hT : 0 ≤ p.T.val) (hκ : 0 ≤ p.κ) :
    0 ≤ p.transformed :=
  mul_nonneg (mul_nonneg hκ (pow_nonneg hT 3))
    (add_nonneg (normSq_nonneg _) (normSq_nonneg _))

theorem target_nonneg (p : PointData E)
    (hT : 0 ≤ p.T.val) (hκ : 0 ≤ p.κ) :
    0 ≤ p.target :=
  mul_nonneg (mul_nonneg (mul_nonneg hκ hT) (sq_nonneg _))
    p.speed_nonneg

theorem axial_nonneg (p : PointData E) (hμ : 0 ≤ p.μ) :
    0 ≤ p.axial :=
  mul_nonneg hμ p.speed_nonneg

/--
The weighted quadratic form is a sum of two actual Hilbert squares.
The signs implement the imaginary part of the complex pairing.
-/
theorem weighted_quadratic (p : PointData E)
    (hT : 0 ≤ p.T.val) (hκ : 0 ≤ p.κ) (a b : ℝ) :
    0 ≤ a ^ 2 * p.thermal -
      (2 * a * b) * p.fractional + b ^ 2 * p.transformed := by
  have h := mul_nonneg (mul_nonneg hκ hT)
    (add_nonneg
      (normSq_nonneg
        (a • p.θI.grad - (b * p.T.val) • p.zR.grad))
      (normSq_nonneg
        (a • p.θR.grad + (b * p.T.val) • p.zI.grad)))
  simp only [normSq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right] at h
  rw [inner_flip p.zR.grad p.θI.grad,
    inner_flip p.zI.grad p.θR.grad] at h
  unfold thermal fractional transformed normSq
  convert h using 1
  ring

/-! The ideal-gas coefficient calculation from (H1) and (H4). -/

def soundSpeed (p : PointData E) (γ cp : ℝ) : ℝ :=
  Real.sqrt ((γ - 1) * cp * p.T.val)

def prandtl (p : PointData E) (cp : ℝ) : ℝ :=
  p.μ * cp / p.κ

/--
The finite expression for c at a nonzero logarithmic gradient.
Lower bounds below are imposed only where the gradient is nonzero.
-/
def coupling (p : PointData E) (ω γ cp : ℝ) : ℝ :=
  ω * Real.sqrt (p.prandtl cp * (γ - 1)) /
    (p.soundSpeed γ cp * |p.logSlope|)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem soundSpeed_pos (p : PointData E) {γ cp : ℝ}
    (hγ : 1 < γ) (hcp : 0 < cp) (hT : 0 < p.T.val) :
    0 < p.soundSpeed γ cp := by
  unfold soundSpeed
  exact Real.sqrt_pos.mpr
    (mul_pos (mul_pos (sub_pos.mpr hγ) hcp) hT)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem prandtl_pos (p : PointData E) {cp : ℝ}
    (hcp : 0 < cp) (hμ : 0 < p.μ) (hκ : 0 < p.κ) :
    0 < p.prandtl cp :=
  div_pos (mul_pos hμ hcp) hκ

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem transport_identity (p : PointData E) {γ cp : ℝ}
    (hγ : 1 < γ) (hcp : 0 < cp)
    (hT : 0 < p.T.val) (hκ : 0 < p.κ) :
    p.κ * p.T.val * (p.prandtl cp * (γ - 1)) =
      p.μ * (p.soundSpeed γ cp) ^ 2 := by
  have hx : 0 < (γ - 1) * cp * p.T.val :=
    mul_pos (mul_pos (sub_pos.mpr hγ) hcp) hT
  unfold soundSpeed prandtl
  rw [Real.sq_sqrt hx.le]
  field_simp [hκ.ne']

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The exact dimensional identity, with no normalization of μ or κ. -/
theorem coupling_identity (p : PointData E) {ω γ cp : ℝ}
    (hγ : 1 < γ) (hcp : 0 < cp)
    (hT : 0 < p.T.val) (hκ : 0 < p.κ) (hμ : 0 < p.μ)
    (hg : p.logSlope ≠ 0) :
    p.coupling ω γ cp ^ 2 *
        (p.κ * p.T.val * p.logSlope ^ 2) =
      ω ^ 2 * p.μ := by
  have hs : 0 < p.soundSpeed γ cp := p.soundSpeed_pos hγ hcp hT
  have hp : 0 < p.prandtl cp * (γ - 1) :=
    mul_pos (p.prandtl_pos hcp hμ hκ) (sub_pos.mpr hγ)
  unfold coupling
  rw [div_pow, mul_pow, Real.sq_sqrt hp.le, mul_pow, sq_abs,
    div_mul_eq_mul_div]
  apply (div_eq_iff
    (mul_ne_zero (pow_ne_zero 2 hs.ne') (pow_ne_zero 2 hg))).mpr
  calc
    _ = ω ^ 2 * p.logSlope ^ 2 *
        (p.κ * p.T.val * (p.prandtl cp * (γ - 1))) := by ring
    _ = _ := by
      rw [p.transport_identity hγ hcp hT hκ]
      ring

/-- A finite lower bound for the extended-valued coupling suffices. -/
theorem coefficient_bound (p : PointData E) {ω γ cp c : ℝ}
    (hγ : 1 < γ) (hcp : 0 < cp) (hc : 0 < c)
    (hT : 0 < p.T.val) (hκ : 0 < p.κ) (hμ : 0 < p.μ)
    (hlower : p.logSlope ≠ 0 → c ≤ p.coupling ω γ cp) :
    c ^ 2 * p.target ≤ ω ^ 2 * p.axial := by
  have hw : c ^ 2 * (p.κ * p.T.val * p.logSlope ^ 2) ≤
      ω ^ 2 * p.μ := by
    by_cases hg : p.logSlope = 0
    · simpa [hg] using mul_nonneg (sq_nonneg ω) hμ.le
    · have hc2 : c ^ 2 ≤ p.coupling ω γ cp ^ 2 := by
        simpa only [pow_two] using
          mul_self_le_mul_self hc.le (hlower hg)
      calc
        _ ≤ p.coupling ω γ cp ^ 2 *
            (p.κ * p.T.val * p.logSlope ^ 2) :=
          mul_le_mul_of_nonneg_right hc2
            (mul_nonneg (mul_nonneg hκ.le hT.le) (sq_nonneg _))
        _ = _ := p.coupling_identity hγ hcp hT hκ hμ hg
  unfold target axial
  calc
    _ = (c ^ 2 * (p.κ * p.T.val * p.logSlope ^ 2)) * p.speed := by
      ring
    _ ≤ (ω ^ 2 * p.μ) * p.speed :=
      mul_le_mul_of_nonneg_right hw p.speed_nonneg
    _ = _ := by ring

end PointData

/-!
The following integral Cauchy--Schwarz lemma uses positivity of the
two-variable quadratic form. Its pointwise hypothesis will be proved
by PointData.weighted_quadratic.
-/

section IntegralCauchy

theorem quadratic_discriminant {A B C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hq : ∀ a b : ℝ, 0 ≤ a ^ 2 * A - (2 * a * b) * B + b ^ 2 * C) :
    B ^ 2 ≤ A * C := by
  by_cases hp : 0 < A + C
  · have hprod : 0 ≤ (A + C) * (A * C - B ^ 2) := by
      linear_combination (hq B A) + (hq C B)
    by_contra! hbad
    have hn : A * C - B ^ 2 < 0 := sub_neg.mpr hbad
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hp hn)
  · have ha : A = 0 := by linarith
    have hc : C = 0 := by linarith
    have h₁ := hq 1 1
    have h₂ := hq 1 (-1)
    rw [ha, hc] at h₁ h₂
    have hb : B = 0 := by linarith
    simp [ha, hb, hc]

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}

theorem integral_cauchy_of_quadratic
    {A B C : Ω → ℝ}
    (iA : Integrable A m) (iB : Integrable B m) (iC : Integrable C m)
    (hA : ∀ᵐ x ∂m, 0 ≤ A x)
    (hC : ∀ᵐ x ∂m, 0 ≤ C x)
    (hq : ∀ᵐ x ∂m, ∀ a b : ℝ,
      0 ≤ a ^ 2 * A x - (2 * a * b) * B x + b ^ 2 * C x) :
    (∫ x, B x ∂m) ^ 2 ≤
      (∫ x, A x ∂m) * (∫ x, C x ∂m) := by
  apply quadratic_discriminant
    (integral_nonneg_of_ae hA) (integral_nonneg_of_ae hC)
  intro a b
  have ia : Integrable (fun x => a ^ 2 * A x) m :=
    iA.const_mul (a ^ 2)
  have ib : Integrable (fun x => (2 * a * b) * B x) m :=
    iB.const_mul (2 * a * b)
  have ic : Integrable (fun x => b ^ 2 * C x) m :=
    iC.const_mul (b ^ 2)
  have iab : Integrable
      (fun x => a ^ 2 * A x - (2 * a * b) * B x) m :=
    ia.sub ib
  have hi : 0 ≤ ∫ x,
      (a ^ 2 * A x - (2 * a * b) * B x + b ^ 2 * C x) ∂m := by
    apply integral_nonneg_of_ae
    filter_upwards [hq] with x hx
    exact hx a b
  rw [integral_add iab ic, integral_sub ia ib] at hi
  simp only [integral_const_mul] at hi
  exact hi

end IntegralCauchy

/-!
Weak fluid problem.

The scalar test predicate wall consists of H¹ tests with the velocity
wall condition and the required periodicity. The predicate productWall
allows the weaker regularity of products with zero trace.

The weak entropy equation is the restriction of the coupled thermal
equation to tests extended by zero in the solid. The test is arbitrary
in both real components. No boundary heat flux is prescribed here.
-/

section Fluid

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def drive (m : Measure Ω) (p : Ω → PointData E) : ℝ :=
  -(∫ x, (p x).entropyPair ∂m) / 2

def thermalLoss (m : Measure Ω) (p : Ω → PointData E) : ℝ :=
  (∫ x, (p x).thermal ∂m) / 2

def axialEnergy (m : Measure Ω) (p : Ω → PointData E) : ℝ :=
  ∫ x, (p x).axial ∂m

def transverseLoss (m : Measure Ω) (p : Ω → PointData E) : ℝ :=
  axialEnergy m p / 2

/--
The lower-bound property of c_min. At a zero logarithmic gradient the
extended coupling is infinite and imposes no finite restriction.
-/
def CouplingLower (m : Measure Ω) (p : Ω → PointData E)
    (ω γ cp c : ℝ) : Prop :=
  ∀ᵐ x ∂m, (p x).logSlope ≠ 0 → c ≤ (p x).coupling ω γ cp

/-- The real weak entropy equation for one arbitrary complex test r + i i'. -/
def EntropyEquation (m : Measure Ω) (p : Ω → PointData E)
    (ω cp : ℝ) (r i : Ω → Jet E) : Prop :=
  Integrable (fun x => (p x).rate (r x) (i x)) m ∧
  Integrable (fun x => (p x).advection cp (r x) (i x)) m ∧
  Integrable (fun x => (p x).conduction (r x) (i x)) m ∧
  ω * (∫ x, (p x).rate (r x) (i x) ∂m) +
      (∫ x, (p x).advection cp (r x) (i x) ∂m) =
    -(∫ x, (p x).conduction (r x) (i x) ∂m)

structure WeakFluid (m : Measure Ω) (p : Ω → PointData E)
    (ω cp : ℝ) where
  regular : (Ω → Jet E) → Prop
  wall : (Ω → Jet E) → Prop
  productWall : (Ω → Jet E) → Prop
  wall_regular : ∀ f, wall f → regular f
  wall_neg : ∀ f, wall f → wall (fun x => (f x).neg)
  wall_multiplier : ∀ f, wall f →
    wall (fun x => (p x).T.logTest (p x).a (f x))
  product_admissible : ∀ f g, regular f → wall g →
    productWall (fun x => (f x).product (g x))
  velocityR : wall (fun x => (p x).uR)
  velocityI : wall (fun x => (p x).uI)
  thetaR : regular (fun x => (p x).θR)
  thetaI : regular (fun x => (p x).θI)
  positive : ∀ᵐ x ∂m,
    0 < (p x).T.val ∧ 0 < (p x).κ ∧ 0 < (p x).μ
  entropy : ∀ r i, wall r → wall i → EntropyEquation m p ω cp r i
  intThermal : Integrable (fun x => (p x).thermal) m
  intFractional : Integrable (fun x => (p x).fractional) m
  intTransformed : Integrable (fun x => (p x).transformed) m
  intTarget : Integrable (fun x => (p x).target) m
  intAxial : Integrable (fun x => (p x).axial) m

namespace WeakFluid

variable {m : Measure Ω} {p : Ω → PointData E} {ω cp : ℝ}

/--
The generic zero-boundary weak Green formula for div(κ ∇T) = 0.

The stronger smoothness of the affine background permits product tests.
In a frozen cell or transverse section the integrand vanishes directly.
-/
def BackgroundGreen (d : WeakFluid m p ω cp) : Prop :=
  ∀ f, d.productWall f →
    Integrable (fun x => (p x).drift (f x)) m ∧
      (∫ x, (p x).drift (f x) ∂m) = 0

theorem backgroundGreen_of_frozen (d : WeakFluid m p ω cp)
    (hfrozen : ∀ᵐ x ∂m, (p x).T.grad = 0) :
    d.BackgroundGreen := by
  intro f _
  have heq : (fun x => (p x).drift (f x)) =ᵐ[m]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hfrozen] with x hx
    simp [PointData.drift, hx]
  have hz : Integrable (fun _ : Ω => (0 : ℝ)) m := by
    simp
  refine ⟨hz.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_zero]

theorem testR (d : WeakFluid m p ω cp) :
    d.wall (fun x => (p x).wR) :=
  d.wall_multiplier _ d.velocityR

theorem testI (d : WeakFluid m p ω cp) :
    d.wall (fun x => (p x).wI) :=
  d.wall_multiplier _ d.velocityI

theorem product_green (d : WeakFluid m p ω cp)
    (hgreen : d.BackgroundGreen)
    {f g : Ω → Jet E} (hf : d.regular f) (hg : d.wall g) :
    Integrable (fun x => (p x).drift ((f x).product (g x))) m ∧
      (∫ x, (p x).drift ((f x).product (g x)) ∂m) = 0 :=
  hgreen _ (d.product_admissible f g hf hg)

/--
Step 1. The quadrature test removes advection before integration.
The identity is written without frequency division.
-/
theorem advection_eliminated (d : WeakFluid m p ω cp) :
    2 * ω * drive m p = ∫ x, (p x).testedFlux ∂m := by
  have he := d.entropy
    (fun x => (p x).wI.neg) (fun x => (p x).wR)
    (d.wall_neg _ d.testI) d.testR
  obtain ⟨_, _, _, heq⟩ := he
  simp only [PointData.rate_quadrature, PointData.advection_quadrature,
    PointData.conduction_quadrature, integral_zero, add_zero] at heq
  unfold drive
  calc
    _ = -(ω * (∫ x, (p x).entropyPair ∂m)) := by ring
    _ = _ := by rw [heq, neg_neg]

/--
Step 2. The two residuals are the background Green pairings
with θI wR and θR wI.
-/
theorem fractional_ibp (d : WeakFluid m p ω cp)
    (hgreen : d.BackgroundGreen) :
    2 * ω * drive m p = ∫ x, (p x).fractional ∂m := by
  rw [d.advection_eliminated]
  obtain ⟨ii, ei⟩ := d.product_green hgreen d.thetaI d.testR
  obtain ⟨ir, er⟩ := d.product_green hgreen d.thetaR d.testI
  have isum : Integrable
      (fun x => (p x).fractional +
        (p x).drift ((p x).θI.product (p x).wR)) m :=
    d.intFractional.add ii
  calc
    _ = ∫ x, ((p x).fractional +
          (p x).drift ((p x).θI.product (p x).wR) -
          (p x).drift ((p x).θR.product (p x).wI)) ∂m := by
      apply integral_congr_ae
      filter_upwards [d.positive] with x hx
      exact (p x).fractional_expansion hx.1.ne'
    _ = _ := by
      rw [integral_sub isum ir, integral_add d.intFractional ii, ei, er]
      ring

theorem fractional_ibp_div (d : WeakFluid m p ω cp)
    (hgreen : d.BackgroundGreen) (hω : 0 < ω) :
    drive m p = (∫ x, (p x).fractional ∂m) / (2 * ω) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hω.ne')).mpr
  rw [mul_comm]
  exact d.fractional_ibp hgreen

/--
Step 3. The correction is the background Green pairing with
wR² + wI². Separating the two terms avoids any trace regularity
assumption on a heat flux.
-/
theorem curvature_integral (d : WeakFluid m p ω cp)
    (hgreen : d.BackgroundGreen) :
    (∫ x, (p x).transformed ∂m) =
      ∫ x, (p x).target ∂m := by
  obtain ⟨ir, er⟩ :=
    d.product_green hgreen (d.wall_regular _ d.testR) d.testR
  obtain ⟨ii, ei⟩ :=
    d.product_green hgreen (d.wall_regular _ d.testI) d.testI
  have isum : Integrable
      (fun x => (p x).drift ((p x).wR.product (p x).wR) +
        (p x).drift ((p x).wI.product (p x).wI)) m :=
    ir.add ii
  have itwo : Integrable
      (fun x => 2 * ((p x).drift ((p x).wR.product (p x).wR) +
        (p x).drift ((p x).wI.product (p x).wI))) m :=
    isum.const_mul 2
  calc
    _ = ∫ x, ((p x).target -
        2 * ((p x).drift ((p x).wR.product (p x).wR) +
          (p x).drift ((p x).wI.product (p x).wI))) ∂m := by
      apply integral_congr_ae
      filter_upwards [d.positive] with x hx
      exact (p x).curvature_expansion hx.1.ne'
    _ = _ := by
      rw [integral_sub d.intTarget itwo, integral_const_mul,
        integral_add ir ii, er, ei]
      ring

theorem thermalLoss_nonneg (d : WeakFluid m p ω cp) :
    0 ≤ thermalLoss m p := by
  unfold thermalLoss
  apply div_nonneg _ (by norm_num)
  apply integral_nonneg_of_ae
  filter_upwards [d.positive] with x hx
  exact (p x).thermal_nonneg hx.1.le hx.2.1.le

theorem axialEnergy_nonneg (d : WeakFluid m p ω cp) :
    0 ≤ axialEnergy m p := by
  unfold axialEnergy
  apply integral_nonneg_of_ae
  filter_upwards [d.positive] with x hx
  exact (p x).axial_nonneg hx.2.2.le

theorem target_integral_nonneg (d : WeakFluid m p ω cp) :
    0 ≤ ∫ x, (p x).target ∂m := by
  apply integral_nonneg_of_ae
  filter_upwards [d.positive] with x hx
  exact (p x).target_nonneg hx.1.le hx.2.1.le

/--
Cauchy--Schwarz on the exact fractional pairing, followed by
curvature cancellation. This is independent of the mechanical model.
-/
theorem cauchy_schwarz (d : WeakFluid m p ω cp)
    (hgreen : d.BackgroundGreen) :
    (2 * ω * drive m p) ^ 2 ≤
      (2 * thermalLoss m p) * (∫ x, (p x).target ∂m) := by
  have hthermal : 2 * thermalLoss m p = ∫ x, (p x).thermal ∂m := by
    unfold thermalLoss
    ring
  rw [d.fractional_ibp hgreen, hthermal, ← d.curvature_integral hgreen]
  apply integral_cauchy_of_quadratic
    d.intThermal d.intFractional d.intTransformed
  · filter_upwards [d.positive] with x hx
    exact (p x).thermal_nonneg hx.1.le hx.2.1.le
  · filter_upwards [d.positive] with x hx
    exact (p x).transformed_nonneg hx.1.le hx.2.1.le
  · filter_upwards [d.positive] with x hx
    exact (p x).weighted_quadratic hx.1.le hx.2.1.le

/-- Integration of the pointwise ideal-gas coefficient inequality. -/
theorem weighted_axial_bound (d : WeakFluid m p ω cp)
    {γ c : ℝ} (hγ : 1 < γ) (hcp : 0 < cp) (hc : 0 < c)
    (hlower : CouplingLower m p ω γ cp c) :
    c ^ 2 * (∫ x, (p x).target ∂m) ≤
      ω ^ 2 * axialEnergy m p := by
  unfold axialEnergy
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae
    (d.intTarget.const_mul (c ^ 2)) (d.intAxial.const_mul (ω ^ 2))
  filter_upwards [d.positive, hlower] with x hx hl
  exact (p x).coefficient_bound hγ hcp hc hx.1 hx.2.1 hx.2.2 hl

end WeakFluid

end Fluid

/-!
Step 4. Weak compressible Korn identity.

V is the scalar velocity space with no-slip trace and the appropriate
periodicity. H is its realified complex L² space. S is a smooth test core.

The input green differentiates the first argument weakly against one
derivative of a smooth test. The input dense requires convergence of
first derivatives against arbitrary fixed L² vectors. Strong H¹ density
implies this property. Second derivatives are used only on S.
-/

abbrev Axis := Fin 3

structure WeakPartials (V H S : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  value : V → H
  d : Axis → V → H
  testD : Axis → S → H
  testDD : Axis → Axis → S → H
  green : ∀ (i j : Axis) (f : V) (φ : S),
    ⟪d i f, testD j φ⟫ =
      -⟪value f, testDD i j φ⟫
  commute : ∀ (i j : Axis) (φ : S),
    testDD i j φ = testDD j i φ
  dense : ∀ g : V, ∃ φ : ℕ → S, ∀ (i : Axis) (h : H),
    Tendsto (fun n => ⟪h, testD i (φ n)⟫)
      atTop (𝓝 (⟪h, d i g⟫))

namespace WeakPartials

variable {V H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exchange of the two derivative indices against a smooth test. -/
theorem exchange_test (D : WeakPartials V H S)
    (i j : Axis) (f : V) (φ : S) :
    ⟪D.d j f, D.testD i φ⟫ =
      ⟪D.d i f, D.testD j φ⟫ := by
  rw [D.green j i f φ, D.green i j f φ, D.commute j i φ]

/--
The integrated mixed-derivative identity for two H¹ fields.
No mixed second derivative of either field is assumed to lie in L².
-/
theorem exchange (D : WeakPartials V H S)
    (i j : Axis) (f g : V) :
    ⟪D.d j f, D.d i g⟫ =
      ⟪D.d i f, D.d j g⟫ := by
  obtain ⟨φ, hφ⟩ := D.dense g
  have heq :
      (fun n => ⟪D.d j f, D.testD i (φ n)⟫) =
        (fun n => ⟪D.d i f, D.testD j (φ n)⟫) := by
    funext n
    exact D.exchange_test i j f (φ n)
  have h := hφ i (D.d j f)
  rw [heq] at h
  exact tendsto_nhds_unique h (hφ j (D.d i f))

def rowEnergy (D : WeakPartials V H S) (v : V) : ℝ :=
  ∑ j : Axis, normSq (D.d j v)

def gradientEnergy (D : WeakPartials V H S) (u : Axis → V) : ℝ :=
  ∑ i : Axis, D.rowEnergy (u i)

def divergence (D : WeakPartials V H S) (u : Axis → V) : H :=
  ∑ i : Axis, D.d i (u i)

def strainEnergy (D : WeakPartials V H S) (u : Axis → V) : ℝ :=
  ∑ i : Axis, ∑ j : Axis,
    normSq ((1 / 2 : ℝ) • (D.d j (u i) + D.d i (u j)))

theorem rowEnergy_nonneg (D : WeakPartials V H S) (v : V) :
    0 ≤ D.rowEnergy v := by
  unfold rowEnergy
  exact Finset.sum_nonneg fun _ _ => normSq_nonneg _

theorem gradientEnergy_nonneg (D : WeakPartials V H S)
    (u : Axis → V) :
    0 ≤ D.gradientEnergy u := by
  unfold gradientEnergy
  exact Finset.sum_nonneg fun _ _ => D.rowEnergy_nonneg _

theorem rowEnergy_le_gradientEnergy (D : WeakPartials V H S)
    (u : Axis → V) (i : Axis) :
    D.rowEnergy (u i) ≤ D.gradientEnergy u := by
  unfold gradientEnergy
  exact Finset.single_le_sum
    (f := fun j : Axis => D.rowEnergy (u j))
    (fun j _ => D.rowEnergy_nonneg (u j)) (Finset.mem_univ i)

/-- The cross term in the squared symmetric gradient. -/
theorem cross_sum (D : WeakPartials V H S) (u : Axis → V) :
    (∑ i : Axis, ∑ j : Axis,
      ⟪D.d j (u i), D.d i (u j)⟫) =
      normSq (D.divergence u) := by
  unfold normSq divergence
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact D.exchange i j (u i) (u j)

/--
The exact compressible Korn identity
2 ‖D(u)‖² = ‖∇u‖² + ‖div u‖².
-/
theorem korn_identity (D : WeakPartials V H S) (u : Axis → V) :
    2 * D.strainEnergy u =
      D.gradientEnergy u + normSq (D.divergence u) := by
  let A : Axis → Axis → ℝ := fun i j => normSq (D.d j (u i))
  have htranspose :
      (∑ i : Axis, ∑ j : Axis, A j i) =
        ∑ i : Axis, ∑ j : Axis, A i j := by
    rw [Finset.sum_comm]
  have hA : (∑ i : Axis, ∑ j : Axis, A i j) = D.gradientEnergy u := by
    rfl
  calc
    2 * D.strainEnergy u =
        ∑ i : Axis, ∑ j : Axis,
          ((1 / 2 : ℝ) * A i j + (1 / 2 : ℝ) * A j i +
            ⟪D.d j (u i), D.d i (u j)⟫) := by
      simp only [strainEnergy, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact twice_symmetrized_normSq (D.d j (u i)) (D.d i (u j))
    _ = D.gradientEnergy u + normSq (D.divergence u) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [htranspose, hA, D.cross_sum u]
      ring

/--
The orthonormal coordinates have been rotated so that axis 0 is the
background gradient direction. The quotient convention includes a
vanishing axial gradient.
-/
def tortuosity (D : WeakPartials V H S) (u : Axis → V) : ℝ :=
  if D.rowEnergy (u 0) = 0 then 1
  else D.gradientEnergy u / D.rowEnergy (u 0)

theorem tortuosity_ge_one (D : WeakPartials V H S) (u : Axis → V) :
    1 ≤ D.tortuosity u := by
  unfold tortuosity
  split
  · exact le_rfl
  · rename_i h
    have hp : 0 < D.rowEnergy (u 0) :=
      lt_of_le_of_ne (D.rowEnergy_nonneg _) (Ne.symm h)
    apply (le_div_iff₀ hp).mpr
    rw [one_mul]
    exact D.rowEnergy_le_gradientEnergy u 0

theorem tortuosity_mul_row_le (D : WeakPartials V H S)
    (u : Axis → V) :
    D.tortuosity u * D.rowEnergy (u 0) ≤ D.gradientEnergy u := by
  unfold tortuosity
  split
  · rename_i h
    rw [h, mul_zero]
    exact D.gradientEnergy_nonneg u
  · rename_i h
    rw [div_mul_cancel₀ _ h]

theorem tortuosity_mul_row_eq (D : WeakPartials V H S)
    (u : Axis → V) (h : D.rowEnergy (u 0) ≠ 0) :
    D.tortuosity u * D.rowEnergy (u 0) = D.gradientEnergy u := by
  rw [tortuosity, ite_eq_right h, div_mul_cancel₀ _ h]

/--
Z is multiplication by √ζ in the realified L² space.
This permits spatially varying nonnegative bulk viscosity.

The definition is the original stress dissipation
μ ‖D(u)‖² + (‖√ζ div u‖² - (2μ/3) ‖div u‖²)/2.
-/
def viscousLoss (D : WeakPartials V H S) (u : Axis → V)
    (μ : ℝ) (Z : H →ₗ[ℝ] H) : ℝ :=
  μ / 2 * (2 * D.strainEnergy u) +
    (normSq (Z (D.divergence u)) -
      (2 * μ / 3) * normSq (D.divergence u)) / 2

/-- The full positive remainder in the compressible Korn formula. -/
theorem viscous_identity (D : WeakPartials V H S) (u : Axis → V)
    (μ : ℝ) (Z : H →ₗ[ℝ] H) :
    D.viscousLoss u μ Z =
      μ / 2 * D.gradientEnergy u +
        (normSq (Z (D.divergence u)) +
          μ / 3 * normSq (D.divergence u)) / 2 := by
  unfold viscousLoss
  rw [D.korn_identity u]
  ring

theorem viscous_nonneg (D : WeakPartials V H S) (u : Axis → V)
    {μ : ℝ} (hμ : 0 ≤ μ) (Z : H →ₗ[ℝ] H) :
    0 ≤ D.viscousLoss u μ Z := by
  rw [D.viscous_identity]
  exact add_nonneg
    (mul_nonneg (div_nonneg hμ (by norm_num)) (D.gradientEnergy_nonneg u))
    (div_nonneg
      (add_nonneg (normSq_nonneg _)
        (mul_nonneg (div_nonneg hμ (by norm_num)) (normSq_nonneg _)))
      (by norm_num))

/-- The lower bound retaining the strictly positive shear remainder. -/
theorem korn_lower_with_divergence (D : WeakPartials V H S)
    (u : Axis → V) {μ : ℝ} (hμ : 0 ≤ μ) (Z : H →ₗ[ℝ] H) :
    D.tortuosity u / 2 * (μ * D.rowEnergy (u 0)) +
        μ / 6 * normSq (D.divergence u) ≤
      D.viscousLoss u μ Z := by
  rw [D.viscous_identity]
  have hgrad := mul_le_mul_of_nonneg_left (D.tortuosity_mul_row_le u) hμ
  have hbulk := normSq_nonneg (Z (D.divergence u))
  linear_combination hgrad / 2 + hbulk / 2

/-- Equation (korn) in the paper. -/
theorem korn_lower (D : WeakPartials V H S) (u : Axis → V)
    {μ : ℝ} (hμ : 0 ≤ μ) (Z : H →ₗ[ℝ] H) :
    D.tortuosity u / 2 * (μ * D.rowEnergy (u 0)) ≤
      D.viscousLoss u μ Z := by
  have h := D.korn_lower_with_divergence u hμ Z
  have hr : 0 ≤ μ / 6 * normSq (D.divergence u) :=
    mul_nonneg (div_nonneg hμ (by norm_num)) (normSq_nonneg _)
  exact (le_add_of_nonneg_right hr).trans h

/-- Equality in the Korn bound forces zero divergence when μ is positive. -/
theorem divergence_eq_zero_of_korn_eq (D : WeakPartials V H S)
    (u : Axis → V) {μ : ℝ} (hμ : 0 < μ) (Z : H →ₗ[ℝ] H)
    (heq : D.viscousLoss u μ Z =
      D.tortuosity u / 2 * (μ * D.rowEnergy (u 0))) :
    D.divergence u = 0 := by
  have h := D.korn_lower_with_divergence u hμ.le Z
  rw [heq] at h
  have hle : μ / 6 * normSq (D.divergence u) ≤ 0 := by
    linarith
  apply (normSq_eq_zero_iff _).mp
  apply le_antisymm _ (normSq_nonneg _)
  by_contra! hp
  exact (not_lt_of_ge hle) (mul_pos (div_pos hμ (by norm_num)) hp)

end WeakPartials

/-!
The bridge between scalar Sobolev representatives and the Hilbert
formulation of the velocity gradient is an L² isometry for every
scalar velocity field. It contains no estimate on the strain or drive.
-/

section Realization

variable {Ω V H S : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure VelocityRealization (m : Measure Ω) (D : WeakPartials V H S)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  realPart : V → Ω → Jet E
  imagPart : V → Ω → Jet E
  integrable : ∀ v : V,
    Integrable (fun x =>
      normSq (realPart v x).grad + normSq (imagPart v x).grad) m
  isometry : ∀ v : V,
    (∫ x, (normSq (realPart v x).grad +
      normSq (imagPart v x).grad) ∂m) = D.rowEnergy v

namespace VelocityRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : Measure Ω} {D : WeakPartials V H S}

/-- The axial scalar data are the first velocity component in rotated axes. -/
def Aligned (R : VelocityRealization m D E)
    (p : Ω → PointData E) (u : Axis → V) : Prop :=
  ∀ᵐ x ∂m, (p x).uR = R.realPart (u 0) x ∧
    (p x).uI = R.imagPart (u 0) x

theorem axialEnergy_eq (R : VelocityRealization m D E)
    {p : Ω → PointData E} {u : Axis → V} {μ : ℝ}
    (halign : R.Aligned p u)
    (hconst : ∀ᵐ x ∂m, (p x).μ = μ) :
    axialEnergy m p = μ * D.rowEnergy (u 0) := by
  unfold axialEnergy
  calc
    _ = ∫ x, μ * (normSq (R.realPart (u 0) x).grad +
        normSq (R.imagPart (u 0) x).grad) ∂m := by
      apply integral_congr_ae
      filter_upwards [halign, hconst] with x hx hm
      unfold PointData.axial PointData.speed
      rw [hm, hx.1, hx.2]
    _ = _ := by
      rw [integral_const_mul, R.isometry]

theorem korn_integral (R : VelocityRealization m D E)
    {p : Ω → PointData E} {u : Axis → V} {μ : ℝ}
    (halign : R.Aligned p u)
    (hconst : ∀ᵐ x ∂m, (p x).μ = μ)
    (hμ : 0 ≤ μ) (Z : H →ₗ[ℝ] H) :
    D.tortuosity u / 2 * axialEnergy m p ≤
      D.viscousLoss u μ Z := by
  rw [R.axialEnergy_eq halign hconst]
  exact D.korn_lower u hμ Z

end VelocityRealization

end Realization

/-!
Scalar assembly. The two square-root estimates are proved from the
squared estimate and the ordinary arithmetic--geometric mean inequality.
-/

section Assembly

structure DriveBound (Q K V τ c : ℝ) : Prop where
  tau_ge_one : 1 ≤ τ
  thermal_nonneg : 0 ≤ K
  viscous_nonneg : 0 ≤ V
  squared : c ^ 2 * τ * Q ^ 2 ≤ K * V
  geometric : |Q| ≤ 1 / (c * Real.sqrt τ) * Real.sqrt (K * V)
  arithmetic :
    1 / (c * Real.sqrt τ) * Real.sqrt (K * V) ≤
      1 / (2 * c * Real.sqrt τ) * (K + V)

theorem DriveBound.sum_bound {Q K V τ c : ℝ}
    (h : DriveBound Q K V τ c) :
    |Q| ≤ 1 / (2 * c * Real.sqrt τ) * (K + V) :=
  h.geometric.trans h.arithmetic

theorem compare_squares {x y : ℝ} (hy : 0 ≤ y)
    (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra! hxy
  have hpos : 0 < x + y :=
    add_pos_of_pos_of_nonneg (lt_of_le_of_lt hy hxy) hy
  have hp := mul_pos (sub_pos.mpr hxy) hpos
  nlinarith only [hp, h]

theorem sqrt_product_le_mean {K V : ℝ} (hK : 0 ≤ K) (hV : 0 ≤ V) :
    Real.sqrt (K * V) ≤ (K + V) / 2 := by
  apply compare_squares (div_nonneg (add_nonneg hK hV) (by norm_num))
  rw [Real.sq_sqrt (mul_nonneg hK hV)]
  nlinarith only [sq_nonneg (K - V)]

theorem drive_bound_of_square {Q K V τ c : ℝ}
    (hc : 0 < c) (hτ : 1 ≤ τ) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hsq : c ^ 2 * τ * Q ^ 2 ≤ K * V) :
    DriveBound Q K V τ c := by
  have ht : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hd : 0 < c * Real.sqrt τ := mul_pos hc hr
  have hs : (|Q| * (c * Real.sqrt τ)) ^ 2 ≤
      (Real.sqrt (K * V)) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg hK hV), mul_pow, sq_abs,
      mul_pow, Real.sq_sqrt ht.le]
    calc
      _ = c ^ 2 * τ * Q ^ 2 := by ring
      _ ≤ _ := hsq
  have hg : |Q| * (c * Real.sqrt τ) ≤ Real.sqrt (K * V) :=
    compare_squares (Real.sqrt_nonneg _) hs
  refine ⟨hτ, hK, hV, hsq, ?_, ?_⟩
  · calc
      |Q| ≤ Real.sqrt (K * V) / (c * Real.sqrt τ) :=
        (le_div_iff₀ hd).mpr hg
      _ = _ := by ring
  · calc
      _ ≤ 1 / (c * Real.sqrt τ) * ((K + V) / 2) :=
        mul_le_mul_of_nonneg_left (sqrt_product_le_mean hK hV)
          (div_nonneg zero_le_one hd.le)
      _ = _ := by
        field_simp [hc.ne', hr.ne']

/--
The three inputs to this algebraic lemma will be supplied respectively
by the proved integral Cauchy--Schwarz inequality, the proved local
coefficient bound, and the mechanical dissipation formula.
-/
theorem assemble_drive_bound {Q K V L A ω τ c : ℝ}
    (hω : 0 < ω) (hc : 0 < c) (hτ : 1 ≤ τ)
    (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hcs : (2 * ω * Q) ^ 2 ≤ (2 * K) * L)
    (hweight : c ^ 2 * L ≤ ω ^ 2 * A)
    (hmech : τ / 2 * A ≤ V) :
    DriveBound Q K V τ c := by
  have ht : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  have hV : 0 ≤ V :=
    (mul_nonneg (div_nonneg ht.le (by norm_num)) hA).trans hmech
  have hscaled :
      (4 * ω ^ 2) * (c ^ 2 * τ * Q ^ 2) ≤
        (4 * ω ^ 2) * (K * V) := by
    calc
      _ = (c ^ 2 * τ) * (2 * ω * Q) ^ 2 := by ring
      _ ≤ (c ^ 2 * τ) * ((2 * K) * L) :=
        mul_le_mul_of_nonneg_left hcs
          (mul_nonneg (sq_nonneg _) ht.le)
      _ = (2 * K * τ) * (c ^ 2 * L) := by ring
      _ ≤ (2 * K * τ) * (ω ^ 2 * A) :=
        mul_le_mul_of_nonneg_left hweight
          (mul_nonneg (mul_nonneg (by norm_num) hK) ht.le)
      _ = (4 * ω ^ 2 * K) * (τ / 2 * A) := by ring
      _ ≤ (4 * ω ^ 2 * K) * V :=
        mul_le_mul_of_nonneg_left hmech
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hK)
      _ = _ := by ring
  have hs : c ^ 2 * τ * Q ^ 2 ≤ K * V := by
    have hpos : 0 < 4 * ω ^ 2 :=
      mul_pos (by norm_num) (pow_pos hω 2)
    by_contra! hbad
    exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left hbad hpos)
  exact drive_bound_of_square hc hτ hK hV hs

end Assembly

/-!
The final entry points require no drive, curvature, Cauchy--Schwarz,
or Korn estimate as a hypothesis.

The parameter c may be instantiated with c_min once the essential
infimum lower-bound property and its positivity have been supplied.
-/

section MainTheorems

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : Measure Ω} {p : Ω → PointData E}
  {ω γ cp c : ℝ}

/--
Case (B). The transverse background derivative vanishes.
Neither μ nor κ is required to be constant in the integration variables.
-/
theorem drive_dissipation_transverse
    (d : WeakFluid m p ω cp)
    (hfrozen : ∀ᵐ x ∂m, (p x).T.grad = 0)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp) (hc : 0 < c)
    (hlower : CouplingLower m p ω γ cp c) :
    DriveBound (drive m p) (thermalLoss m p)
      (transverseLoss m p) 1 c := by
  have hgreen := d.backgroundGreen_of_frozen hfrozen
  have hcs := d.cauchy_schwarz hgreen
  have hw := d.weighted_axial_bound hγ hcp hc hlower
  have hmech : (1 : ℝ) / 2 * axialEnergy m p ≤ transverseLoss m p := by
    unfold transverseLoss
    exact le_of_eq (by ring)
  exact assemble_drive_bound hω hc le_rfl
    d.thermalLoss_nonneg d.axialEnergy_nonneg hcs hw hmech

variable {V H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : WeakPartials V H S} {u : Axis → V} {μ : ℝ}

/--
Case (A1), and the periodic version of (A2) with the indicated background
Green formula. The scalar velocity representatives are tied to the first
row of the full 3D gradient by the L² realization.
-/
theorem drive_dissipation_3d
    (d : WeakFluid m p ω cp)
    (hgreen : d.BackgroundGreen)
    (R : VelocityRealization m D E)
    (halign : R.Aligned p u)
    (hconst : ∀ᵐ x ∂m, (p x).μ = μ)
    (hμ : 0 < μ) (Z : H →ₗ[ℝ] H)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp) (hc : 0 < c)
    (hlower : CouplingLower m p ω γ cp c) :
    DriveBound (drive m p) (thermalLoss m p)
      (D.viscousLoss u μ Z) (D.tortuosity u) c := by
  have hcs := d.cauchy_schwarz hgreen
  have hw := d.weighted_axial_bound hγ hcp hc hlower
  have hk := R.korn_integral halign hconst hμ.le Z
  exact assemble_drive_bound hω hc (D.tortuosity_ge_one u)
    d.thermalLoss_nonneg d.axialEnergy_nonneg hcs hw hk

/-- Case (A2) with locally frozen temperature in the cell derivatives. -/
theorem drive_dissipation_frozen_cell
    (d : WeakFluid m p ω cp)
    (hfrozen : ∀ᵐ x ∂m, (p x).T.grad = 0)
    (R : VelocityRealization m D E)
    (halign : R.Aligned p u)
    (hconst : ∀ᵐ x ∂m, (p x).μ = μ)
    (hμ : 0 < μ) (Z : H →ₗ[ℝ] H)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp) (hc : 0 < c)
    (hlower : CouplingLower m p ω γ cp c) :
    DriveBound (drive m p) (thermalLoss m p)
      (D.viscousLoss u μ Z) (D.tortuosity u) c :=
  drive_dissipation_3d d (d.backgroundGreen_of_frozen hfrozen)
    R halign hconst hμ Z hω hγ hcp hc hlower

/-- The two inequalities in the displayed drive--dissipation bound. -/
theorem drive_dissipation_inequalities_3d
    (d : WeakFluid m p ω cp)
    (hgreen : d.BackgroundGreen)
    (R : VelocityRealization m D E)
    (halign : R.Aligned p u)
    (hconst : ∀ᵐ x ∂m, (p x).μ = μ)
    (hμ : 0 < μ) (Z : H →ₗ[ℝ] H)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp) (hc : 0 < c)
    (hlower : CouplingLower m p ω γ cp c) :
    |drive m p| ≤
        1 / (c * Real.sqrt (D.tortuosity u)) *
          Real.sqrt (thermalLoss m p * D.viscousLoss u μ Z) ∧
      1 / (c * Real.sqrt (D.tortuosity u)) *
          Real.sqrt (thermalLoss m p * D.viscousLoss u μ Z) ≤
        1 / (2 * c * Real.sqrt (D.tortuosity u)) *
          (thermalLoss m p + D.viscousLoss u μ Z) := by
  have h := drive_dissipation_3d d hgreen R halign hconst hμ Z
    hω hγ hcp hc hlower
  exact ⟨h.geometric, h.arithmetic⟩

end MainTheorems

end Thermoviscous.Korn
