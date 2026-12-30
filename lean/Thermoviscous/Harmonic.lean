-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis
@[expose] public section
noncomputable section
namespace Thermoviscous.Harmonic

open scoped ComplexConjugate

/-!
Theorem 7.1, Step 1.

`V` is the complex periodic temperature test space, including constants.
`G` carries the conductivity-weighted gradient inner product and `M` the
capacity-weighted temperature inner product. Mathlib's complex inner product
is linear in its second argument.

The analytic inputs are the weak cell equation, the Darcy weak divergence
identity, the phase integral and energy formulas, ordinary periodic Poincaré,
and the two weak Poisson problems. The latter can alternatively be obtained
from continuous loads on the complete gradient space by `weakPoisson_of_dual`.

The realization of these spaces on the physical torus, the Sobolev estimates
giving continuity of the loads, and homogenization are outside this module.
-/

set_option maxHeartbeats 800000

namespace Auxiliary

theorem le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  by_contra! hba
  have hp : 0 < (a - b) * (a + b) :=
    mul_pos (sub_pos.mpr hba)
      (add_pos_of_pos_of_nonneg (hb.trans_lt hba) hb)
  nlinarith only [h, hp]

theorem eq_of_sq_eq_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  exact le_antisymm (le_of_sq_le_sq hb h.le)
    (le_of_sq_le_sq ha h.symm.le)

theorem sqrt_mul_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  apply le_of_sq_le_sq (by positivity)
  rw [Real.sq_sqrt (mul_nonneg ha hb)]
  nlinarith only [sq_nonneg (a - b)]

theorem max_one_div {a b : ℝ} (ha : 0 < a) :
    max 1 (b / a) = max a b / a := by
  rcases le_total a b with h | h
  · have hd : 1 ≤ b / a := (le_div_iff₀ ha).2 (by simpa using h)
    rw [max_eq_right hd, max_eq_right h]
  · have hd : b / a ≤ 1 := (div_le_iff₀ ha).2 (by simpa using h)
    rw [max_eq_left hd, max_eq_left h, div_self ha.ne']

theorem min_one_div {a b : ℝ} (ha : 0 < a) :
    min 1 (b / a) = min a b / a := by
  rcases le_total a b with h | h
  · have hd : 1 ≤ b / a := (le_div_iff₀ ha).2 (by simpa using h)
    rw [min_eq_left hd, min_eq_left h, div_self ha.ne']
  · have hd : b / a ≤ 1 := (div_le_iff₀ ha).2 (by simpa using h)
    rw [min_eq_right hd, min_eq_right h]

theorem re_real_mul (a : ℝ) (z : ℂ) :
    ((a : ℂ) * z).re = a * z.re := by
  simp [Complex.mul_re]

theorem re_conj_mul_comm (u p : ℂ) :
    (conj u * p).re = (conj p * u).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem im_real_mul_conj_self (a : ℝ) (u : ℂ) :
    ((a : ℂ) * (conj u * u)).im = 0 := by
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem re_drive_split (p u m r : ℂ) (a : ℝ) :
    (conj u * (p - (a : ℂ) * (m + r))).re =
      (conj u * (p - (a : ℂ) * m)).re - a * (conj u * r).re := by
  rw [show conj u * (p - (a : ℂ) * (m + r)) =
      conj u * (p - (a : ℂ) * m) - (a : ℂ) * (conj u * r) by ring]
  rw [Complex.sub_re, re_real_mul]

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem inner_reverse (x y : E) :
    inner ℂ x y = conj (inner ℂ y x) := by
  rw [inner_conj_symm]

theorem inner_diag (x : E) :
    inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

theorem norm_sub_sq_complex (x y : E) :
    ‖x - y‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * (inner ℂ x y).re + ‖y‖ ^ 2 := by
  have h :
      inner ℂ (x - y) (x - y) =
        (inner ℂ x x - inner ℂ x y) -
          (conj (inner ℂ x y) - inner ℂ y y) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_reverse y x]
  have hr := congrArg Complex.re h
  simp only [inner_diag, Complex.ofReal_re, Complex.sub_re,
    Complex.conj_re] at hr
  linarith only [hr]

theorem norm_sq_le_norm_sub_sq_of_orthogonal (x y : E)
    (h : inner ℂ x y = 0) :
    ‖x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [norm_sub_sq_complex, h, Complex.zero_re, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem inner_bound_of_sq_bounds {x y : E} {a b τ : ℝ}
    (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ‖x‖ ^ 2 ≤ τ * a ^ 2)
    (hy : ‖y‖ ^ 2 ≤ τ * b ^ 2) :
    ‖inner ℂ x y‖ ≤ τ * a * b := by
  have hcs : ‖inner ℂ x y‖ ≤ ‖x‖ * ‖y‖ :=
    norm_inner_le_norm _ _
  refine hcs.trans ?_
  apply le_of_sq_le_sq (by positivity)
  calc
    (‖x‖ * ‖y‖) ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring
    _ ≤ (τ * a ^ 2) * (τ * b ^ 2) :=
      mul_le_mul hx hy (sq_nonneg _) (mul_nonneg hτ (sq_nonneg _))
    _ = (τ * a * b) ^ 2 := by ring

end InnerProduct

end Auxiliary

/-- `cf` and `cs` are volumetric heat capacities.
`k0` and `kt` denote the Darcy and thermal permeabilities, respectively.
The logarithmic background gradient `g` is signed. -/
structure Parameters where
  Vf : ℝ
  Vs : ℝ
  cf : ℝ
  cs : ℝ
  kf : ℝ
  ks : ℝ
  k0 : ℝ
  kt : ℝ
  mu : ℝ
  T0 : ℝ
  omega : ℝ
  period : ℝ
  g : ℝ
  Vf_pos : 0 < Vf
  Vs_pos : 0 < Vs
  cf_pos : 0 < cf
  cs_pos : 0 < cs
  kf_pos : 0 < kf
  ks_pos : 0 < ks
  k0_pos : 0 < k0
  kt_pos : 0 < kt
  mu_pos : 0 < mu
  T0_pos : 0 < T0
  omega_pos : 0 < omega
  period_pos : 0 < period

namespace Parameters

variable (P : Parameters)

def volume : ℝ := P.Vf + P.Vs

def phi : ℝ := P.Vf / P.volume

def Cf : ℝ := P.cf * P.Vf

def Cs : ℝ := P.cs * P.Vs

def total : ℝ := P.Cf + P.Cs

def chi : ℝ := P.Cs / P.total

def K : ℝ := P.cf * P.T0 * P.g * P.volume

def alpha : ℝ := P.kf / P.cf

def gap : ℝ := (2 * Real.pi / P.period) ^ 2

def tau : ℝ :=
  max P.cf P.cs / (min P.kf P.ks * P.gap)

def xConj : ℝ := P.omega * P.tau

def xR : ℝ := P.omega * P.kt / (P.phi * P.alpha)

def Rf : ℝ := P.kt / (P.phi * P.kf * P.Vf)

/-- The reciprocal coupling invariant from (H1) and (H4).
This expression also gives zero at zero background gradient. -/
def invC : ℝ :=
  Real.sqrt (P.kf * P.T0 * P.g ^ 2 / (P.mu * P.omega ^ 2))

def coupling (cp gamma : ℝ) : ℝ :=
  P.omega / (Real.sqrt ((gamma - 1) * cp * P.T0) * |P.g|) *
    Real.sqrt (P.mu * cp / P.kf * (gamma - 1))

def iw : ℂ := Complex.I * (P.omega : ℂ)

def pressureLoad (p : ℂ) : ℂ := P.iw * (P.Vf : ℂ) * p

def wallHeat (p u : ℂ) : ℂ :=
  (P.chi : ℂ) * (P.pressureLoad p - (P.K : ℂ) * u)

def viscous (u : ℂ) : ℝ :=
  P.mu * P.volume / (2 * P.k0) * ‖u‖ ^ 2

def baseDrive (p u : ℂ) : ℝ :=
  P.g * P.volume / 2 * (P.chi * (conj p * u).re)

/-- Dimensional coefficient multiplying the norm of the representer mismatch. -/
def driveScale : ℝ :=
  Real.sqrt (P.k0 / (P.mu * P.T0 * P.volume)) * |P.K|

/-- The paper's dimensionless remainder for mismatch norm `r`. -/
def epsilonRem (r : ℝ) : ℝ :=
  P.xR * P.invC * Real.sqrt (P.k0 / P.kt) * r / Real.sqrt P.Rf

theorem volume_pos : 0 < P.volume :=
  add_pos P.Vf_pos P.Vs_pos

theorem phi_pos : 0 < P.phi :=
  div_pos P.Vf_pos P.volume_pos

theorem Cf_pos : 0 < P.Cf :=
  mul_pos P.cf_pos P.Vf_pos

theorem Cs_pos : 0 < P.Cs :=
  mul_pos P.cs_pos P.Vs_pos

theorem total_pos : 0 < P.total :=
  add_pos P.Cf_pos P.Cs_pos

theorem total_ne : (P.total : ℂ) ≠ 0 := by
  exact_mod_cast P.total_pos.ne'

theorem total_cast :
    (P.total : ℂ) = (P.Cf : ℂ) + (P.Cs : ℂ) := by
  unfold total
  rw [Complex.ofReal_add]

theorem volume_k0_ne :
    ((P.volume * P.k0 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (mul_pos P.volume_pos P.k0_pos).ne'

theorem chi_pos : 0 < P.chi :=
  div_pos P.Cs_pos P.total_pos

theorem chi_lt_one : P.chi < 1 := by
  unfold chi
  apply (div_lt_iff₀ P.total_pos).2
  rw [one_mul, total]
  exact lt_add_of_pos_left _ P.Cf_pos

theorem chi_mul_total :
    (P.chi : ℂ) * (P.total : ℂ) = (P.Cs : ℂ) := by
  unfold chi
  rw [Complex.ofReal_div, div_mul_cancel₀ _ P.total_ne]

theorem alpha_pos : 0 < P.alpha :=
  div_pos P.kf_pos P.cf_pos

theorem gap_pos : 0 < P.gap := by
  have hp := P.period_pos
  have hpi := Real.pi_pos
  unfold gap
  positivity

theorem maxCapacity_pos : 0 < max P.cf P.cs :=
  P.cf_pos.trans_le (le_max_left _ _)

theorem minConductivity_pos : 0 < min P.kf P.ks :=
  lt_min P.kf_pos P.ks_pos

theorem tau_pos : 0 < P.tau :=
  div_pos P.maxCapacity_pos (mul_pos P.minConductivity_pos P.gap_pos)

theorem xConj_pos : 0 < P.xConj :=
  mul_pos P.omega_pos P.tau_pos

theorem xR_pos : 0 < P.xR :=
  div_pos (mul_pos P.omega_pos P.kt_pos) (mul_pos P.phi_pos P.alpha_pos)

theorem Rf_pos : 0 < P.Rf :=
  div_pos P.kt_pos (mul_pos (mul_pos P.phi_pos P.kf_pos) P.Vf_pos)

theorem invC_nonneg : 0 ≤ P.invC :=
  Real.sqrt_nonneg _

theorem driveScale_nonneg : 0 ≤ P.driveScale :=
  mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)

theorem viscous_nonneg (u : ℂ) : 0 ≤ P.viscous u := by
  unfold viscous
  exact mul_nonneg
    (div_nonneg (mul_pos P.mu_pos P.volume_pos).le
      (mul_pos (by norm_num) P.k0_pos).le)
    (sq_nonneg _)

theorem twice_temperature_pos : 0 < 2 * P.T0 :=
  mul_pos (by norm_num) P.T0_pos

theorem norm_iw : ‖P.iw‖ = P.omega := by
  rw [iw, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos P.omega_pos, one_mul]

theorem iw_real_re (a : ℝ) :
    (P.iw * (a : ℂ)).re = 0 := by
  simp [iw, Complex.mul_re, Complex.mul_im]

theorem iw_product_im (a : ℝ) (z : ℂ) :
    (P.iw * (a : ℂ) * z).im = P.omega * a * z.re := by
  simp [iw, Complex.mul_re, Complex.mul_im]

/-- Identification of the frequency parameter with the max/min form
in Theorem 7.1. -/
theorem xConj_formula :
    P.xConj =
      P.omega / (P.alpha * P.gap) *
        (max 1 (P.cs / P.cf) / min 1 (P.ks / P.kf)) := by
  rw [Auxiliary.max_one_div P.cf_pos, Auxiliary.min_one_div P.kf_pos]
  have hc := P.cf_pos
  have hk := P.kf_pos
  have hm := P.minConductivity_pos
  have hl := P.gap_pos
  unfold xConj tau alpha
  field_simp

/-- Elimination of the sound speed and Prandtl number in (H4). -/
theorem invC_eq_coupling_inv (cp gamma : ℝ)
    (hcp : 0 < cp) (hgamma : 1 < gamma) :
    P.invC = (P.coupling cp gamma)⁻¹ := by
  have hg : 0 < gamma - 1 := sub_pos.mpr hgamma
  have ht := P.T0_pos
  have hk := P.kf_pos
  have hm := P.mu_pos
  have hw := P.omega_pos
  have hs : 0 < (gamma - 1) * cp * P.T0 := by positivity
  have hpr : 0 < P.mu * cp / P.kf * (gamma - 1) := by positivity
  have hr : 0 ≤ P.kf * P.T0 * P.g ^ 2 / (P.mu * P.omega ^ 2) := by
    positivity
  calc
    P.invC =
        Real.sqrt ((gamma - 1) * cp * P.T0) * |P.g| /
          (P.omega * Real.sqrt (P.mu * cp / P.kf * (gamma - 1))) := by
      apply Auxiliary.eq_of_sq_eq_sq P.invC_nonneg (by positivity)
      unfold invC
      simp only [div_pow, mul_pow, Real.sq_sqrt hr, Real.sq_sqrt hs.le,
        Real.sq_sqrt hpr.le, sq_abs]
      field_simp
    _ = (P.coupling cp gamma)⁻¹ := by
      unfold coupling
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring

theorem epsilonRem_formula (r cp gamma : ℝ)
    (hcp : 0 < cp) (hgamma : 1 < gamma) :
    P.epsilonRem r =
      P.xR / P.coupling cp gamma * Real.sqrt (P.k0 / P.kt) * r /
        Real.sqrt P.Rf := by
  unfold epsilonRem
  rw [P.invC_eq_coupling_inv cp gamma hcp hgamma, div_eq_mul_inv P.xR]

/-- The exact scaling identity, with the absolute value needed for
a signed choice of the axial coordinate. -/
theorem driveScale_identity :
    P.driveScale * Real.sqrt P.Rf =
      P.xR * P.invC * Real.sqrt (P.k0 / P.kt) := by
  have hV := P.volume_pos
  have hv := P.Vf_pos
  have hc := P.cf_pos
  have hk := P.kf_pos
  have hk0 := P.k0_pos
  have hkt := P.kt_pos
  have hm := P.mu_pos
  have ht := P.T0_pos
  have hw := P.omega_pos
  have hx := P.xR_pos
  have hi := P.invC_nonneg
  have hd := P.driveScale_nonneg
  have h1 : 0 ≤ P.k0 / (P.mu * P.T0 * P.volume) := by positivity
  have h2 : 0 ≤ P.kf * P.T0 * P.g ^ 2 / (P.mu * P.omega ^ 2) := by
    positivity
  have h3 : 0 ≤ P.k0 / P.kt := by positivity
  apply Auxiliary.eq_of_sq_eq_sq (by positivity) (by positivity)
  unfold driveScale invC
  simp only [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2,
    Real.sq_sqrt h3, Real.sq_sqrt P.Rf_pos.le, sq_abs]
  unfold Rf xR phi alpha K
  field_simp

theorem epsilonRem_eq_driveScale (r : ℝ) :
    P.epsilonRem r = P.driveScale * r := by
  unfold epsilonRem
  rw [← P.driveScale_identity]
  apply (div_eq_iff (Real.sqrt_pos.2 P.Rf_pos).ne').2
  ring

theorem epsilonRem_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ P.epsilonRem r := by
  rw [P.epsilonRem_eq_driveScale]
  exact mul_nonneg P.driveScale_nonneg hr

/-- Conversion of the dimensional Cauchy–Schwarz product into the
geometric mean of the two physical dissipations. No division by a
velocity, a gradient norm, or the mismatch norm is required. -/
theorem normalize_drive_product (u : ℂ) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖u‖ * (|P.K| * r * s) / (2 * P.T0) =
      P.epsilonRem r *
        Real.sqrt (P.viscous u * (s ^ 2 / (2 * P.T0))) := by
  have hV := P.volume_pos
  have hk := P.k0_pos
  have hm := P.mu_pos
  have ht := P.T0_pos
  have hn := P.viscous_nonneg u
  have hε := P.epsilonRem_nonneg hr
  have h1 : 0 ≤ P.k0 / (P.mu * P.T0 * P.volume) := by positivity
  have h2 : 0 ≤ P.viscous u * (s ^ 2 / (2 * P.T0)) := by positivity
  apply Auxiliary.eq_of_sq_eq_sq (by positivity) (by positivity)
  rw [P.epsilonRem_eq_driveScale]
  unfold driveScale
  simp only [mul_pow, div_pow, Real.sq_sqrt h1, Real.sq_sqrt h2, sq_abs]
  unfold viscous
  field_simp

end Parameters

/-- The normalized phase functionals `fluid` and `solid` are phase averages.
`axial v` is the integral of `wν,x * v` over the fluid.
`transport q v` is the integral of `(wν · ∇q) * v` over the fluid.
`divPair q` pairs the divergence of the Darcy field with q.
The Green formula includes the periodic boundary and no-slip
conditions. The actual corrector is supplied by the background cell problem. -/
structure Cell (P : Parameters) (V G M : Type*)
    [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] where
  one : V
  grad : V →ₗ[ℂ] G
  mass : V →ₗ[ℂ] M
  fluid : V →ₗ[ℂ] ℂ
  solid : V →ₗ[ℂ] ℂ
  axial : V →ₗ[ℂ] ℂ
  transport : V →ₗ[ℂ] V →ₗ[ℂ] ℂ
  corrector : V
  grad_one : grad one = 0
  fluid_one : fluid one = 1
  solid_one : solid one = 1
  axial_one : axial one = ((P.volume * P.k0 : ℝ) : ℂ)
  divPair : V →ₗ[ℂ] ℂ
  solenoidal : divPair = 0
  green : ∀ q : V, transport q one + divPair q = 0
  mass_integral : ∀ v : V,
    inner ℂ (mass one) (mass v) =
      (P.Cf : ℂ) * fluid v + (P.Cs : ℂ) * solid v

variable {P : Parameters}
variable {V G M : Type*}
variable [AddCommGroup V] [Module ℂ V]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M]

namespace Cell

variable (A : Cell P V G M)

/-- The normalized full advective profile, including the background
conductivity corrector. Its denominator is `|Y| k0`. -/
def adv : V →ₗ[ℂ] ℂ :=
  ((P.volume * P.k0 : ℝ) : ℂ)⁻¹ •
    (A.axial + A.transport A.corrector)

/-- The normalized integral of `h_shear * v` over the fluid. -/
def shearLoad (v : V) : ℂ := A.adv v - A.fluid v

def volumeMean (v : V) : ℂ :=
  ((P.Vf : ℂ) * A.fluid v + (P.Vs : ℂ) * A.solid v) /
    (P.volume : ℂ)

def volumeCentered (v : V) : V :=
  v - A.volumeMean v • A.one

def mean (v : V) : ℂ :=
  inner ℂ (A.mass A.one) (A.mass v) / (P.total : ℂ)

def center (v : V) : V :=
  v - A.mean v • A.one

def Gauge (v : V) : Prop :=
  inner ℂ (A.mass A.one) (A.mass v) = 0

def thermal (v : V) : ℝ :=
  ‖A.grad v‖ ^ 2 / (2 * P.T0)

/-- Full weak harmonic equation before removal of the constant mode.
The test field is conjugated. -/
def IsHarmonic (p u : ℂ) (t : V) : Prop :=
  ∀ v : V,
    inner ℂ (A.grad v) (A.grad t) +
        P.iw * inner ℂ (A.mass v) (A.mass t) =
      P.pressureLoad p * conj (A.fluid v) -
        (P.K : ℂ) * u * conj (A.adv v)

/-- The mean-free forcing in the paper's Poisson equation. -/
def forcing (p u : ℂ) (v : V) : ℂ :=
  P.wallHeat p u * conj (A.fluid v - A.solid v) -
    (P.K : ℂ) * u * conj (A.shearLoad v)

def IsPoisson (p u : ℂ) (z : V) : Prop :=
  ∀ v : V, inner ℂ (A.grad v) (A.grad z) = A.forcing p u v

/-- `d` is the exact fluctuation and `z` the static solution. -/
def ErrorEquation (d z : V) : Prop :=
  ∀ v : V,
    inner ℂ (A.grad v) (A.grad (d - z)) +
      P.iw * inner ℂ (A.mass v) (A.mass d) = 0

/-- Entropy drive evaluated on the full temperature and Darcy profile.
The pressure term is integrated against the same profile as the
temperature term. -/
def drive (p u : ℂ) (t : V) : ℝ :=
  P.g * P.volume / 2 *
    (conj u * A.adv (p • A.one - (P.cf : ℂ) • t)).re

/-- The integral of the Darcy velocity dotted with a periodic
gradient vanishes by the Green formula and incompressibility. -/
theorem divergence_free (q : V) : A.transport q A.one = 0 := by
  simpa only [A.solenoidal,LinearMap.zero_apply,add_zero] using A.green q

theorem adv_one : A.adv A.one = 1 := by
  change ((P.volume * P.k0 : ℝ) : ℂ)⁻¹ *
    (A.axial A.one + A.transport A.corrector A.one) = 1
  rw [A.axial_one, A.divergence_free, add_zero,
    inv_mul_cancel₀ P.volume_k0_ne]

theorem shearLoad_one : A.shearLoad A.one = 0 := by
  rw [shearLoad, A.adv_one, A.fluid_one, sub_self]

theorem forcing_one (p u : ℂ) : A.forcing p u A.one = 0 := by
  simp [forcing, A.fluid_one, A.solid_one, A.shearLoad_one]

theorem mass_one_one :
    inner ℂ (A.mass A.one) (A.mass A.one) = (P.total : ℂ) := by
  rw [A.mass_integral, A.fluid_one, A.solid_one,
    mul_one, mul_one, P.total_cast]

theorem mean_formula (v : V) :
    A.mean v =
      ((P.Cf : ℂ) * A.fluid v + (P.Cs : ℂ) * A.solid v) /
        (P.total : ℂ) := by
  rw [mean, A.mass_integral]

theorem total_mean (v : V) :
    (P.total : ℂ) * A.mean v =
      inner ℂ (A.mass A.one) (A.mass v) := by
  unfold mean
  field_simp [P.total_ne]

theorem mean_one : A.mean A.one = 1 := by
  rw [mean, A.mass_one_one, div_self P.total_ne]

theorem decomposition (v : V) :
    v = A.mean v • A.one + A.center v := by
  unfold center
  abel

theorem grad_center (v : V) : A.grad (A.center v) = A.grad v := by
  rw [center, map_sub, map_smul, A.grad_one, smul_zero, sub_zero]

theorem center_gauge (v : V) : A.Gauge (A.center v) := by
  unfold Gauge center
  rw [map_sub, map_smul, inner_sub_right, inner_smul_right,
    A.mass_one_one, mul_comm (A.mean v), A.total_mean, sub_self]

theorem gauge_sub {v w : V} (hv : A.Gauge v) (hw : A.Gauge w) :
    A.Gauge (v - w) := by
  unfold Gauge at hv hw ⊢
  rw [map_sub, inner_sub_right, hv, hw, sub_zero]

theorem mean_eq_zero_of_gauge {v : V} (hv : A.Gauge v) :
    A.mean v = 0 := by
  unfold Gauge at hv
  rw [mean, hv, zero_div]

theorem center_eq_self_of_gauge {v : V} (hv : A.Gauge v) :
    A.center v = v := by
  rw [center, A.mean_eq_zero_of_gauge hv, zero_smul, sub_zero]

theorem gauge_phase_balance {v : V} (hv : A.Gauge v) :
    (P.Cf : ℂ) * A.fluid v + (P.Cs : ℂ) * A.solid v = 0 := by
  unfold Gauge at hv
  rw [A.mass_integral] at hv
  exact hv

theorem fluid_projection {v : V} (hv : A.Gauge v) :
    A.fluid v = (P.chi : ℂ) * (A.fluid v - A.solid v) := by
  have hb := A.gauge_phase_balance hv
  rw [Parameters.chi, Complex.ofReal_div, div_mul_eq_mul_div,
    eq_div_iff P.total_ne, P.total_cast]
  linear_combination hb

/-- Orthogonal minimization over all complex constants in the capacity norm. -/
theorem mass_minimal {v : V} (hv : A.Gauge v) (c : ℂ) :
    ‖A.mass v‖ ^ 2 ≤ ‖A.mass (v - c • A.one)‖ ^ 2 := by
  unfold Gauge at hv
  rw [map_sub, map_smul]
  apply Auxiliary.norm_sq_le_norm_sub_sq_of_orthogonal
  rw [Auxiliary.inner_reverse (A.mass v) (c • A.mass A.one),
    inner_smul_left, hv, mul_zero, map_zero]

theorem adv_split (t : V) :
    A.adv t = A.mean t + A.adv (A.center t) := by
  rw [center, map_sub, map_smul, smul_eq_mul, A.adv_one, mul_one]
  ring

theorem thermal_nonneg (v : V) : 0 ≤ A.thermal v :=
  div_nonneg (sq_nonneg _) P.twice_temperature_pos.le

theorem thermal_center (v : V) : A.thermal (A.center v) = A.thermal v := by
  unfold thermal
  rw [A.grad_center]

/-- Integration of the full weak PDE by testing against the constant field. -/
theorem mean_balance {p u : ℂ} {t : V} (h : A.IsHarmonic p u t) :
    P.iw * (P.total : ℂ) * A.mean t =
      P.pressureLoad p - (P.K : ℂ) * u := by
  have hh := h A.one
  rw [A.grad_one, inner_zero_left, zero_add, A.fluid_one,
    A.adv_one, map_one, mul_one, mul_one] at hh
  rw [mul_assoc, A.total_mean]
  exact hh

theorem wall_heat_eq {p u : ℂ} {t : V} (h : A.IsHarmonic p u t) :
    P.wallHeat p u = P.iw * (P.Cs : ℂ) * A.mean t := by
  unfold Parameters.wallHeat
  rw [← A.mean_balance h]
  calc
    (P.chi : ℂ) * (P.iw * (P.total : ℂ) * A.mean t) =
        P.iw * ((P.chi : ℂ) * (P.total : ℂ)) * A.mean t := by ring
    _ = P.iw * (P.Cs : ℂ) * A.mean t := by rw [P.chi_mul_total]

/-- Subtraction of the weighted constant mode gives the exchange and
negative shear forcing, including their relative sign. -/
theorem centered_equation {p u : ℂ} {t : V} (h : A.IsHarmonic p u t)
    (v : V) :
    inner ℂ (A.grad v) (A.grad (A.center t)) +
        P.iw * inner ℂ (A.mass v) (A.mass (A.center t)) =
      A.forcing p u v := by
  have ht := h v
  have hm := A.mean_balance h
  have hw := A.wall_heat_eq h
  rw [P.total_cast] at hm
  rw [A.grad_center]
  unfold center forcing shearLoad
  rw [map_sub, map_smul, inner_sub_right, inner_smul_right,
    Auxiliary.inner_reverse (A.mass v) (A.mass A.one), A.mass_integral]
  simp only [map_add, map_mul, map_sub, Complex.conj_ofReal]
  linear_combination ht - (conj (A.fluid v)) * hm -
    (conj (A.fluid v) - conj (A.solid v)) * hw

theorem error_equation {p u : ℂ} {t z : V}
    (h : A.IsHarmonic p u t) (hz : A.IsPoisson p u z) :
    A.ErrorEquation (A.center t) z := by
  intro v
  rw [map_sub, inner_sub_right]
  linear_combination A.centered_equation h v - hz v

theorem error_equation_static_rhs {d z : V} (he : A.ErrorEquation d z)
    (v : V) :
    inner ℂ (A.grad v) (A.grad (d - z)) +
        P.iw * inner ℂ (A.mass v) (A.mass (d - z)) =
      -P.iw * inner ℂ (A.mass v) (A.mass z) := by
  have hm : A.mass d = A.mass (d - z) + A.mass z := by
    rw [map_sub, sub_add_cancel]
  have h := he v
  rw [hm, inner_add_right] at h
  linear_combination h

/-- Testing the error equation on the exact field eliminates the imaginary
capacity term. This is real orthogonality in the complex gradient space. -/
theorem error_orthogonal {d z : V} (he : A.ErrorEquation d z) :
    (inner ℂ (A.grad d) (A.grad (d - z))).re = 0 := by
  have h := he d
  rw [Auxiliary.inner_diag] at h
  have hr := congrArg Complex.re h
  rw [Complex.add_re, P.iw_real_re, add_zero, Complex.zero_re] at hr
  exact hr

theorem error_static_cross {d z : V} (he : A.ErrorEquation d z) :
    (inner ℂ (A.grad (d - z)) (A.grad z)).re =
      -‖A.grad (d - z)‖ ^ 2 := by
  calc
    (inner ℂ (A.grad (d - z)) (A.grad z)).re =
        (inner ℂ (A.grad (d - z))
          (A.grad d - A.grad (d - z))).re := by
      rw [← map_sub, sub_sub_cancel]
    _ = -‖A.grad (d - z)‖ ^ 2 := by
      rw [inner_sub_right, Auxiliary.inner_diag,
        Auxiliary.inner_reverse (A.grad (d - z)) (A.grad d),
        Complex.sub_re, Complex.conj_re, A.error_orthogonal he,
        Complex.ofReal_re, zero_sub]

/-- Exact Pythagorean identity for the harmonic and static dissipations. -/
theorem pythagorean {d z : V} (he : A.ErrorEquation d z) :
    ‖A.grad d‖ ^ 2 = ‖A.grad z‖ ^ 2 - ‖A.grad (d - z)‖ ^ 2 := by
  have hn := Auxiliary.norm_sub_sq_complex (A.grad d) (A.grad (d - z))
  rw [← map_sub, sub_sub_cancel, A.error_orthogonal he] at hn
  linarith only [hn]

theorem thermal_pythagorean {d z : V} (he : A.ErrorEquation d z) :
    A.thermal d = A.thermal z - A.thermal (d - z) := by
  unfold thermal
  rw [A.pythagorean he, sub_div]

theorem thermal_le_static {d z : V} (he : A.ErrorEquation d z) :
    A.thermal d ≤ A.thermal z := by
  rw [A.thermal_pythagorean he]
  exact sub_le_self _ (A.thermal_nonneg _)

/-- Testing the error equation on the error itself. -/
theorem error_energy {d z : V} (he : A.ErrorEquation d z) :
    ‖A.grad (d - z)‖ ^ 2 =
      (-P.iw * inner ℂ (A.mass (d - z)) (A.mass z)).re := by
  have h := A.error_equation_static_rhs he (d - z)
  rw [Auxiliary.inner_diag, Auxiliary.inner_diag] at h
  have hr := congrArg Complex.re h
  rw [Complex.add_re, Complex.ofReal_re, P.iw_real_re, add_zero] at hr
  exact hr

/-- The two weak loads determine unique gradients independently of gauge. -/
theorem grad_unique {x y : V}
    (h : ∀ v : V,
      inner ℂ (A.grad x) (A.grad v) =
        inner ℂ (A.grad y) (A.grad v)) :
    A.grad x = A.grad y := by
  have hz : inner ℂ (A.grad (x - y)) (A.grad (x - y)) = 0 := by
    calc
      inner ℂ (A.grad (x - y)) (A.grad (x - y)) =
          inner ℂ (A.grad x - A.grad y) (A.grad (x - y)) := by
        rw [map_sub]
      _ = 0 := by
        rw [inner_sub_left, h (x - y), sub_self]
  have hs : ‖A.grad (x - y)‖ ^ 2 = 0 := by
    have hr := congrArg Complex.re hz
    simpa only [Auxiliary.inner_diag, Complex.ofReal_re,
      Complex.zero_re] using hr
  have hn : ‖A.grad (x - y)‖ = 0 := by
    nlinarith only [hs]
  rw [norm_eq_zero, map_sub, sub_eq_zero] at hn
  exact hn

theorem poisson_grad_unique {p u : ℂ} {x y : V}
    (hx : A.IsPoisson p u x) (hy : A.IsPoisson p u y) :
    A.grad x = A.grad y := by
  apply A.grad_unique
  intro v
  rw [Auxiliary.inner_reverse (A.grad x) (A.grad v),
    Auxiliary.inner_reverse (A.grad y) (A.grad v), hx v, hy v]

/-- Imaginary part of the integrated equation after multiplication by
the conjugate velocity. The advective self-product is real. -/
theorem mean_velocity_balance {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    P.total * (conj u * A.mean t).re =
      P.Vf * (conj u * p).re := by
  have hm := A.mean_balance h
  unfold Parameters.pressureLoad at hm
  have hc :
      P.iw * (P.total : ℂ) * (conj u * A.mean t) =
        P.iw * (P.Vf : ℂ) * (conj u * p) -
          (P.K : ℂ) * (conj u * u) := by
    linear_combination (conj u) * hm
  have hi := congrArg Complex.im hc
  rw [P.iw_product_im, Complex.sub_im, P.iw_product_im,
    Auxiliary.im_real_mul_conj_self, sub_zero] at hi
  apply mul_left_cancel₀ P.omega_pos.ne'
  rw [← mul_assoc, ← mul_assoc]
  exact hi

theorem mean_drive_signal {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    (conj u * (p - (P.cf : ℂ) * A.mean t)).re =
      P.chi * (conj p * u).re := by
  have hm := A.mean_velocity_balance h
  calc
    (conj u * (p - (P.cf : ℂ) * A.mean t)).re =
        (conj u * p).re - P.cf * (conj u * A.mean t).re := by
      rw [mul_sub, mul_left_comm (conj u) (P.cf : ℂ),
        Complex.sub_re, Auxiliary.re_real_mul]
    _ = P.chi * (conj p * u).re := by
      rw [← Auxiliary.re_conj_mul_comm u p, Parameters.chi,
        div_mul_eq_mul_div, eq_div_iff P.total_pos.ne']
      unfold Parameters.total Parameters.Cf at hm ⊢
      linear_combination -P.cf * hm

theorem drive_at_mean {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    A.drive p u (A.mean t • A.one) = P.baseDrive p u := by
  unfold drive Parameters.baseDrive
  simp only [map_sub, map_smul, smul_eq_mul, A.adv_one, mul_one]
  rw [A.mean_drive_signal h]

theorem drive_split {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    A.drive p u t - P.baseDrive p u =
      -(P.K * (conj u * A.adv (A.center t)).re) / (2 * P.T0) := by
  unfold drive Parameters.baseDrive
  simp only [map_sub, map_smul, smul_eq_mul, A.adv_one, mul_one]
  rw [A.adv_split t, Auxiliary.re_drive_split, A.mean_drive_signal h]
  have ht := P.T0_pos
  unfold Parameters.K
  field_simp
  ring

end Cell

/-- Ordinary phasewise L² norms and the ordinary periodic Poincaré inequality.
The gradient quantities are unweighted phasewise L² norms of gradients.
The capacity and conductivity comparisons will be proved from the two
energy formulas. -/
structure PeriodicData (A : Cell P V G M) where
  fluidNorm : V → ℝ
  solidNorm : V → ℝ
  fluidGradNorm : V → ℝ
  solidGradNorm : V → ℝ
  mass_sq : ∀ v : V,
    ‖A.mass v‖ ^ 2 =
      P.cf * (fluidNorm v) ^ 2 + P.cs * (solidNorm v) ^ 2
  grad_sq : ∀ v : V,
    ‖A.grad v‖ ^ 2 =
      P.kf * (fluidGradNorm v) ^ 2 + P.ks * (solidGradNorm v) ^ 2
  poincare : ∀ v : V,
    P.gap *
        ((fluidNorm (A.volumeCentered v)) ^ 2 +
          (solidNorm (A.volumeCentered v)) ^ 2) ≤
      (fluidGradNorm v) ^ 2 + (solidGradNorm v) ^ 2

namespace PeriodicData

variable {A : Cell P V G M} (B : PeriodicData A)

theorem mass_upper (v : V) :
    ‖A.mass v‖ ^ 2 ≤
      max P.cf P.cs * ((B.fluidNorm v) ^ 2 + (B.solidNorm v) ^ 2) := by
  rw [B.mass_sq, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem grad_lower (v : V) :
    min P.kf P.ks *
        ((B.fluidGradNorm v) ^ 2 + (B.solidGradNorm v) ^ 2) ≤
      ‖A.grad v‖ ^ 2 := by
  rw [B.grad_sq, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

include B

/-- Capacity-weighted Poincaré derived using minimization over constants
and ordinary Poincaré on the whole periodic cell. -/
theorem weighted_poincare {v : V} (hv : A.Gauge v) :
    ‖A.mass v‖ ^ 2 ≤ P.tau * ‖A.grad v‖ ^ 2 := by
  let m :=
    (B.fluidNorm (A.volumeCentered v)) ^ 2 +
      (B.solidNorm (A.volumeCentered v)) ^ 2
  have hp : min P.kf P.ks * (P.gap * m) ≤ ‖A.grad v‖ ^ 2 := by
    exact (mul_le_mul_of_nonneg_left (B.poincare v)
      P.minConductivity_pos.le).trans (B.grad_lower v)
  have hm : ‖A.mass v‖ ^ 2 ≤ max P.cf P.cs * m := by
    have hmin := A.mass_minimal hv (A.volumeMean v)
    exact hmin.trans (B.mass_upper (A.volumeCentered v))
  refine hm.trans ?_
  unfold Parameters.tau
  rw [div_mul_eq_mul_div,
    le_div_iff₀ (mul_pos P.minConductivity_pos P.gap_pos)]
  calc
    max P.cf P.cs * m * (min P.kf P.ks * P.gap) =
        max P.cf P.cs * (min P.kf P.ks * (P.gap * m)) := by ring
    _ ≤ max P.cf P.cs * ‖A.grad v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hp P.maxCapacity_pos.le

theorem mass_pair_bound {v w : V} (hv : A.Gauge v) (hw : A.Gauge w) :
    ‖inner ℂ (A.mass v) (A.mass w)‖ ≤
      P.tau * ‖A.grad v‖ * ‖A.grad w‖ := by
  exact Auxiliary.inner_bound_of_sq_bounds
    P.tau_pos.le (norm_nonneg _) (norm_nonneg _)
    (B.weighted_poincare hv) (B.weighted_poincare hw)

theorem gauge_unique (hinj : Function.Injective A.mass)
    {v w : V} (hv : A.Gauge v) (hw : A.Gauge w)
    (hg : A.grad v = A.grad w) : v = w := by
  have h := B.weighted_poincare (A.gauge_sub hv hw)
  rw [map_sub A.grad, hg, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero] at h
  have hs : ‖A.mass (v - w)‖ ^ 2 = 0 :=
    le_antisymm h (sq_nonneg _)
  have hn : ‖A.mass (v - w)‖ = 0 := by
    nlinarith only [hs]
  rw [norm_eq_zero, map_sub, sub_eq_zero] at hn
  exact hinj hn

/-- The estimate before cancellation of the error norm. -/
theorem error_energy_bound {d z : V}
    (hd : A.Gauge d) (hz : A.Gauge z) (he : A.ErrorEquation d z) :
    ‖A.grad (d - z)‖ ^ 2 ≤
      P.xConj * ‖A.grad z‖ * ‖A.grad (d - z)‖ := by
  have heg := A.gauge_sub hd hz
  calc
    ‖A.grad (d - z)‖ ^ 2 =
        (-P.iw * inner ℂ (A.mass (d - z)) (A.mass z)).re :=
      A.error_energy he
    _ ≤ ‖-P.iw * inner ℂ (A.mass (d - z)) (A.mass z)‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ = P.omega * ‖inner ℂ (A.mass (d - z)) (A.mass z)‖ := by
      rw [norm_mul, norm_neg, P.norm_iw]
    _ ≤ P.omega * (P.tau * ‖A.grad (d - z)‖ * ‖A.grad z‖) :=
      mul_le_mul_of_nonneg_left (B.mass_pair_bound heg hz) P.omega_pos.le
    _ = P.xConj * ‖A.grad z‖ * ‖A.grad (d - z)‖ := by
      unfold Parameters.xConj
      ring

theorem error_norm_bound {d z : V}
    (hd : A.Gauge d) (hz : A.Gauge z) (he : A.ErrorEquation d z) :
    ‖A.grad (d - z)‖ ≤ P.xConj * ‖A.grad z‖ := by
  have hb := B.error_energy_bound hd hz he
  have hn : 0 ≤ P.xConj * ‖A.grad z‖ :=
    mul_nonneg P.xConj_pos.le (norm_nonneg _)
  by_contra! hlt
  have hp : 0 < ‖A.grad (d - z)‖ := hn.trans_lt hlt
  have hc := mul_lt_mul_of_pos_right hlt hp
  rw [pow_two] at hb
  exact (not_lt_of_ge hb) hc

theorem gradient_envelope {d z : V}
    (hd : A.Gauge d) (hz : A.Gauge z) (he : A.ErrorEquation d z) :
    (1 - P.xConj ^ 2) * ‖A.grad z‖ ^ 2 ≤ ‖A.grad d‖ ^ 2 := by
  have hn := B.error_norm_bound hd hz he
  have hs := mul_self_le_mul_self (norm_nonneg _) hn
  rw [A.pythagorean he]
  nlinarith only [hs]

theorem thermal_envelope {d z : V}
    (hd : A.Gauge d) (hz : A.Gauge z) (he : A.ErrorEquation d z) :
    (1 - P.xConj ^ 2) * A.thermal z ≤ A.thermal d := by
  unfold Cell.thermal
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (B.gradient_envelope hd hz he)
    P.twice_temperature_pos.le

theorem thermal_bounds {d z : V}
    (hd : A.Gauge d) (hz : A.Gauge z) (he : A.ErrorEquation d z) :
    (1 - P.xConj ^ 2) * A.thermal z ≤ A.thermal d ∧
      A.thermal d ≤ A.thermal z :=
  ⟨B.thermal_envelope hd hz he, A.thermal_le_static he⟩

theorem total_envelope (u : ℂ) {d z : V}
    (hd : A.Gauge d) (hz : A.Gauge z) (he : A.ErrorEquation d z) :
    (1 - P.xConj ^ 2) * (P.viscous u + A.thermal z) ≤
      P.viscous u + A.thermal d := by
  have hv : (1 - P.xConj ^ 2) * P.viscous u ≤ P.viscous u := by
    calc
      (1 - P.xConj ^ 2) * P.viscous u =
          P.viscous u - P.xConj ^ 2 * P.viscous u := by ring
      _ ≤ P.viscous u :=
        sub_le_self _ (mul_nonneg (sq_nonneg _) (P.viscous_nonneg u))
  rw [mul_add]
  exact add_le_add hv (B.thermal_envelope hd hz he)

end PeriodicData

/-- Riesz realization of a supplied continuous gradient-space load.
Surjectivity here means that `G` is chosen to be the gradient space,
with the quotient by constants already taken. -/
theorem weakPoisson_of_dual [CompleteSpace G]
    (A : Cell P V G M) (onto : Function.Surjective A.grad)
    (F : StrongDual ℂ G) :
    ∃ ψ : V, A.Gauge ψ ∧
      ∀ v : V, inner ℂ (A.grad ψ) (A.grad v) = F (A.grad v) := by
  obtain ⟨x, hx⟩ := (InnerProductSpace.toDual ℂ G).surjective F
  obtain ⟨w, hw⟩ := onto x
  refine ⟨A.center w, A.center_gauge w, ?_⟩
  intro v
  rw [A.grad_center, hw]
  change InnerProductSpace.toDual ℂ G x (A.grad v) = F (A.grad v)
  rw [hx]

/-- The temperature representatives need not have any preassigned gauge.
Their weak formulas are linear in the test field. -/
structure PoissonPair (A : Cell P V G M) where
  exchange : V
  shear : V
  exchange_eq : ∀ v : V,
    inner ℂ (A.grad exchange) (A.grad v) =
      A.fluid v - A.solid v
  shear_eq : ∀ v : V,
    inner ℂ (A.grad shear) (A.grad v) = -A.shearLoad v

namespace PoissonPair

variable {A : Cell P V G M}

/-- Optional construction from the two continuous dual loads.
Continuity and descent of the physical loads to `G` are the analytic inputs. -/
theorem nonempty_of_duals [CompleteSpace G]
    (onto : Function.Surjective A.grad)
    (F H : StrongDual ℂ G)
    (hF : ∀ v : V, F (A.grad v) = A.fluid v - A.solid v)
    (hH : ∀ v : V, H (A.grad v) = -A.shearLoad v) :
    Nonempty (PoissonPair A) := by
  obtain ⟨x, _, hx⟩ := weakPoisson_of_dual A onto F
  obtain ⟨y, _, hy⟩ := weakPoisson_of_dual A onto H
  exact ⟨⟨x, y, fun v => (hx v).trans (hF v),
    fun v => (hy v).trans (hH v)⟩⟩

variable (D : PoissonPair A)

def effectiveResistance : ℝ := ‖A.grad D.exchange‖ ^ 2

def shearResistance : ℝ := ‖A.grad D.shear‖ ^ 2

theorem effectiveResistance_nonneg : 0 ≤ D.effectiveResistance :=
  sq_nonneg _

theorem shearResistance_nonneg : 0 ≤ D.shearResistance :=
  sq_nonneg _

theorem exchange_grad_unique (D' : PoissonPair A) :
    A.grad D.exchange = A.grad D'.exchange := by
  apply A.grad_unique
  intro v
  rw [D.exchange_eq, D'.exchange_eq]

theorem shear_grad_unique (D' : PoissonPair A) :
    A.grad D.shear = A.grad D'.shear := by
  apply A.grad_unique
  intro v
  rw [D.shear_eq, D'.shear_eq]

theorem exchange_energy :
    ((D.effectiveResistance : ℝ) : ℂ) =
      A.fluid D.exchange - A.solid D.exchange := by
  have h := D.exchange_eq D.exchange
  rw [Auxiliary.inner_diag] at h
  exact h

theorem shear_energy :
    ((D.shearResistance : ℝ) : ℂ) = -A.shearLoad D.shear := by
  have h := D.shear_eq D.shear
  rw [Auxiliary.inner_diag] at h
  exact h

/-- The static temperature is constructed by superposition, then assigned
the capacity-weighted gauge. -/
def quasiStatic (p u : ℂ) : V :=
  A.center
    (P.wallHeat p u • D.exchange + ((P.K : ℂ) * u) • D.shear)

theorem quasiStatic_gauge (p u : ℂ) :
    A.Gauge (D.quasiStatic p u) :=
  A.center_gauge _

theorem grad_quasiStatic (p u : ℂ) :
    A.grad (D.quasiStatic p u) =
      P.wallHeat p u • A.grad D.exchange +
        ((P.K : ℂ) * u) • A.grad D.shear := by
  unfold quasiStatic
  rw [A.grad_center, map_add, map_smul, map_smul]

theorem quasiStatic_poisson (p u : ℂ) :
    A.IsPoisson p u (D.quasiStatic p u) := by
  intro v
  unfold Cell.forcing
  rw [D.grad_quasiStatic, inner_add_right, inner_smul_right,
    inner_smul_right,
    Auxiliary.inner_reverse (A.grad v) (A.grad D.exchange),
    Auxiliary.inner_reverse (A.grad v) (A.grad D.shear),
    D.exchange_eq, D.shear_eq, map_neg]
  ring

theorem quasiStatic_grad_unique {p u : ℂ} {z : V}
    (hz : A.IsPoisson p u z) :
    A.grad z = A.grad (D.quasiStatic p u) :=
  A.poisson_grad_unique hz (D.quasiStatic_poisson p u)

theorem quasiStatic_unique (B : PeriodicData A)
    (hinj : Function.Injective A.mass) {p u : ℂ} {z : V}
    (hg : A.Gauge z) (hz : A.IsPoisson p u z) :
    z = D.quasiStatic p u :=
  B.gauge_unique hinj hg (D.quasiStatic_gauge p u)
    (D.quasiStatic_grad_unique hz)

def mismatch : G :=
  (P.chi : ℂ) • A.grad D.exchange - A.grad D.shear

def v₂ : G := (P.K : ℂ) • D.mismatch

def epsilon : ℝ := P.epsilonRem ‖D.mismatch‖

theorem epsilon_nonneg : 0 ≤ D.epsilon :=
  P.epsilonRem_nonneg (norm_nonneg _)

theorem epsilon_formula (cp gamma : ℝ)
    (hcp : 0 < cp) (hgamma : 1 < gamma) :
    D.epsilon =
      P.xR / P.coupling cp gamma * Real.sqrt (P.k0 / P.kt) *
        ‖(P.chi : ℂ) • A.grad D.exchange - A.grad D.shear‖ /
          Real.sqrt P.Rf :=
  P.epsilonRem_formula ‖D.mismatch‖ cp gamma hcp hgamma

theorem norm_v₂ :
    ‖D.v₂‖ = |P.K| * ‖D.mismatch‖ := by
  rw [v₂, norm_smul, Complex.norm_real, Real.norm_eq_abs]

theorem fluid_eval {v : V} (hv : A.Gauge v) :
    A.fluid v =
      (P.chi : ℂ) * inner ℂ (A.grad D.exchange) (A.grad v) := by
  rw [D.exchange_eq]
  exact A.fluid_projection hv

theorem shear_eval (v : V) :
    A.shearLoad v = -inner ℂ (A.grad D.shear) (A.grad v) := by
  rw [D.shear_eq, neg_neg]

/-- Representation of the full advective functional on the gauged space.
This is where the exchange and shear terms combine into one vector. -/
theorem mismatch_eval {v : V} (hv : A.Gauge v) :
    inner ℂ D.mismatch (A.grad v) = A.adv v := by
  rw [mismatch, inner_sub_left, inner_smul_left, Complex.conj_ofReal,
    D.exchange_eq, D.shear_eq, ← A.fluid_projection hv]
  unfold Cell.shearLoad
  ring

theorem v₂_eval {v : V} (hv : A.Gauge v) :
    inner ℂ D.v₂ (A.grad v) = (P.K : ℂ) * A.adv v := by
  rw [v₂, inner_smul_left, Complex.conj_ofReal, D.mismatch_eval hv]

/-- The explicit static gradient in a form usable by the subsequent
quadratic optimization. -/
theorem grad_quasiStatic_expanded (p u : ℂ) :
    A.grad (D.quasiStatic p u) =
      ((P.chi : ℂ) * P.pressureLoad p) • A.grad D.exchange -
        u • D.v₂ := by
  rw [D.grad_quasiStatic]
  unfold Parameters.wallHeat v₂ mismatch
  rw [mul_sub, sub_smul, smul_sub, smul_sub]
  simp only [smul_smul]
  rw [show u * ((P.K : ℂ) * (P.chi : ℂ)) =
      (P.chi : ℂ) * ((P.K : ℂ) * u) by ring]
  rw [show u * (P.K : ℂ) = (P.K : ℂ) * u by ring]
  abel

theorem error_equation {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    A.ErrorEquation (A.center t) (D.quasiStatic p u) :=
  A.error_equation h (D.quasiStatic_poisson p u)

theorem error_gauge (p u : ℂ) (t : V) :
    A.Gauge (A.center t - D.quasiStatic p u) :=
  A.gauge_sub (A.center_gauge t) (D.quasiStatic_gauge p u)

theorem pythagorean {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    ‖A.grad (A.center t)‖ ^ 2 =
      ‖A.grad (D.quasiStatic p u)‖ ^ 2 -
        ‖A.grad (A.center t - D.quasiStatic p u)‖ ^ 2 :=
  A.pythagorean (D.error_equation h)

theorem error_norm_bound (B : PeriodicData A) {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    ‖A.grad (A.center t - D.quasiStatic p u)‖ ≤
      P.xConj * ‖A.grad (D.quasiStatic p u)‖ :=
  B.error_norm_bound (A.center_gauge t) (D.quasiStatic_gauge p u)
    (D.error_equation h)

theorem thermal_bounds (B : PeriodicData A) {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    (1 - P.xConj ^ 2) * A.thermal (D.quasiStatic p u) ≤
        A.thermal (A.center t) ∧
      A.thermal (A.center t) ≤ A.thermal (D.quasiStatic p u) :=
  B.thermal_bounds (A.center_gauge t) (D.quasiStatic_gauge p u)
    (D.error_equation h)

theorem total_envelope (B : PeriodicData A) {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    (1 - P.xConj ^ 2) *
        (P.viscous u + A.thermal (D.quasiStatic p u)) ≤
      P.viscous u + A.thermal (A.center t) :=
  B.total_envelope u (A.center_gauge t) (D.quasiStatic_gauge p u)
    (D.error_equation h)

/-- Exact global drive remainder from the uncentered entropy drive. -/
theorem drive_identity {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    A.drive p u t - P.baseDrive p u =
      -(conj u * inner ℂ D.v₂ (A.grad (A.center t))).re /
        (2 * P.T0) := by
  rw [A.drive_split h, D.v₂_eval (A.center_gauge t),
    mul_left_comm (conj u) (P.K : ℂ), Auxiliary.re_real_mul]

/-- Dimensional drive estimate before substitution of the dissipation scales. -/
theorem drive_error_dimensional {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    |A.drive p u t - P.baseDrive p u| ≤
      ‖u‖ * (|P.K| * ‖D.mismatch‖ * ‖A.grad (A.center t)‖) /
        (2 * P.T0) := by
  rw [D.drive_identity h, abs_div, abs_neg,
    abs_of_pos P.twice_temperature_pos]
  apply div_le_div_of_nonneg_right _ P.twice_temperature_pos.le
  calc
    |(conj u * inner ℂ D.v₂ (A.grad (A.center t))).re| ≤
        ‖conj u * inner ℂ D.v₂ (A.grad (A.center t))‖ :=
      Complex.abs_re_le_norm _
    _ = ‖u‖ * ‖inner ℂ D.v₂ (A.grad (A.center t))‖ := by
      rw [norm_mul, Complex.norm_conj]
    _ ≤ ‖u‖ * (‖D.v₂‖ * ‖A.grad (A.center t)‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖u‖ * (|P.K| * ‖D.mismatch‖ * ‖A.grad (A.center t)‖) := by
      rw [D.norm_v₂]

/-- Global in the complex velocity, including the zero velocity. -/
theorem drive_error_geometric {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    |A.drive p u t - P.baseDrive p u| ≤
      D.epsilon * Real.sqrt (P.viscous u * A.thermal (A.center t)) := by
  refine (D.drive_error_dimensional h).trans_eq ?_
  exact P.normalize_drive_product u ‖D.mismatch‖ ‖A.grad (A.center t)‖
    (norm_nonneg _) (norm_nonneg _)

theorem drive_geometric_le_arithmetic (u : ℂ) (v : V) :
    D.epsilon * Real.sqrt (P.viscous u * A.thermal v) ≤
      D.epsilon / 2 * (P.viscous u + A.thermal v) := by
  calc
    D.epsilon * Real.sqrt (P.viscous u * A.thermal v) ≤
        D.epsilon * ((P.viscous u + A.thermal v) / 2) :=
      mul_le_mul_of_nonneg_left
        (Auxiliary.sqrt_mul_le_half_add
          (P.viscous_nonneg u) (A.thermal_nonneg v))
        D.epsilon_nonneg
    _ = D.epsilon / 2 * (P.viscous u + A.thermal v) := by ring

theorem drive_error_arithmetic {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    |A.drive p u t - P.baseDrive p u| ≤
      D.epsilon / 2 * (P.viscous u + A.thermal (A.center t)) :=
  (D.drive_error_geometric h).trans
    (D.drive_geometric_le_arithmetic u (A.center t))

theorem drive_error_bounds {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    |A.drive p u t - P.baseDrive p u| ≤
        D.epsilon * Real.sqrt (P.viscous u * A.thermal (A.center t)) ∧
      D.epsilon * Real.sqrt (P.viscous u * A.thermal (A.center t)) ≤
        D.epsilon / 2 * (P.viscous u + A.thermal (A.center t)) :=
  ⟨D.drive_error_geometric h,
    D.drive_geometric_le_arithmetic u (A.center t)⟩

/-- Reverse triangle inequality in the form needed for the global
dissipation argument. -/
theorem baseDrive_abs_lower {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    |A.drive p u t| -
        D.epsilon / 2 * (P.viscous u + A.thermal (A.center t)) ≤
      |P.baseDrive p u| := by
  have ht := abs_add_le (A.drive p u t - P.baseDrive p u) (P.baseDrive p u)
  rw [sub_add_cancel] at ht
  have he := D.drive_error_arithmetic h
  linarith only [ht, he]

theorem drive_upper {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    A.drive p u t ≤ P.baseDrive p u +
      D.epsilon / 2 * (P.viscous u + A.thermal (A.center t)) := by
  have he := (le_abs_self _).trans (D.drive_error_arithmetic h)
  linarith only [he]

theorem drive_lower {p u : ℂ} {t : V}
    (h : A.IsHarmonic p u t) :
    P.baseDrive p u -
      D.epsilon / 2 * (P.viscous u + A.thermal (A.center t)) ≤
        A.drive p u t := by
  have he := (abs_le.mp (D.drive_error_arithmetic h)).1
  linarith only [he]

end PoissonPair

/-- The Step 1 conclusions packaged for use by the subsequent resistance,
Gram determinant and power optimization arguments. -/
structure StepOne {A : Cell P V G M} (D : PoissonPair A)
    (p u : ℂ) (t : V) : Prop where
  mean_balance :
    P.iw * (P.total : ℂ) * A.mean t =
      P.pressureLoad p - (P.K : ℂ) * u
  wall_heat :
    P.wallHeat p u = P.iw * (P.Cs : ℂ) * A.mean t
  exact_gauge :
    A.Gauge (A.center t)
  static_gauge :
    A.Gauge (D.quasiStatic p u)
  error_gauge :
    A.Gauge (A.center t - D.quasiStatic p u)
  centered_equation :
    ∀ v : V,
      inner ℂ (A.grad v) (A.grad (A.center t)) +
          P.iw * inner ℂ (A.mass v) (A.mass (A.center t)) =
        A.forcing p u v
  static_equation :
    A.IsPoisson p u (D.quasiStatic p u)
  error_equation :
    A.ErrorEquation (A.center t) (D.quasiStatic p u)
  pythagorean :
    ‖A.grad (A.center t)‖ ^ 2 =
      ‖A.grad (D.quasiStatic p u)‖ ^ 2 -
        ‖A.grad (A.center t - D.quasiStatic p u)‖ ^ 2
  error_norm :
    ‖A.grad (A.center t - D.quasiStatic p u)‖ ≤
      P.xConj * ‖A.grad (D.quasiStatic p u)‖
  thermal_lower :
    (1 - P.xConj ^ 2) * A.thermal (D.quasiStatic p u) ≤
      A.thermal (A.center t)
  thermal_upper :
    A.thermal (A.center t) ≤ A.thermal (D.quasiStatic p u)
  total_lower :
    (1 - P.xConj ^ 2) *
        (P.viscous u + A.thermal (D.quasiStatic p u)) ≤
      P.viscous u + A.thermal (A.center t)
  mean_drive :
    A.drive p u (A.mean t • A.one) = P.baseDrive p u
  drive_identity :
    A.drive p u t - P.baseDrive p u =
      -(conj u * inner ℂ D.v₂ (A.grad (A.center t))).re /
        (2 * P.T0)
  drive_error_geometric :
    |A.drive p u t - P.baseDrive p u| ≤
      D.epsilon * Real.sqrt (P.viscous u * A.thermal (A.center t))
  geometric_le_arithmetic :
    D.epsilon * Real.sqrt (P.viscous u * A.thermal (A.center t)) ≤
      D.epsilon / 2 * (P.viscous u + A.thermal (A.center t))
  drive_error_arithmetic :
    |A.drive p u t - P.baseDrive p u| ≤
      D.epsilon / 2 * (P.viscous u + A.thermal (A.center t))
  baseDrive_abs_lower :
    |A.drive p u t| -
        D.epsilon / 2 * (P.viscous u + A.thermal (A.center t)) ≤
      |P.baseDrive p u|

/-- Theorem 7.1, Step 1. The estimates hold without a small-frequency
or small-remainder hypothesis. The restrictions `xConj < 1` and
`epsilon < 2` enter when positive lower factors are needed later. -/
theorem step_one {A : Cell P V G M}
    (B : PeriodicData A) (D : PoissonPair A)
    {p u : ℂ} {t : V} (h : A.IsHarmonic p u t) :
    StepOne D p u t := by
  have ht := D.thermal_bounds B h
  exact
    { mean_balance := A.mean_balance h
      wall_heat := A.wall_heat_eq h
      exact_gauge := A.center_gauge t
      static_gauge := D.quasiStatic_gauge p u
      error_gauge := D.error_gauge p u t
      centered_equation := A.centered_equation h
      static_equation := D.quasiStatic_poisson p u
      error_equation := D.error_equation h
      pythagorean := D.pythagorean h
      error_norm := D.error_norm_bound B h
      thermal_lower := ht.1
      thermal_upper := ht.2
      total_lower := D.total_envelope B h
      mean_drive := A.drive_at_mean h
      drive_identity := D.drive_identity h
      drive_error_geometric := D.drive_error_geometric h
      geometric_le_arithmetic :=
        D.drive_geometric_le_arithmetic u (A.center t)
      drive_error_arithmetic := D.drive_error_arithmetic h
      baseDrive_abs_lower := D.baseDrive_abs_lower h }

end Thermoviscous.Harmonic
