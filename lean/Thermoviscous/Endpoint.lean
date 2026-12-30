-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Crossover
public import Thermoviscous.Drift
@[expose] public section
noncomputable section
namespace Thermoviscous.Endpoint

open Filter Topology
open Thermoviscous.Harmonic Thermoviscous.Crossover
open Thermoviscous.PhysicalExchange (Corrector coupling coupling_sq)
open scoped ComplexConjugate

set_option maxHeartbeats 1500000

/-!
Theorem 7.1(3), the fixed positive frequency endpoint in a straight
prismatic cell with the Darcy velocity profile.

E is the transverse Dirichlet energy space with inner product given
by the fluid average of the gradient pairing. L is fluid L² with its
averaged inner product. The inclusion j is bounded by Dirichlet
Poincaré. The positive Dirichlet Laplacian is represented weakly.

The analytical boundary consists of the periodic and Dirichlet
Sobolev realizations, the two static weak equations, axial averaging
and zero extension, the integral identifications of the forms and
loads, and the conductive background cell equation. The axial
periodicity identity uses conductivity independent of the axial
coordinate. The Darcy equation is the axial scalar equation for
fully developed flow in the straight prism.

In particular, no harmonic transverse solution, formula for the
velocity response, formula for the maximum, or convergence of
solutions is an input. The transverse resolvent is constructed
from the library's constrained solve. The lifted solutions are
verified against every test in the kernel of solid capacity.

The coupling is PhysicalExchange.coupling. Its identification with
the gas convention is PhysicalExchange.coupling_eq.
-/

def beta (P : Parameters) : ℝ := P.omega * P.cf / P.kf

def iBeta (P : Parameters) : ℂ := Complex.I * (beta P : ℂ)

def weight (P : Parameters) : ℝ := P.kf * P.Vf

def staticValue (P : Parameters) : ℝ :=
  1 - 4 * coupling P ^ 2 * (P.kt / P.k0)

theorem beta_pos (P : Parameters) : 0 < beta P :=
  div_pos (mul_pos P.omega_pos P.cf_pos) P.kf_pos

theorem iBeta_ne (P : Parameters) : iBeta P ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (beta_pos P).ne')

theorem iw_ne (P : Parameters) : P.iw ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr P.omega_pos.ne')

theorem weight_ne (P : Parameters) : (weight P : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (mul_pos P.kf_pos P.Vf_pos).ne'

theorem iBeta_eq (P : Parameters) :
    iBeta P = P.iw * (P.cf : ℂ) / (P.kf : ℂ) := by
  rw [iBeta, beta, Parameters.iw, Complex.ofReal_div, Complex.ofReal_mul]
  ring

theorem weight_beta (P : Parameters) :
    (weight P : ℂ) * iBeta P =
      P.iw * (P.Vf : ℂ) * (P.cf : ℂ) := by
  rw [weight, Complex.ofReal_mul, iBeta_eq]
  field_simp [Complex.ofReal_ne_zero.mpr P.kf_pos.ne']

/-- Scaling solid capacity leaves the frequency, thermal relaxation
parameter, coupling and permeability ratio unchanged. -/
theorem fixed_parameters (P : Parameters) (t : ℝ) (ht : 0 < t) :
    (scaled P t ht).omega = P.omega ∧
    (scaled P t ht).xR = P.xR ∧
    coupling (scaled P t ht) = coupling P ∧
    staticValue (scaled P t ht) = staticValue P :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem diagonal_zero {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {x : X} (h : inner ℂ x x = 0) : x = 0 := by
  have hr := congrArg Complex.re h
  rw [Auxiliary.inner_diag, Complex.ofReal_re, Complex.zero_re] at hr
  exact norm_eq_zero.mp (by nlinarith only [hr])

variable {H G M : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M]

def normalizedPower (D : Model H) (p : ℂ) (t : ℝ) : ℝ :=
  D.best 0 t p / (fraction D.P t ^ 2 * D.bare p)

theorem bare_pos (D : Model H) (p : ℂ) (hp : p ≠ 0)
    (hg : D.P.g ≠ 0) : 0 < D.bare p := by
  have hn := norm_pos_iff.mpr hp
  have hg' := sq_pos_of_ne_zero hg
  have hk := D.P.k0_pos
  have hm := D.P.mu_pos
  have hv := D.P.volume_pos
  unfold Model.bare
  positivity

/-- The pressure loss is exactly the thermal dissipation of the
pressure-only solution. This holds before specializing the geometry. -/
theorem pressure_loss_form [CompleteSpace H] (D : Model H) (p : ℂ) :
    loss D.P p (inner ℂ D.m (D.C.solve D.C.S.op 1 (D.pressure p))) =
      D.C.A.q (D.C.solve D.C.S.op 1 (D.pressure p)) / (2 * D.P.T0) := by
  let X := D.C.solve D.C.S.op 1 (D.pressure p)
  have hs : D.C.State D.C.S.op 1 (D.pressure p) X :=
    D.C.solve_spec D.C.S.op D.C.S.symm le_rfl _
  have h := hs.2 X hs.1
  rw [Model.pressure, inner_smul_right, Auxiliary.inner_reverse X D.m] at h
  change loss D.P p (inner ℂ D.m X) = D.C.A.q X / (2 * D.P.T0)
  rw [loss, ← h, (D.C.parts 1 X).1]

/-- Physical data for the prismatic specialization.

`slice` takes the axial average in the fluid. On the wall space
this is the inclusion of the transverse Dirichlet field `project v`.
`embed` extends a transverse field constantly along the axis and
by zero in the solid.

The two dimensional form identities refer to the original full
harmonic cell at reference solid capacity. The restricted gradient
and mass identities are Fubini identities with one transverse
argument. No surjectivity onto the wall space is required.

`w` is thermal torsion and `d` is the axial Darcy torsion. The
permeability k0 is encoded by Cell.axial_one. The permeability kt
uses the defining thermal torsion integral. -/
structure Duct (D : Model H) (B : Cell D.P H G M) (E L : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] where
  j : E →L[ℂ] L
  oneF : L
  w : E
  d : E
  poisson : ∀ v : E, inner ℂ w v = inner ℂ oneF (j v)
  darcy : ∀ v : E, inner ℂ d v = inner ℂ oneF (j v)
  thermal : D.P.kt = D.P.phi * (inner ℂ oneF (j w)).re
  embed : E →ₗ[ℂ] H
  project : H → E
  slice : H →ₗ[ℂ] L
  wall : ∀ x : E, D.C.S.op (embed x) = 0
  retract : ∀ x : E, project (embed x) = x
  slice_wall : ∀ v : H, D.C.S.op v = 0 → slice v = j (project v)
  slice_one : slice B.one = oneF
  fluid : ∀ v : H, B.fluid v = inner ℂ oneF (slice v)
  axial : ∀ v : H,
    B.axial v = (D.P.Vf : ℂ) * inner ℂ (j d) (slice v)
  bg : Corrector B
  axis : ∀ v : H, inner ℂ (B.grad v) bg.e = 0
  noTransport : ∀ q : H, B.grad q = 0 → ∀ v : H, B.transport q v = 0
  mRep : ∀ v : H, inner ℂ D.m v = B.fluid v
  aRep : ∀ v : H, inner ℂ D.a v = B.adv v
  formA : ∀ v x : H,
    inner ℂ v (D.C.A.op x) = inner ℂ (B.grad v) (B.grad x)
  formMass : ∀ v x : H,
    inner ℂ v (D.C.F.op x) + inner ℂ v (D.C.S.op x) =
      (D.P.omega : ℂ) * inner ℂ (B.mass v) (B.mass x)
  grad : ∀ v : H, D.C.S.op v = 0 → ∀ x : E,
    inner ℂ (B.grad v) (B.grad (embed x)) =
      (weight D.P : ℂ) * inner ℂ (project v) x
  mass : ∀ v : H, D.C.S.op v = 0 → ∀ x : E,
    inner ℂ (B.mass v) (B.mass (embed x)) =
      ((D.P.cf * D.P.Vf : ℝ) : ℂ) * inner ℂ (j (project v)) (j x)

namespace Duct

variable {E L : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  {D : Model H} {B : Cell D.P H G M} (U : Duct D B E L)

include U

/-- The thermal and axial Darcy equations have the same solution. -/
theorem aligned : U.d = U.w := by
  apply sub_eq_zero.mp
  apply diagonal_zero
  rw [inner_sub_left, U.darcy, U.poisson, sub_self]

def m : ℝ := ‖U.w‖ ^ 2

theorem ww : inner ℂ U.w U.w = (U.m : ℂ) :=
  Auxiliary.inner_diag U.w

theorem mean_w : inner ℂ U.oneF (U.j U.w) = (U.m : ℂ) :=
  (U.poisson U.w).symm.trans U.ww

theorem kt_eq : D.P.kt = D.P.phi * U.m := by
  rw [U.thermal, U.mean_w, Complex.ofReal_re]

theorem m_pos : 0 < U.m := by
  have h := D.P.kt_pos
  rw [U.kt_eq] at h
  exact pos_of_mul_pos_right h D.P.phi_pos.le

theorem m_ne : (U.m : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr U.m_pos.ne'

theorem volume_k0 : D.P.volume * D.P.k0 = D.P.Vf * U.m := by
  have h := B.axial_one.symm.trans (U.axial B.one)
  rw [U.slice_one, U.aligned, Auxiliary.inner_reverse (U.j U.w) U.oneF,
    U.mean_w, Complex.conj_ofReal, ← Complex.ofReal_mul] at h
  simpa only [Complex.ofReal_re] using congrArg Complex.re h

theorem k0_eq : D.P.k0 = D.P.phi * U.m := by
  rw [Parameters.phi, div_mul_eq_mul_div, eq_div_iff D.P.volume_pos.ne',
    mul_comm D.P.k0, U.volume_k0]

theorem permeabilities : D.P.kt = D.P.k0 :=
  U.kt_eq.trans U.k0_eq.symm

theorem xR_eq : D.P.xR = beta D.P * U.m := by
  have hp := D.P.phi_pos
  have hk := D.P.kf_pos
  have hc := D.P.cf_pos
  rw [Parameters.xR, U.kt_eq, Parameters.alpha, beta]
  field_simp

/-- The periodic conductive correction has zero gradient in the
prism, even with unequal phase conductivities. -/
theorem corrector_zero : B.grad B.corrector = 0 := by
  have h := U.bg.weak B.corrector
  rw [inner_add_right, U.axis, zero_add] at h
  exact diagonal_zero h

/-- Derivation of the normalized profile w/m from the dimensional
Darcy integral and the background cell equation. -/
theorem adv_eq (v : H) :
    inner ℂ D.a v =
      ((U.m⁻¹ : ℝ) : ℂ) * inner ℂ (U.j U.w) (U.slice v) := by
  rw [U.aRep]
  change ((D.P.volume * D.P.k0 : ℝ) : ℂ)⁻¹ *
    (B.axial v + B.transport B.corrector v) = _
  rw [U.noTransport _ U.corrector_zero v, add_zero, U.axial, U.aligned,
    U.volume_k0, Complex.ofReal_mul, Complex.ofReal_inv]
  have hv := Complex.ofReal_ne_zero.mpr D.P.Vf_pos.ne'
  have hm := U.m_ne
  field_simp

theorem test_m (v : H) (hv : D.C.S.op v = 0) :
    inner ℂ v D.m = inner ℂ (U.project v) U.w := by
  rw [Auxiliary.inner_reverse v D.m, U.mRep, U.fluid,
    U.slice_wall v hv, ← U.poisson, inner_conj_symm]

theorem test_a (v : H) (hv : D.C.S.op v = 0) :
    inner ℂ v D.a =
      ((U.m⁻¹ : ℝ) : ℂ) * inner ℂ (U.j (U.project v)) (U.j U.w) := by
  rw [Auxiliary.inner_reverse v D.a, U.adv_eq, U.slice_wall v hv,
    map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- Weak form of the positive transverse Laplacian plus i beta. -/
def q (v x : E) : ℂ :=
  inner ℂ v x + iBeta D.P * inner ℂ (U.j v) (U.j x)

theorem conduction (v : H) (hv : D.C.S.op v = 0) (x : E) :
    inner ℂ v (D.C.A.op (U.embed x)) =
      (weight D.P : ℂ) * inner ℂ (U.project v) x := by
  rw [U.formA, U.grad v hv x]

theorem capacity (v : H) (hv : D.C.S.op v = 0) (x : E) :
    inner ℂ v (D.C.F.op (U.embed x)) =
      ((D.P.omega * D.P.cf * D.P.Vf : ℝ) : ℂ) *
        inner ℂ (U.j (U.project v)) (U.j x) := by
  have h := U.formMass v (U.embed x)
  rw [U.wall, inner_zero_right, add_zero, U.mass v hv x] at h
  rw [h]
  push_cast
  ring

private theorem pair_op (v x : H) (a b : E) (hx : D.C.S.op x = 0)
    (ha : inner ℂ v (D.C.A.op x) =
      (weight D.P : ℂ) * inner ℂ a b)
    (hf : inner ℂ v (D.C.F.op x) =
      ((D.P.omega * D.P.cf * D.P.Vf : ℝ) : ℂ) *
        inner ℂ (U.j a) (U.j b)) :
    inner ℂ v (D.C.op 1 x) = (weight D.P : ℂ) * U.q a b := by
  rw [D.C.op_apply, hx, smul_zero, add_zero]
  change inner ℂ v (D.C.A.op x + Complex.I • D.C.F.op x) = _
  rw [inner_add_right, inner_smul_right, ha, hf, q, mul_add,
    ← mul_assoc (weight D.P : ℂ) (iBeta D.P), weight_beta, Parameters.iw]
  push_cast
  ring

theorem op_embed (v : H) (hv : D.C.S.op v = 0) (x : E) :
    inner ℂ v (D.C.op 1 (U.embed x)) =
      (weight D.P : ℂ) * U.q (U.project v) x :=
  U.pair_op v (U.embed x) (U.project v) x (U.wall x)
    (U.conduction v hv x) (U.capacity v hv x)

theorem op_test (v : E) (x : H) (hx : D.C.S.op x = 0) :
    inner ℂ (U.embed v) (D.C.op 1 x) =
      (weight D.P : ℂ) * U.q v (U.project x) := by
  refine U.pair_op (U.embed v) x v (U.project x) hx ?_ ?_
  · rw [D.C.A.symm, Auxiliary.inner_reverse (D.C.A.op (U.embed v)) x,
      U.conduction x hx v, map_mul, Complex.conj_ofReal, inner_conj_symm]
  · rw [D.C.F.symm, Auxiliary.inner_reverse (D.C.F.op (U.embed v)) x,
      U.capacity x hx v, map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- Construct z from the full constrained problem with unit
transverse source after removal of the dimensional conductivity. -/
def z : E :=
  U.project (D.C.solve D.C.S.op 1 ((weight D.P : ℂ) • D.m))

def R : ℂ := inner ℂ U.w U.z / (U.m : ℂ)

theorem R_mean :
    U.R = inner ℂ U.oneF (U.j U.z) / (U.m : ℂ) := by
  rw [R, U.poisson]

theorem wz : inner ℂ U.w U.z = (U.m : ℂ) * U.R := by
  rw [R, mul_div_cancel₀ _ U.m_ne]

variable [CompleteSpace H]

/-- The constructed field solves (B + i beta) z = 1 weakly. -/
theorem weak (v : E) : U.q v U.z = inner ℂ v U.w := by
  have h := D.C.solve_spec D.C.S.op D.C.S.symm le_rfl
    ((weight D.P : ℂ) • D.m)
  have ht := h.2 (U.embed v) (U.wall v)
  rw [U.op_test v _ h.1, inner_smul_right,
    U.test_m _ (U.wall v), U.retract] at ht
  exact mul_left_cancel₀ (weight_ne D.P) ht

theorem z_energy : ‖U.z‖ ^ 2 = (inner ℂ U.w U.z).re := by
  have h := U.weak U.z
  rw [q, Auxiliary.inner_diag, Auxiliary.inner_diag,
    Auxiliary.inner_reverse U.z U.w] at h
  have hi (a : ℝ) : (iBeta D.P * (a : ℂ)).re = 0 := by
    simp [iBeta, Complex.mul_re, Complex.mul_im]
  have hr := congrArg Complex.re h
  rw [Complex.add_re, Complex.ofReal_re, hi, add_zero, Complex.conj_re] at hr
  exact hr

theorem gap :
    ‖U.w - U.z‖ ^ 2 = U.m - (inner ℂ U.w U.z).re := by
  rw [Auxiliary.norm_sub_sq_complex, U.z_energy, m]
  ring

theorem distinct : U.w ≠ U.z := by
  have hj : U.j U.w ≠ 0 := by
    intro he
    apply U.m_ne
    rw [← U.mean_w, he, inner_zero_right]
  intro he
  have h := U.weak U.w
  rw [q, ← he, Auxiliary.inner_diag (U.j U.w)] at h
  have hz : iBeta D.P * ((‖U.j U.w‖ ^ 2 : ℝ) : ℂ) = 0 :=
    add_left_cancel (h.trans (add_zero _).symm)
  exact (mul_ne_zero (iBeta_ne D.P)
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hj)))) hz

/-- The harmonic response lies in the closed disk with diameter
[0,1], and strictly to the left of 1 at every positive frequency. -/
theorem bounds : ‖U.R‖ ^ 2 ≤ U.R.re ∧ U.R.re < 1 := by
  have hcs := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) U.w U.z) 2
  rw [mul_pow, U.z_energy] at hcs
  have h :
      ‖inner ℂ U.w U.z‖ ^ 2 ≤ U.m * (inner ℂ U.w U.z).re := hcs
  have hs := sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr U.distinct))
  rw [U.gap] at hs
  have hm := U.m_pos
  rw [R, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hm, div_pow, Complex.div_ofReal_re]
  constructor
  · calc
      _ ≤ (U.m * (inner ℂ U.w U.z).re) / U.m ^ 2 :=
        div_le_div_of_nonneg_right h (sq_nonneg _)
      _ = _ := by field_simp
  · rw [div_lt_iff₀ hm]
    linarith only [hs]

/-- The mixed test fixes the phase of the pressure-driven advection. -/
theorem mixed :
    iBeta D.P * inner ℂ (U.j U.w) (U.j U.z) =
      (U.m : ℂ) * (1 - U.R) := by
  have h := U.weak U.w
  rw [q, U.wz, U.ww] at h
  linear_combination h

/-- Resolvent subtraction gives the harmonic response to the
Darcy profile without a second transverse existence assumption. -/
theorem resolvent (v : E) :
    U.q v (U.w - U.z) =
      iBeta D.P * inner ℂ (U.j v) (U.j U.w) := by
  have h := U.weak v
  rw [q] at h
  rw [q, inner_sub_right, map_sub, inner_sub_right]
  linear_combination -h

/-- Actual library pressure-only temperature at the limiting wall. -/
theorem pressure_solve (p : ℂ) :
    D.C.solve D.C.S.op 1 (D.pressure p) =
      (D.P.iw * p / (D.P.kf : ℂ)) • U.embed U.z := by
  refine D.C.unique le_rfl
    (D.C.solve_spec D.C.S.op D.C.S.symm le_rfl (D.pressure p)) ?_
  refine ⟨by rw [map_smul, U.wall, smul_zero], ?_⟩
  intro v hv
  rw [map_smul, inner_smul_right, U.op_embed v hv, U.weak,
    Model.pressure, inner_smul_right, U.test_m v hv,
    Parameters.pressureLoad, weight, Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr D.P.kf_pos.ne']

/-- The pressure-only entropy drive contains R without conjugation. -/
theorem pressure_response (p : ℂ) :
    p - (D.P.cf : ℂ) *
      inner ℂ D.a (D.C.solve D.C.S.op 1 (D.pressure p)) = p * U.R := by
  rw [U.pressure_solve, inner_smul_right, U.adv_eq,
    U.slice_wall _ (U.wall U.z), U.retract, Complex.ofReal_inv]
  calc
    _ = p - p * (iBeta D.P * inner ℂ (U.j U.w) (U.j U.z)) /
          (U.m : ℂ) := by
      rw [iBeta_eq]
      ring
    _ = p * U.R := by
      rw [U.mixed]
      field_simp [U.m_ne]
      ring

theorem pressure_drive (p u : ℂ) :
    B.drive p u (D.C.solve D.C.S.op 1 (D.pressure p)) =
      D.P.g * D.P.volume / 2 * (conj u * (p * U.R)).re := by
  unfold Cell.drive
  rw [map_sub, map_smul, map_smul, B.adv_one, smul_eq_mul,
    smul_eq_mul, mul_one, ← U.aRep, U.pressure_response]

/-- Since K = cf T0 g |Y| and weight = kf Vf, this coefficient is
-cf T0 g / (phi kf m i beta). -/
def velocityFactor : ℂ :=
  -(D.P.K : ℂ) / ((weight D.P : ℂ) * iBeta D.P * (U.m : ℂ))

theorem velocity_solve :
    D.C.solve D.C.S.op 1 D.velocity =
      U.velocityFactor • U.embed (U.w - U.z) := by
  refine D.C.unique le_rfl
    (D.C.solve_spec D.C.S.op D.C.S.symm le_rfl D.velocity) ?_
  refine ⟨by rw [map_smul, U.wall, smul_zero], ?_⟩
  intro v hv
  rw [map_smul, inner_smul_right, U.op_embed v hv, U.resolvent,
    Model.velocity, inner_smul_right, U.test_a v hv,
    velocityFactor, Complex.ofReal_inv]
  field_simp [weight_ne D.P, iBeta_ne D.P, U.m_ne]

theorem velocity_mean :
    D.P.iw * (D.P.Vf : ℂ) *
        inner ℂ D.m (D.C.solve D.C.S.op 1 D.velocity) =
      ((D.P.T0 * D.P.g * D.P.volume : ℝ) : ℂ) * (U.R - 1) := by
  rw [U.velocity_solve, inner_smul_right, U.mRep, U.fluid,
    U.slice_wall _ (U.wall (U.w - U.z)), U.retract,
    ← U.poisson, inner_sub_right, U.ww, U.wz,
    velocityFactor, weight_beta, Parameters.K]
  have hv := Complex.ofReal_ne_zero.mpr D.P.Vf_pos.ne'
  have hc := Complex.ofReal_ne_zero.mpr D.P.cf_pos.ne'
  have hw := iw_ne D.P
  have hm := U.m_ne
  push_cast
  field_simp
  ring

/-- After the thermal cancellation in Model.work_affine, the
coefficient of conjugate velocity contains conj R. -/
theorem signal_eq (p : ℂ) :
    signal D.P p (inner ℂ D.m (D.C.solve D.C.S.op 1 D.velocity)) =
      ((D.P.g * D.P.volume / 2 : ℝ) : ℂ) * p * conj U.R := by
  let b := inner ℂ D.m (D.C.solve D.C.S.op 1 D.velocity)
  have hi : conj D.P.iw = -D.P.iw := by
    apply Complex.ext <;> simp [Parameters.iw, Complex.mul_re, Complex.mul_im]
  have hv : D.P.iw * (D.P.Vf : ℂ) * b =
      ((D.P.T0 * D.P.g * D.P.volume : ℝ) : ℂ) * (U.R - 1) :=
    U.velocity_mean
  have h := congrArg (fun x : ℂ => conj x) hv
  simp only [map_mul, map_sub, map_one, hi, Complex.conj_ofReal] at h
  have hb : D.P.iw * (D.P.Vf : ℂ) * conj b =
      ((D.P.T0 * D.P.g * D.P.volume : ℝ) : ℂ) * (1 - conj U.R) := by
    linear_combination -h
  change signal D.P p b = _
  unfold signal Parameters.pressureLoad
  rw [show D.P.iw * (D.P.Vf : ℂ) * p * conj b =
    p * (D.P.iw * (D.P.Vf : ℂ) * conj b) by ring, hb]
  have ht := Complex.ofReal_ne_zero.mpr D.P.T0_pos.ne'
  push_cast
  field_simp
  ring

theorem grad_z :
    ‖B.grad (U.embed U.z)‖ ^ 2 = weight D.P * (U.m * U.R.re) := by
  have h := U.grad _ (U.wall U.z) U.z
  rw [U.retract, Auxiliary.inner_diag, Auxiliary.inner_diag,
    U.z_energy, U.wz, Auxiliary.re_real_mul, ← Complex.ofReal_mul] at h
  simpa only [Complex.ofReal_re] using congrArg Complex.re h

/-- The actual pressure loss in cell power units. -/
theorem loss_eq (p : ℂ) (hg : D.P.g ≠ 0) :
    loss D.P p (inner ℂ D.m (D.C.solve D.C.S.op 1 (D.pressure p))) =
      D.bare p * (4 * coupling D.P ^ 2 * U.R.re) := by
  have hk := D.P.kf_pos
  have ht := D.P.T0_pos
  have hv := D.P.volume_pos
  have hμ := D.P.mu_pos
  rw [pressure_loss_form, U.pressure_solve, Form.q, U.formA,
    map_smul, Auxiliary.inner_diag, Complex.ofReal_re,
    norm_smul, norm_div, norm_mul, D.P.norm_iw, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hk, mul_pow, U.grad_z,
    weight, Model.bare, coupling_sq, U.k0_eq, Parameters.phi]
  field_simp
  ring

theorem gain_eq (p : ℂ) :
    ‖signal D.P p (inner ℂ D.m (D.C.solve D.C.S.op 1 D.velocity))‖ ^ 2 /
        (4 * drag D.P) =
      D.bare p * ‖U.R‖ ^ 2 := by
  have hk := D.P.k0_pos
  have hv := D.P.volume_pos
  have hμ := D.P.mu_pos
  rw [U.signal_eq, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    drag, Model.bare]
  field_simp
  ring

/-- Identification on every actual wall state. The left side is
the dimensional drive less both physical dissipations. -/
theorem work_eq (p u : ℂ) (x : H) (hg : D.P.g ≠ 0)
    (hx : D.C.State D.C.S.op 1 (D.force p u) x) :
    B.drive p u x - D.P.viscous u - B.thermal x =
      (conj u * (((D.P.g * D.P.volume / 2 : ℝ) : ℂ) * p * conj U.R)).re -
        drag D.P * ‖u‖ ^ 2 - D.bare p * (4 * coupling D.P ^ 2 * U.R.re) := by
  have hw : B.drive p u x - D.P.viscous u - B.thermal x = D.work p u x := by
    unfold Cell.drive Cell.thermal Model.work Form.q
    rw [map_sub, map_smul, map_smul, B.adv_one, smul_eq_mul,
      smul_eq_mul, mul_one, ← U.aRep, U.formA,
      Auxiliary.inner_diag, Complex.ofReal_re]
  have hs : D.C.State D.C.S.op 1 (D.force p u)
      (D.C.solve D.C.S.op 1 (D.pressure p) +
        u • D.C.solve D.C.S.op 1 D.velocity) :=
    D.C.state_add (D.C.solve_spec D.C.S.op D.C.S.symm le_rfl _)
      (D.C.state_smul u (D.C.solve_spec D.C.S.op D.C.S.symm le_rfl _))
  rw [hw, D.C.unique le_rfl hx hs, D.work_affine hs,
    U.signal_eq, U.loss_eq p hg]

/-- Exact value of the library maximum, including volume. -/
theorem best_eq (p : ℂ) (hg : D.P.g ≠ 0) :
    D.best D.C.S.op 1 p =
      D.bare p * (‖U.R‖ ^ 2 - 4 * coupling D.P ^ 2 * U.R.re) := by
  rw [Model.best, U.gain_eq, U.loss_eq p hg, mul_sub]

/-- Attainment and global optimality over all complex velocities
and all corresponding constrained temperatures. -/
theorem maximum (p : ℂ) (hg : D.P.g ≠ 0) :
    IsGreatest (D.values D.C.S.op 1 p)
      (D.bare p * (‖U.R‖ ^ 2 - 4 * coupling D.P ^ 2 * U.R.re)) := by
  rw [← U.best_eq p hg]
  exact D.wall_maximum p

theorem normalized_wall (p : ℂ) (hp : p ≠ 0) (hg : D.P.g ≠ 0) :
    D.best D.C.S.op 1 p / D.bare p =
      ‖U.R‖ ^ 2 - 4 * coupling D.P ^ 2 * U.R.re := by
  rw [U.best_eq p hg, mul_div_cancel_left₀ _ (bare_pos D p hp hg).ne']

/-- The high-capacity limit of the actual optimized full-cell power. -/
theorem endpoint (p : ℂ) (hp : p ≠ 0) (hg : D.P.g ≠ 0) :
    Tendsto (normalizedPower D p) atTop
      (𝓝 (‖U.R‖ ^ 2 - 4 * coupling D.P ^ 2 * U.R.re)) := by
  have h := D.normalized_limit p hp hg
  rw [U.normalized_wall p hp hg] at h
  exact h

theorem strict_mismatch
    (hc : 0 < 2 * coupling D.P) (hl : 2 * coupling D.P < 1) :
    ‖U.R‖ ^ 2 - 4 * coupling D.P ^ 2 * U.R.re < staticValue D.P := by
  have ha : 0 < 1 - 4 * coupling D.P ^ 2 := by
    have h := mul_pos (sub_pos.mpr hl) (add_pos (show (0 : ℝ) < 1 by norm_num) hc)
    nlinarith only [h]
  rw [staticValue, U.permeabilities, div_self D.P.k0_pos.ne', mul_one]
  calc
    _ ≤ (1 - 4 * coupling D.P ^ 2) * U.R.re := by
      linarith only [U.bounds.1]
    _ < (1 - 4 * coupling D.P ^ 2) * 1 :=
      mul_lt_mul_of_pos_left U.bounds.2 ha
    _ = _ := mul_one _

/-- Separation of the harmonic and static endpoints for the prismatic cell.
The frequency is positive and fixed. Solid capacity alone increases.
The limit is strictly below the static value whenever 0 < 2c < 1. -/
theorem counterexample (p : ℂ) (hp : p ≠ 0)
    (hc : 0 < 2 * coupling D.P) (hl : 2 * coupling D.P < 1) :
    0 < D.P.xR ∧
    Tendsto (fraction D.P) atTop (𝓝[<] 1) ∧
    Tendsto (normalizedPower D p) atTop
      (𝓝 (‖U.R‖ ^ 2 - 4 * coupling D.P ^ 2 * U.R.re)) ∧
    ‖U.R‖ ^ 2 - 4 * coupling D.P ^ 2 * U.R.re < staticValue D.P ∧
    ¬ Tendsto (normalizedPower D p) atTop (𝓝 (staticValue D.P)) := by
  have hg : D.P.g ≠ 0 := by
    intro he
    simp [coupling, Parameters.invC, he] at hc
  have h := U.endpoint p hp hg
  have hs := U.strict_mismatch hc hl
  exact ⟨D.P.xR_pos, fraction_limit D.P, h, hs,
    fun hstatic => hs.ne (tendsto_nhds_unique h hstatic)⟩

/-! ### Subsequent low-frequency limit -/

/-- An explicit resolvent estimate using only the norm of the
Dirichlet inclusion. In particular, the constant is independent
of pressure and of the imposed gradient. -/
theorem small_bound : ‖U.R - 1‖ ≤ beta D.P * ‖U.j‖ ^ 2 := by
  have hz : ‖U.z‖ ≤ ‖U.w‖ := by
    apply Auxiliary.le_of_sq_le_sq (norm_nonneg _)
    rw [U.z_energy]
    have h := sq_nonneg ‖U.w - U.z‖
    rw [U.gap, m] at h
    linarith only [h]
  have hβ : ‖iBeta D.P‖ = beta D.P := by
    rw [iBeta, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (beta_pos D.P)]
  have h := congrArg (fun x : ℂ => ‖x‖) U.mixed
  change ‖iBeta D.P * inner ℂ (U.j U.w) (U.j U.z)‖ =
    ‖(U.m : ℂ) * (1 - U.R)‖ at h
  rw [norm_mul, norm_mul, hβ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos U.m_pos, norm_sub_rev] at h
  have hj : ‖U.j U.z‖ ≤ ‖U.j‖ * ‖U.w‖ :=
    (U.j.le_opNorm U.z).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  apply le_of_mul_le_mul_left _ U.m_pos
  rw [← h]
  calc
    _ ≤ beta D.P * ((‖U.j‖ * ‖U.w‖) * (‖U.j‖ * ‖U.w‖)) := by
      apply mul_le_mul_of_nonneg_left _ (beta_pos D.P).le
      exact (norm_inner_le_norm (𝕜 := ℂ) (U.j U.w) (U.j U.z)).trans
        (mul_le_mul (U.j.le_opNorm U.w) hj (norm_nonneg _) (by positivity))
    _ = _ := by unfold m; ring

end Duct

/-- The static expression is recovered in a separate limit of the
harmonic wall maxima. The family has fixed transverse inclusion,
fixed mean torsion and fixed coupling. The gradient may vary with
frequency to maintain that coupling. Each member retains positive
frequency and a nonzero gradient.

The hypothesis on xR is the low-frequency limit in the paper's
normalization. No continuity of the full cell solves is assumed. -/
theorem low_frequency [CompleteSpace H]
    {E L : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {ι : Type*} {l : Filter ι}
    (F : ι → Model H)
    (B : ∀ i, Cell (F i).P H G M)
    (U : ∀ i, Duct (F i) (B i) E L)
    (p : ℂ) (hp : p ≠ 0)
    (hg : ∀ i, (F i).P.g ≠ 0)
    (J : E →L[ℂ] L) (hJ : ∀ i, (U i).j = J)
    (m₀ c : ℝ) (hm : ∀ i, (U i).m = m₀)
    (hc : ∀ i, coupling (F i).P = c)
    (hx : Tendsto (fun i => (F i).P.xR) l (𝓝 0)) :
    Tendsto (fun i =>
      (F i).best (F i).C.S.op 1 p / (F i).bare p)
      l (𝓝 (1 - 4 * c ^ 2)) := by
  have hb : Tendsto (fun i => beta (F i).P) l (𝓝 0) := by
    have h : Tendsto (fun i => (F i).P.xR / m₀) l (𝓝 0) := by
      simpa only [zero_div] using hx.div_const m₀
    refine h.congr' (Eventually.of_forall fun i => ?_)
    rw [(U i).xR_eq, ← hm i, mul_div_cancel_right₀ _ (U i).m_pos.ne']
  have hs : Tendsto (fun i => beta (F i).P * ‖J‖ ^ 2) l (𝓝 0) := by
    simpa only [zero_mul] using hb.mul_const (‖J‖ ^ 2)
  have hd : Tendsto (fun i => (U i).R - 1) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun i => norm_nonneg _) ?_ hs
    intro i
    simpa only [hJ i] using (U i).small_bound
  have hr : Tendsto (fun i => (U i).R) l (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using
      hd.add (tendsto_const_nhds (x := (1 : ℂ)))
  have hre : Tendsto (fun i => (U i).R.re) l (𝓝 1) := by
    simpa only [Function.comp_def, Complex.one_re] using
      (Complex.continuous_re.tendsto (1 : ℂ)).comp hr
  have hlim : Tendsto
      (fun i => ‖(U i).R‖ ^ 2 - 4 * c ^ 2 * (U i).R.re)
      l (𝓝 (1 - 4 * c ^ 2)) := by
    simpa only [norm_one, one_pow, mul_one] using
      (hr.norm.pow 2).sub (hre.const_mul (4 * c ^ 2))
  refine hlim.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [(U i).normalized_wall p hp (hg i), hc i]

end Thermoviscous.Endpoint
