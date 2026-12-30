-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.ModalEnergy
public import Thermoviscous.Korn

@[expose] public section
noncomputable section
namespace Thermoviscous.PhysicalModes

open scoped RealInnerProductSpace

/-!
Dimensional spectral reduction for Theorems 4.1 and 5.1.

H represents real L² of the fluid, E the scalar Dirichlet form domain,
with periodicity where appropriate. The pressure phase is chosen real
and nonnegative. Axis 0 points along the logarithmic temperature gradient.
For a transverse channel take the axial derivative and the two transverse
velocity components to be zero.

The analytic inputs in `Cell.Laws` are the two Parseval formulas, the
eigenfunction Green formula, the dense weak derivative test system and the
frozen dimensional weak entropy equation. The relaxed work functional
is the stipulated isothermal energy balance of the paper. No momentum
equation or geometric realization of a spectrum is assumed.

The normalization divides by the common pressure amplitude and the
square root of fluid volume. It never divides by a pressure projection.
The pressure node is treated before normalization.
-/

set_option maxHeartbeats 1000000

/-! ## Dimensional gas constants -/

structure Gas where
  γ : ℝ
  ρ : ℝ
  cp : ℝ
  T : ℝ
  μ : ℝ
  κ : ℝ
  ω : ℝ
  g : ℝ
  hγ : 1 < γ
  hρ : 0 < ρ
  hcp : 0 < cp
  hT : 0 < T
  hμ : 0 < μ
  hκ : 0 < κ
  hω : 0 < ω
  hg : 0 < g

namespace Gas

variable (G : Gas)

/-- Volumetric heat capacity times background temperature. -/
def B : ℝ := G.ρ * G.cp * G.T

def cs : ℝ := Real.sqrt ((G.γ - 1) * G.cp * G.T)

def p₀ : ℝ := G.ρ * G.cs ^ 2 / G.γ

def ν : ℝ := G.μ / G.ρ

def α : ℝ := G.κ / (G.ρ * G.cp)

def pr : ℝ := G.μ * G.cp / G.κ

def c : ℝ :=
  Real.sqrt ((G.γ - 1) * G.pr * G.ω ^ 2 / (G.cs ^ 2 * G.g ^ 2))

def rate (e : ℝ) : ℝ := G.α * e

def x (e : ℝ) : ℝ := G.ω / G.rate e

/-- Common acoustic power density scale. -/
def scale (p : ℝ) : ℝ :=
  (G.γ - 1) / (2 * G.γ * G.p₀) * G.ω * p ^ 2

def mach (p : ℝ) : ℝ := p / (G.ρ * G.cs ^ 2)

def theta (p ke : ℝ) : ℝ :=
  2 / ((G.γ - 1) * (G.mach p) ^ 2) * (ke / G.κ) *
    (G.ω * G.ν / G.cs ^ 2)

theorem gamma_pos : 0 < G.γ := by
  linarith only [G.hγ]

theorem gamma_sub_pos : 0 < G.γ - 1 := sub_pos.mpr G.hγ

theorem B_pos : 0 < G.B :=
  mul_pos (mul_pos G.hρ G.hcp) G.hT

theorem cs_sq : G.cs ^ 2 = (G.γ - 1) * G.cp * G.T :=
  Real.sq_sqrt
    (mul_nonneg (mul_nonneg G.gamma_sub_pos.le G.hcp.le) G.hT.le)

theorem cs_pos : 0 < G.cs :=
  Real.sqrt_pos.mpr (mul_pos (mul_pos G.gamma_sub_pos G.hcp) G.hT)

theorem p₀_pos : 0 < G.p₀ :=
  div_pos (mul_pos G.hρ (pow_pos G.cs_pos 2)) G.gamma_pos

theorem ν_pos : 0 < G.ν := div_pos G.hμ G.hρ

theorem α_pos : 0 < G.α := div_pos G.hκ (mul_pos G.hρ G.hcp)

theorem pr_pos : 0 < G.pr := div_pos (mul_pos G.hμ G.hcp) G.hκ

theorem pr_eq : G.ρ * G.ν * G.cp / G.κ = G.pr := by
  unfold ν pr
  field_simp [G.hρ.ne', G.hκ.ne']

theorem coupling_rad_pos :
    0 < (G.γ - 1) * G.pr * G.ω ^ 2 / (G.cs ^ 2 * G.g ^ 2) :=
  div_pos
    (mul_pos (mul_pos G.gamma_sub_pos G.pr_pos) (pow_pos G.hω 2))
    (mul_pos (pow_pos G.cs_pos 2) (pow_pos G.hg 2))

theorem c_pos : 0 < G.c :=
  Real.sqrt_pos.mpr G.coupling_rad_pos

theorem c_sq :
    G.c ^ 2 =
      (G.γ - 1) * G.pr * G.ω ^ 2 / (G.cs ^ 2 * G.g ^ 2) :=
  Real.sq_sqrt G.coupling_rad_pos.le

theorem rate_pos {e : ℝ} (he : 0 < e) : 0 < G.rate e :=
  mul_pos G.α_pos he

theorem x_pos {e : ℝ} (he : 0 < e) : 0 < G.x e :=
  div_pos G.hω (G.rate_pos he)

theorem rate_x {e : ℝ} (he : 0 < e) :
    G.rate e * G.x e = G.ω := by
  unfold x
  exact mul_div_cancel₀ _ (G.rate_pos he).ne'

theorem diffusion (e : ℝ) :
    G.B * G.rate e = G.κ * G.T * e := by
  unfold B rate α
  field_simp [G.hρ.ne', G.hcp.ne']

theorem ideal_gas : G.γ * G.p₀ = (G.γ - 1) * G.B := by
  unfold p₀ B
  rw [G.cs_sq]
  field_simp [G.gamma_pos.ne']

theorem pressure_temperature (p : ℝ) :
    p / G.B = (G.γ - 1) / (G.γ * G.p₀) * p := by
  rw [G.ideal_gas]
  field_simp [G.gamma_sub_pos.ne', G.B_pos.ne']

theorem scale_eq (p : ℝ) :
    G.scale p = G.ω * p ^ 2 / (2 * G.B) := by
  unfold scale
  rw [mul_assoc (2 : ℝ) G.γ G.p₀, G.ideal_gas]
  field_simp [G.gamma_sub_pos.ne', G.B_pos.ne']

theorem scale_pos {p : ℝ} (hp : 0 < p) : 0 < G.scale p := by
  rw [G.scale_eq]
  exact div_pos (mul_pos G.hω (pow_pos hp 2))
    (mul_pos (by norm_num) G.B_pos)

/-- The velocity normalization turns the thermal coefficient into μ. -/
theorem viscosity_factor :
    G.c ^ 2 * (G.g / G.ω) ^ 2 * (G.κ * G.T) = G.μ := by
  rw [G.c_sq, G.cs_sq]
  unfold pr
  field_simp [G.gamma_sub_pos.ne', G.hcp.ne', G.hT.ne',
    G.hκ.ne', G.hg.ne', G.hω.ne']

theorem mach_pos {p : ℝ} (hp : 0 < p) : 0 < G.mach p :=
  div_pos hp (mul_pos G.hρ (pow_pos G.cs_pos 2))

theorem mach_pressure (p : ℝ) :
    G.mach p * G.ρ * G.cs ^ 2 = p := by
  unfold mach
  field_simp [G.hρ.ne', G.cs_pos.ne']

theorem mach_eq (p : ℝ) :
    G.mach p = p / (G.γ * G.p₀) := by
  unfold mach p₀
  rw [mul_div_cancel₀ _ G.gamma_pos.ne']

theorem temperature_eq :
    G.cs ^ 2 / ((G.γ - 1) * G.cp) = G.T := by
  rw [G.cs_sq]
  field_simp [G.gamma_sub_pos.ne', G.hcp.ne']

/-- The dimensional conduction figure of merit has no explicit gradient. -/
theorem theta_scale (p ke : ℝ) (hp : 0 < p) :
    G.c ^ 2 * (ke * G.T * G.g ^ 2) / G.scale p = G.theta p ke := by
  have h := Power.gradient_invariant G.γ G.ρ G.cs G.cp (G.mach p)
    G.ν G.ω G.κ ke G.g G.hγ G.hρ G.cs_pos G.hcp
    (G.mach_pos hp) G.hω G.hκ G.hg
  rw [G.c_sq]
  simpa only [scale, theta, p₀, G.temperature_eq, G.mach_pressure,
    G.pr_eq] using h

end Gas

/-! ## Real variational data -/

abbrev Axis := Fin 3

section RealPairings

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def square (f : H) : ℝ := ⟪f, f⟫

theorem square_nonneg (f : H) : 0 ≤ square f := by
  rw [square, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

private theorem flip_inner (f h : H) : ⟪f, h⟫ = ⟪h, f⟫ := by
  rw [real_inner_comm]

private theorem symmetric_square (f h : H) :
    2 * square ((1 / 2 : ℝ) • (f + h)) =
      (1 / 2 : ℝ) * square f + (1 / 2 : ℝ) * square h + ⟪f, h⟫ := by
  simp only [square, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right]
  rw [flip_inner h f]
  ring

end RealPairings

/--
The real and imaginary temperature fields are the components of T₁/T₀.
The velocity fields are dimensional. `one` represents the constant
function 1, `phi` the real Dirichlet eigenfunctions, and `Z`
multiplication by the square root of the bulk viscosity.
-/
structure Cell (H E : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  G : Gas
  one : H
  value : E → H
  d : Axis → E → H
  Z : H →ₗ[ℝ] H
  phi : ℕ → E
  eig : ℕ → ℝ
  p : ℝ
  ur : Axis → E
  ui : Axis → E
  tr : E
  ti : E

namespace Cell

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (A : Cell H E)

def volume : ℝ := ⟪A.one, A.one⟫

def form (f h : E) : ℝ :=
  ∑ i : Axis, ⟪A.d i f, A.d i h⟫

def coeff (f : H) (n : ℕ) : ℝ := ⟪f, A.value (A.phi n)⟫

def mode (f : E) (n : ℕ) : ℝ := A.coeff (A.value f) n

/--
All outside identities are given before the physical normalization.

The form Parseval formula uses the energy-orthonormal family
φₙ/√λₙ. The mixed Green identity is integration by parts with
exchanged derivative indices on the zero-wall-trace space.

The last two equations are the real and imaginary weak equations of
iω(Bϑ − p) + B g u∥ = κ T₀ Δϑ.
-/
structure Laws : Prop where
  volume_pos : 0 < A.volume
  pressure_nonneg : 0 ≤ A.p
  eig_pos : ∀ n, 0 < A.eig n
  parseval : ∀ f h : H,
    HasSum (fun n => A.coeff f n * A.coeff h n) ⟪f, h⟫
  form_parseval : ∀ f : E,
    HasSum (fun n => (A.form f (A.phi n)) ^ 2 / A.eig n) (A.form f f)
  green : ∀ (f : E) (n : ℕ),
    A.form f (A.phi n) = A.eig n * A.mode f n
  partials : ∃ (smooth : Set E) (D : Korn.WeakPartials E H smooth), D.d = A.d
  entropy : ∀ z : E,
    A.G.κ * A.G.T * A.form A.tr z -
      A.G.ω * A.G.B * ⟪A.value A.ti, A.value z⟫ +
      A.G.B * A.G.g * ⟪A.value (A.ur 0), A.value z⟫ = 0 ∧
    A.G.κ * A.G.T * A.form A.ti z +
      A.G.ω * (A.G.B * ⟪A.value A.tr, A.value z⟫ -
        A.p * ⟪A.one, A.value z⟫) +
      A.G.B * A.G.g * ⟪A.value (A.ui 0), A.value z⟫ = 0

theorem form_nonneg (f : E) : 0 ≤ A.form f f := by
  unfold form
  exact Finset.sum_nonneg fun _ _ => square_nonneg _

/-- The usual Dirichlet energy expansion follows from form Parseval
and the eigenfunction Green identity. -/
theorem energy_sum (h : A.Laws) (f : E) :
    HasSum (fun n => A.eig n * (A.mode f n) ^ 2) (A.form f f) := by
  have he :
      (fun n => A.eig n * (A.mode f n) ^ 2) =
      (fun n => (A.form f (A.phi n)) ^ 2 / A.eig n) := by
    funext n
    rw [h.green f n]
    field_simp [(h.eig_pos n).ne']
  rw [he]
  exact h.form_parseval f

/-! ## Full viscous loss and the axial remainder -/

def gradient (w : Axis → E) : ℝ :=
  ∑ i : Axis, A.form (w i) (w i)

def divergence (w : Axis → E) : H :=
  ∑ i : Axis, A.d i (w i)

def strain (w : Axis → E) : ℝ :=
  ∑ i : Axis, ∑ j : Axis,
    square ((1 / 2 : ℝ) • (A.d j (w i) + A.d i (w j)))

/-- Original stress dissipation of one real velocity component field. -/
def stress (w : Axis → E) : ℝ :=
  A.G.μ / 2 * (2 * A.strain w) +
    (square (A.Z (A.divergence w)) -
      (2 * A.G.μ / 3) * square (A.divergence w)) / 2

theorem cross_sum (h : A.Laws) (w : Axis → E) :
    (∑ i : Axis, ∑ j : Axis, ⟪A.d j (w i), A.d i (w j)⟫) =
      square (A.divergence w) := by
  unfold square divergence
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨_,D,hd⟩ := h.partials
  rw [← hd]
  exact D.exchange i j (w i) (w j)

theorem korn (h : A.Laws) (w : Axis → E) :
    2 * A.strain w = A.gradient w + square (A.divergence w) := by
  let M : Axis → Axis → ℝ := fun i j => square (A.d j (w i))
  have ht :
      (∑ i : Axis, ∑ j : Axis, M j i) =
        ∑ i : Axis, ∑ j : Axis, M i j := by
    rw [Finset.sum_comm]
  have hm : (∑ i : Axis, ∑ j : Axis, M i j) = A.gradient w := by
    rfl
  calc
    2 * A.strain w =
        ∑ i : Axis, ∑ j : Axis,
          ((1 / 2 : ℝ) * M i j + (1 / 2 : ℝ) * M j i +
            ⟪A.d j (w i), A.d i (w j)⟫) := by
      simp only [strain, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact symmetric_square (A.d j (w i)) (A.d i (w j))
    _ = A.gradient w + square (A.divergence w) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [ht, hm, A.cross_sum h w]
      ring

theorem stress_identity (h : A.Laws) (w : Axis → E) :
    A.stress w =
      A.G.μ / 2 * A.gradient w +
        (square (A.Z (A.divergence w)) +
          A.G.μ / 3 * square (A.divergence w)) / 2 := by
  unfold stress
  rw [A.korn h w]
  ring

theorem axial_gradient_le (w : Axis → E) :
    A.form (w 0) (w 0) ≤ A.gradient w := by
  unfold gradient
  exact Finset.single_le_sum
    (f := fun i : Axis => A.form (w i) (w i))
    (fun i _ => A.form_nonneg (w i)) (Finset.mem_univ 0)

theorem stress_ge_axial (h : A.Laws) (w : Axis → E) :
    A.G.μ / 2 * A.form (w 0) (w 0) ≤ A.stress w := by
  rw [A.stress_identity h w]
  have hm := A.G.hμ
  have hz := square_nonneg (A.Z (A.divergence w))
  have hd := square_nonneg (A.divergence w)
  have hr :
      0 ≤ (square (A.Z (A.divergence w)) +
        A.G.μ / 3 * square (A.divergence w)) / 2 := by
    positivity
  exact (mul_le_mul_of_nonneg_left (A.axial_gradient_le w)
    (by positivity : 0 ≤ A.G.μ / 2)).trans (le_add_of_nonneg_right hr)

def viscous : ℝ := A.stress A.ur + A.stress A.ui

def axial : ℝ :=
  A.G.μ / 2 *
    (A.form (A.ur 0) (A.ur 0) + A.form (A.ui 0) (A.ui 0))

def residual : ℝ := A.viscous - A.axial

theorem axial_nonneg : 0 ≤ A.axial := by
  exact mul_nonneg (div_nonneg A.G.hμ.le (by norm_num))
    (add_nonneg (A.form_nonneg _) (A.form_nonneg _))

theorem axial_le_viscous (h : A.Laws) : A.axial ≤ A.viscous := by
  unfold axial viscous
  rw [mul_add]
  exact add_le_add (A.stress_ge_axial h A.ur) (A.stress_ge_axial h A.ui)

theorem viscous_nonneg (h : A.Laws) : 0 ≤ A.viscous :=
  A.axial_nonneg.trans (A.axial_le_viscous h)

theorem residual_nonneg (h : A.Laws) : 0 ≤ A.residual :=
  sub_nonneg.mpr (A.axial_le_viscous h)

/-- The remainder contains exactly the other rows of the velocity
gradient and the two compressional corrections. -/
theorem residual_eq (h : A.Laws) :
    A.residual =
      A.G.μ / 2 *
        ((A.gradient A.ur - A.form (A.ur 0) (A.ur 0)) +
         (A.gradient A.ui - A.form (A.ui 0) (A.ui 0))) +
      (square (A.Z (A.divergence A.ur)) +
       square (A.Z (A.divergence A.ui)) +
       A.G.μ / 3 *
         (square (A.divergence A.ur) + square (A.divergence A.ui))) / 2 := by
  unfold residual viscous axial
  rw [A.stress_identity h A.ur, A.stress_identity h A.ui]
  ring

/-! ## Dimensional drive, thermal loss and acoustic work -/

/-- Negative entropy enthalpy flux paired with the background gradient. -/
def drive : ℝ :=
  -(A.G.g / 2) *
    (⟪A.G.B • A.value A.tr - A.p • A.one, A.value (A.ur 0)⟫ +
     ⟪A.G.B • A.value A.ti, A.value (A.ui 0)⟫)

def thermal : ℝ :=
  A.G.κ * A.G.T / 2 * (A.form A.tr A.tr + A.form A.ti A.ti)

/-- The relaxed isothermal acoustic energy balance. -/
def work : ℝ := A.drive - A.viscous - A.thermal

def conduction (ke : ℝ) : ℝ := A.volume * (ke * A.G.T * A.G.g ^ 2)

def efficiency (ke : ℝ) : ℝ := A.work / (A.drive + A.conduction ke)

theorem thermal_nonneg : 0 ≤ A.thermal :=
  mul_nonneg
    (div_nonneg (mul_nonneg A.G.hκ.le A.G.hT.le) (by norm_num))
    (add_nonneg (A.form_nonneg _) (A.form_nonneg _))

theorem conduction_pos (h : A.Laws) {ke : ℝ} (hke : 0 < ke) :
    0 < A.conduction ke :=
  mul_pos h.volume_pos
    (mul_pos (mul_pos hke A.G.hT) (pow_pos A.G.hg 2))

theorem drive_eq :
    A.drive = A.G.g / 2 *
      (A.p * ⟪A.one, A.value (A.ur 0)⟫ -
       A.G.B * ⟪A.value A.tr, A.value (A.ur 0)⟫ -
       A.G.B * ⟪A.value A.ti, A.value (A.ui 0)⟫) := by
  simp only [drive, inner_sub_left, real_inner_smul_left]
  ring

/-- The two temperature tests cancel the skew frequency pairing. -/
theorem entropy_test (h : A.Laws) :
    A.thermal +
      A.G.B * A.G.g / 2 *
        (⟪A.value A.tr, A.value (A.ur 0)⟫ +
         ⟪A.value A.ti, A.value (A.ui 0)⟫) =
      A.G.ω * A.p / 2 * ⟪A.one, A.value A.ti⟫ := by
  have hr := (h.entropy A.tr).1
  have hi := (h.entropy A.ti).2
  rw [flip_inner (A.value A.ti) (A.value A.tr),
    flip_inner (A.value (A.ur 0)) (A.value A.tr)] at hr
  rw [flip_inner (A.value (A.ui 0)) (A.value A.ti)] at hi
  unfold thermal
  linear_combination hr / 2 + hi / 2

/-- Pressure work after elimination of the thermal dissipation. -/
theorem pressure_work (h : A.Laws) :
    A.work =
      A.p / 2 *
        (A.G.g * ⟪A.one, A.value (A.ur 0)⟫ -
         A.G.ω * ⟪A.one, A.value A.ti⟫) - A.viscous := by
  unfold work
  rw [A.drive_eq]
  linear_combination -A.entropy_test h

theorem pressure_node (h : A.Laws) (hp : A.p = 0) :
    A.work = -A.viscous := by
  rw [A.pressure_work h, hp]
  ring

theorem node_nonpositive (h : A.Laws) (hp : A.p = 0) :
    A.work ≤ 0 := by
  rw [A.pressure_node h hp]
  exact neg_nonpos.mpr (A.viscous_nonneg h)

theorem pressure_pos (h : A.Laws) (hw : 0 < A.work) : 0 < A.p := by
  rcases lt_or_eq_of_le h.pressure_nonneg with hp | hp
  · exact hp
  · exact False.elim (hw.not_ge (A.node_nonpositive h hp.symm))

theorem drive_pos (h : A.Laws) (hw : 0 < A.work) : 0 < A.drive := by
  unfold work at hw
  linarith only [hw, A.viscous_nonneg h, A.thermal_nonneg]

/-! ## Modal normalization -/

def rootVol : ℝ := Real.sqrt A.volume

def powerUnit : ℝ := A.volume * A.G.scale A.p

/-- Multiplier of the fractional temperature coefficients. -/
def tScale : ℝ := A.G.B / (A.p * A.rootVol)

/-- Multiplier of the dimensional axial velocity coefficients. -/
def vScale : ℝ := A.tScale * (A.G.g / A.G.ω)

def x (n : ℕ) : ℝ := A.G.x (A.eig n)

def a (n : ℕ) : ℝ := (1 / A.rootVol) * A.coeff A.one n

def u (n : ℕ) : ℝ := A.vScale * A.mode (A.ur 0) n

def v (n : ℕ) : ℝ := A.vScale * A.mode (A.ui 0) n

def R (n : ℕ) : ℝ := A.tScale * A.mode A.tr n

def J (n : ℕ) : ℝ := A.tScale * A.mode A.ti n

def Q : ℝ := A.drive / A.powerUnit

def K : ℝ := A.thermal / A.powerUnit

def V : ℝ := A.axial / A.powerUnit

def F : ℝ := A.residual / A.powerUnit

def D (ke : ℝ) : ℝ := A.conduction ke / A.powerUnit

theorem root_pos (h : A.Laws) : 0 < A.rootVol :=
  Real.sqrt_pos.mpr h.volume_pos

theorem root_sq (h : A.Laws) : A.rootVol ^ 2 = A.volume :=
  Real.sq_sqrt h.volume_pos.le

theorem powerUnit_pos (h : A.Laws) (hp : 0 < A.p) :
    0 < A.powerUnit :=
  mul_pos h.volume_pos (A.G.scale_pos hp)

theorem x_pos (h : A.Laws) (n : ℕ) : 0 < A.x n :=
  A.G.x_pos (h.eig_pos n)

theorem F_nonneg (h : A.Laws) (hp : 0 < A.p) : 0 ≤ A.F :=
  div_nonneg (A.residual_nonneg h) (A.powerUnit_pos h hp).le

theorem D_pos (h : A.Laws) (hp : 0 < A.p) {ke : ℝ} (hke : 0 < ke) :
    0 < A.D ke :=
  div_pos (A.conduction_pos h hke) (A.powerUnit_pos h hp)

theorem weight (h : A.Laws) (n : ℕ) :
    (A.a n) ^ 2 = (A.coeff A.one n) ^ 2 / A.volume := by
  unfold a
  rw [← A.root_sq h]
  have hs := A.root_pos h
  field_simp

theorem projection_zero_iff (h : A.Laws) (n : ℕ) :
    A.a n = 0 ↔ A.coeff A.one n = 0 := by
  unfold a
  have hs : 1 / A.rootVol ≠ 0 :=
    div_ne_zero one_ne_zero (A.root_pos h).ne'
  rw [mul_eq_zero]
  exact or_iff_right hs

theorem forcing_factor (h : A.Laws) (hp : 0 < A.p) (n : ℕ) :
    A.G.B * A.a n = A.tScale * A.p * A.coeff A.one n := by
  unfold a tScale
  have hs := A.root_pos h
  field_simp

theorem velocity_factor :
    A.G.ω * A.vScale = A.tScale * A.G.g := by
  unfold vScale
  field_simp [A.G.hω.ne']

/-- This scalar calculation keeps the unscaled Green coefficient k
separate from the diffusion rate d. -/
private theorem projection_algebra
    {B d x ω k g p b a t m r j y z : ℝ}
    (hB : 0 < B) (hd : 0 < d)
    (hx : d * x = ω)
    (hk : B * d = k)
    (ha : B * a = t * p * b)
    (hm : ω * m = t * g)
    (hr : k * r - ω * B * j + B * g * y = 0)
    (hi : k * j + ω * (B * r - p * b) + B * g * z = 0) :
    Power.projected x a (m * y) (m * z) (t * r) (t * j) := by
  have hne := (mul_pos hB hd).ne'
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination
      t * hr + (t * r) * hk + (B * m * y - B * t * j) * hx +
        (B * y) * hm
  · apply mul_left_cancel₀ hne
    linear_combination
      t * hi + (t * j) * hk +
        (B * t * r - B * a + B * m * z) * hx -
        ω * ha + (B * z) * hm

/-- Testing the dimensional entropy equation against φₙ gives precisely
the projected equation used by `Power.Budget`. -/
theorem projected (h : A.Laws) (hp : 0 < A.p) (n : ℕ) :
    Power.projected (A.x n) (A.a n) (A.u n) (A.v n) (A.R n) (A.J n) := by
  have he := h.entropy (A.phi n)
  rw [h.green A.tr n, h.green A.ti n] at he
  unfold u v R J x
  refine projection_algebra
    (B := A.G.B) (d := A.G.rate (A.eig n))
    (ω := A.G.ω) (k := A.G.κ * A.G.T * A.eig n)
    (g := A.G.g) (p := A.p) (b := A.coeff A.one n)
    A.G.B_pos (A.G.rate_pos (h.eig_pos n))
    (A.G.rate_x (h.eig_pos n)) (A.G.diffusion (A.eig n))
    (A.forcing_factor h hp n) A.velocity_factor ?_ ?_
  · simpa only [mode, coeff, mul_assoc] using he.1
  · simpa only [mode, coeff, mul_assoc] using he.2

/-- The real and imaginary temperature responses, including unforced
modes. -/
theorem temperature_response (h : A.Laws) (hp : 0 < A.p) (n : ℕ) :
    A.R n =
      ((A.x n) ^ 2 * (A.a n - A.v n) - A.x n * A.u n) /
        (1 + (A.x n) ^ 2) ∧
    A.J n =
      (A.x n * (A.a n - A.v n) + (A.x n) ^ 2 * A.u n) /
        (1 + (A.x n) ^ 2) := by
  obtain ⟨hr, hi⟩ := A.projected h hp n
  have hd : 0 < 1 + (A.x n) ^ 2 := by positivity
  constructor
  · apply (eq_div_iff hd.ne').mpr
    linear_combination hr + A.x n * hi
  · apply (eq_div_iff hd.ne').mpr
    linear_combination hi - A.x n * hr

/-! ## Conversion factors for all three energy sums -/

theorem temperature_scale_sq (h : A.Laws) (hp : 0 < A.p) :
    A.powerUnit * A.tScale ^ 2 = A.G.B * A.G.ω / 2 := by
  rw [powerUnit, A.G.scale_eq, tScale, ← A.root_sq h]
  have hs := A.root_pos h
  have hb := A.G.B_pos
  field_simp

theorem drive_factors (h : A.Laws) (hp : 0 < A.p) :
    A.powerUnit * (1 / A.rootVol) * A.vScale = A.G.g / 2 * A.p ∧
    A.powerUnit * A.tScale * A.vScale = A.G.g / 2 * A.G.B := by
  have hs := A.root_pos h
  have hb := A.G.B_pos
  have hw := A.G.hω
  constructor
  · rw [powerUnit, A.G.scale_eq, vScale, tScale, ← A.root_sq h]
    field_simp
  · calc
      _ = (A.powerUnit * A.tScale ^ 2) * (A.G.g / A.G.ω) := by
        unfold vScale
        ring
      _ = _ := by
        rw [A.temperature_scale_sq h hp]
        field_simp

theorem thermal_factor (h : A.Laws) (hp : 0 < A.p) (n : ℕ) :
    A.powerUnit * A.tScale ^ 2 =
      A.G.κ * A.G.T / 2 * A.eig n * A.x n := by
  rw [A.temperature_scale_sq h hp]
  have hd := A.G.diffusion (A.eig n)
  have hx : A.G.rate (A.eig n) * A.x n = A.G.ω :=
    A.G.rate_x (h.eig_pos n)
  linear_combination A.x n / 2 * hd - A.G.B / 2 * hx

theorem viscous_factor (h : A.Laws) (hp : 0 < A.p) (n : ℕ) :
    A.powerUnit * A.G.c ^ 2 * A.vScale ^ 2 =
      A.G.μ / 2 * A.eig n * A.x n := by
  calc
    _ = A.powerUnit * A.tScale ^ 2 *
        (A.G.c ^ 2 * (A.G.g / A.G.ω) ^ 2) := by
      unfold vScale
      ring
    _ = _ := by
      rw [A.thermal_factor h hp n]
      linear_combination (A.eig n * A.x n / 2) * A.G.viscosity_factor

private theorem scaled_sum {f q : ℕ → ℝ} {S W : ℝ}
    (hs : 0 < S) (hq : HasSum q W)
    (he : ∀ n, S * f n = q n) :
    HasSum f (W / S) := by
  have hf : f = fun n => q n * S⁻¹ := by
    funext n
    rw [← he n]
    field_simp
  rw [hf, div_eq_mul_inv]
  exact hq.mul_right _

private theorem scaled_square {S b z x C e : ℝ}
    (hx : 0 < x) (he : S * b * z ^ 2 = C * e * x) (r j : ℝ) :
    S * (b * ((z * r) ^ 2 + (z * j) ^ 2) / x) =
      C * (e * r ^ 2 + e * j ^ 2) := by
  rw [← mul_div_assoc, div_eq_iff hx.ne']
  linear_combination (r ^ 2 + j ^ 2) * he

/-! ## Construction of the normalized convergent sums -/

theorem forcing_sum (h : A.Laws) :
    HasSum (fun n => (A.a n) ^ 2) 1 := by
  have hs : HasSum (fun n => (A.a n) ^ 2) (A.volume / A.volume) := by
    refine scaled_sum h.volume_pos (h.parseval A.one A.one) ?_
    intro n
    rw [A.weight h n, mul_div_cancel₀ _ h.volume_pos.ne', pow_two]
  rwa [div_self h.volume_pos.ne'] at hs

theorem drive_sum (h : A.Laws) (hp : 0 < A.p) :
    HasSum (fun n =>
      A.a n * A.u n - A.R n * A.u n - A.J n * A.v n) A.Q := by
  have hs :
      HasSum (fun n => A.G.g / 2 *
        (A.p * (A.coeff A.one n * A.mode (A.ur 0) n) -
         A.G.B * (A.mode A.tr n * A.mode (A.ur 0) n) -
         A.G.B * (A.mode A.ti n * A.mode (A.ui 0) n))) A.drive := by
    rw [A.drive_eq]
    exact ((((h.parseval A.one (A.value (A.ur 0))).mul_left A.p).sub
      ((h.parseval (A.value A.tr) (A.value (A.ur 0))).mul_left A.G.B)).sub
      ((h.parseval (A.value A.ti) (A.value (A.ui 0))).mul_left A.G.B)).mul_left
        (A.G.g / 2)
  unfold Q
  refine scaled_sum (A.powerUnit_pos h hp) hs ?_
  intro n
  obtain ⟨hf, ht⟩ := A.drive_factors h hp
  unfold a u v R J
  linear_combination
    (A.coeff A.one n * A.mode (A.ur 0) n) * hf -
    (A.mode A.tr n * A.mode (A.ur 0) n +
      A.mode A.ti n * A.mode (A.ui 0) n) * ht

theorem thermal_sum (h : A.Laws) (hp : 0 < A.p) :
    HasSum (fun n => ((A.R n) ^ 2 + (A.J n) ^ 2) / A.x n) A.K := by
  have hs := ((A.energy_sum h A.tr).add
    (A.energy_sum h A.ti)).mul_left (A.G.κ * A.G.T / 2)
  unfold K thermal
  refine scaled_sum (A.powerUnit_pos h hp) hs ?_
  intro n
  have ht :
      A.powerUnit * 1 * A.tScale ^ 2 =
        A.G.κ * A.G.T / 2 * A.eig n * A.x n := by
    rw [mul_one]
    exact A.thermal_factor h hp n
  simpa only [one_mul, R, J] using
    (scaled_square (A.x_pos h n) ht (A.mode A.tr n) (A.mode A.ti n))

theorem viscous_sum (h : A.Laws) (hp : 0 < A.p) :
    HasSum (fun n =>
      A.G.c ^ 2 * ((A.u n) ^ 2 + (A.v n) ^ 2) / A.x n) A.V := by
  have hs := ((A.energy_sum h (A.ur 0)).add
    (A.energy_sum h (A.ui 0))).mul_left (A.G.μ / 2)
  unfold V axial
  refine scaled_sum (A.powerUnit_pos h hp) hs ?_
  intro n
  exact scaled_square (A.x_pos h n) (A.viscous_factor h hp n)
    (A.mode (A.ur 0) n) (A.mode (A.ui 0) n)

/-- The budget is constructed from the dimensional data. In particular
none of the three normalized energy expansions is an input. -/
def budget (h : A.Laws) (hp : 0 < A.p) :
    Power.Budget A.G.c A.Q A.K A.V where
  x := A.x
  a := A.a
  u := A.u
  v := A.v
  R := A.R
  J := A.J
  hx := A.x_pos h
  entropy := A.projected h hp
  forcing := A.forcing_sum h
  drive := A.drive_sum h hp
  thermal := A.thermal_sum h hp
  viscous := A.viscous_sum h hp

/-! ## Explicit modal work and drive identities -/

def modalDrive (n : ℕ) : ℝ :=
  (A.a n * A.u n - A.a n * A.x n * A.v n +
    A.x n * ((A.u n) ^ 2 + (A.v n) ^ 2)) / (1 + (A.x n) ^ 2)

def modalWork (n : ℕ) : ℝ :=
  (A.a n * A.u n + A.a n * A.x n * A.v n -
    A.x n * (A.a n) ^ 2) / (1 + (A.x n) ^ 2) -
    A.G.c ^ 2 * ((A.u n) ^ 2 + (A.v n) ^ 2) / A.x n

theorem modal_drive_eq (h : A.Laws) (hp : 0 < A.p) (n : ℕ) :
    A.a n * A.u n - A.R n * A.u n - A.J n * A.v n =
      A.modalDrive n := by
  obtain ⟨hr, hi⟩ := A.projected h hp n
  have hR :
      (1 + (A.x n) ^ 2) * A.R n =
        (A.x n) ^ 2 * (A.a n - A.v n) - A.x n * A.u n := by
    linear_combination hr + A.x n * hi
  have hJ :
      (1 + (A.x n) ^ 2) * A.J n =
        A.x n * (A.a n - A.v n) + (A.x n) ^ 2 * A.u n := by
    linear_combination hi - A.x n * hr
  unfold modalDrive
  apply (eq_div_iff (by positivity : 1 + (A.x n) ^ 2 ≠ 0)).mpr
  linear_combination -A.u n * hR - A.v n * hJ

theorem modal_work_eq (h : A.Laws) (hp : 0 < A.p) (n : ℕ) :
    Power.objective 0 A.G.c (A.x n) (A.a n)
      (A.u n) (A.v n) (A.R n) (A.J n) = A.modalWork n := by
  rw [Power.reduce _ _ _ _ _ _ _ _ (A.x_pos h n) (A.projected h hp n)]
  unfold modalWork
  ring

/-- One identity gives the objective of both the power and the
conduction problems. -/
theorem modal_objective_eq (h : A.Laws) (hp : 0 < A.p) (l : ℝ) (n : ℕ) :
    Power.objective l A.G.c (A.x n) (A.a n)
      (A.u n) (A.v n) (A.R n) (A.J n) =
      A.modalWork n - l * A.modalDrive n := by
  rw [← A.modal_work_eq h hp n, ← A.modal_drive_eq h hp n]
  unfold Power.objective
  ring

/-- On a forced mode the usual unit-pressure formulas can also be used. -/
theorem forced_mode (n : ℕ) (ha : A.a n ≠ 0) :
    A.modalWork n =
      (A.a n) ^ 2 * Modes.work A.G.c (A.x n)
        (A.u n / A.a n) (A.v n / A.a n) ∧
    A.modalDrive n =
      (A.a n) ^ 2 * Modes.drive (A.x n)
        (A.u n / A.a n) (A.v n / A.a n) := by
  constructor
  · unfold modalWork Modes.work
    by_cases hx : A.x n = 0
    · simp only [hx, div_zero]
      field_simp
      ring
    · have hd : 0 < 1 + (A.x n) ^ 2 := by positivity
      field_simp
  · unfold modalDrive Modes.drive
    have hd : 0 < 1 + (A.x n) ^ 2 := by positivity
    field_simp

/-- At a vanishing projection the thermal contribution to the work
cancels the drive. The axial viscous loss remains. -/
theorem unforced_mode (n : ℕ) (ha : A.coeff A.one n = 0) :
    A.modalWork n =
      -(A.G.c ^ 2 * ((A.u n) ^ 2 + (A.v n) ^ 2) / A.x n) ∧
    A.modalDrive n =
      A.x n * ((A.u n) ^ 2 + (A.v n) ^ 2) / (1 + (A.x n) ^ 2) := by
  have hz : A.a n = 0 := by
    rw [a, ha, mul_zero]
  constructor
  · unfold modalWork
    rw [hz]
    ring
  · unfold modalDrive
    rw [hz]
    ring

theorem unforced_objective_nonpositive
    (h : A.Laws) (hp : 0 < A.p) {l : ℝ} (hl : 0 ≤ l)
    (n : ℕ) (ha : A.coeff A.one n = 0) :
    Power.objective l A.G.c (A.x n) (A.a n)
      (A.u n) (A.v n) (A.R n) (A.J n) ≤ 0 := by
  rw [A.modal_objective_eq h hp l n,
    (A.unforced_mode n ha).1, (A.unforced_mode n ha).2]
  have hx := A.x_pos h n
  have hv : 0 ≤ A.G.c ^ 2 * ((A.u n) ^ 2 + (A.v n) ^ 2) / A.x n := by
    positivity
  have hd :
      0 ≤ l * (A.x n * ((A.u n) ^ 2 + (A.v n) ^ 2) /
        (1 + (A.x n) ^ 2)) := by
    positivity
  exact sub_nonpos.mpr ((neg_nonpos.mpr hv).trans hd)

/-! ## Exact aggregate identities -/

theorem drive_series (h : A.Laws) (hp : 0 < A.p) :
    HasSum A.modalDrive (A.drive / A.powerUnit) := by
  have he :
      A.modalDrive =
        (fun n => A.a n * A.u n - A.R n * A.u n - A.J n * A.v n) := by
    funext n
    exact (A.modal_drive_eq h hp n).symm
  rw [he]
  exact A.drive_sum h hp

theorem work_normalized :
    A.work / A.powerUnit = A.Q - A.K - A.V - A.F := by
  unfold work Q K V F residual
  ring

theorem work_density (h : A.Laws) (hp : 0 < A.p) :
    A.work / A.volume =
      A.G.scale A.p * (A.Q - A.K - A.V - A.F) := by
  rw [← A.work_normalized]
  unfold powerUnit
  field_simp [h.volume_pos.ne', (A.G.scale_pos hp).ne']

theorem drive_density (h : A.Laws) (hp : 0 < A.p) :
    A.drive / A.volume = A.G.scale A.p * A.Q := by
  unfold Q powerUnit
  field_simp [h.volume_pos.ne', (A.G.scale_pos hp).ne']

theorem conduction_density (h : A.Laws) (ke : ℝ) :
    A.conduction ke / A.volume = ke * A.G.T * A.G.g ^ 2 := by
  unfold conduction
  field_simp [h.volume_pos.ne']

/-- Exact normalized objective before dropping the nonnegative
transverse and compressional remainder. -/
theorem objective_total (l : ℝ) :
    (A.work - l * A.drive + A.residual) / A.powerUnit =
      (1 - l) * A.Q - A.K - A.V := by
  unfold work residual Q K V
  ring

theorem objective_sum (h : A.Laws) (hp : 0 < A.p) (l : ℝ) :
    HasSum (fun n =>
      Power.objective l A.G.c (A.x n) (A.a n)
        (A.u n) (A.v n) (A.R n) (A.J n))
      ((A.work - l * A.drive + A.residual) / A.powerUnit) := by
  rw [A.objective_total l]
  exact ((A.budget h hp).spectral l).sum

theorem reduced_sum (h : A.Laws) (hp : 0 < A.p) (l : ℝ) :
    HasSum (fun n => A.modalWork n - l * A.modalDrive n)
      ((A.work - l * A.drive + A.residual) / A.powerUnit) := by
  have he :
      (fun n => A.modalWork n - l * A.modalDrive n) =
      (fun n => Power.objective l A.G.c (A.x n) (A.a n)
        (A.u n) (A.v n) (A.R n) (A.J n)) := by
    funext n
    exact (A.modal_objective_eq h hp l n).symm
  rw [he]
  exact A.objective_sum h hp l

theorem work_series (h : A.Laws) (hp : 0 < A.p) :
    HasSum A.modalWork ((A.work + A.residual) / A.powerUnit) := by
  simpa only [zero_mul, sub_zero] using A.reduced_sum h hp 0

/-- The physical work bound required by `Power.relaxed_power`. -/
theorem work_le_spectral (h : A.Laws) (hp : 0 < A.p) :
    A.work / A.volume ≤
      A.G.scale A.p * ((1 - 0) * A.Q - A.K - A.V) := by
  rw [A.work_density h hp]
  apply mul_le_mul_of_nonneg_left _ (A.G.scale_pos hp).le
  linarith only [A.F_nonneg h hp]

/-- Dimensional trial-field constraint for an arbitrary proposed
Carnot fraction. No sign assumption on the trial fraction is needed. -/
theorem trial_constraint (h : A.Laws) (hp : 0 < A.p) (ke l : ℝ)
    (ht : l * (A.drive + A.conduction ke) ≤ A.work) :
    l * A.D ke ≤ (1 - l) * A.Q - A.K - A.V := by
  calc
    l * A.D ke =
        (l * (A.drive + A.conduction ke) - l * A.drive) /
          A.powerUnit := by
      unfold D
      ring
    _ ≤ (A.work - l * A.drive) / A.powerUnit :=
      div_le_div_of_nonneg_right (sub_le_sub_right ht _)
        (A.powerUnit_pos h hp).le
    _ ≤ (A.work - l * A.drive + A.residual) / A.powerUnit :=
      div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (A.residual_nonneg h))
        (A.powerUnit_pos h hp).le
    _ = (1 - l) * A.Q - A.K - A.V := A.objective_total l

/-! ## Theorem 4.1 -/

/-- Dimensional work density bound, including a pressure node. -/
theorem acoustic_power (h : A.Laws) (hu : A.G.c < 1 / 2) :
    A.work / A.volume ≤
      (A.G.γ - 1) / (16 * A.G.γ) *
        (A.G.ω * A.p ^ 2 / A.G.p₀) *
        ((1 - 4 * A.G.c ^ 2) / A.G.c ^ 2) := by
  rcases lt_or_eq_of_le h.pressure_nonneg with hp | hp
  · rw [A.work_density h hp]
    exact Power.acoustic_power (A.budget h hp)
      A.G.γ A.G.ω A.p A.G.p₀ A.F
      A.G.hγ A.G.hω A.G.p₀_pos A.G.c_pos hu (A.F_nonneg h hp)
  · calc
      A.work / A.volume ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (A.node_nonpositive h hp.symm) h.volume_pos.le
      _ = _ := by
        rw [← hp]
        ring

/-! ## Theorem 5.1 -/

theorem normalized_conduction (h : A.Laws) (hp : 0 < A.p) (ke : ℝ) :
    A.D ke = ke * A.G.T * A.G.g ^ 2 / A.G.scale A.p := by
  unfold D conduction powerUnit
  field_simp [h.volume_pos.ne', (A.G.scale_pos hp).ne']

theorem theta_eq (h : A.Laws) (hp : 0 < A.p) (ke : ℝ) :
    A.G.c ^ 2 * A.D ke = A.G.theta A.p ke := by
  rw [A.normalized_conduction h hp ke, ← mul_div_assoc]
  exact A.G.theta_scale A.p ke hp

theorem theta_pos (h : A.Laws) (hp : 0 < A.p) {ke : ℝ} (hke : 0 < ke) :
    0 < A.G.theta A.p ke := by
  rw [← A.theta_eq h hp ke]
  exact mul_pos (pow_pos A.G.c_pos 2) (A.D_pos h hp hke)

theorem efficiency_eq (h : A.Laws) (hp : 0 < A.p) (ke : ℝ) :
    A.efficiency ke = (A.Q - A.K - A.V - A.F) / (A.Q + A.D ke) := by
  rw [efficiency, ← A.work_normalized, Q, D, ← add_div,
    div_div_div_cancel_right₀ (A.powerUnit_pos h hp).ne']

theorem efficiency_constraint (h : A.Laws) {ke : ℝ}
    (hke : 0 < ke) (hw : 0 < A.work) :
    A.efficiency ke * A.D ke ≤
      (1 - A.efficiency ke) * A.Q - A.K - A.V := by
  have hp := A.pressure_pos h hw
  have hd : 0 < A.drive + A.conduction ke :=
    add_pos (A.drive_pos h hw) (A.conduction_pos h hke)
  apply A.trial_constraint h hp ke (A.efficiency ke)
  unfold efficiency
  exact le_of_eq (div_mul_cancel₀ _ hd.ne')

/-- The physical form of the implicit and inverse conduction envelopes.
The positive pressure needed for normalization follows from positive work. -/
theorem with_conduction (h : A.Laws) (ke : ℝ)
    (hke : 0 < ke) (hw : 0 < A.work) :
    0 < A.efficiency ke ∧
    A.efficiency ke < 1 ∧
    2 * A.G.c < 1 - A.efficiency ke ∧
    A.G.theta A.p ke ≤
      Limits.thetaMax Limits.Wave.hybrid (A.efficiency ke) ∧
    A.efficiency ke ≤
      Limits.lambdaMax Limits.Wave.hybrid (A.G.theta A.p ke) := by
  have hp := A.pressure_pos h hw
  have hw' : 0 < A.Q - A.K - A.V - A.F := by
    rw [← A.work_normalized]
    exact div_pos hw (A.powerUnit_pos h hp)
  have hb := Power.with_conduction (A.budget h hp)
    (A.D ke) A.F A.G.c_pos (A.D_pos h hp hke) (A.F_nonneg h hp) hw'
  rw [A.efficiency_eq h hp ke, ← A.theta_eq h hp ke]
  exact hb

/-- The same envelope with the Mach-number expression written out. -/
theorem conduction_envelope (h : A.Laws) (ke : ℝ)
    (hke : 0 < ke) (hw : 0 < A.work) :
    let M := A.p / (A.G.γ * A.G.p₀)
    let Θ := 2 / ((A.G.γ - 1) * M ^ 2) * (ke / A.G.κ) *
      (A.G.ω * A.G.ν / A.G.cs ^ 2)
    let l := A.work / (A.drive + A.conduction ke)
    0 < l ∧ l < 1 ∧ 2 * A.G.c < 1 - l ∧
      Θ ≤ Envelope.value l (Envelope.rad l) ∧
      l ≤ Limits.lambdaMax Limits.Wave.hybrid Θ := by
  obtain ⟨hl, hu, hc, ht, hi⟩ := A.with_conduction h ke hke hw
  have hm : A.efficiency ke ∈ Set.Ioo (0 : ℝ) 1 := ⟨hl, hu⟩
  rw [Axial.common_envelope hm] at ht
  have he :
      A.G.theta A.p ke =
        2 / ((A.G.γ - 1) * (A.p / (A.G.γ * A.G.p₀)) ^ 2) *
          (ke / A.G.κ) * (A.G.ω * A.G.ν / A.G.cs ^ 2) := by
    unfold Gas.theta
    rw [A.G.mach_eq]
  rw [he] at ht hi
  exact ⟨hl, hu, hc, ht, hi⟩

end Cell

end Thermoviscous.PhysicalModes
