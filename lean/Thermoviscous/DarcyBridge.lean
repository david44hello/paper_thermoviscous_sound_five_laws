-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.CellEnergy
@[expose] public section
noncomputable section
namespace Thermoviscous.DarcyBridge

open Real Filter Topology Asymptotics
open scoped RealInnerProductSpace

set_option maxHeartbeats 1000000

/- The additional header import supplies CellEnergy.Response and regenerator.

   E is the real periodic zero-wall-trace fluid space with inner product
   ∫ κ ∇u · ∇v. H is real fluid L², j is inclusion and oneF is the
   constant function 1. All integrals are unnormalized.

   Outside inputs are the weak Poisson solver, the solenoidal Stokes
   problem, a nonzero-flux trial field, Dirichlet Poincaré, and the
   harmonic weak equations below. The Darcy approximation is imposed
   before the reduction. The pressure phase is chosen real positive
   and the axial orientation makes the gradient positive. -/

structure Cell (E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  Y : ℝ
  φ : ℝ
  κ : ℝ
  lam : ℝ
  ρ : ℝ
  cp : ℝ
  μ : ℝ
  T : ℝ
  γ : ℝ
  p : ℝ
  c : ℝ
  basic : 0 < Y ∧ 0 < φ ∧ 0 < κ ∧ 0 < lam ∧ 0 < ρ ∧ 0 < cp
  gas : 0 < μ ∧ 0 < T ∧ 1 < γ ∧ 0 < p ∧ 0 < c
  j : E →ₗ[ℝ] H
  oneF : H
  volume : ⟪oneF,oneF⟫ = φ*Y
  L : H → E
  poisson : ∀ r z, ⟪L r,z⟫ = ⟪r,j z⟫
  poincare : ∀ z, ‖j z‖^2 ≤ 1/(κ*lam)*‖z‖^2
  sol : Submodule ℝ (E × E × E)
  wx : E
  wy : E
  wz : E
  admissible : (wx,wy,wz) ∈ sol
  percolates : ∃ x y z, (x,y,z) ∈ sol ∧ ⟪oneF,j x⟫ ≠ 0
  stokes : ∀ x y z, (x,y,z) ∈ sol →
    ⟪wx,x⟫ + ⟪wy,y⟫ + ⟪wz,z⟫ = κ*⟪oneF,j x⟫

namespace Cell

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Cell E H)

def V := d.φ*d.Y
def wt := d.κ • d.L d.oneF
def k := ⟪d.oneF,d.j d.wx⟫ / d.Y
def kt := ⟪d.oneF,d.j d.wt⟫ / d.Y
def R := d.kt / (d.φ*d.κ*d.V)
def ψ := (d.κ*d.V)⁻¹ • d.wt
def shear := (d.φ/d.k) • d.j d.wx - d.oneF
def ψsh := (-d.V⁻¹) • d.L d.shear

def Pr := d.μ*d.cp/d.κ
def cs := √((d.γ-1)*d.cp*d.T)
def β := √(d.Pr*(d.γ-1))
def α := d.κ/(d.ρ*d.cp)
def τ := 1/(d.α*d.lam)
def xr (ω : ℝ) := ω*d.kt/(d.φ*d.α)
def x₁ (ω : ℝ) := ω*d.τ
def grad (ω : ℝ) := ω*d.β/(d.c*d.cs)
def K (ω : ℝ) := d.ρ*d.cp*d.T*d.grad ω*d.Y
def a := 2*d.c*√(d.kt/d.k)

/-- Whole-cell pressure power, velocity unit and temperature unit. -/
def P (ω : ℝ) := d.p^2*(d.grad ω)^2*d.k/(8*d.μ)*d.Y
def speed (ω : ℝ) := d.p*d.grad ω*d.k/(2*d.μ)
def s (ω : ℝ) := √(2*d.T*d.P ω)

def C (z : E) := (d.ρ*d.cp) • d.L (d.j z)
def adv (ω : ℝ) := d.K ω • (d.ψ-d.ψsh)
def f (ω : ℝ) := (ω*d.V*d.p/d.s ω) • d.ψ
def g (ω : ℝ) := (d.speed ω/d.s ω) • d.adv ω
def u (ω r : ℝ) := r/d.speed ω
def U (ω : ℝ) (A : E) := (d.s ω)⁻¹ • A

def shape := √(d.k/d.kt)*‖d.ψ-d.ψsh‖/√d.R
def ε (ω : ℝ) := d.xr ω/d.c*d.shape
def attenuation (ω : ℝ) := CellEnergy.penalty d.a (d.x₁ ω) (d.ε ω)
def err (ω : ℝ) := 1-d.attenuation ω/d.a
def onset := 2*√(d.Pr*(d.γ-1)*(d.kt/d.k))

theorem stokes_work :
    ‖d.wx‖^2 + ‖d.wy‖^2 + ‖d.wz‖^2 = d.κ*⟪d.oneF,d.j d.wx⟫ := by
  simpa only [real_inner_self_eq_norm_sq] using
    d.stokes d.wx d.wy d.wz d.admissible

theorem wt_test (z : E) : ⟪d.wt,z⟫ = d.κ*⟪d.oneF,d.j z⟫ := by
  rw [wt,real_inner_smul_left,d.poisson]

theorem permeability : 0 < d.k ∧ d.k ≤ d.kt ∧ 0 < d.kt := by
  obtain ⟨hY,_,hκ,_,_,_⟩ := d.basic
  have hp : 0 < d.κ*⟪d.oneF,d.j d.wx⟫ := by
    rw [← d.stokes_work]
    by_contra! hn
    have hz (t : E) (ht : ‖t‖^2 ≤ 0) : t = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _)))
    have hx := sq_nonneg ‖d.wx‖
    have hy := sq_nonneg ‖d.wy‖
    have hw := sq_nonneg ‖d.wz‖
    obtain ⟨x,y,z,had,hne⟩ := d.percolates
    have he := d.stokes x y z had
    rw [hz d.wx (by linarith),hz d.wy (by linarith),hz d.wz (by linarith)] at he
    exact mul_ne_zero hκ.ne' hne (by simpa using he.symm)
  have hm := pos_of_mul_pos_right hp hκ.le
  have ht : ‖d.wt‖^2 = d.κ*⟪d.oneF,d.j d.wt⟫ := by
    rw [← real_inner_self_eq_norm_sq,d.wt_test]
  have hd := sq_nonneg ‖d.wt-d.wx‖
  rw [norm_sub_sq_real,ht,d.wt_test] at hd
  have hi : ⟪d.oneF,d.j d.wx⟫ ≤ ⟪d.oneF,d.j d.wt⟫ := by
    apply le_of_mul_le_mul_left _ hκ
    linarith only [hd,d.stokes_work,sq_nonneg ‖d.wy‖,sq_nonneg ‖d.wz‖]
  exact ⟨div_pos hm hY,div_le_div_of_nonneg_right hi hY.le,
    div_pos (hm.trans_le hi) hY⟩

theorem constants :
    0 < d.V ∧ 0 < d.R ∧ 0 < d.α ∧ 0 < d.τ ∧
    0 < d.cs ∧ 0 < d.β ∧ 0 < d.a := by
  obtain ⟨hY,hφ,hκ,hl,hρ,hcp⟩ := d.basic
  obtain ⟨hμ,hT,hγ,_,hc⟩ := d.gas
  obtain ⟨hk,_,ht⟩ := d.permeability
  have hg := sub_pos.mpr hγ
  unfold R V τ α cs β Pr a
  exact ⟨by positivity,by positivity,by positivity,by positivity,
    by positivity,by positivity,by positivity⟩

variable {ω : ℝ}

theorem scales (hω : 0 < ω) :
    0 < d.grad ω ∧ 0 < d.K ω ∧ 0 < d.P ω ∧
    0 < d.speed ω ∧ 0 < d.s ω := by
  obtain ⟨hY,_,_,_,hρ,hcp⟩ := d.basic
  obtain ⟨hμ,hT,_,hp,hc⟩ := d.gas
  obtain ⟨_,_,_,_,hcs,hβ,_⟩ := d.constants
  have hk := d.permeability.1
  unfold s P speed K grad
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem flux_eq : ⟪d.oneF,d.j d.wx⟫ = d.k*d.Y := by
  exact (div_mul_cancel₀ _ d.basic.1.ne').symm

theorem shear_mean : ⟪d.oneF,d.shear⟫ = 0 := by
  have hk := d.permeability.1
  rw [shear,inner_sub_right,real_inner_smul_right,d.flux_eq,d.volume]
  field_simp
  ring

theorem ψ_test (z : E) : ⟪d.ψ,z⟫ = ⟪d.oneF,d.j z⟫/d.V := by
  obtain ⟨_,_,hκ,_,_,_⟩ := d.basic
  have hV := d.constants.1
  rw [ψ,real_inner_smul_left,d.wt_test]
  field_simp

theorem ψ_energy : ‖d.ψ‖^2 = d.R := by
  obtain ⟨hY,hφ,hκ,_,_,_⟩ := d.basic
  rw [← real_inner_self_eq_norm_sq,d.ψ_test,ψ,map_smul,real_inner_smul_right]
  unfold R kt V
  field_simp

theorem adv_test (ω : ℝ) (z : E) :
    ⟪d.adv ω,z⟫ =
      d.ρ*d.cp*d.T*d.grad ω/d.k*⟪d.j d.wx,d.j z⟫ := by
  obtain ⟨hY,hφ,_,_,_,_⟩ := d.basic
  have hk := d.permeability.1
  rw [adv,real_inner_smul_left,inner_sub_left,d.ψ_test,ψsh,
    real_inner_smul_left,d.poisson,shear,inner_sub_left,real_inner_smul_left]
  unfold K V
  field_simp
  ring

theorem capacity_test (x y : E) :
    ⟪d.C x,y⟫ = d.ρ*d.cp*⟪d.j x,d.j y⟫ := by
  rw [C,real_inner_smul_left,d.poisson]

theorem capacity (x : E) : ‖d.C x‖ ≤ d.τ*‖x‖ := by
  obtain ⟨_,_,hκ,hl,hρ,hcp⟩ := d.basic
  obtain ⟨_,_,_,hτ,_,_,_⟩ := d.constants
  let r := √(1/(d.κ*d.lam))
  have hr : r^2 = 1/(d.κ*d.lam) := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hj (z : E) : ‖d.j z‖ ≤ r*‖z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hr]
    exact d.poincare z
  by_cases hn : d.C x = 0
  · rw [hn,norm_zero]
    exact mul_nonneg hτ.le (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
  calc
    _ = d.ρ*d.cp*⟪d.j x,d.j (d.C x)⟫ := by
      rw [← sq,← real_inner_self_eq_norm_sq,d.capacity_test]
    _ ≤ d.ρ*d.cp*(r*‖x‖*(r*‖d.C x‖)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul (hj x) (hj _) (norm_nonneg _) (by positivity))
    _ = d.ρ*d.cp*(r^2*(‖x‖*‖d.C x‖)) := by ring
    _ = _ := by rw [hr]; unfold τ α; field_simp

theorem invariant (hω : 0 < ω) :
    ω/(d.cs*d.grad ω)*√(d.Pr*(d.γ-1)) = d.c := by
  obtain ⟨_,_,_,_,hcs,hβ,_⟩ := d.constants
  obtain ⟨_,_,_,_,hc⟩ := d.gas
  change ω/(d.cs*d.grad ω)*d.β = d.c
  unfold grad
  field_simp

theorem grad_sq (ω : ℝ) :
    (d.grad ω)^2 = ω^2*d.μ/(d.c^2*d.κ*d.T) := by
  obtain ⟨_,_,hκ,_,_,hcp⟩ := d.basic
  obtain ⟨hμ,hT,hγ,_,hc⟩ := d.gas
  have hg := sub_pos.mpr hγ
  unfold grad β cs Pr
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp

theorem frequency_scale (ω : ℝ) :
    d.x₁ ω = ω/(d.α*d.lam) ∧
    d.x₁ ω = d.φ/(d.lam*d.kt)*d.xr ω := by
  obtain ⟨_,hφ,_,hl,_,_⟩ := d.basic
  obtain ⟨_,_,hα,_,_,_,_⟩ := d.constants
  have ht := d.permeability.2.2
  unfold x₁ τ xr
  constructor <;> field_simp

theorem power_scale (ω : ℝ) :
    d.μ*d.Y/(2*d.k)*(d.speed ω)^2 = d.P ω := by
  have hk := d.permeability.1
  have hμ := d.gas.1
  unfold speed P
  field_simp
  ring

theorem s_sq (hω : 0 < ω) : (d.s ω)^2 = 2*d.T*d.P ω := by
  obtain ⟨_,hT,_,_,_⟩ := d.gas
  obtain ⟨_,_,hP,_,_⟩ := d.scales hω
  exact Real.sq_sqrt (by positivity)

private theorem same_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2 = y^2) : x = y :=
  le_antisymm (le_of_sq_le_sq h.le hy) (le_of_sq_le_sq h.ge hx)

theorem speed_scale (hω : 0 < ω) :
    d.speed ω/d.s ω = √(d.k/(d.μ*d.T*d.Y)) := by
  obtain ⟨hY,_,_,_,_,_⟩ := d.basic
  obtain ⟨hμ,hT,_,_,_⟩ := d.gas
  obtain ⟨_,_,_,hv,hs⟩ := d.scales hω
  have hk := d.permeability.1
  apply same_sq (by positivity) (by positivity)
  rw [div_pow,d.s_sq hω,← d.power_scale,Real.sq_sqrt (by positivity)]
  field_simp

theorem norm_f (hω : 0 < ω) : ‖d.f ω‖ = 2*d.c*√(d.kt/d.k) := by
  obtain ⟨hY,hφ,hκ,_,_,_⟩ := d.basic
  obtain ⟨hμ,hT,_,hp,hc⟩ := d.gas
  obtain ⟨hk,_,ht⟩ := d.permeability
  apply same_sq (norm_nonneg _) (by positivity)
  rw [f,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,d.ψ_energy,
    div_pow,d.s_sq hω,mul_pow (2*d.c),Real.sq_sqrt (by positivity)]
  unfold P R V
  rw [d.grad_sq]
  field_simp
  ring

theorem remainder_scale (ω : ℝ) :
    √(d.k/(d.μ*d.T*d.Y))*d.K ω*√d.R =
      d.xr ω/d.c*√(d.k/d.kt) := by
  obtain ⟨hY,hφ,hκ,_,hρ,hcp⟩ := d.basic
  obtain ⟨hμ,hT,_,_,hc⟩ := d.gas
  obtain ⟨hk,_,ht⟩ := d.permeability
  obtain ⟨_,hR,hα,_,hcs,hβ,_⟩ := d.constants
  by_cases hw : ω = 0
  · simp [hw,K,grad,xr]
  have he :
      (√(d.k/(d.μ*d.T*d.Y))*d.K ω*√d.R)^2 =
      (d.xr ω/d.c*√(d.k/d.kt))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hR.le,
      mul_pow,Real.sq_sqrt (by positivity)]
    unfold K R V xr α
    rw [mul_pow (_ * d.grad ω) d.Y,mul_pow _ (d.grad ω),d.grad_sq]
    field_simp
  rcases lt_or_gt_of_ne hw with hn|hp
  · have hK : d.K ω ≤ 0 := by
      unfold K grad
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hn.le hβ.le) (by positivity))) hY.le
    have hr : d.xr ω ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hn.le ht.le) (by positivity)
    apply neg_injective
    apply same_sq
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hK) (Real.sqrt_nonneg _))
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hr hc.le) (Real.sqrt_nonneg _))
    · simpa only [neg_sq] using he
  · obtain ⟨_,hK,_,_,_⟩ := d.scales hp
    have hr : 0 < d.xr ω := by unfold xr; positivity
    exact same_sq (by positivity) (by positivity) he

theorem norm_g (hω : 0 < ω) : ‖d.g ω‖ = d.ε ω := by
  obtain ⟨_,hK,_,hv,hs⟩ := d.scales hω
  have hr := Real.sqrt_pos.mpr d.constants.2.1
  rw [g,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hv hs),
    adv,norm_smul,Real.norm_eq_abs,abs_of_pos hK,d.speed_scale hω]
  calc
    _ = (√(d.k/(d.μ*d.T*d.Y))*d.K ω*√d.R)*‖d.ψ-d.ψsh‖/√d.R := by
      field_simp
    _ = _ := by rw [d.remainder_scale]; unfold ε shape; ring

/-- Real and imaginary weak equations with physical Darcy velocity
    (r + i t) wν/k and physical temperature A + i B. -/
def Weak (ω r t : ℝ) (A B : E) : Prop :=
  (∀ z, ⟪A,z⟫ - ω*(d.ρ*d.cp*⟪d.j B,d.j z⟫) =
    -(r/d.k)*(d.ρ*d.cp*d.T*d.grad ω)*⟪d.j d.wx,d.j z⟫) ∧
  (∀ z, ⟪B,z⟫ + ω*(d.ρ*d.cp*⟪d.j A,d.j z⟫) =
    ω*d.p*⟪d.oneF,d.j z⟫ -
      (t/d.k)*(d.ρ*d.cp*d.T*d.grad ω)*⟪d.j d.wx,d.j z⟫)

private theorem eq_of_tests {x y : E} (h : ∀ z, ⟪x,z⟫ = ⟪y,z⟫) : x = y := by
  have he : ‖x-y‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,h,sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

variable {r t : ℝ} {A B : E}

theorem response (hω : 0 < ω) (h : d.Weak ω r t A B) :
    CellEnergy.Response d.C (d.f ω) (d.g ω) (d.U ω A) (d.U ω B)
      (d.u ω r) (d.u ω t) ω d.τ := by
  obtain ⟨hV,_,_,hτ,_,_,_⟩ := d.constants
  obtain ⟨_,_,_,hv,hs⟩ := d.scales hω
  have hk := d.permeability.1
  refine ⟨hω,hτ,?_,d.capacity,?_,?_⟩
  · intro x y
    rw [real_inner_comm,d.capacity_test,d.capacity_test,real_inner_comm]
  · apply eq_of_tests
    intro z
    simp only [u,U,g,inner_sub_left,real_inner_smul_left,
      d.capacity_test,map_smul,d.adv_test]
    calc
      _ = (-(r/d.k)*(d.ρ*d.cp*d.T*d.grad ω)*⟪d.j d.wx,d.j z⟫)/d.s ω := by
        field_simp
      _ = _ := by rw [← h.1 z]; ring
  · apply eq_of_tests
    intro z
    simp only [u,U,f,g,inner_sub_left,inner_add_left,real_inner_smul_left,
      d.capacity_test,map_smul,d.ψ_test,d.adv_test]
    calc
      _ = (ω*d.p*⟪d.oneF,d.j z⟫ -
          (t/d.k)*(d.ρ*d.cp*d.T*d.grad ω)*⟪d.j d.wx,d.j z⟫)/d.s ω := by
        field_simp
      _ = _ := by rw [← h.2 z]; ring

/-- Physical powers computed from the integrated Darcy and thermal fields. -/
def visc (r t : ℝ) := d.μ/(2*d.κ)*((r/d.k)^2+(t/d.k)^2)*
  (‖d.wx‖^2+‖d.wy‖^2+‖d.wz‖^2)
def D (r t : ℝ) (A B : E) := d.visc r t + (‖A‖^2+‖B‖^2)/(2*d.T)
def Q (ω r t : ℝ) (A B : E) :=
  d.p*r*d.grad ω*d.Y/2 - d.ρ*d.cp*d.grad ω/(2*d.k)*
    (r*⟪d.j d.wx,d.j A⟫ + t*⟪d.j d.wx,d.j B⟫)

theorem visc_eq (r t : ℝ) :
    d.visc r t = d.μ*d.Y/(2*d.k)*(r^2+t^2) := by
  obtain ⟨_,_,hκ,_,_,_⟩ := d.basic
  have hk := d.permeability.1
  rw [visc,d.stokes_work,d.flux_eq]
  field_simp

theorem diss_eq (hω : 0 < ω) (r t : ℝ) (A B : E) :
    d.D r t A B = d.P ω*CellEnergy.diss
      (d.U ω A) (d.U ω B) (d.u ω r) (d.u ω t) := by
  obtain ⟨_,hT,_,_,_⟩ := d.gas
  obtain ⟨_,_,hP,hv,hs⟩ := d.scales hω
  have hk := d.permeability.1
  rw [D,d.visc_eq,CellEnergy.diss,mul_add (d.P ω)]
  refine congrArg₂ (fun x y : ℝ => x+y) ?_ ?_
  · rw [← d.power_scale]
    unfold u
    field_simp
  · simp only [U,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,d.s_sq hω]
    field_simp

theorem base_eq (hω : 0 < ω) (r : ℝ) :
    d.p*r*d.grad ω*d.Y/2 = d.P ω*(2*1*d.u ω r) := by
  obtain ⟨hμ,_,_,hp,_⟩ := d.gas
  have hg := (d.scales hω).1
  have hk := d.permeability.1
  unfold P u speed
  field_simp
  ring

theorem drive_eq (hω : 0 < ω) (r t : ℝ) (A B : E) :
    d.Q ω r t A B = d.P ω*CellEnergy.drive
      (d.g ω) (d.U ω A) (d.U ω B) (d.u ω r) (d.u ω t) 1 := by
  obtain ⟨_,hT,_,_,_⟩ := d.gas
  obtain ⟨_,_,_,hv,hs⟩ := d.scales hω
  have hk := d.permeability.1
  have hP : d.P ω = (d.s ω)^2/(2*d.T) := by
    rw [d.s_sq hω]; field_simp
  rw [Q,CellEnergy.drive,mul_sub]
  refine congrArg₂ (fun x y : ℝ => x-y) (d.base_eq hω r) ?_
  simp only [u,U,g,real_inner_smul_left,real_inner_smul_right,d.adv_test]
  rw [hP]
  field_simp

theorem drive_remainder (hω : 0 < ω) (r t : ℝ) (A B : E) :
    |d.Q ω r t A B - d.p*r*d.grad ω*d.Y/2| ≤ d.ε ω/2*d.D r t A B := by
  obtain ⟨_,_,hP,_,_⟩ := d.scales hω
  rw [d.drive_eq hω,d.base_eq hω,d.diss_eq hω,← mul_sub,abs_mul,
    abs_of_pos hP,← d.norm_g hω,mul_left_comm (‖d.g ω‖/2)]
  exact mul_le_mul_of_nonneg_left (CellEnergy.fluctuation _ _ _ _ _ _) hP.le

theorem factor (ω : ℝ) :
    d.attenuation ω = d.a*(1-d.err ω) := by
  obtain ⟨_,_,_,_,_,_,ha⟩ := d.constants
  rw [err,sub_sub_cancel,mul_div_cancel₀ _ ha.ne']

theorem window (hω : 0 < ω) (hx : d.x₁ ω < 1) :
    0 < d.attenuation ω ∧ 0 ≤ d.err ω ∧
    d.err ω ≤ (d.x₁ ω)^2+d.a*d.ε ω/2 := by
  obtain ⟨_,_,_,hτ,_,_,ha⟩ := d.constants
  have he : 0 ≤ d.ε ω := (d.norm_g hω) ▸ norm_nonneg (d.g ω)
  have hw := CellEnergy.penalty_window ha (mul_pos hω hτ).le hx he
  refine ⟨hw.1,?_,?_⟩
  · unfold err
    exact sub_nonneg.mpr ((div_le_iff₀ ha).mpr (by rw [one_mul]; exact hw.2.2))
  · have hl : 1-((d.x₁ ω)^2+d.a*d.ε ω/2) ≤ d.attenuation ω/d.a := by
      rw [le_div_iff₀ ha,mul_comm]
      exact hw.2.1
    unfold err
    linarith only [hl]

theorem onset_bound (hω : 0 < ω) (hb : d.attenuation ω < 1) :
    d.onset*(1-d.err ω) < d.cs/ω*d.grad ω := by
  obtain ⟨_,_,hκ,_,_,hcp⟩ := d.basic
  obtain ⟨hμ,_,hγ,_,hc⟩ := d.gas
  obtain ⟨_,_,_,_,hcs,hβ,_⟩ := d.constants
  have hg := sub_pos.mpr hγ
  have hp : 0 ≤ d.Pr*(d.γ-1) := by unfold Pr; positivity
  calc
    _ = d.β/d.c*d.attenuation ω := by
      rw [d.factor,onset,Real.sqrt_mul hp]
      unfold β a
      field_simp
    _ < d.β/d.c*1 := mul_lt_mul_of_pos_left hb (by positivity)
    _ = _ := by unfold grad; field_simp

/-- Theorem 4.6 in physical cell powers, for arbitrary real and imaginary
    axial velocity components. The rational penalty needs only x₁ < 1. -/
theorem regenerator (hω : 0 < ω) (h : d.Weak ω r t A B) (hx : d.x₁ ω < 1) :
    let Q := d.Q ω r t A B
    let D := d.D r t A B
    let b := d.attenuation ω
    b*|Q| ≤ D ∧
    (0 < Q-D → 0 < Q ∧ (Q-D)/Q ≤ 1-b ∧
      d.onset*(1-d.err ω) < d.cs/ω*d.grad ω) ∧
    (Q < 0 → (-Q)/(D-Q) ≤ 1/(1+b)) := by
  intro Q D b
  obtain ⟨_,_,_,_,hc⟩ := d.gas
  obtain ⟨hk,hkt,_⟩ := d.permeability
  obtain ⟨_,_,hP,_,_⟩ := d.scales hω
  have hn := CellEnergy.regenerator (d.response hω h) d.c d.k d.kt
    hc hk hkt (d.norm_f hω) hx
  have hd : b*|Q| ≤ D := by
    change d.attenuation ω*|d.Q ω r t A B| ≤ d.D r t A B
    rw [d.drive_eq hω,d.diss_eq hω,abs_mul,abs_of_pos hP,
      mul_left_comm,attenuation,← d.norm_g hω]
    exact mul_le_mul_of_nonneg_left hn.1 hP.le
  have hp := CellEnergy.consequences Q D b (d.window hω hx).1 hd
  refine ⟨hd,?_,hp.2⟩
  intro hw
  obtain ⟨hq,hb,he⟩ := hp.1 hw
  exact ⟨hq,he,d.onset_bound hω hb⟩

/-- Fixed cell, material, positive pressure and c. The gradient varies
    with frequency according to the printed coupling invariant. -/
theorem small_frequency :
    Tendsto d.xr (𝓝[>] 0) (𝓝[>] 0) ∧
    Tendsto d.x₁ (𝓝[>] 0) (𝓝 0) ∧
    Tendsto d.ε (𝓝[>] 0) (𝓝 0) ∧
    Tendsto d.attenuation (𝓝[>] 0) (𝓝 d.a) ∧
    Tendsto d.err (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,hφ,_,_,_,_⟩ := d.basic
  obtain ⟨_,_,hα,_,_,_,ha⟩ := d.constants
  have ht := d.permeability.2.2
  have hi : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h1 : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  have hr : Tendsto d.xr (𝓝[>] 0) (𝓝 0) := by
    unfold xr
    simpa using (hi.mul_const d.kt).div_const (d.φ*d.α)
  have hx : Tendsto d.x₁ (𝓝[>] 0) (𝓝 0) := by
    unfold x₁
    simpa using hi.mul_const d.τ
  have he : Tendsto d.ε (𝓝[>] 0) (𝓝 0) := by
    unfold ε
    simpa using (hr.div_const d.c).mul_const d.shape
  have hn : Tendsto (fun w => (1-(d.x₁ w)^2)*d.a) (𝓝[>] 0) (𝓝 d.a) := by
    simpa using (h1.sub (hx.pow 2)).mul_const d.a
  have hd : Tendsto (fun w => 1+(1-(d.x₁ w)^2)*d.a*d.ε w/2)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using h1.add ((hn.mul he).div_const 2)
  have hb : Tendsto d.attenuation (𝓝[>] 0) (𝓝 d.a) := by
    unfold attenuation CellEnergy.penalty
    simpa [Pi.div_def] using hn.div hd one_ne_zero
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨hr,?_⟩,hx,he,hb,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : 0 < w := hw
    change 0 < d.xr w
    unfold xr
    positivity
  · unfold err
    simpa [div_self ha.ne'] using h1.sub (hb.div_const d.a)

theorem limiting_bounds :
    Tendsto (fun w => 1-d.attenuation w) (𝓝[>] 0) (𝓝 (1-d.a)) ∧
    Tendsto (fun w => 1/(1+d.attenuation w)) (𝓝[>] 0) (𝓝 (1/(1+d.a))) ∧
    Tendsto (fun w => d.onset*(1-d.err w)) (𝓝[>] 0) (𝓝 d.onset) := by
  obtain ⟨_,_,_,hb,he⟩ := d.small_frequency
  obtain ⟨_,_,_,_,_,_,ha⟩ := d.constants
  have h1 : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  refine ⟨h1.sub hb,h1.div (h1.add hb) (by positivity),?_⟩
  simpa using (h1.sub he).const_mul d.onset

theorem eventually_small :
    ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w ∧ d.x₁ w < 1 ∧ d.ε w < 2 := by
  obtain ⟨_,hx,he,_,_⟩ := d.small_frequency
  filter_upwards [self_mem_nhdsWithin,hx.eventually (Iio_mem_nhds one_pos),
    he.eventually (Iio_mem_nhds (show (0:ℝ) < 2 by norm_num))] with w hw h1 h2
  exact ⟨hw,h1,h2⟩

theorem error_orders :
    d.x₁ =O[𝓝[>] (0:ℝ)] d.xr ∧
    d.ε =O[𝓝[>] (0:ℝ)] (fun w => d.xr w/d.c) ∧
    d.err =O[𝓝[>] (0:ℝ)] (fun w => d.xr w/d.c+(d.x₁ w)^2) := by
  obtain ⟨_,hφ,_,_,_,_⟩ := d.basic
  obtain ⟨_,_,_,_,hc⟩ := d.gas
  obtain ⟨_,_,hα,_,_,_,ha⟩ := d.constants
  have ht := d.permeability.2.2
  refine ⟨?_,?_,?_⟩
  · refine IsBigO.of_bound ‖d.φ/(d.lam*d.kt)‖ (Eventually.of_forall fun w => ?_)
    exact le_of_eq (by rw [(d.frequency_scale w).2,norm_mul])
  · refine IsBigO.of_bound ‖d.shape‖ (Eventually.of_forall fun w => ?_)
    exact le_of_eq (by rw [ε,norm_mul,mul_comm])
  · have hs : 0 ≤ d.shape := by unfold shape; positivity
    have hm : 0 ≤ d.a*d.shape/2 := by positivity
    refine IsBigO.of_bound (1+d.a*d.shape/2) ?_
    filter_upwards [d.eventually_small] with w hw
    obtain ⟨hp,hx,_⟩ := hw
    obtain ⟨_,hlo,hhi⟩ := d.window hp hx
    have hr : 0 ≤ d.xr w/d.c := by unfold xr; positivity
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hlo,
      abs_of_nonneg (add_nonneg hr (sq_nonneg _))]
    unfold ε at hhi
    linarith only [hhi,hr,mul_nonneg hm (sq_nonneg (d.x₁ w))]

end Cell
end Thermoviscous.DarcyBridge
