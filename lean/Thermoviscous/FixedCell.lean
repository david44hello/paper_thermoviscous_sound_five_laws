-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Drift
public import Thermoviscous.ExchangeMetric

@[expose] public section
noncomputable section
namespace Thermoviscous.PhysicalExchange
open Harmonic Real

variable {P Q : Parameters} {V G M : Type*}
variable [AddCommGroup V] [Module ℂ V]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M]
variable {A : Cell P V G M} {B : Cell Q V G M}

/-- Use the gradient subspace for the Riesz construction. A constant
axial field in the ambient vector space need not be a periodic gradient. -/
theorem solve_on_gradients (A : Cell P V G M) [CompleteSpace A.grad.range]
    (F : StrongDual ℂ A.grad.range) :
    ∃ u : V, ∀ v, inner ℂ (A.grad u) (A.grad v) = F (A.grad.rangeRestrict v) := by
  obtain ⟨z,hz⟩ := (InnerProductSpace.toDual ℂ A.grad.range).surjective F
  obtain ⟨u,hu⟩ := z.property
  refine ⟨u,fun v => ?_⟩
  rw [hu]
  change InnerProductSpace.toDual ℂ A.grad.range z (A.grad.rangeRestrict v) = _
  rw [hz]

/-- The static loads are continuous on the complete gradient space.
These two analytic identifications suffice for a pair of solutions,
without a surjectivity assumption on the ambient vector space. -/
theorem poisson_pair (A : Cell P V G M) [CompleteSpace A.grad.range]
    (F J : StrongDual ℂ A.grad.range)
    (hf : ∀ v, F (A.grad.rangeRestrict v) = A.fluid v - A.solid v)
    (hj : ∀ v, J (A.grad.rangeRestrict v) = -A.shearLoad v) :
    Nonempty (PoissonPair A) := by
  obtain ⟨u,hu⟩ := solve_on_gradients A F
  obtain ⟨w,hw⟩ := solve_on_gradients A J
  exact ⟨⟨u,w,fun v => (hu v).trans (hf v),fun v => (hw v).trans (hj v)⟩⟩

/-- A common cell under a change of operating conditions. Conductivity
is multiplied in both phases by a. In energy coordinates this multiplies
the gradient and the unit axial field by √a. Transport depends on a
periodic potential only through its gradient. No relation between the
two capacity metrics or the two Poisson solutions is prescribed. -/
structure FixedCell (C : Corrector A) (E : Corrector B) (a : ℝ) : Prop where
  pos : 0 < a
  vf : Q.Vf = P.Vf
  vs : Q.Vs = P.Vs
  period : Q.period = P.period
  darcy : Q.k0 = P.k0
  thermal : Q.kt = P.kt
  kf : Q.kf = a * P.kf
  ks : Q.ks = a * P.ks
  grad : ∀ u, B.grad u = (√a : ℂ) • A.grad u
  axis : E.e = (√a : ℂ) • C.e
  fluid : B.fluid = A.fluid
  solid : B.solid = A.solid
  axial : B.axial = A.axial
  transport : B.transport = A.transport
  descent : ∀ u v, A.grad u = A.grad v → A.transport u = A.transport v

namespace FixedCell
variable {C : Corrector A} {E : Corrector B} {a : ℝ}
variable (h : FixedCell C E a)
include h

theorem form (v w : V) :
    inner ℂ (B.grad v) (B.grad w) = (a:ℂ)*inner ℂ (A.grad v) (A.grad w) := by
  rw [h.grad,h.grad,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,
    ← Complex.ofReal_mul,Real.mul_self_sqrt h.pos.le]

theorem corrector : A.grad B.corrector = A.grad A.corrector := by
  apply A.grad_unique
  intro v
  have ht := E.weak v
  rw [h.grad,h.axis,h.grad,← smul_add,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,Real.mul_self_sqrt h.pos.le] at ht
  have hi := (mul_eq_zero.mp ht).resolve_left (Complex.ofReal_ne_zero.mpr h.pos.ne')
  have hj := C.weak v
  rw [inner_add_right] at hi hj
  have he := add_left_cancel (hi.trans hj.symm)
  rw [← inner_conj_symm,← inner_conj_symm (A.grad A.corrector),he]

theorem shear (v : V) : B.shearLoad v = A.shearLoad v := by
  unfold Cell.shearLoad Cell.adv Parameters.volume
  rw [h.vf,h.vs,h.darcy,h.axial,h.transport,h.fluid,h.descent _ _ h.corrector]

theorem fluid_resistance : Q.Rf = P.Rf/a := by
  have ha := h.pos
  have hk := P.kf_pos
  have hv := P.Vf_pos
  have hs := P.Vs_pos
  unfold Parameters.Rf Parameters.phi Parameters.volume
  rw [h.vf,h.vs,h.thermal,h.kf]
  field_simp

theorem energies (D : PoissonPair A) (F : PoissonPair B) :
    F.effectiveResistance = D.effectiveResistance / a ∧
    F.shearResistance = D.shearResistance / a ∧
    F.shearResistance / Q.Rf = D.shearResistance / P.Rf := by
  have he := conductivity_scaling (A := A) a h.pos (fun v => A.fluid v - A.solid v)
    D.exchange F.exchange D.exchange_eq (fun v => by
      rw [← h.form,F.exchange_eq,h.fluid,h.solid])
  have hs := conductivity_scaling (A := A) a h.pos (fun v => -A.shearLoad v)
    D.shear F.shear D.shear_eq (fun v => by rw [← h.form,F.shear_eq,h.shear])
  have hn (v : V) : ‖B.grad v‖^2 = a*‖A.grad v‖^2 := by
    rw [h.grad,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt h.pos.le]
  unfold PoissonPair.effectiveResistance PoissonPair.shearResistance
  rw [hn,hn,h.fluid_resistance]
  exact ⟨he.1,hs.1,hs.2⟩

theorem same_normFactor (D : PoissonPair A) (F : PoissonPair B) :
    normFactor F = normFactor D := by
  have he := h.energies D F
  have hx : ‖B.grad F.exchange‖ = ‖A.grad D.exchange‖ / √a := by
    simpa only [PoissonPair.effectiveResistance,Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt he.1
  have hs : ‖B.grad F.shear‖ = ‖A.grad D.shear‖ / √a := by
    simpa only [PoissonPair.shearResistance,Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt he.2.1
  unfold normFactor
  rw [h.darcy,h.thermal,hx,hs,h.fluid_resistance,Real.sqrt_div P.Rf_pos.le,
    ← add_div,← mul_div_assoc,div_div_div_cancel_right₀ (sqrt_pos.mpr h.pos).ne']

theorem same_windowFactor (cap : ℝ) :
    windowFactor Q cap = windowFactor P cap := by
  unfold windowFactor geometryFactor Parameters.phi Parameters.volume Parameters.gap
  rw [h.vf,h.vs,h.period,h.thermal,h.ks,h.kf,mul_div_mul_left _ _ h.pos.ne']

end FixedCell

/-- At fixed geometry and conductivity ratio a single reference solve
sets the frequency window for every sufficiently low driving frequency.
The same window applies to every positive capacity fraction below cap,
even when both conductivities vary by a common factor. -/
theorem fixed_window (C : Corrector A) (D : PoissonPair A) {cap c₀ : ℝ}
    (hu : cap < 1) (hc : 0 < c₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Q : Parameters} {B : Cell Q V G M} (E : Corrector B)
      (F : PoissonPair B) {a : ℝ}, FixedCell C E a →
      Q.chi ≤ cap → c₀ ≤ coupling Q → Q.xR < δ →
        Q.xConj ≤ 1/2 ∧ F.epsilon ≤ 1 ∧ 3/8 ≤ gammaErr F 0 ∧
        gammaErr F 0 ≤ 1 ∧
        1-gammaErr F 0 ≤ normFactor D/2*(Q.xR/c₀)+Q.xConj^2 := by
  have ha : 0 < windowFactor P cap :=
    mul_pos (geometry_pos P) (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hb : 0 ≤ normFactor D := by unfold normFactor; positivity
  obtain ⟨δ,hδ,hwin⟩ := uniform_constants (V := V) (G := G) (M := M) ha hb hc
  exact ⟨δ,hδ,fun E F _ h hχ hc' hr =>
    hwin F cap hu hχ (h.same_windowFactor cap).le (h.same_normFactor D F).le hc' hr⟩

/-- At a pressure node the mean drive vanishes. In the low-frequency
window the dissipation bounds the entire residual drive. -/
theorem node (B : PeriodicData A) (D : PoissonPair A) {u : ℂ} {t : V}
    (h : A.IsHarmonic 0 u t) (hx : P.xConj < 1) (he : D.epsilon < 2) :
    CellEnergy.penalty (aEff D) P.xConj D.epsilon * |A.drive 0 u t| ≤
      P.viscous u + A.thermal t ∧
    A.drive 0 u t - (P.viscous u + A.thermal t) ≤ 0 := by
  have hd := add_nonneg (P.viscous_nonneg u) (A.thermal_nonneg t)
  have hb := (Harmonic.step_one B D h).drive_error_arithmetic
  rw [show P.baseDrive 0 u = 0 by simp [Parameters.baseDrive],sub_zero,A.thermal_center] at hb
  have hA : 0 ≤ (1 - P.xConj^2)*aEff D :=
    mul_nonneg (by nlinarith [P.xConj_pos]) (aEff_nonneg D)
  have hn := D.epsilon_nonneg
  have hden : 0 < 1+(1-P.xConj^2)*aEff D*D.epsilon/2 := by positivity
  constructor
  · unfold CellEnergy.penalty
    rw [div_mul_eq_mul_div,div_le_iff₀ hden]
    linarith only [hd,mul_le_mul_of_nonneg_left hb hA]
  · linarith only [hb, le_abs_self (A.drive 0 u t),
      mul_le_mul_of_nonneg_right he.le hd]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two estimates with the truncated periodic-gradient correction.
Here λ includes the drift term in the loss. -/
theorem drift_bounds (R : RealCell A E) (C : Corrector A) (D : PoissonPair A)
    (d : Scaling P) (B : PeriodicData A) (T : Torsion A) {u : ℂ} {t : V}
    (h : A.IsHarmonic (d.p : ℂ) u t)
    (hx : P.xConj < 1) (he : D.epsilon < 2) (hκ : 0 < C.conductivity) :
    let z := ‖A.grad t - (A.mean t * (P.g:ℂ)) • C.direction‖^2/(2*P.T0)
    let q := A.drive (d.p:ℂ) u t
    let w := q - (P.viscous u + z)
    let l := w / (q + axialLoss P C.conductivity)
    (0 ≤ powerFactor D → w / P.volume ≤ P.chi ^ 2 * d.P0 * powerFactor D) ∧
    (0 < w → 0 < l ∧ l < 1 ∧ 0 ≤ T.conductionFactor D l ∧
      permeabilityRatio P * d.theta C.conductivity / P.chi ^ 2 ≤
        P.xR / (4 * l) * T.conductionFactor D l) := by
  intro z q w l
  have hw : w ≤ A.drive (d.p : ℂ) u t - (P.viscous u + A.thermal t) := by
    obtain ⟨hz,hp⟩ := C.split t
    change z = _ at hz
    unfold w q
    rw [hz]
    exact sub_le_sub_left (by linarith only [hp]) _
  exact ⟨fun hs => (div_le_div_of_nonneg_right hw P.volume_pos.le).trans
      (R.power D d B h hx he hs),
    fun hw' => R.conduction_of_work_le D d B T h hx he _ hκ hw' hw⟩

end Thermoviscous.PhysicalExchange
