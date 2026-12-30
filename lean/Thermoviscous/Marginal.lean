-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Korn
public import Thermoviscous.Onset

@[expose] public section
noncomputable section
namespace Thermoviscous.Korn
open Real Filter Topology

open MeasureTheory
variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : Measure Ω} {p : Ω → PointData E}
  {ω γ cp c : ℝ}
  {V H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : WeakPartials V H S} {u : Axis → V} {μ : ℝ}

/-- Theorem 3.2(A1). Pressure work is the real pairing of pressure
with velocity divergence. In a closed resonator it equals viscous loss.
Thermal loss in the solid is nonnegative. -/
theorem marginal_onset
    (d : WeakFluid m p ω cp) (hgreen : d.BackgroundGreen)
    (R : VelocityRealization m D E) (halign : R.Aligned p u)
    (hconst : ∀ᵐ x ∂m, (p x).μ = μ)
    (hμ : 0 < μ) (Z : H →ₗ[ℝ] H)
    (hω : 0 < ω) (hγ : 1 < γ) (hcp : 0 < cp) (hc : 0 < c)
    (hlower : CouplingLower m p ω γ cp c)
    (pressureWork : H →ₗ[ℝ] ℝ)
    (hmom : pressureWork (D.divergence u) = D.viscousLoss u μ Z)
    (solid : ℝ) (hs : 0 ≤ solid)
    (hbal : drive m p = D.viscousLoss u μ Z + thermalLoss m p + solid)
    (hmode : 0 < thermalLoss m p + D.viscousLoss u μ Z) :
    1/c > 2*√(D.tortuosity u) ∧ 2 ≤ 2*√(D.tortuosity u) := by
  let va := D.tortuosity u / 2 * axialEnergy m p
  have ht := D.tortuosity_ge_one u
  have hτ : 0 < D.tortuosity u := by linarith
  have hk := R.korn_integral halign hconst hμ.le Z
  have ha : DriveBound (drive m p) (thermalLoss m p) va (D.tortuosity u) c :=
    assemble_drive_bound hω hc ht d.thermalLoss_nonneg d.axialEnergy_nonneg
      (d.cauchy_schwarz hgreen) (d.weighted_axial_bound hγ hcp hc hlower) le_rfl
  have hcs : (c*√(D.tortuosity u)*|drive m p|)^2 ≤ thermalLoss m p * va := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hτ.le,sq_abs]
    exact ha.squared
  have hclosed : (0:ℝ) ≤ drive m p - thermalLoss m p - D.viscousLoss u μ Z :=
    by linarith only [hbal,hs]
  have h := Onset.conclusions hc ht d.thermalLoss_nonneg ha.viscous_nonneg
    hk hclosed hcs
  refine ⟨h.2.2.2.1 rfl hmode ?_,h.2.2.2.2.2⟩
  intro he
  have hdiv := D.divergence_eq_zero_of_korn_eq u hμ Z (by
    unfold va at he
    rw [R.axialEnergy_eq halign hconst] at he
    exact he.symm)
  rw [hdiv,map_zero] at hmom
  linarith only [hmom]

end Thermoviscous.Korn
