-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.PlanarShape

@[expose] public section
noncomputable section
namespace Thermoviscous.PlanarShape

abbrev Lift := ℝ × ℝ × ℝ

/-- A path making nonzero axial progress and closing on the torus.
In the periodic lift its two ends lie in one open connected piece of
the fluid. The transverse coordinates may wind as well. -/
def Winds (Ω : Set Point) : Prop :=
  ∃ U : Set Lift, IsOpen U ∧ IsPreconnected U ∧ U ⊆ wrap ⁻¹' Ω ∧
    ∃ x ∈ U, ∃ y ∈ U, wrap x = wrap y ∧ x.1 ≠ y.1

def axialForm : Lift →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

theorem pressure_obstruction {Ω : Set Point} (hw : Winds Ω) (p : Point → ℝ)
    (he : ∀ x : Lift, wrap x ∈ Ω → HasFDerivAt (p ∘ wrap) axialForm x) : False := by
  obtain ⟨U,ho,hc,hs,x,hx,y,hy,hxy,hne⟩ := hw
  let q := fun z => p (wrap z) - z.1
  have hd (z : Lift) (hz : z ∈ U) : HasFDerivAt q (0 : Lift →L[ℝ] ℝ) z := by
    have := (he z (hs hz)).sub (axialForm.hasFDerivAt (x := z))
    rw [sub_self] at this
    exact this
  have hq : q x = q y := ho.is_const_of_fderiv_eq_zero hc
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).fderiv) hx hy
  unfold q at hq
  rw [hxy] at hq
  exact hne (by linarith only [hq])

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {d : Cell F} {w : Velocity F} {t : F}

/-- The classical interior Stokes pressure equation on the periodic
lift. The component Laplacians are paired with the test direction.
The only property of the interior Laplacian used separately is that
it vanishes on the zero velocity. -/
structure InteriorStokes (d : Cell F) (w : Velocity F) where
  pressure : Point → ℝ
  laplacian : Velocity F → Lift → Lift →L[ℝ] ℝ
  zero : ∀ z, laplacian 0 z = 0
  equation : ∀ z, wrap z ∈ d.Ω →
    HasFDerivAt (pressure ∘ wrap) (axialForm + laplacian w z) z

theorem Weak.flux_of_winding (h : Weak d w t)
    (P : InteriorStokes d w) (hw : Winds d.Ω) : d.Percolates := by
  have hn : w ≠ 0 := by
    intro hz
    apply pressure_obstruction hw P.pressure
    intro z hd
    simpa only [hz,P.zero,add_zero] using P.equation z hd
  refine ⟨w,h.sol,?_⟩
  change d.k0 w ≠ 0
  rw [h.k0_energy]
  exact (pow_pos (norm_pos_iff.mpr hn) 2).ne'

/-- Theorem 4.6 for a periodic conducting path with nonzero axial
winding. The strong interior equation excludes a pressure-only solution. -/
theorem Weak.winding_comparison (h : Weak d w t)
    (P : InteriorStokes d w) (hw : Winds d.Ω) :
    0 < d.k0 w ∧ d.k0 w ≤ d.kt t ∧
    (d.k0 w = d.kt t ↔ Straight d.Ω) ∧
    1 ≤ d.tau w ∧ d.tau w ≤ d.kt t / d.k0 w := by
  obtain ⟨ha,hb,_,hc,_,hd,he,_⟩ := h.static_comparison (h.flux_of_winding P hw)
  exact ⟨ha,hb,hc,hd,he⟩

end Thermoviscous.PlanarShape
