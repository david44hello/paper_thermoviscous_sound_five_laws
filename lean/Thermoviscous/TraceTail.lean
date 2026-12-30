-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.SpectralTail
public import Thermoviscous.StandingWave
public import Thermoviscous.Winding

@[expose] public section
noncomputable section
namespace Thermoviscous

/-- The spectral form-domain criterion and the zero-trace theorem
for a Dirichlet Laplacian. V represents H¹, including constants.
The trace functional may be the mean over the wall. Coefficients use
the normalization chosen for the L² measure. -/
structure DirichletForm (V : Type*) [AddCommGroup V] [Module ℝ V]
    (rate weight : ℕ → ℝ) where
  one : V
  zeroWall : Submodule ℝ V
  trace : V →ₗ[ℝ] ℝ
  constant : trace one = 1
  homogeneous : ∀ v ∈ zeroWall, trace v = 0
  coeff : ℕ → V →ₗ[ℝ] ℝ
  form : ∀ v, v ∈ zeroWall ↔ Summable (fun i => rate i * (coeff i v)^2)
  forcing : ∀ i, weight i = (coeff i one)^2

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem DirichletForm.obstruction {rate weight : ℕ → ℝ}
    (F : DirichletForm V rate weight) :
    ¬ Summable (fun i => weight i * rate i) := by
  intro hs
  have hz : F.one ∈ F.zeroWall := by
    apply (F.form _).mpr
    simpa only [F.forcing,mul_comm] using hs
  exact one_ne_zero (F.constant.symm.trans (F.homogeneous _ hz))

theorem Standing.constant_trace (S : Pin.Spectrum)
    (F : DirichletForm V S.eigen S.weight) : Standing.nonzeroTrace S :=
  F.obstruction

namespace Passivity.Slab
open Filter Topology LayerTail Asymptotics
variable (M : Slab)

/-- Corollary 6.2. For a single slab the high-frequency tail can be
evaluated along every cutoff asymptotic to sound speed over length.
The abstract magnitude limit in LayerTail is derived here. -/
theorem fixed_cutoff (F : DirichletForm V M.lambdaT M.b)
    {a : ℝ} (ha : 1 ≤ a) (hm : HasSum M.a (M.phi/a))
    (n : ℝ → ℂ) (hb : ∀ᶠ w in atTop, 0 ≤ (n w).re)
    (hd : ∀ᶠ w in atTop, M.indexEquation n w)
    {Ω : ℝ → ℝ} (hcut : Tendsto (fun ℓ => Ω ℓ / (M.c / ℓ)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun ℓ => tail (fun w : ℝ => M.reflection w) (Ω ℓ) /
      ((ℓ / M.d) * (M.phi * M.gamma * M.d / M.c)))
      (𝓝[>] 0) (𝓝 (-Real.log (rInf M.phi a) / (M.phi * M.gamma))) ∧
    (fun ℓ => tail (fun w : ℝ => M.reflection w) (Ω ℓ)) =O[𝓝[>] (0 : ℝ)]
      (fun ℓ => (ℓ / M.d) * (M.phi * M.gamma * M.d / M.c)) := by
  have hr := (M.common_tail ha hm F.obstruction n hb hd).1.norm
  rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rInf_mem M.phi_pos M.phi_lt_one ha).1] at hr
  exact cutoff_scale M.phi_pos M.phi_lt_one ha (zero_lt_one.trans M.gamma_gt_one)
    M.c_pos M.d_pos M.real_axis_measurable hr hcut

open PlanarShape in
/-- The geometric floor at the static permeabilities of this same cell.
The two identifications are the zero-frequency spectral representation. -/
theorem geometric_floor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : Cell H} {w : Velocity H} {t : H} (h : Weak d w t)
    (hv : M.k0 = d.k0 w) (ht : HasSum (fun n => M.b n / M.lambdaT n) (d.kt t))
    (hs : PassiveSumRule) :
    let r := M.nu / M.alphaTh * (M.gamma-1)
    let L := M.rayleigh (d.kt t) * M.d^2 / (2*M.c^2)
    8*M.gamma/Real.sqrt 3*M.phi*Real.sqrt r ≤ M.rayleigh (d.kt t) ∧
    absorptionIntegral M.reflection / L ≤ Real.pi*Real.sqrt 3/4*(M.c/M.d)/Real.sqrt r := by
  intro r L
  have hp : d.Percolates := ⟨w,h.sol,show d.k0 w ≠ 0 by rw [← hv]; exact M.k0_pos.ne'⟩
  have hk := hv.le.trans (h.static_comparison hp).2.1
  obtain ⟨h₁,h₂,_,_,h₃,h₄⟩ := M.causal_law ht hk hs
  exact ⟨h₁.trans h₂,h₃.trans h₄⟩

end Passivity.Slab
end Thermoviscous
