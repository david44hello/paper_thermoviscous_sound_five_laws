-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.StaticLimit
public import Thermoviscous.Slab

@[expose] public section
noncomputable section
namespace Thermoviscous.Absorption
open Real Filter Topology

open Prism Transition

/-- Effective compressibility in SI units. The two spectra have been
normalized separately, with masses φ and φ/a. -/
def compliance (t : Duct) (ρ c γ φ ν α ω : ℝ) : ℂ :=
  ⟨φ/(ρ*c^2)*realHeat t γ (ν/α) (ω/ν), - (φ/(ρ*c^2)*lossHeat t γ (ν/α) (ω/ν))⟩

/-- Frequency times the effective mass density, which has a finite limit. -/
def mass (v : Duct) (ρ φ a ν ω : ℝ) : ℂ :=
  ⟨ρ/φ * (ω * realDensity v a (ω/ν)), -(ρ/φ * (ω * lossDensity v a (ω/ν)))⟩

theorem complex_limit {R J : ℝ → ℝ} {r j : ℝ}
    (hr : Tendsto R (𝓝[>] 0) (𝓝 r)) (hj : Tendsto J (𝓝[>] 0) (𝓝 j)) :
    Tendsto (fun x => (⟨R x,J x⟩ : ℂ)) (𝓝[>] 0) (𝓝 (⟨r,j⟩ : ℂ)) := by
  have h := ((Complex.continuous_ofReal.tendsto r).comp hr).add
    (((Complex.continuous_ofReal.tendsto j).comp hj).mul_const Complex.I)
  have he (x y : ℝ) : (x:ℂ)+(y:ℂ)*Complex.I = (⟨x,y⟩ : ℂ) :=
    Complex.re_add_im (⟨x,y⟩ : ℂ)
  simpa only [Function.comp_def,he] using h

private theorem rescale (ν : ℝ) (hν : 0 < ν) :
    Tendsto (fun ω : ℝ => ω/ν) (𝓝[>] 0) (𝓝[>] 0) := by
  have h0 : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using h0.div_const ν,?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact div_pos hw hν

theorem fluid_limits (t v : Duct) (ρ c γ φ a ν α : ℝ) (hφ : 0 < φ)
    (ha : 0 < a) (hν : 0 < ν) (hα : 0 < α) :
    let C := compliance t ρ c γ φ ν α
    let M := mass v ρ φ a ν
    let kt := φ*t.m₁
    let k := φ/a*v.m₁
    Tendsto C (𝓝[>] 0) (𝓝 ((φ*γ/(ρ*c^2):ℝ):ℂ)) ∧
    Tendsto (fun w => -(C w).im/w) (𝓝[>] 0) (𝓝 ((γ-1)*kt/(ρ*c^2*α))) ∧
    Tendsto M (𝓝[>] 0) (𝓝 (⟨0,-(ρ*ν/k)⟩ : ℂ)) := by
  intro C M kt k
  have h0 : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hy := rescale ν hν
  obtain ⟨hr,hi⟩ := heat t γ (ν/α) (div_pos hν hα)
  obtain ⟨hR,hJ⟩ := density v a
  have hB : Tendsto (fun w => -(C w).im/w) (𝓝[>] 0)
      (𝓝 ((γ-1)*kt/(ρ*c^2*α))) := by
    have h := (hi.comp hy).const_mul (φ/(ρ*c^2)/ν)
    rw [show φ/(ρ*c^2)/ν * ((γ-1)*(ν/α)*t.m₁) =
      (γ-1)*kt/(ρ*c^2*α) by unfold kt; field_simp] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hp : 0 < w := hw
    simp only [C,compliance,Function.comp_apply,neg_neg]
    field_simp
  refine ⟨?_,hB,?_⟩
  · have hh : Tendsto (fun w => (C w).re) (𝓝[>] 0) (𝓝 (φ*γ/(ρ*c^2))) := by
      rw [show φ*γ/(ρ*c^2) = φ/(ρ*c^2)*γ by ring]
      exact (hr.comp hy).const_mul _
    have hI : Tendsto (fun w => (C w).im) (𝓝[>] 0) (𝓝 0) := by
      have h := (hB.mul h0).neg
      rw [mul_zero, neg_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [div_mul_cancel₀ _ (show 0 < w from hw).ne',neg_neg]
    exact complex_limit hh hI
  · have h₁ : Tendsto (fun w => (M w).re) (𝓝[>] 0) (𝓝 0) := by
      have h := (h0.mul (hR.comp hy)).const_mul (ρ/φ)
      rw [zero_mul,mul_zero] at h
      exact h
    have h₂ : Tendsto (fun w => (M w).im) (𝓝[>] 0) (𝓝 (-(ρ*ν/k))) := by
      have hp := first_positive v
      have h := ((hJ.comp hy).const_mul (ρ/φ*ν)).neg
      rw [show ρ/φ*ν * (a/v.m₁) = ρ*ν/k by unfold k; field_simp] at h
      refine h.congr' (Eventually.of_forall fun w => ?_)
      simp only [M,mass,Function.comp_apply]
      field_simp
    exact complex_limit h₁ h₂

/-- The dispersion relation gives the punctured limit required by the
cotangent expansion. This also handles the singular density at zero. -/
theorem thickness_limit {C M z : ℝ → ℂ} {d : ℝ} {A P : ℂ}
    (hc : Tendsto C (𝓝[>] 0) (𝓝 A)) (hm : Tendsto M (𝓝[>] 0) (𝓝 P))
    (hdisp : ∀ ω : ℝ, 0 < ω → (z ω)^2 = (ω:ℂ)*M ω*C ω*(d:ℂ)^2)
    (hne : ∀ ω : ℝ, 0 < ω → z ω ≠ 0) :
    Tendsto z (𝓝[>] 0) (𝓝[≠] (0:ℂ)) := by
  have hw : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h0 := ((((Complex.continuous_ofReal.tendsto 0).comp hw).mul hm).mul hc).mul_const ((d:ℂ)^2)
  rw [Complex.ofReal_zero,zero_mul,zero_mul,zero_mul] at h0
  have hs : Tendsto (fun w => (z w)^2) (𝓝[>] 0) (𝓝 0) := by
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w h
    exact (hdisp w h).symm
  rw [tendsto_nhdsWithin_iff]
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_pow, Real.sqrt_sq (norm_nonneg _), norm_zero,Real.sqrt_zero]
      using hs.norm.sqrt
  · filter_upwards [self_mem_nhdsWithin] with w h
    exact hne w h

end Thermoviscous.Absorption
