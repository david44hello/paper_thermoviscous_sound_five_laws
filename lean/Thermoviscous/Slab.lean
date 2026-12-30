-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Absorption
public import Thermoviscous.SlabKernel

@[expose] public section
noncomputable section
namespace Thermoviscous.Absorption
open Real Filter Topology

/-- C is effective compressibility, M is angular frequency times
effective density, z is thickness times the acoustic wavenumber. -/
def impedance (C z : ℂ) (d ω : ℝ) :=
  -Complex.I / ((ω:ℂ)*(d:ℂ)*C) * (z*Complex.cos z / Complex.sin z)

def remainder (M z : ℂ) (d : ℝ) :=
  Complex.I * (d:ℂ) * M * SlabKernel.correction z

theorem split (C M z : ℂ) (d ω : ℝ) (hω : 0 < ω) (hd : 0 < d)
    (hc : C ≠ 0) (hz : z ≠ 0) (he : z^2 = (ω:ℂ)*M*C*(d:ℂ)^2) :
    impedance C z d ω = (-Complex.I / C)/((ω:ℂ)*(d:ℂ)) + remainder M z d := by
  have hw : (ω:ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm : M = z^2/((ω:ℂ)*C*(d:ℂ)^2) := by
    rw [he]
    field_simp
  unfold impedance remainder SlabKernel.correction
  rw [hm]
  generalize z*Complex.cos z / Complex.sin z = u
  field_simp
  ring

theorem coordinates (C M z : ℂ) (d ω : ℝ) (hω : 0 < ω) (hd : 0 < d)
    (hc : C ≠ 0) (hz : z ≠ 0) (he : z^2 = (ω:ℂ)*M*C*(d:ℂ)^2) :
    (impedance C z d ω).re = (-C.im/ω)/(d*Complex.normSq C) + (remainder M z d).re ∧
    ω*(impedance C z d ω).im = -C.re/(d*Complex.normSq C) + ω*(remainder M z d).im := by
  rw [split C M z d ω hω hd hc hz he, ← Complex.ofReal_mul]
  have hn := Complex.normSq_pos.mpr hc
  simp only [Complex.add_re, Complex.add_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
  simp only [Complex.div_re,Complex.div_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
  constructor <;> field_simp <;> ring

/-- Real and imaginary limits of the slab input impedance, permitting
arbitrary spectra on the two sides of the constitutive relation. -/
theorem leading_impedance (C M z : ℝ → ℂ) (d A B P : ℝ) (hd : 0 < d) (ha : 0 < A)
    (hC : Tendsto C (𝓝[>] 0) (𝓝 (A:ℂ)))
    (hB : Tendsto (fun ω => -(C ω).im/ω) (𝓝[>] 0) (𝓝 B))
    (hP : Tendsto M (𝓝[>] 0) (𝓝 (⟨0,-P⟩ : ℂ)))
    (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] (0:ℂ)))
    (hdisp : ∀ ω : ℝ, 0 < ω → (z ω)^2 = (ω:ℂ)*M ω*C ω*(d:ℂ)^2) :
    Tendsto (fun ω => (impedance (C ω) (z ω) d ω).re) (𝓝[>] 0)
      (𝓝 (B/(d*A^2)+d*P/3)) ∧
    Tendsto (fun ω => ω*(impedance (C ω) (z ω) d ω).im) (𝓝[>] 0)
      (𝓝 (-(1/(d*A)))) := by
  have hcor := SlabKernel.coefficient.comp hz
  have hrem : Tendsto (fun ω => remainder (M ω) (z ω) d) (𝓝[>] 0)
      (𝓝 (Complex.I * (d:ℂ) * (⟨0,-P⟩ : ℂ) * (1/3))) :=
    (hP.const_mul (Complex.I*(d:ℂ))).mul hcor
  have hnorm : Tendsto (fun ω => d*Complex.normSq (C ω)) (𝓝[>] 0) (𝓝 (d*A^2)) := by
    simpa [Complex.normSq_apply,sq,Function.comp_def] using
      ((Complex.continuous_normSq.tendsto _).comp hC).const_mul d
  have hnr : d*A^2 ≠ 0 := by positivity
  have h0 : Tendsto (fun ω : ℝ => ω) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc := hC.eventually (isOpen_ne.mem_nhds (by exact_mod_cast ha.ne' : (A:ℂ) ≠ 0))
  have hev : ∀ᶠ ω in 𝓝[>] (0:ℝ), 0 < ω := self_mem_nhdsWithin
  have hne : ∀ᶠ ω in 𝓝[>] (0:ℝ), z ω ≠ 0 := hz.eventually self_mem_nhdsWithin
  constructor
  · have hh := (hB.div hnorm hnr).add (Complex.continuous_re.continuousAt.tendsto.comp hrem)
    have hr : (Complex.I * (d:ℂ) * (⟨0,-P⟩ : ℂ) * (1/3)).re = d*P/3 := by
      norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.normSq_apply]
      ring
    rw [hr] at hh
    refine hh.congr' ?_
    filter_upwards [hev,hc,hne] with ω hw hcw hzw
    exact (coordinates _ _ _ _ _ hw hd hcw hzw (hdisp _ hw)).1.symm
  · have hh := (((Complex.continuous_re.tendsto _).comp hC).neg.div hnorm hnr).add
      (h0.mul ((Complex.continuous_im.tendsto _).comp hrem))
    rw [Complex.ofReal_re, zero_mul, add_zero,
      show -A/(d*A^2) = -(1/(d*A)) by field_simp] at hh
    refine hh.congr' ?_
    filter_upwards [hev,hc,hne] with ω hw hcw hzw
    exact (coordinates _ _ _ _ _ hw hd hcw hzw (hdisp _ hw)).2.symm

end Thermoviscous.Absorption
