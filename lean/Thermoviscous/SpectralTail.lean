-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.CausalSlab
public import Thermoviscous.LayerTail

@[expose] public section
noncomputable section
namespace Thermoviscous.Passivity.Slab
open Filter Topology LayerTail

variable (M : Slab) {a : ℝ}

def heatModes : LayerTail.Modes where
  weight i := M.b i / M.phi
  rate i := M.alphaTh * M.lambdaT i
  nonneg i := div_nonneg (M.b_nonneg i) M.phi_pos.le
  rate_pos i := mul_pos M.alphaTh_pos (M.lambdaT_pos i)
  mass := by simpa only [div_self M.phi_pos.ne'] using M.thermal_mass.div_const M.phi

def viscModes (ha : 0 < a) (hm : HasSum M.a (M.phi/a)) : LayerTail.Modes where
  weight i := M.a i / (M.phi/a)
  rate i := M.nu * M.lambdaV i
  nonneg i := div_nonneg (M.a_nonneg i) (div_pos M.phi_pos ha).le
  rate_pos i := mul_pos M.nu_pos (M.lambdaV_pos i)
  mass := by
    simpa only [div_self (div_pos M.phi_pos ha).ne'] using hm.div_const (M.phi/a)

/-- The spectral form-domain trace obstruction used for Theorem 4.4
also forces the first moment in the high-frequency tail argument. -/
theorem divergent (ht : ¬ Summable (fun i => M.b i * M.lambdaT i)) :
    M.heatModes.InfiniteFirstMoment := by
  intro b
  by_contra! hb
  have hs : Summable (fun i => M.heatModes.weight i * M.heatModes.rate i) :=
    summable_of_sum_le (fun i => mul_nonneg (M.heatModes.nonneg i)
      (M.heatModes.rate_pos i).le) (fun F => (hb F).le)
  apply ht
  convert hs.mul_left (M.phi/M.alphaTh) using 1
  funext i
  change _ = M.phi/M.alphaTh * (M.b i / M.phi * (M.alphaTh * M.lambdaT i))
  have hp := M.phi_pos
  have ha := M.alphaTh_pos
  field_simp

theorem heat_eq (w : ℝ) :
    M.acousticC w = ((M.phi / (M.rho*M.c^2) : ℝ):ℂ) * LayerTail.thermal M.heatModes M.gamma w := by
  have hp : (M.phi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.phi_pos.ne'
  have ht : M.heatModes.response w = M.thermal.response (freq w) / M.phi := by
    unfold LayerTail.Modes.response Modes.response
    rw [← tsum_div_const]
    apply tsum_congr
    intro i
    simp only [heatModes, LayerTail.Modes.term, thermal, Modes.term, Modes.rate,
      freq, Complex.ofReal_mul, Complex.ofReal_div]
    ring
  unfold acousticC compliance complianceScale thermalScale LayerTail.thermal
  rw [ht, Complex.ofReal_div (M.gamma-1), Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem visc_eq (ha : 0 < a) (hm : HasSum M.a (M.phi/a)) (w : ℝ) :
    1 - (M.viscModes ha hm).response w =
      (a:ℂ)/M.phi * freq w / M.nu * M.permeability (freq w) := by
  let v := M.viscModes ha hm
  have ht : HasSum (fun i => (v.weight i:ℂ)) 1 := by
    have hh : HasSum (fun i => (v.weight i:ℂ)) ((1:ℝ):ℂ) :=
      v.mass.map Complex.ofRealCLM.toLinearMap.toAddMonoidHom Complex.ofRealCLM.continuous
    rw [Complex.ofReal_one] at hh
    exact hh
  have hs := (Summable.of_norm_bounded v.mass.summable (v.term_bound w)).hasSum
  have hu := (M.permeability_stieltjes (freq_re w)).mul_left ((a:ℂ)/M.phi * freq w / M.nu)
  refine (ht.sub hs).unique ?_
  convert hu using 1
  funext i
  have hn := Complex.ofReal_ne_zero.mpr M.nu_pos.ne'
  have hp := Complex.ofReal_ne_zero.mpr M.phi_pos.ne'
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  have hd : (M.nu:ℂ)*M.lambdaV i + freq w ≠ 0 := by
    have := M.viscous.denominator_ne i (freq_re w)
    simpa only [viscous, Modes.rate, Complex.ofReal_mul] using this
  have hden : (M.lambdaV i : ℂ) + freq w / M.nu =
      ((M.nu:ℂ)*M.lambdaV i + freq w)/M.nu := by field_simp
  rw [hden]
  simp only [v, viscModes, LayerTail.Modes.term, Complex.ofReal_div,
    Complex.ofReal_mul, freq]
  unfold freq at hd
  field_simp
  ring

def indexEquation (n : ℝ → ℂ) (w : ℝ) :=
  (Complex.I * waveNumber n M.c w)^2 = M.inertia (freq w) * M.storage (freq w)

theorem index_normalized (ha : 0 < a) (hm : HasSum M.a (M.phi/a))
    {n : ℝ → ℂ} {w : ℝ} (hw : 0 < w) (he : M.indexEquation n w) :
    n w^2 * (1 - (M.viscModes ha hm).response w) =
      (a:ℂ) * LayerTail.thermal M.heatModes M.gamma w := by
  have hp := Complex.ofReal_ne_zero.mpr M.phi_pos.ne'
  have hc := Complex.ofReal_ne_zero.mpr M.c_pos.ne'
  have hr := Complex.ofReal_ne_zero.mpr M.rho_pos.ne'
  have hv := Complex.ofReal_ne_zero.mpr M.nu_pos.ne'
  have hw' := Complex.ofReal_ne_zero.mpr hw.ne'
  have hk := M.permeability_ne (freq_re w)
  have hc' : M.compliance (freq w) = _ := M.heat_eq w
  rw [M.visc_eq ha hm]
  unfold indexEquation at he
  rw [storage,hc',inertia, waveNumber] at he
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow] at he
  unfold freq at hk he ⊢
  field_simp at he ⊢
  linear_combination he

private theorem exponential_coth (z : ℂ) :
    Complex.cosh z / Complex.sinh z =
      (1+Complex.exp (-(z+z)))/(1-Complex.exp (-(z+z))) := by
  have he := Complex.exp_ne_zero z
  rw [Complex.cosh, Complex.sinh, Complex.exp_neg z, Complex.exp_neg (z+z), Complex.exp_add]
  field_simp

theorem front_exponential {n : ℝ → ℂ} {w : ℝ} (hw : 0 < w) (he : M.indexEquation n w) :
    M.front w =
      slabImpedance (characteristic n M.heatModes M.ambientImpedance M.phi M.gamma)
        (waveNumber n M.c) M.d w := by
  let q := Complex.I * waveNumber n M.c w
  have hq : q ≠ 0 := by
    intro h
    have hz : M.inertia (freq w) * M.storage (freq w) = 0 := by
      change q^2 = _ at he
      rw [← he,h]
      norm_num
    exact mul_ne_zero (complex_ne_zero_of_re_pos (M.inertia_re_pos (freq_re w)))
      (complex_ne_zero_of_re_pos (M.storage_re_pos (freq_re w) (freq_ne hw))) hz
  have hid := M.impedance_of_solution (freq_re w) (freq_ne hw)
    (backed_solution M.d hq he) (backed_nontrivial M.d_pos _ _)
  have hc : q / M.storage (freq w) =
      characteristic n M.heatModes M.ambientImpedance M.phi M.gamma w := by
    have hr := Complex.ofReal_ne_zero.mpr M.rho_pos.ne'
    have hω := Complex.ofReal_ne_zero.mpr hw.ne'
    have hv := Complex.ofReal_ne_zero.mpr M.c_pos.ne'
    have hC : M.compliance (freq w) = _ := M.heat_eq w
    rw [storage,hC,characteristic,ambientImpedance]
    unfold q waveNumber freq
    push_cast
    field_simp [Complex.I_ne_zero]
  have hs : roundTrip (waveNumber n M.c) M.d w =
      Complex.exp (-(((M.d:ℂ)*q)+((M.d:ℂ)*q))) := by
    unfold roundTrip q
    congr 1
    ring
  rw [front, ← hid, slabImpedance, ← hc, hs, ← exponential_coth]
  simp only [backedPressure,backedVelocity,Complex.ofReal_zero,sub_zero]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem real_axis_measurable :
    Measurable (fun w : ℝ => M.reflection w) := by
  have h : Continuous (fun w : ℝ => M.reflection w) :=
    M.reflection_continuousOn.comp_continuous Complex.continuous_ofReal
      (fun w => by simp [closedLowerHalfPlane])
  exact h.measurable

/-- The fixed-response tail of Corollary 6.2 for the same reflection
as in the causal integral. Its trace input is the Dirichlet domain
criterion. The high-frequency tortuosity specifies the viscous mass. -/
theorem common_tail (ha : 1 ≤ a) (hm : HasSum M.a (M.phi/a))
    (ht : ¬ Summable (fun i => M.b i * M.lambdaT i))
    (n : ℝ → ℂ) (hb : ∀ᶠ w in atTop, 0 ≤ (n w).re)
    (hd : ∀ᶠ w in atTop, M.indexEquation n w) :
    Tendsto (fun w : ℝ => M.reflection w) atTop (𝓝 (rInf M.phi a : ℂ)) ∧
    Tendsto (fun Ω => tail (fun w : ℝ => M.reflection w) Ω /
      (-Real.log (rInf M.phi a) / Ω)) atTop (𝓝 1) := by
  have ha' := zero_lt_one.trans_le ha
  have hn := propagation_limits (M.viscModes ha' hm) M.heatModes ha' M.gamma_gt_one
    M.c_pos (M.divergent ht) hb (by
      filter_upwards [eventually_gt_atTop (0:ℝ),hd] with w hw he
      exact M.index_normalized ha' hm hw he)
  have hz : Tendsto (characteristic n M.heatModes M.ambientImpedance M.phi M.gamma)
      atTop (𝓝 ((M.ambientImpedance * Real.sqrt a / M.phi : ℝ) : ℂ)) := by
    have hβ := (thermal_limit M.heatModes M.gamma).const_mul (M.phi : ℂ)
    rw [mul_one] at hβ
    rw [Complex.ofReal_div, Complex.ofReal_mul]
    exact (hn.1.const_mul (M.ambientImpedance:ℂ)).div hβ
      (Complex.ofReal_ne_zero.mpr M.phi_pos.ne')
  have hs := slab_impedance_limit M.d_pos hz hn.2
  have hR : Tendsto (fun w : ℝ => M.reflection w) atTop (𝓝 (rInf M.phi a : ℂ)) := by
    refine (reflection_limit M.ambientImpedance_pos M.phi_pos ha hs).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ),hd] with w hw he
    change LayerTail.reflection _ _ w = M.laplaceReflection (freq w)
    rw [M.laplaceReflection_eq (freq_re w) (freq_ne hw)]
    change _ = reflectionTransform _ (M.front w)
    rw [M.front_exponential hw he]
    rfl
  have hmag := hR.norm
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (rInf_mem M.phi_pos M.phi_lt_one ha).1] at hmag
  exact ⟨hR,(tail_asymptotic M.phi_pos M.phi_lt_one ha M.real_axis_measurable hmag).2⟩

end Thermoviscous.Passivity.Slab
