-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Passivity
public import Thermoviscous.Bandwidth

@[expose] public section
noncomputable section
namespace Thermoviscous.Passivity
open Filter Topology Real
open Thermoviscous.Absorption Thermoviscous.Rayleigh

def freq (ω : ℝ) := Complex.I * (ω : ℂ)

theorem freq_re (ω : ℝ) : 0 ≤ (freq ω).re := by simp [freq]

theorem freq_ne {ω : ℝ} (hw : 0 < ω) : freq ω ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne')

theorem freq_tendsto : Tendsto freq (𝓝[>] 0) (𝓝[closedRightHalfPlane] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall freq_re⟩
  have h : ContinuousAt freq 0 := by unfold freq; fun_prop
  simpa [freq] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

namespace Modes

variable (m : Modes)

def slope (ω : ℝ) (n : ℕ) : ℝ :=
  m.weight n * m.rate n / (m.rate n ^ 2 + ω ^ 2)

theorem slope_sum {ω : ℝ} (hw : 0 < ω) :
    HasSum (m.slope ω) (-(m.response (freq ω)).im / ω) := by
  have h : HasSum (fun n => (m.term n (freq ω)).im)
      (m.response (freq ω)).im :=
    (m.hasSum_response (freq_re ω)).map Complex.imCLM.toLinearMap.toAddMonoidHom
      Complex.imCLM.continuous
  convert h.neg.div_const ω using 1
  funext n
  simp only [slope, term, freq, Complex.div_im, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    sub_zero, zero_mul, mul_zero, zero_add, add_zero, one_mul]
  field_simp
  ring

theorem slope_limit {k : ℝ} (hk : HasSum (fun i => m.weight i / m.pole i) k) :
    Tendsto (fun ω => -(m.response (freq ω)).im / ω) (𝓝[>] 0)
      (𝓝 (k/m.diffusivity)) := by
  have hs : HasSum (fun n => m.weight n / m.rate n) (k/m.diffusivity) := by
    convert hk.div_const m.diffusivity using 1
    funext n
    simp [rate, div_eq_mul_inv, mul_comm, mul_assoc]
  have ht : Tendsto (fun ω => ∑' i, m.slope ω i) (𝓝[>] 0)
      (𝓝 (k/m.diffusivity)) := by
    rw [← hs.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence (f := m.slope) hs.summable ?_ ?_
    · intro n
      have hr := m.rate_pos n
      have h : ContinuousAt (fun ω => m.slope ω n) 0 := by
        unfold slope
        fun_prop (disch := positivity)
      have h0 : m.slope 0 n = m.weight n / m.rate n := by
        unfold slope
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        field_simp
      rw [← h0]
      exact h.tendsto.mono_left nhdsWithin_le_nhds
    · refine Eventually.of_forall fun ω n => ?_
      have hr := m.rate_pos n
      have hn := m.weight_nonneg n
      unfold slope
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_le_div_iff₀ (by positivity) hr]
      nlinarith only [mul_nonneg hn (sq_nonneg ω)]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (m.slope_sum hw).tsum_eq

end Modes

namespace Slab

variable (M : Slab)

def acousticC (ω : ℝ) := M.compliance (freq ω)
def acousticM (ω : ℝ) := -Complex.I * M.inertia (freq ω)
def acousticZ (ω : ℝ) := M.phase (freq ω) * Complex.I
def front (ω : ℝ) := M.surfaceImpedance (freq ω)

theorem acousticC_limit : Tendsto M.acousticC (𝓝[>] 0)
    (𝓝 ((M.phi*M.gamma/(M.rho*M.c^2) : ℝ) : ℂ)) := by
  rw [← M.compliance_zero]
  exact (M.compliance_continuousOn 0 (show (0:ℂ) ∈ closedRightHalfPlane by
    simp [closedRightHalfPlane])).tendsto.comp freq_tendsto

theorem acousticM_limit : Tendsto M.acousticM (𝓝[>] 0)
    (𝓝 (⟨0,-(M.rho*M.nu/M.k0)⟩ : ℂ)) := by
  have h := ((M.inertia_continuousOn 0 (show (0:ℂ) ∈ closedRightHalfPlane by
    simp [closedRightHalfPlane])).tendsto.comp freq_tendsto).const_mul (-Complex.I)
  have he : -Complex.I * M.inertia 0 = (⟨0,-(M.rho*M.nu/M.k0)⟩ : ℂ) := by
    rw [inertia, M.permeability_zero, ← Complex.ofReal_div]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [he] at h
  exact h

theorem acousticC_slope {kt : ℝ} (hk : HasSum (fun n => M.b n / M.lambdaT n) kt) :
    Tendsto (fun w => -(M.acousticC w).im / w) (𝓝[>] 0)
      (𝓝 ((M.gamma-1)*kt/(M.rho*M.c^2*M.alphaTh))) := by
  have hp := M.phi_pos
  have he := (M.thermal.slope_limit hk).const_mul (M.complianceScale*M.thermalScale)
  have hu : M.complianceScale*M.thermalScale*(kt/M.thermal.diffusivity) =
      (M.gamma-1)*kt/(M.rho*M.c^2*M.alphaTh) := by
    change M.phi/(M.rho*M.c^2)*((M.gamma-1)/M.phi)*(kt/M.alphaTh) = _
    field_simp
  rw [hu] at he
  refine he.congr' (Eventually.of_forall fun w => ?_)
  simp only [acousticC, compliance, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.add_im, Complex.one_im]
  ring

theorem acousticZ_sq (w : ℝ) :
    (M.acousticZ w)^2 = (w:ℂ)*M.acousticM w*M.acousticC w*(M.d:ℂ)^2 := by
  rw [acousticZ, phase, mul_pow, mul_pow, M.propagation_sq, Complex.I_sq]
  unfold storage acousticM acousticC freq
  ring

theorem acousticZ_ne {w : ℝ} (hw : 0 < w) : M.acousticZ w ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr M.d_pos.ne')
    (M.propagation_ne (freq_re w) (freq_ne hw))) Complex.I_ne_zero

theorem front_eq {w : ℝ} (hw : 0 < w) :
    M.front w = impedance (M.acousticC w) (M.acousticZ w) M.d w := by
  rw [front, (M.surfaceImpedance_coth (freq_re w) (freq_ne hw)).2,
    impedance, acousticZ, Complex.cos_mul_I, Complex.sin_mul_I, phase, storage, acousticC]
  have hd := Complex.ofReal_ne_zero.mpr M.d_pos.ne'
  generalize Complex.cosh ((M.d:ℂ)*M.propagation (freq w)) = F
  generalize Complex.sinh ((M.d:ℂ)*M.propagation (freq w)) = G
  have hi : (Complex.I : ℂ)⁻¹ = -Complex.I := by simp
  unfold freq
  rw [← hi]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp [hd, Complex.I_ne_zero]

theorem front_limits {kt : ℝ} (hk : HasSum (fun n => M.b n / M.lambdaT n) kt) :
    Tendsto (fun w => (M.front w).re) (𝓝[>] 0)
      (𝓝 (intercept M.rho M.c M.gamma kt M.alphaTh M.d M.phi M.nu M.k0)) ∧
    Tendsto (fun w => w*(M.front w).im) (𝓝[>] 0)
      (𝓝 (-pole M.rho M.c M.gamma M.d M.phi)) := by
  have hp := M.phi_pos
  have hg := zero_lt_one.trans M.gamma_gt_one
  have hr := M.rho_pos
  have hc := M.c_pos
  have hd := M.d_pos
  have he := M.acousticZ_sq
  have ht := thickness_limit M.acousticC_limit M.acousticM_limit
    (d := M.d) (fun w _ => he w) (fun _ hw => M.acousticZ_ne hw)
  obtain ⟨hR,hJ⟩ := leading_impedance M.acousticC M.acousticM M.acousticZ M.d _ _ _
    hd (by positivity) M.acousticC_limit (M.acousticC_slope hk)
    M.acousticM_limit ht (fun w _ => he w)
  have h1 : ((M.gamma-1)*kt/(M.rho*M.c^2*M.alphaTh))/
      (M.d*(M.phi*M.gamma/(M.rho*M.c^2))^2)+M.d*(M.rho*M.nu/M.k0)/3 =
      intercept M.rho M.c M.gamma kt M.alphaTh M.d M.phi M.nu M.k0 := by
    unfold intercept
    field_simp
  have h2 : 1/(M.d*(M.phi*M.gamma/(M.rho*M.c^2))) =
      pole M.rho M.c M.gamma M.d M.phi := by unfold pole; field_simp
  rw [h1] at hR
  rw [h2] at hJ
  refine ⟨hR.congr' ?_, hJ.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [M.front_eq hw]
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [M.front_eq hw]

theorem absorption_eq {w : ℝ} (hw : 0 < w) :
    1 - ‖M.reflection w‖^2 =
      1 - (amplitude (fun t => (M.front t).re) (fun t => (M.front t).im)
        (M.rho*M.c) w)^2 := by
  have hR := M.surfaceImpedance_re_pos (freq_re w) (freq_ne hw)
  rw [reflected (fun t => (M.front t).re) (fun t => (M.front t).im) _ w
    (mul_pos M.rho_pos M.c_pos) hR]
  change 1 - ‖M.laplaceReflection (freq w)‖^2 = _
  rw [M.laplaceReflection_eq (freq_re w) (freq_ne hw),
    reflection_norm_identity M.ambientImpedance_pos hR, Complex.sq_norm]
  simp [Reflection.absorption, front, freq, ambientImpedance, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, pow_two]

def rayleigh (kt : ℝ) :=
  coefficient M.gamma M.c kt M.alphaTh M.d M.phi M.nu M.k0

theorem rayleigh_limit {kt : ℝ} (hk : HasSum (fun n => M.b n / M.lambdaT n) kt)
    (ht : M.k0 ≤ kt) :
    Tendsto (fun w : ℝ => (1 - ‖M.reflection w‖^2)/w^2) (𝓝[>] 0)
      (𝓝 (M.rayleigh kt * M.d^2 / M.c^2)) := by
  obtain ⟨hR,hJ⟩ := M.front_limits hk
  have h := absorption_limit M.rho_pos M.gamma_gt_one M.c_pos M.alphaTh_pos
    M.d_pos M.phi_pos M.nu_pos M.k0_pos ht hR hJ
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [M.absorption_eq hw]

/-- Theorem 6.1(4) and Corollary 6.2 with the very same reflection
function. The first moment is the static thermal permeability and the
ordering is the variational one. The general passive sum rule is external. -/
theorem causal_law {kt : ℝ} (hk : HasSum (fun n => M.b n / M.lambdaT n) kt)
    (ht : M.k0 ≤ kt) (hsum : Thermoviscous.Passivity.PassiveSumRule) :
    let L := M.rayleigh kt * M.d^2 / (2*M.c^2)
    let r := M.nu / M.alphaTh * (M.gamma-1)
    8*M.gamma/√3*M.phi*√r ≤ 8*M.gamma/√3*M.phi*√(r*(kt/M.k0)) ∧
    8*M.gamma/√3*M.phi*√(r*(kt/M.k0)) ≤ M.rayleigh kt ∧
    Tendsto (weightedLogLoss M.reflection) (𝓝[>] 0) (𝓝 L) ∧ 0 < L ∧
    absorptionIntegral M.reflection / L ≤ Real.pi*√3/4*(M.c/M.d)/√(r*(kt/M.k0)) ∧
    Real.pi*√3/4*(M.c/M.d)/√(r*(kt/M.k0)) ≤ Real.pi*√3/4*(M.c/M.d)/√r := by
  intro L r
  obtain ⟨h1,h2⟩ := floor_bound _ _ _ _ _ _ _ _ M.gamma_gt_one M.c_pos M.alphaTh_pos
    M.d_pos M.phi_pos M.nu_pos M.k0_pos ht
  refine ⟨h1,h2,?_,normalized _ _ _ _ _ _ _ _ L (absorptionIntegral M.reflection)
    M.gamma_gt_one M.c_pos M.alphaTh_pos M.d_pos M.phi_pos M.nu_pos M.k0_pos ht
    rfl (M.causal_sum hsum)⟩
  have h := Reflection.log_loss (R := fun w : ℝ => ‖M.reflection w‖) (M.rayleigh_limit hk ht)
  rw [show M.rayleigh kt * M.d^2 / M.c^2 / 2 = L by unfold L; ring] at h
  change Tendsto (fun w : ℝ => -Real.log ‖M.reflection w‖/w^2) _ _
  simpa only [abs_of_nonneg (norm_nonneg _)] using h

end Slab
end Thermoviscous.Passivity
