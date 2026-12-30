-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
@[expose] public section
noncomputable section
namespace Thermoviscous.Passivity

open Set Filter MeasureTheory
open scoped Topology ComplexConjugate

/-!
Theorem 6.1(4), Laplace passivity and the causal absorption integral.

The starting data are the countable Stieltjes spectra of equation
(eq:stieltjes), including their static normalizations. The scalar slab
equations are solved below with unit pressure at the rigid backing.

`PassiveSumRule` is the sole outside theorem. Its domain, symmetry,
boundary regularity, normalization, zero multiplicities and singular
inner contribution are explicit. The second-order Rayleigh calculation
is independent of this module.

-/

set_option maxHeartbeats 800000

def rightHalfPlane : Set ℂ := {s | 0 < s.re}

def closedRightHalfPlane : Set ℂ := {s | 0 ≤ s.re}

def lowerHalfPlane : Set ℂ := {w | w.im < 0}

def closedLowerHalfPlane : Set ℂ := {w | w.im ≤ 0}

theorem rightHalfPlane_open : IsOpen rightHalfPlane := by
  exact isOpen_lt continuous_const Complex.continuous_re

theorem lowerHalfPlane_open : IsOpen lowerHalfPlane := by
  exact isOpen_lt Complex.continuous_im continuous_const

theorem closedRight_mem_nhds {s : ℂ} (hs : 0 < s.re) :
    closedRightHalfPlane ∈ 𝓝 s := by
  exact Filter.mem_of_superset (rightHalfPlane_open.mem_nhds hs)
    (fun x h => (show 0 < x.re from h).le)

theorem complex_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z ≠ 0 := by
  intro h
  subst z
  simp at hz

theorem normSq_strict {z : ℂ} (hz : z ≠ 0) :
    0 < Complex.normSq z := by
  rw [← Complex.sq_norm]
  exact pow_pos (norm_pos_iff.mpr hz) 2

theorem rotate_open {w : ℂ} (hw : w ∈ lowerHalfPlane) :
    Complex.I * w ∈ rightHalfPlane := by
  change w.im < 0 at hw
  change 0 < (Complex.I * w).re
  simpa [Complex.mul_re] using hw

theorem rotate_closed {w : ℂ} (hw : w ∈ closedLowerHalfPlane) :
    Complex.I * w ∈ closedRightHalfPlane := by
  change w.im ≤ 0 at hw
  change 0 ≤ (Complex.I * w).re
  simpa [Complex.mul_re] using hw

theorem rotate_symmetry (w : ℂ) :
    Complex.I * (-conj w) = conj (Complex.I * w) := by
  simp

theorem rotate_bijective :
    Set.BijOn (fun w : ℂ => Complex.I * w)
      lowerHalfPlane rightHalfPlane := by
  refine ⟨fun _ h => rotate_open h, ?_, ?_⟩
  · intro x _ y _ h
    exact mul_left_cancel₀ Complex.I_ne_zero h
  · intro s hs
    refine ⟨-Complex.I * s, ?_, ?_⟩
    · change 0 < s.re at hs
      change (-Complex.I * s).im < 0
      simpa [Complex.mul_im] using hs
    · change Complex.I * (-Complex.I * s) = s
      rw [← mul_assoc]
      simp

/-! ## Countable positive relaxation spectra -/

/-- A spectrum with finite static mass. The rate of mode `n` is
`diffusivity * pole n`, and its static contribution is `weight n`. -/
structure Modes where
  diffusivity : ℝ
  pole : ℕ → ℝ
  weight : ℕ → ℝ
  total : ℝ
  diffusivity_pos : 0 < diffusivity
  pole_pos : ∀ n, 0 < pole n
  weight_nonneg : ∀ n, 0 ≤ weight n
  total_pos : 0 < total
  mass : HasSum weight total

namespace Modes

variable (m : Modes)

def rate (n : ℕ) : ℝ :=
  m.diffusivity * m.pole n

theorem rate_pos (n : ℕ) : 0 < m.rate n :=
  mul_pos m.diffusivity_pos (m.pole_pos n)

def term (n : ℕ) (s : ℂ) : ℂ :=
  ((m.weight n : ℂ) * (m.rate n : ℂ)) / ((m.rate n : ℂ) + s)

def response (s : ℂ) : ℂ :=
  ∑' n : ℕ, m.term n s

theorem positive_weight : ∃ n, 0 < m.weight n := by
  by_contra! h
  have hw : m.weight = fun _ => 0 := by
    funext n
    exact le_antisymm (h n) (m.weight_nonneg n)
  have hz : HasSum m.weight 0 := by
    rw [hw]
    exact hasSum_zero
  exact m.total_pos.ne' (m.mass.unique hz)

theorem denominator_re (n : ℕ) (s : ℂ) :
    ((m.rate n : ℂ) + s).re = m.rate n + s.re := by
  simp

theorem denominator_pos (n : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    0 < ((m.rate n : ℂ) + s).re := by
  rw [m.denominator_re]
  exact add_pos_of_pos_of_nonneg (m.rate_pos n) hs

theorem denominator_ne (n : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    (m.rate n : ℂ) + s ≠ 0 :=
  complex_ne_zero_of_re_pos (m.denominator_pos n hs)

theorem denominator_norm_lower (n : ℕ) (s : ℂ) :
    m.rate n + s.re ≤ ‖(m.rate n : ℂ) + s‖ := by
  rw [← m.denominator_re]
  exact Complex.re_le_norm _

/-- The relaxation term in the original pole normalization. -/
theorem term_eq_pole (n : ℕ) (s : ℂ) :
    m.term n s =
      ((m.weight n : ℂ) * (m.pole n : ℂ)) /
        ((m.pole n : ℂ) + s / (m.diffusivity : ℂ)) := by
  have hd : (m.diffusivity : ℂ) ≠ 0 := by
    exact_mod_cast m.diffusivity_pos.ne'
  have he :
      (m.pole n : ℂ) + s / (m.diffusivity : ℂ) =
        ((m.rate n : ℂ) + s) / (m.diffusivity : ℂ) := by
    rw [rate, Complex.ofReal_mul]
    field_simp [hd]
  rw [he, div_div_eq_mul_div]
  unfold term rate
  rw [Complex.ofReal_mul]
  ring

theorem term_norm_le (n : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖m.term n s‖ ≤ m.weight n := by
  have hw := m.weight_nonneg n
  have hr := m.rate_pos n
  have hden := norm_pos_iff.mpr (m.denominator_ne n hs)
  have hl : m.rate n ≤ ‖(m.rate n : ℂ) + s‖ :=
    le_trans (le_add_of_nonneg_right hs) (m.denominator_norm_lower n s)
  rw [term, norm_div, norm_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw,
    abs_of_pos hr]
  exact (div_le_iff₀ hden).2 (mul_le_mul_of_nonneg_left hl hw)

theorem summable {s : ℂ} (hs : 0 ≤ s.re) :
    Summable (fun n => m.term n s) :=
  Summable.of_norm_bounded m.mass.summable (fun n => m.term_norm_le n hs)

theorem hasSum_response {s : ℂ} (hs : 0 ≤ s.re) :
    HasSum (fun n => m.term n s) (m.response s) :=
  (m.summable hs).hasSum

theorem response_zero : m.response 0 = (m.total : ℂ) := by
  have h : HasSum (fun n => (m.weight n : ℂ)) (m.total : ℂ) :=
    m.mass.map Complex.ofRealCLM.toLinearMap.toAddMonoidHom
      Complex.ofRealCLM.continuous
  have he : (fun n => m.term n 0) = fun n => (m.weight n : ℂ) := by
    funext n
    have hr : (m.rate n : ℂ) ≠ 0 := by
      exact_mod_cast (m.rate_pos n).ne'
    simp [term, hr]
  unfold response
  rw [he]
  exact h.tsum_eq

theorem term_conj (n : ℕ) (s : ℂ) :
    m.term n (conj s) = conj (m.term n s) := by
  simp [term]

theorem response_conj {s : ℂ} (hs : 0 ≤ s.re) :
    m.response (conj s) = conj (m.response s) := by
  have hc : 0 ≤ (conj s).re := by simpa using hs
  have h :
      HasSum (fun n => conj (m.term n s)) (conj (m.response s)) :=
    (m.hasSum_response hs).map
      (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
  have he :
      (fun n => m.term n (conj s)) = fun n => conj (m.term n s) := by
    funext n
    exact m.term_conj n s
  have h' := m.hasSum_response hc
  rw [he] at h'
  exact h'.unique h

theorem term_re (n : ℕ) (s : ℂ) :
    (m.term n s).re =
      m.weight n * m.rate n * (m.rate n + s.re) /
        ‖(m.rate n : ℂ) + s‖ ^ 2 := by
  simp only [term, Complex.div_re, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sq_norm]
  ring

theorem s_mul_term_re (n : ℕ) (s : ℂ) :
    (s * m.term n s).re =
      m.weight n * m.rate n * (m.rate n * s.re + ‖s‖ ^ 2) /
        ‖(m.rate n : ℂ) + s‖ ^ 2 := by
  rw [term, ← mul_div_assoc]
  simp only [Complex.div_re, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

theorem term_re_nonneg (n : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    0 ≤ (m.term n s).re := by
  rw [m.term_re]
  exact div_nonneg
    (mul_nonneg
      (mul_nonneg (m.weight_nonneg n) (m.rate_pos n).le)
      (add_nonneg (m.rate_pos n).le hs))
    (sq_nonneg _)

theorem term_re_pos (n : ℕ) {s : ℂ} (hs : 0 ≤ s.re)
    (hw : 0 < m.weight n) :
    0 < (m.term n s).re := by
  rw [m.term_re]
  exact div_pos
    (mul_pos (mul_pos hw (m.rate_pos n))
      (add_pos_of_pos_of_nonneg (m.rate_pos n) hs))
    (pow_pos (norm_pos_iff.mpr (m.denominator_ne n hs)) 2)

theorem s_mul_term_re_nonneg (n : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    0 ≤ (s * m.term n s).re := by
  rw [m.s_mul_term_re]
  exact div_nonneg
    (mul_nonneg
      (mul_nonneg (m.weight_nonneg n) (m.rate_pos n).le)
      (add_nonneg (mul_nonneg (m.rate_pos n).le hs) (sq_nonneg _)))
    (sq_nonneg _)

theorem s_mul_term_re_pos (n : ℕ) {s : ℂ} (hs : 0 ≤ s.re)
    (hs0 : s ≠ 0) (hw : 0 < m.weight n) :
    0 < (s * m.term n s).re := by
  rw [m.s_mul_term_re]
  exact div_pos
    (mul_pos (mul_pos hw (m.rate_pos n))
      (add_pos_of_nonneg_of_pos
        (mul_nonneg (m.rate_pos n).le hs)
        (pow_pos (norm_pos_iff.mpr hs0) 2)))
    (pow_pos (norm_pos_iff.mpr (m.denominator_ne n hs)) 2)

theorem positive_re_of_hasSum {f : ℕ → ℂ} {z : ℂ}
    (h : HasSum f z)
    (hn : ∀ n, 0 ≤ (f n).re)
    (hp : ∃ n, 0 < (f n).re) :
    0 < z.re := by
  have hr : HasSum (fun n => (f n).re) z.re :=
    h.map Complex.reCLM.toLinearMap.toAddMonoidHom
      Complex.reCLM.continuous
  obtain ⟨n, hpos⟩ := hp
  rw [← hr.tsum_eq]
  exact lt_of_lt_of_le hpos
    (hr.summable.le_tsum n (fun i _ => hn i))

theorem response_re_pos {s : ℂ} (hs : 0 ≤ s.re) :
    0 < (m.response s).re := by
  obtain ⟨n, hn⟩ := m.positive_weight
  exact positive_re_of_hasSum (m.hasSum_response hs)
    (fun i => m.term_re_nonneg i hs)
    ⟨n, m.term_re_pos n hs hn⟩

theorem s_mul_response_re_pos {s : ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    0 < (s * m.response s).re := by
  obtain ⟨n, hn⟩ := m.positive_weight
  exact positive_re_of_hasSum ((m.hasSum_response hs).mul_left s)
    (fun i => m.s_mul_term_re_nonneg i hs)
    ⟨n, m.s_mul_term_re_pos n hs hs0 hn⟩

theorem term_continuousOn (n : ℕ) :
    ContinuousOn (m.term n) closedRightHalfPlane := by
  unfold term
  exact continuousOn_const.div
    (continuousOn_const.add continuousOn_id)
    (fun _ hs => m.denominator_ne n hs)

theorem response_continuousOn :
    ContinuousOn m.response closedRightHalfPlane := by
  unfold response
  exact continuousOn_tsum (fun n => m.term_continuousOn n)
    m.mass.summable (fun n _ hs => m.term_norm_le n hs)

/-- The resolvent identity permits differentiation with a summable
majorant `weight n / s.re`. No uniform lower bound on the poles is
needed for this interior argument. -/
theorem response_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ m.response s := by
  let g : ℕ → ℂ → ℂ :=
    fun n z => m.term n z / ((m.rate n : ℂ) + s)
  let G : ℂ → ℂ := fun z => ∑' n : ℕ, g n z
  have hmajor : Summable (fun n => m.weight n / s.re) :=
    m.mass.summable.div_const _
  have hbound : ∀ n, ∀ z ∈ closedRightHalfPlane,
      ‖g n z‖ ≤ m.weight n / s.re := by
    intro n z hz
    have hl : s.re ≤ ‖(m.rate n : ℂ) + s‖ :=
      le_trans (le_add_of_nonneg_left (m.rate_pos n).le)
        (m.denominator_norm_lower n s)
    dsimp only [g]
    rw [norm_div]
    calc
      _ ≤ ‖m.term n z‖ / s.re :=
        div_le_div_of_nonneg_left (norm_nonneg _) hs hl
      _ ≤ _ :=
        div_le_div_of_nonneg_right (m.term_norm_le n hz) hs.le
  have hG : ContinuousOn G closedRightHalfPlane := by
    unfold G
    refine continuousOn_tsum ?_ hmajor hbound
    intro n
    exact (m.term_continuousOn n).div continuousOn_const
      (fun _ _ => m.denominator_ne n hs.le)
  have hGc : ContinuousAt G s :=
    hG.continuousAt (closedRight_mem_nhds hs)
  have hsum : ∀ z ∈ closedRightHalfPlane,
      HasSum (fun n => g n z) (G z) := by
    intro z hz
    exact (Summable.of_norm_bounded hmajor
      (fun n => hbound n z hz)).hasSum
  suffices hd : HasDerivAt m.response (-G s) s from hd.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope]
  have ht : Tendsto (fun z => -G z) (𝓝[≠] s) (𝓝 (-G s)) :=
    hGc.tendsto.neg.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (closedRight_mem_nhds hs)] with z hzs hz
  change z ≠ s at hzs
  have he :
      (fun n => (z - s) * (-g n z)) =
        fun n => m.term n z - m.term n s := by
    funext n
    have hdz := m.denominator_ne n (s := z) hz
    have hds := m.denominator_ne n hs.le
    dsimp only [g, term]
    field_simp [hdz, hds]
    ring
  have hdifference :
      HasSum (fun n => (z - s) * (-g n z))
        (m.response z - m.response s) := by
    rw [he]
    exact (m.hasSum_response hz).sub (m.hasSum_response hs.le)
  have hval : (z - s) * (-G z) = m.response z - m.response s :=
    ((hsum z hz).neg.mul_left (z - s)).unique hdifference
  rw [slope_def_field, eq_div_iff (sub_ne_zero.mpr hzs)]
  exact (mul_comm _ _).trans hval

theorem response_holomorphic :
    DifferentiableOn ℂ m.response rightHalfPlane := by
  intro s hs
  exact (m.response_differentiableAt hs).differentiableWithinAt

end Modes

/-! ## Physical parameters and the two positive-real coefficients -/

/-- The modal data of equation (eq:stieltjes). The unused high-frequency
normalization of the viscous spectrum can be imposed independently.
Only its finite, strictly positive static mass enters this proof. -/
structure Slab where
  rho : ℝ
  c : ℝ
  phi : ℝ
  gamma : ℝ
  nu : ℝ
  alphaTh : ℝ
  d : ℝ
  k0 : ℝ
  a : ℕ → ℝ
  b : ℕ → ℝ
  lambdaV : ℕ → ℝ
  lambdaT : ℕ → ℝ
  rho_pos : 0 < rho
  c_pos : 0 < c
  phi_pos : 0 < phi
  phi_lt_one : phi < 1
  gamma_gt_one : 1 < gamma
  nu_pos : 0 < nu
  alphaTh_pos : 0 < alphaTh
  d_pos : 0 < d
  k0_pos : 0 < k0
  a_nonneg : ∀ n, 0 ≤ a n
  b_nonneg : ∀ n, 0 ≤ b n
  lambdaV_pos : ∀ n, 0 < lambdaV n
  lambdaT_pos : ∀ n, 0 < lambdaT n
  viscous_static : HasSum (fun n => a n / lambdaV n) k0
  thermal_mass : HasSum b phi

namespace Slab

variable (M : Slab)

def viscous : Modes where
  diffusivity := M.nu
  pole := M.lambdaV
  weight := fun n => M.a n / M.lambdaV n
  total := M.k0
  diffusivity_pos := M.nu_pos
  pole_pos := M.lambdaV_pos
  weight_nonneg := fun n =>
    div_nonneg (M.a_nonneg n) (M.lambdaV_pos n).le
  total_pos := M.k0_pos
  mass := M.viscous_static

def thermal : Modes where
  diffusivity := M.alphaTh
  pole := M.lambdaT
  weight := M.b
  total := M.phi
  diffusivity_pos := M.alphaTh_pos
  pole_pos := M.lambdaT_pos
  weight_nonneg := M.b_nonneg
  total_pos := M.phi_pos
  mass := M.thermal_mass

def ambientImpedance : ℝ := M.rho * M.c

def staticDelay : ℝ := M.phi * M.gamma * M.d / M.c

def permeability (s : ℂ) : ℂ := M.viscous.response s

def thermalScale : ℝ := (M.gamma - 1) / M.phi

def complianceScale : ℝ := M.phi / (M.rho * M.c ^ 2)

def compliance (s : ℂ) : ℂ :=
  (M.complianceScale : ℂ) *
    (1 + (M.thermalScale : ℂ) * M.thermal.response s)

/-- `s * rho_macro(s)`, regular at the origin. -/
def inertia (s : ℂ) : ℂ :=
  ((M.rho * M.nu : ℝ) : ℂ) / M.permeability s

/-- `s * C_macro(s)`. -/
def storage (s : ℂ) : ℂ := s * M.compliance s

theorem ambientImpedance_pos : 0 < M.ambientImpedance :=
  mul_pos M.rho_pos M.c_pos

theorem staticDelay_pos : 0 < M.staticDelay :=
  div_pos
    (mul_pos (mul_pos M.phi_pos (lt_trans zero_lt_one M.gamma_gt_one))
      M.d_pos)
    M.c_pos

theorem thermalScale_pos : 0 < M.thermalScale :=
  div_pos (sub_pos.mpr M.gamma_gt_one) M.phi_pos

theorem complianceScale_pos : 0 < M.complianceScale :=
  div_pos M.phi_pos (mul_pos M.rho_pos (pow_pos M.c_pos 2))

theorem viscous_term (n : ℕ) (s : ℂ) :
    M.viscous.term n s =
      (M.a n : ℂ) /
        ((M.lambdaV n : ℂ) + s / (M.nu : ℂ)) := by
  rw [M.viscous.term_eq_pole]
  change
    (((M.a n / M.lambdaV n : ℝ) : ℂ) * (M.lambdaV n : ℂ)) /
      ((M.lambdaV n : ℂ) + s / (M.nu : ℂ)) = _
  have hl : (M.lambdaV n : ℂ) ≠ 0 := by
    exact_mod_cast (M.lambdaV_pos n).ne'
  rw [Complex.ofReal_div, div_mul_cancel₀ _ hl]

theorem thermal_term (n : ℕ) (s : ℂ) :
    M.thermal.term n s =
      ((M.b n : ℂ) * (M.lambdaT n : ℂ)) /
        ((M.lambdaT n : ℂ) + s / (M.alphaTh : ℂ)) := by
  exact M.thermal.term_eq_pole n s

theorem permeability_stieltjes {s : ℂ} (hs : 0 ≤ s.re) :
    HasSum
      (fun n => (M.a n : ℂ) /
        ((M.lambdaV n : ℂ) + s / (M.nu : ℂ)))
      (M.permeability s) := by
  have h := M.viscous.hasSum_response hs
  simp_rw [M.viscous_term] at h
  exact h

theorem thermal_stieltjes {s : ℂ} (hs : 0 ≤ s.re) :
    HasSum
      (fun n => ((M.b n : ℂ) * (M.lambdaT n : ℂ)) /
        ((M.lambdaT n : ℂ) + s / (M.alphaTh : ℂ)))
      (M.thermal.response s) := by
  have h := M.thermal.hasSum_response hs
  simp_rw [M.thermal_term] at h
  exact h

theorem thermal_storage_stieltjes {s : ℂ} (hs : 0 ≤ s.re) :
    HasSum
      (fun n =>
        ((M.b n : ℂ) / (M.phi : ℂ)) *
          (((M.lambdaT n : ℂ) * s) /
            ((M.lambdaT n : ℂ) + s / (M.alphaTh : ℂ))))
      ((s / (M.phi : ℂ)) * M.thermal.response s) := by
  have h := (M.thermal_stieltjes hs).mul_left (s / (M.phi : ℂ))
  have he :
      (fun n =>
        ((M.b n : ℂ) / (M.phi : ℂ)) *
          (((M.lambdaT n : ℂ) * s) /
            ((M.lambdaT n : ℂ) + s / (M.alphaTh : ℂ)))) =
      (fun n =>
        (s / (M.phi : ℂ)) *
          (((M.b n : ℂ) * (M.lambdaT n : ℂ)) /
            ((M.lambdaT n : ℂ) + s / (M.alphaTh : ℂ)))) := by
    funext n
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  exact h

theorem permeability_zero :
    M.permeability 0 = (M.k0 : ℂ) :=
  M.viscous.response_zero

theorem compliance_zero :
    M.compliance 0 =
      ((M.phi * M.gamma / (M.rho * M.c ^ 2) : ℝ) : ℂ) := by
  have hp : (M.phi : ℂ) ≠ 0 := by exact_mod_cast M.phi_pos.ne'
  have hr : (M.rho : ℂ) ≠ 0 := by exact_mod_cast M.rho_pos.ne'
  have hc : (M.c : ℂ) ≠ 0 := by exact_mod_cast M.c_pos.ne'
  have ht : M.thermal.response 0 = (M.phi : ℂ) :=
    M.thermal.response_zero
  rw [compliance, ht, complianceScale, thermalScale]
  push_cast
  field_simp [hp, hr, hc]
  ring

@[simp] theorem storage_zero : M.storage 0 = 0 := by
  simp [storage]

theorem permeability_re_pos {s : ℂ} (hs : 0 ≤ s.re) :
    0 < (M.permeability s).re :=
  M.viscous.response_re_pos hs

theorem permeability_ne {s : ℂ} (hs : 0 ≤ s.re) :
    M.permeability s ≠ 0 :=
  complex_ne_zero_of_re_pos (M.permeability_re_pos hs)

theorem inertia_re (s : ℂ) :
    (M.inertia s).re =
      M.rho * M.nu * (M.permeability s).re /
        ‖M.permeability s‖ ^ 2 := by
  simp only [inertia, Complex.div_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sq_norm]
  ring

theorem inertia_re_pos {s : ℂ} (hs : 0 ≤ s.re) :
    0 < (M.inertia s).re := by
  rw [M.inertia_re]
  exact div_pos
    (mul_pos (mul_pos M.rho_pos M.nu_pos) (M.permeability_re_pos hs))
    (pow_pos (norm_pos_iff.mpr (M.permeability_ne hs)) 2)

theorem storage_expanded (s : ℂ) :
    M.storage s =
      (M.complianceScale : ℂ) *
        (s + (M.thermalScale : ℂ) * (s * M.thermal.response s)) := by
  unfold storage compliance
  ring

theorem storage_re (s : ℂ) :
    (M.storage s).re =
      M.complianceScale *
        (s.re + M.thermalScale * (s * M.thermal.response s).re) := by
  rw [M.storage_expanded]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem storage_re_pos {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    0 < (M.storage s).re := by
  rw [M.storage_re]
  exact mul_pos M.complianceScale_pos
    (add_pos_of_nonneg_of_pos hs
      (mul_pos M.thermalScale_pos
        (M.thermal.s_mul_response_re_pos hs hs0)))

theorem positive_real_coefficients {s : ℂ} (hs : 0 < s.re) :
    0 < (M.inertia s).re ∧ 0 < (M.storage s).re :=
  ⟨M.inertia_re_pos hs.le,
    M.storage_re_pos hs.le (complex_ne_zero_of_re_pos hs)⟩

theorem permeability_conj {s : ℂ} (hs : 0 ≤ s.re) :
    M.permeability (conj s) = conj (M.permeability s) :=
  M.viscous.response_conj hs

theorem compliance_conj {s : ℂ} (hs : 0 ≤ s.re) :
    M.compliance (conj s) = conj (M.compliance s) := by
  simp [compliance, M.thermal.response_conj hs]

theorem inertia_conj {s : ℂ} (hs : 0 ≤ s.re) :
    M.inertia (conj s) = conj (M.inertia s) := by
  simp [inertia, M.permeability_conj hs]

theorem storage_conj {s : ℂ} (hs : 0 ≤ s.re) :
    M.storage (conj s) = conj (M.storage s) := by
  simp [storage, M.compliance_conj hs]

theorem permeability_continuousOn :
    ContinuousOn M.permeability closedRightHalfPlane :=
  M.viscous.response_continuousOn

theorem compliance_continuousOn :
    ContinuousOn M.compliance closedRightHalfPlane := by
  unfold compliance
  exact continuousOn_const.mul
    (continuousOn_const.add
      (continuousOn_const.mul M.thermal.response_continuousOn))

theorem inertia_continuousOn :
    ContinuousOn M.inertia closedRightHalfPlane := by
  unfold inertia
  exact continuousOn_const.div M.permeability_continuousOn
    (fun _ hs => M.permeability_ne hs)

theorem storage_continuousOn :
    ContinuousOn M.storage closedRightHalfPlane := by
  unfold storage
  exact continuousOn_id.mul M.compliance_continuousOn

theorem permeability_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ M.permeability s :=
  M.viscous.response_differentiableAt hs

theorem compliance_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ M.compliance s := by
  unfold compliance
  exact (differentiableAt_const _).mul
    ((differentiableAt_const _).add
      ((differentiableAt_const _).mul (M.thermal.response_differentiableAt hs)))

theorem inertia_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ M.inertia s := by
  unfold inertia
  exact (differentiableAt_const _).div
    (M.permeability_differentiableAt hs) (M.permeability_ne hs.le)

theorem storage_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ M.storage s := by
  unfold storage
  exact differentiableAt_id.mul (M.compliance_differentiableAt hs)

theorem inertia_holomorphic :
    DifferentiableOn ℂ M.inertia rightHalfPlane := by
  intro s hs
  exact (M.inertia_differentiableAt hs).differentiableWithinAt

theorem storage_holomorphic :
    DifferentiableOn ℂ M.storage rightHalfPlane := by
  intro s hs
  exact (M.storage_differentiableAt hs).differentiableWithinAt

end Slab

/-! ## Slab energy identity for arbitrary classical solutions -/

/-- The coefficients `A` and `B` stand for `s rho_macro` and
`s C_macro`. Classical solutions on the closed slab are represented
by functions defined on the real line, with the equations imposed
only on the slab. -/
structure Solution (A B : ℂ) (d : ℝ) (p u : ℝ → ℂ) : Prop where
  pressure : ∀ x ∈ Icc 0 d, HasDerivAt p (-A * u x) x
  velocity : ∀ x ∈ Icc 0 d, HasDerivAt u (-B * p x) x
  rigid : u d = 0

def NontrivialSolution (d : ℝ) (p u : ℝ → ℂ) : Prop :=
  ∃ x ∈ Icc 0 d, p x ≠ 0 ∨ u x ≠ 0

def flux (p u : ℝ → ℂ) (x : ℝ) : ℝ :=
  (conj (p x) * u x).re

def dissipation (A B : ℂ) (p u : ℝ → ℂ) (x : ℝ) : ℝ :=
  A.re * ‖u x‖ ^ 2 + B.re * ‖p x‖ ^ 2

theorem hasDerivAt_conjugate {f : ℝ → ℂ} {v : ℂ} {x : ℝ}
    (h : HasDerivAt f v x) :
    HasDerivAt (fun y => conj (f y)) (conj v) x := by
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h

theorem hasDerivAt_realPart {f : ℝ → ℂ} {v : ℂ} {x : ℝ}
    (h : HasDerivAt f v x) :
    HasDerivAt (fun y => (f y).re) v.re x := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

theorem dissipation_nonneg {A B : ℂ} (hA : 0 ≤ A.re) (hB : 0 ≤ B.re)
    (p u : ℝ → ℂ) (x : ℝ) :
    0 ≤ dissipation A B p u x := by
  exact add_nonneg (mul_nonneg hA (sq_nonneg _))
    (mul_nonneg hB (sq_nonneg _))

theorem dissipation_pos {A B : ℂ} (hA : 0 < A.re) (hB : 0 < B.re)
    {p u : ℝ → ℂ} {x : ℝ} (hx : p x ≠ 0 ∨ u x ≠ 0) :
    0 < dissipation A B p u x := by
  rcases hx with hp | hu
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg hA.le (sq_nonneg _))
      (mul_pos hB (pow_pos (norm_pos_iff.mpr hp) 2))
  · exact add_pos_of_pos_of_nonneg
      (mul_pos hA (pow_pos (norm_pos_iff.mpr hu) 2))
      (mul_nonneg hB.le (sq_nonneg _))

namespace Solution

variable {A B : ℂ} {d : ℝ} {p u : ℝ → ℂ}

theorem pressure_continuousOn (h : Solution A B d p u) :
    ContinuousOn p (Icc 0 d) := by
  intro x hx
  exact (h.pressure x hx).continuousAt.continuousWithinAt

theorem velocity_continuousOn (h : Solution A B d p u) :
    ContinuousOn u (Icc 0 d) := by
  intro x hx
  exact (h.velocity x hx).continuousAt.continuousWithinAt

theorem dissipation_continuousOn (h : Solution A B d p u) :
    ContinuousOn (dissipation A B p u) (Icc 0 d) := by
  unfold dissipation
  exact (continuousOn_const.mul (h.velocity_continuousOn.norm.pow 2)).add
    (continuousOn_const.mul (h.pressure_continuousOn.norm.pow 2))

theorem conjugate (h : Solution A B d p u) :
    Solution (conj A) (conj B) d
      (fun x => conj (p x)) (fun x => conj (u x)) := by
  constructor
  · intro x hx
    simpa only [map_mul, map_neg] using
      hasDerivAt_conjugate (h.pressure x hx)
  · intro x hx
    simpa only [map_mul, map_neg] using
      hasDerivAt_conjugate (h.velocity x hx)
  · simp [h.rigid]

theorem flux_derivative (h : Solution A B d p u)
    {x : ℝ} (hx : x ∈ Icc 0 d) :
    HasDerivAt (flux p u) (-dissipation A B p u x) x := by
  have hp := hasDerivAt_conjugate (h.pressure x hx)
  have hu := h.velocity x hx
  have hm := hasDerivAt_realPart (hp.mul hu)
  have he :
      (conj (-A * u x) * u x + conj (p x) * (-B * p x)).re =
        -dissipation A B p u x := by
    simp only [dissipation, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [← he]
  exact hm

/-- FTC on every subinterval, with the sign convention of the paper. -/
theorem energy_between (h : Solution A B d p u)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ d) :
    flux p u a - flux p u b =
      ∫ x in a..b, dissipation A B p u x := by
  have hsub : Set.uIcc a b ⊆ Icc 0 d := by
    rw [Set.uIcc_of_le hab]
    intro x hx
    exact ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (flux p u) (-dissipation A B p u x) x := by
    intro x hx
    exact h.flux_derivative (hsub hx)
  have hc : ContinuousOn (dissipation A B p u) (Set.uIcc a b) :=
    h.dissipation_continuousOn.mono hsub
  have hi :
      IntervalIntegrable (fun x => -dissipation A B p u x) volume a b :=
    hc.neg.intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_neg] at he
  linarith

/-- The rigid wall contributes zero outgoing flux. -/
theorem energy_identity (h : Solution A B d p u) (hd : 0 < d) :
    (conj (p 0) * u 0).re =
      ∫ x in (0 : ℝ)..d, dissipation A B p u x := by
  have he := h.energy_between (a := 0) (b := d)
    le_rfl hd.le le_rfl
  simpa [flux, h.rigid] using he

theorem flux_antitone (h : Solution A B d p u)
    (hA : 0 ≤ A.re) (hB : 0 ≤ B.re) :
    AntitoneOn (flux p u) (Icc 0 d) := by
  intro x hx y hy hxy
  have hi : 0 ≤ ∫ t in x..y, dissipation A B p u t :=
    intervalIntegral.integral_nonneg hxy
      (fun t _ => dissipation_nonneg hA hB p u t)
  rw [← h.energy_between hx.1 hxy hy.2] at hi
  exact sub_nonneg.mp hi

/-- Strict positivity follows even if the witness of nontriviality is
an endpoint. Vanishing energy would make the flux constant on the
entire interval, forcing its derivative there to vanish. -/
theorem flux_pos (h : Solution A B d p u) (hd : 0 < d)
    (hA : 0 < A.re) (hB : 0 < B.re)
    (hnt : NontrivialSolution d p u) :
    0 < flux p u 0 := by
  have hm := h.flux_antitone hA.le hB.le
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have hD : d ∈ Icc 0 d := ⟨hd.le, le_rfl⟩
  have hend : flux p u d = 0 := by simp [flux, h.rigid]
  by_contra! hn
  have heq : Set.EqOn (flux p u) (fun _ => (0 : ℝ)) (Icc 0 d) := by
    intro x hx
    have hl := hm hx hD hx.2
    have hu := hm h0 hx hx.1
    change flux p u x = 0
    rw [hend] at hl
    exact le_antisymm (hu.trans hn) hl
  obtain ⟨x, hx, hne⟩ := hnt
  have hc :
      HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Icc 0 d) x :=
    (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt
  have hc' : HasDerivWithinAt (flux p u) 0 (Icc 0 d) x :=
    hc.congr heq (heq hx)
  have he :
      -dissipation A B p u x = 0 :=
    ((h.flux_derivative hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hd x hx)).symm.trans
      (hc'.derivWithin (uniqueDiffOn_Icc hd x hx))
  have hp := dissipation_pos hA hB hne
  linarith

theorem energy_integral_pos (h : Solution A B d p u) (hd : 0 < d)
    (hA : 0 < A.re) (hB : 0 < B.re)
    (hnt : NontrivialSolution d p u) :
    0 < ∫ x in (0 : ℝ)..d, dissipation A B p u x := by
  rw [← h.energy_identity hd]
  exact h.flux_pos hd hA hB hnt

theorem entrance_velocity_ne (h : Solution A B d p u) (hd : 0 < d)
    (hA : 0 < A.re) (hB : 0 < B.re)
    (hnt : NontrivialSolution d p u) :
    u 0 ≠ 0 := by
  intro hu
  have hp := h.flux_pos hd hA hB hnt
  simp [flux, hu] at hp

theorem entrance_pressure_ne (h : Solution A B d p u) (hd : 0 < d)
    (hA : 0 < A.re) (hB : 0 < B.re)
    (hnt : NontrivialSolution d p u) :
    p 0 ≠ 0 := by
  intro hp
  have hf := h.flux_pos hd hA hB hnt
  simp [flux, hp] at hf

theorem impedance_re (p u : ℝ → ℂ) :
    (p 0 / u 0).re = flux p u 0 / ‖u 0‖ ^ 2 := by
  rw [Complex.div_re, Complex.sq_norm]
  simp only [flux, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem impedance_re_pos (h : Solution A B d p u) (hd : 0 < d)
    (hA : 0 < A.re) (hB : 0 < B.re)
    (hnt : NontrivialSolution d p u) :
    0 < (p 0 / u 0).re := by
  rw [impedance_re]
  exact div_pos (h.flux_pos hd hA hB hnt)
    (pow_pos
      (norm_pos_iff.mpr (h.entrance_velocity_ne hd hA hB hnt)) 2)

/-- Constancy of the Wronskian shows that any two nontrivial
rigid-backed solutions yield the same input impedance. -/
theorem cross_product (h : Solution A B d p u)
    {q v : ℝ → ℂ} (k : Solution A B d q v) (hd : 0 < d) :
    p 0 * v 0 = u 0 * q 0 := by
  have hw : ∀ x ∈ Set.uIcc (0 : ℝ) d,
      HasDerivAt (fun y => p y * v y - u y * q y) (0 : ℂ) x := by
    intro x hx
    rw [Set.uIcc_of_le hd.le] at hx
    have h₁ := (h.pressure x hx).mul (k.velocity x hx)
    have h₂ := (h.velocity x hx).mul (k.pressure x hx)
    convert h₁.sub h₂ using 1
    ring
  have hi : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume 0 d :=
    continuous_const.intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hw hi
  have hz : p 0 * v 0 - u 0 * q 0 = 0 := by
    exact sub_eq_zero.mpr (sub_eq_zero.mp (show u 0 * q 0 - p 0 * v 0 = 0 from
      by simpa [h.rigid, k.rigid] using he.symm)).symm
  exact sub_eq_zero.mp hz

theorem impedance_unique (h : Solution A B d p u)
    {q v : ℝ → ℂ} (k : Solution A B d q v)
    (hd : 0 < d) (hA : 0 < A.re) (hB : 0 < B.re)
    (hp : NontrivialSolution d p u) (hq : NontrivialSolution d q v) :
    p 0 / u 0 = q 0 / v 0 := by
  have hu := h.entrance_velocity_ne hd hA hB hp
  have hv := k.entrance_velocity_ne hd hA hB hq
  rw [div_eq_div_iff hu hv]
  exact (h.cross_product k hd).trans (mul_comm _ _)

end Solution

/-! ## The reflection transform -/

def reflectionTransform (r : ℝ) (z : ℂ) : ℂ :=
  (z - (r : ℂ)) / (z + (r : ℂ))

theorem reflection_denominator_ne {r : ℝ} {z : ℂ}
    (hr : 0 < r) (hz : 0 < z.re) :
    z + (r : ℂ) ≠ 0 := by
  apply complex_ne_zero_of_re_pos
  simpa using add_pos hz hr

theorem reflection_norm_identity {r : ℝ} {z : ℂ}
    (hr : 0 < r) (hz : 0 < z.re) :
    1 - ‖reflectionTransform r z‖ ^ 2 =
      4 * r * z.re / ‖z + (r : ℂ)‖ ^ 2 := by
  have hd : ‖z + (r : ℂ)‖ ^ 2 ≠ 0 :=
    (pow_pos (norm_pos_iff.mpr (reflection_denominator_ne hr hz)) 2).ne'
  rw [reflectionTransform, norm_div, div_pow]
  apply (eq_div_iff hd).2
  rw [sub_mul, div_mul_cancel₀ _ hd, one_mul]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem reflection_defect_pos {r : ℝ} {z : ℂ}
    (hr : 0 < r) (hz : 0 < z.re) :
    0 < 1 - ‖reflectionTransform r z‖ ^ 2 := by
  rw [reflection_norm_identity hr hz]
  exact div_pos (mul_pos (mul_pos (by norm_num) hr) hz)
    (pow_pos (norm_pos_iff.mpr (reflection_denominator_ne hr hz)) 2)

theorem reflection_norm_lt_one {r : ℝ} {z : ℂ}
    (hr : 0 < r) (hz : 0 < z.re) :
    ‖reflectionTransform r z‖ < 1 := by
  have h := reflection_defect_pos hr hz
  by_contra! hn
  nlinarith

theorem reflectionTransform_conj (r : ℝ) (z : ℂ) :
    reflectionTransform r (conj z) = conj (reflectionTransform r z) := by
  simp [reflectionTransform]

/-! ## A single-valued propagation root and the normalized slab solution -/

/-- The root is evaluated off the negative real axis in the open
Laplace half-plane. Its value at zero is the continuous extension. -/
def propagationRoot (z : ℂ) : ℂ :=
  if z = 0 then 0 else Complex.exp (Complex.log z / 2)

@[simp] theorem propagationRoot_zero : propagationRoot 0 = 0 := by
  simp [propagationRoot]

theorem propagationRoot_sq (z : ℂ) :
    propagationRoot z ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [propagationRoot, ite_eq_right hz, pow_two, ← Complex.exp_add]
    rw [show Complex.log z / 2 + Complex.log z / 2 =
      Complex.log z by ring]
    exact Complex.exp_log hz

theorem propagationRoot_ne {z : ℂ} (hz : z ≠ 0) :
    propagationRoot z ≠ 0 := by
  intro h
  have he := propagationRoot_sq z
  rw [h] at he
  simp at he
  exact hz he.symm

theorem propagationRoot_continuousAt_zero :
    ContinuousAt propagationRoot 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε ^ 2, pow_pos hε 2, ?_⟩
  intro z hz
  rw [dist_zero_right] at hz
  rw [propagationRoot_zero, dist_zero_right]
  have he : ‖propagationRoot z‖ ^ 2 = ‖z‖ := by
    rw [← norm_pow, propagationRoot_sq]
  by_contra! hn
  nlinarith

theorem positive_product_slitPlane {A B : ℂ}
    (hA : 0 < A.re) (hB : 0 < B.re) :
    A * B ∈ Complex.slitPlane := by
  change 0 < (A * B).re ∨ (A * B).im ≠ 0
  by_cases hi : (A * B).im = 0
  · left
    have he :
        (A * B).re * A.re + (A * B).im * A.im =
          Complex.normSq A * B.re := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
      ring
    rw [hi, zero_mul, add_zero] at he
    have hp : 0 < (A * B).re * A.re := by
      rw [he]
      exact mul_pos
        (normSq_strict (complex_ne_zero_of_re_pos hA)) hB
    exact pos_of_mul_pos_left hp hA.le
  · exact Or.inr hi

theorem propagationRoot_differentiableAt {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (hne : z ≠ 0) :
    DifferentiableAt ℂ propagationRoot z := by
  have hf :
      DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Complex.log w / 2)) z :=
    ((Complex.hasDerivAt_log hz).differentiableAt.div_const _).cexp
  apply hf.congr_of_eventuallyEq
  have hmem : ({0} : Set ℂ)ᶜ ∈ 𝓝 z :=
    isOpen_compl_singleton.mem_nhds hne
  filter_upwards [hmem] with w hw
  change w ≠ 0 at hw
  simp [propagationRoot, hw]

/-- The removable value at zero keeps the entrance velocity regular
when the propagation constant tends to zero. -/
def sinhc (z : ℂ) : ℂ :=
  if z = 0 then 1 else Complex.sinh z / z

@[simp] theorem sinhc_zero : sinhc 0 = 1 := by
  simp [sinhc]

theorem sinhc_differentiableAt {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ sinhc z := by
  have hf : DifferentiableAt ℂ (fun w : ℂ => Complex.sinh w / w) z :=
    (Complex.hasDerivAt_sinh z).differentiableAt.div differentiableAt_id hz
  apply hf.congr_of_eventuallyEq
  have hmem : ({0} : Set ℂ)ᶜ ∈ 𝓝 z :=
    isOpen_compl_singleton.mem_nhds hz
  filter_upwards [hmem] with w hw
  change w ≠ 0 at hw
  simp [sinhc, hw]

theorem sinhc_continuousAt_zero :
    ContinuousAt sinhc 0 := by
  have hd : HasDerivAt Complex.sinh 1 0 := by
    simpa using Complex.hasDerivAt_sinh 0
  have ht :
      Tendsto (slope Complex.sinh 0) (𝓝[≠] (0 : ℂ)) (𝓝 1) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp ht) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  by_cases hzero : z = 0
  · simpa [hzero] using hε
  · have hm : z ∈ ({0} : Set ℂ)ᶜ := hzero
    have h := @hsmall z hm hz
    simpa [sinhc, hzero, slope_def_field] using h

theorem sinhc_continuous : Continuous sinhc := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact sinhc_continuousAt_zero
  · exact (sinhc_differentiableAt hz).continuousAt

def backedPressure (d : ℝ) (q : ℂ) (x : ℝ) : ℂ :=
  Complex.cosh (((d : ℂ) - (x : ℂ)) * q)

def backedVelocity (d : ℝ) (B q : ℂ) (x : ℝ) : ℂ :=
  (B / q) * Complex.sinh (((d : ℂ) - (x : ℂ)) * q)

theorem backedPressure_end (d : ℝ) (q : ℂ) :
    backedPressure d q d = 1 := by
  simp [backedPressure]

theorem backedVelocity_end (d : ℝ) (B q : ℂ) :
    backedVelocity d B q d = 0 := by
  simp [backedVelocity]

theorem hasDerivAt_complex_coordinate (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) ((1 : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)
  simpa using h

theorem backed_argument_derivative (d x : ℝ) (q : ℂ) :
    HasDerivAt (fun t : ℝ => ((d : ℂ) - (t : ℂ)) * q) (-q) x := by
  simpa using
    ((hasDerivAt_const x (d : ℂ)).sub
      (hasDerivAt_complex_coordinate x)).mul_const q

theorem backed_solution {A B q : ℂ} (d : ℝ)
    (hq : q ≠ 0) (hsq : q ^ 2 = A * B) :
    Solution A B d (backedPressure d q) (backedVelocity d B q) := by
  have hAB : A * (B / q) = q := by
    rw [← mul_div_assoc, div_eq_iff hq, ← hsq, pow_two]
  constructor
  · intro x _
    let t := ((d : ℂ) - (x : ℂ)) * q
    have ht := backed_argument_derivative d x q
    have hc :
        HasDerivAt (backedPressure d q)
          (Complex.sinh t * (-q)) x := by
      exact (Complex.hasDerivAt_cosh t).comp x ht
    have he : -A * backedVelocity d B q x = Complex.sinh t * (-q) := by
      change -A * (B / q * Complex.sinh t) = _
      rw [neg_mul, ← mul_assoc, hAB]
      ring
    rw [he]
    exact hc
  · intro x _
    let t := ((d : ℂ) - (x : ℂ)) * q
    have ht := backed_argument_derivative d x q
    have hs :
        HasDerivAt
          (fun y : ℝ => Complex.sinh (((d : ℂ) - (y : ℂ)) * q))
          (Complex.cosh t * (-q)) x := by
      exact (Complex.hasDerivAt_sinh t).comp x ht
    have he :
        -B * backedPressure d q x =
          (B / q) * (Complex.cosh t * (-q)) := by
      change -B * Complex.cosh t = _
      field_simp [hq]
    rw [he]
    exact hs.const_mul (B / q)
  · exact backedVelocity_end d B q

theorem backed_nontrivial {d : ℝ} (hd : 0 < d) (B q : ℂ) :
    NontrivialSolution d (backedPressure d q) (backedVelocity d B q) := by
  refine ⟨d, ⟨hd.le, le_rfl⟩, Or.inl ?_⟩
  rw [backedPressure_end]
  exact one_ne_zero

/-! ## The analytic surface impedance and reflection coefficient -/

namespace Slab

variable (M : Slab)

def propagation (s : ℂ) : ℂ :=
  propagationRoot (M.inertia s * M.storage s)

def phase (s : ℂ) : ℂ := (M.d : ℂ) * M.propagation s

def entrancePressure (s : ℂ) : ℂ := Complex.cosh (M.phase s)

/-- The entrance velocity with its explicit factor `s` removed. -/
def reducedVelocity (s : ℂ) : ℂ :=
  M.compliance s * (M.d : ℂ) * sinhc (M.phase s)

def entranceVelocity (s : ℂ) : ℂ := s * M.reducedVelocity s

def surfaceImpedance (s : ℂ) : ℂ :=
  M.entrancePressure s / M.entranceVelocity s

def incident (s : ℂ) : ℂ :=
  M.entrancePressure s +
    (M.ambientImpedance : ℂ) * M.entranceVelocity s

/-- The pressure-velocity quotient also defines reflection at `s = 0`,
where the surface impedance itself has a pole. -/
def laplaceReflection (s : ℂ) : ℂ :=
  (M.entrancePressure s -
    (M.ambientImpedance : ℂ) * M.entranceVelocity s) / M.incident s

def reflection (w : ℂ) : ℂ :=
  M.laplaceReflection (Complex.I * w)

theorem propagation_sq (s : ℂ) :
    M.propagation s ^ 2 = M.inertia s * M.storage s :=
  propagationRoot_sq _

theorem propagation_ne {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    M.propagation s ≠ 0 := by
  apply propagationRoot_ne
  exact mul_ne_zero
    (complex_ne_zero_of_re_pos (M.inertia_re_pos hs))
    (complex_ne_zero_of_re_pos (M.storage_re_pos hs hs0))

theorem phase_ne {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    M.phase s ≠ 0 := by
  have hd : (M.d : ℂ) ≠ 0 := by exact_mod_cast M.d_pos.ne'
  exact mul_ne_zero hd (M.propagation_ne hs hs0)

@[simp] theorem propagation_zero : M.propagation 0 = 0 := by
  simp [propagation]

@[simp] theorem phase_zero : M.phase 0 = 0 := by
  simp [phase]

@[simp] theorem entrancePressure_zero : M.entrancePressure 0 = 1 := by
  simp [entrancePressure]

@[simp] theorem entranceVelocity_zero : M.entranceVelocity 0 = 0 := by
  simp [entranceVelocity]

@[simp] theorem incident_zero : M.incident 0 = 1 := by
  simp [incident]

@[simp] theorem laplaceReflection_zero : M.laplaceReflection 0 = 1 := by
  simp [laplaceReflection]

@[simp] theorem reflection_zero : M.reflection 0 = 1 := by
  simp [reflection]

theorem reducedVelocity_zero :
    M.reducedVelocity 0 =
      ((M.phi * M.gamma * M.d / (M.rho * M.c ^ 2) : ℝ) : ℂ) := by
  rw [reducedVelocity, M.compliance_zero, M.phase_zero, sinhc_zero]
  push_cast
  ring

theorem entrancePressure_eq (s : ℂ) :
    M.entrancePressure s = backedPressure M.d (M.propagation s) 0 := by
  simp [entrancePressure, phase, backedPressure]

theorem entranceVelocity_eq {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    M.entranceVelocity s =
      backedVelocity M.d (M.storage s) (M.propagation s) 0 := by
  have hd : (M.d : ℂ) ≠ 0 := by exact_mod_cast M.d_pos.ne'
  have hq := M.propagation_ne hs hs0
  have ht := M.phase_ne hs hs0
  rw [entranceVelocity, reducedVelocity, sinhc, ite_eq_right ht]
  simp only [backedVelocity, Complex.ofReal_zero, sub_zero, phase, storage]
  field_simp [hd, hq]

theorem normalized_solution {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    Solution (M.inertia s) (M.storage s) M.d
      (backedPressure M.d (M.propagation s))
      (backedVelocity M.d (M.storage s) (M.propagation s)) :=
  backed_solution M.d (M.propagation_ne hs hs0) (M.propagation_sq s)

theorem normalized_nontrivial (s : ℂ) :
    NontrivialSolution M.d
      (backedPressure M.d (M.propagation s))
      (backedVelocity M.d (M.storage s) (M.propagation s)) :=
  backed_nontrivial M.d_pos _ _

theorem energy_passivity {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0)
    {p u : ℝ → ℂ}
    (h : Solution (M.inertia s) (M.storage s) M.d p u)
    (hnt : NontrivialSolution M.d p u) :
    (conj (p 0) * u 0).re =
        (∫ x in (0 : ℝ)..M.d,
          (M.inertia s).re * ‖u x‖ ^ 2 +
          (M.storage s).re * ‖p x‖ ^ 2) ∧
      0 < (conj (p 0) * u 0).re ∧
      u 0 ≠ 0 ∧
      0 < (p 0 / u 0).re := by
  have hA := M.inertia_re_pos hs
  have hB := M.storage_re_pos hs hs0
  exact ⟨h.energy_identity M.d_pos,
    h.flux_pos M.d_pos hA hB hnt,
    h.entrance_velocity_ne M.d_pos hA hB hnt,
    h.impedance_re_pos M.d_pos hA hB hnt⟩

theorem entranceVelocity_ne {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    M.entranceVelocity s ≠ 0 := by
  rw [M.entranceVelocity_eq hs hs0]
  exact (M.normalized_solution hs hs0).entrance_velocity_ne
    M.d_pos (M.inertia_re_pos hs) (M.storage_re_pos hs hs0)
    (M.normalized_nontrivial s)

theorem surfaceImpedance_re_pos {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    0 < (M.surfaceImpedance s).re := by
  rw [surfaceImpedance, M.entrancePressure_eq, M.entranceVelocity_eq hs hs0]
  exact (M.normalized_solution hs hs0).impedance_re_pos
    M.d_pos (M.inertia_re_pos hs) (M.storage_re_pos hs hs0)
    (M.normalized_nontrivial s)

theorem impedance_of_solution {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0)
    {p u : ℝ → ℂ}
    (h : Solution (M.inertia s) (M.storage s) M.d p u)
    (hnt : NontrivialSolution M.d p u) :
    p 0 / u 0 = M.surfaceImpedance s := by
  rw [surfaceImpedance, M.entrancePressure_eq, M.entranceVelocity_eq hs hs0]
  exact h.impedance_unique (M.normalized_solution hs hs0)
    M.d_pos (M.inertia_re_pos hs) (M.storage_re_pos hs hs0)
    hnt (M.normalized_nontrivial s)

/-- Both coth expressions in the paper, with coth written explicitly
as a quotient of the hyperbolic functions. -/
theorem surfaceImpedance_coth {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    M.surfaceImpedance s =
        M.inertia s / M.propagation s *
          (Complex.cosh (M.phase s) / Complex.sinh (M.phase s)) ∧
    M.surfaceImpedance s =
        M.propagation s / M.storage s *
          (Complex.cosh (M.phase s) / Complex.sinh (M.phase s)) := by
  have hq := M.propagation_ne hs hs0
  have hB := complex_ne_zero_of_re_pos (M.storage_re_pos hs hs0)
  have he : M.inertia s / M.propagation s =
      M.propagation s / M.storage s := by
    rw [div_eq_div_iff hq hB, ← pow_two]
    exact (M.propagation_sq s).symm
  have hz :
      M.surfaceImpedance s =
        M.propagation s / M.storage s *
          (Complex.cosh (M.phase s) / Complex.sinh (M.phase s)) := by
    rw [surfaceImpedance, M.entranceVelocity_eq hs hs0]
    simp only [backedVelocity, Complex.ofReal_zero, sub_zero,
      entrancePressure, phase, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  exact ⟨by rw [he]; exact hz, hz⟩

/-- The Wronskian argument also removes dependence on the sign of
the chosen square root. -/
theorem surfaceImpedance_for_any_root {s q : ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0)
    (hq : q ^ 2 = M.inertia s * M.storage s) :
    backedPressure M.d q 0 /
      backedVelocity M.d (M.storage s) q 0 =
        M.surfaceImpedance s := by
  have hn : q ≠ 0 := by
    intro h
    have hp : M.inertia s * M.storage s ≠ 0 :=
      mul_ne_zero
        (complex_ne_zero_of_re_pos (M.inertia_re_pos hs))
        (complex_ne_zero_of_re_pos (M.storage_re_pos hs hs0))
    apply hp
    rw [← hq, h]
    norm_num
  exact M.impedance_of_solution hs hs0
    (backed_solution M.d hn hq) (backed_nontrivial M.d_pos _ _)

theorem incident_factorization {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    M.incident s =
      (M.surfaceImpedance s + (M.ambientImpedance : ℂ)) *
        M.entranceVelocity s := by
  have hu := M.entranceVelocity_ne hs hs0
  rw [incident, surfaceImpedance, add_mul, div_mul_cancel₀ _ hu]

theorem incident_ne {s : ℂ} (hs : 0 ≤ s.re) :
    M.incident s ≠ 0 := by
  by_cases hs0 : s = 0
  · subst s
    simp
  · rw [M.incident_factorization hs hs0]
    exact mul_ne_zero
      (reflection_denominator_ne M.ambientImpedance_pos
        (M.surfaceImpedance_re_pos hs hs0))
      (M.entranceVelocity_ne hs hs0)

theorem laplaceReflection_eq {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    M.laplaceReflection s =
      reflectionTransform M.ambientImpedance (M.surfaceImpedance s) := by
  have hu := M.entranceVelocity_ne hs hs0
  have hn :
      M.entrancePressure s -
          (M.ambientImpedance : ℂ) * M.entranceVelocity s =
        (M.surfaceImpedance s - (M.ambientImpedance : ℂ)) *
          M.entranceVelocity s := by
    rw [surfaceImpedance, sub_mul, div_mul_cancel₀ _ hu]
  rw [laplaceReflection, hn, M.incident_factorization hs hs0,
    reflectionTransform]
  exact mul_div_mul_right _ _ hu

theorem absorption_identity {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    1 - ‖M.laplaceReflection s‖ ^ 2 =
      4 * M.ambientImpedance * (M.surfaceImpedance s).re /
        ‖M.surfaceImpedance s + (M.ambientImpedance : ℂ)‖ ^ 2 := by
  rw [M.laplaceReflection_eq hs hs0]
  exact reflection_norm_identity M.ambientImpedance_pos
    (M.surfaceImpedance_re_pos hs hs0)

theorem laplaceReflection_norm_lt_one {s : ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    ‖M.laplaceReflection s‖ < 1 := by
  rw [M.laplaceReflection_eq hs hs0]
  exact reflection_norm_lt_one M.ambientImpedance_pos
    (M.surfaceImpedance_re_pos hs hs0)

theorem laplaceReflection_norm_le_one {s : ℂ} (hs : 0 ≤ s.re) :
    ‖M.laplaceReflection s‖ ≤ 1 := by
  by_cases hs0 : s = 0
  · simp [hs0]
  · exact (M.laplaceReflection_norm_lt_one hs hs0).le

theorem reflection_norm_lt_one {w : ℂ} (hw : w ∈ lowerHalfPlane) :
    ‖M.reflection w‖ < 1 := by
  have hs : 0 < (Complex.I * w).re := rotate_open hw
  exact M.laplaceReflection_norm_lt_one hs.le
    (complex_ne_zero_of_re_pos hs)

theorem real_frequency_norm_lt_one {w : ℝ} (hw : w ≠ 0) :
    ‖M.reflection (w : ℂ)‖ < 1 := by
  have hs : 0 ≤ (Complex.I * (w : ℂ)).re := by simp
  have hn : Complex.I * (w : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hw)
  exact M.laplaceReflection_norm_lt_one hs hn

theorem real_frequency_absorption {w : ℝ} (hw : 0 < w) :
    0 < 1 - ‖M.reflection (w : ℂ)‖ ^ 2 := by
  have hs : 0 ≤ (Complex.I * (w : ℂ)).re := by simp
  have hn : Complex.I * (w : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hw.ne')
  rw [reflection, M.laplaceReflection_eq hs hn]
  exact reflection_defect_pos M.ambientImpedance_pos
    (M.surfaceImpedance_re_pos hs hn)

/-! ### Analyticity and boundary continuity -/

theorem propagation_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ M.propagation s := by
  obtain ⟨hA, hB⟩ := M.positive_real_coefficients hs
  have hprod : M.inertia s * M.storage s ≠ 0 :=
    mul_ne_zero (complex_ne_zero_of_re_pos hA)
      (complex_ne_zero_of_re_pos hB)
  have hroot :=
    propagationRoot_differentiableAt (positive_product_slitPlane hA hB) hprod
  exact hroot.comp s
    ((M.inertia_differentiableAt hs).mul (M.storage_differentiableAt hs))

theorem propagation_continuousOn :
    ContinuousOn M.propagation closedRightHalfPlane := by
  intro s hs
  have hc :
      ContinuousWithinAt (fun z => M.inertia z * M.storage z)
        closedRightHalfPlane s :=
    (M.inertia_continuousOn s hs).mul (M.storage_continuousOn s hs)
  have hroot :
      ContinuousAt propagationRoot (M.inertia s * M.storage s) := by
    by_cases hs0 : s = 0
    · subst s
      rw [M.storage_zero, mul_zero]
      exact propagationRoot_continuousAt_zero
    · have hA := M.inertia_re_pos hs
      have hB := M.storage_re_pos hs hs0
      exact (propagationRoot_differentiableAt
        (positive_product_slitPlane hA hB)
        (mul_ne_zero (complex_ne_zero_of_re_pos hA)
          (complex_ne_zero_of_re_pos hB))).continuousAt
  exact hroot.tendsto.comp hc

theorem phase_continuousOn :
    ContinuousOn M.phase closedRightHalfPlane := by
  unfold phase
  exact continuousOn_const.mul M.propagation_continuousOn

theorem phase_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ M.phase s := by
  unfold phase
  exact (differentiableAt_const _).mul (M.propagation_differentiableAt hs)

theorem entrancePressure_continuousOn :
    ContinuousOn M.entrancePressure closedRightHalfPlane := by
  intro s hs
  exact (Complex.hasDerivAt_cosh (M.phase s)).continuousAt.tendsto.comp
    (M.phase_continuousOn s hs)

theorem reducedVelocity_continuousOn :
    ContinuousOn M.reducedVelocity closedRightHalfPlane := by
  unfold reducedVelocity
  exact (M.compliance_continuousOn.mul continuousOn_const).mul
    (sinhc_continuous.comp_continuousOn M.phase_continuousOn)

theorem entranceVelocity_continuousOn :
    ContinuousOn M.entranceVelocity closedRightHalfPlane := by
  unfold entranceVelocity
  exact continuousOn_id.mul M.reducedVelocity_continuousOn

theorem incident_continuousOn :
    ContinuousOn M.incident closedRightHalfPlane := by
  unfold incident
  exact M.entrancePressure_continuousOn.add
    (continuousOn_const.mul M.entranceVelocity_continuousOn)

theorem laplaceReflection_continuousOn :
    ContinuousOn M.laplaceReflection closedRightHalfPlane := by
  unfold laplaceReflection
  exact (M.entrancePressure_continuousOn.sub
    (continuousOn_const.mul M.entranceVelocity_continuousOn)).div
      M.incident_continuousOn (fun _ hs => M.incident_ne hs)

theorem reflection_continuousOn :
    ContinuousOn M.reflection closedLowerHalfPlane := by
  have hc : ContinuousOn (fun w : ℂ => Complex.I * w)
      closedLowerHalfPlane :=
    continuousOn_const.mul continuousOn_id
  exact M.laplaceReflection_continuousOn.comp hc
    (fun _ hw => rotate_closed hw)

theorem entrancePressure_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ M.entrancePressure s := by
  exact (Complex.hasDerivAt_cosh (M.phase s)).differentiableAt.comp s
    (M.phase_differentiableAt hs)

theorem reducedVelocity_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ M.reducedVelocity s := by
  have ht := M.phase_ne hs.le (complex_ne_zero_of_re_pos hs)
  unfold reducedVelocity
  exact ((M.compliance_differentiableAt hs).mul (differentiableAt_const _)).mul
    ((sinhc_differentiableAt ht).comp s (M.phase_differentiableAt hs))

theorem entranceVelocity_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ M.entranceVelocity s := by
  unfold entranceVelocity
  exact differentiableAt_id.mul (M.reducedVelocity_differentiableAt hs)

theorem surfaceImpedance_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ M.surfaceImpedance s := by
  unfold surfaceImpedance
  exact (M.entrancePressure_differentiableAt hs).div
    (M.entranceVelocity_differentiableAt hs)
    (M.entranceVelocity_ne hs.le (complex_ne_zero_of_re_pos hs))

theorem surfaceImpedance_holomorphic :
    DifferentiableOn ℂ M.surfaceImpedance rightHalfPlane := by
  intro s hs
  exact (M.surfaceImpedance_differentiableAt hs).differentiableWithinAt

theorem incident_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ M.incident s := by
  unfold incident
  exact (M.entrancePressure_differentiableAt hs).add
    ((differentiableAt_const _).mul (M.entranceVelocity_differentiableAt hs))

theorem laplaceReflection_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ M.laplaceReflection s := by
  unfold laplaceReflection
  exact ((M.entrancePressure_differentiableAt hs).sub
    ((differentiableAt_const _).mul (M.entranceVelocity_differentiableAt hs))).div
    (M.incident_differentiableAt hs) (M.incident_ne hs.le)

theorem laplaceReflection_holomorphic :
    DifferentiableOn ℂ M.laplaceReflection rightHalfPlane := by
  intro s hs
  exact (M.laplaceReflection_differentiableAt hs).differentiableWithinAt

theorem reflection_differentiableAt {w : ℂ} (hw : w ∈ lowerHalfPlane) :
    DifferentiableAt ℂ M.reflection w := by
  have hrot : DifferentiableAt ℂ (fun z : ℂ => Complex.I * z) w :=
    (differentiableAt_const _).mul differentiableAt_id
  exact (M.laplaceReflection_differentiableAt
    (s := Complex.I * w) (rotate_open hw)).comp w hrot

theorem reflection_holomorphic :
    DifferentiableOn ℂ M.reflection lowerHalfPlane := by
  intro w hw
  exact (M.reflection_differentiableAt hw).differentiableWithinAt

theorem surfaceImpedance_analytic :
    AnalyticOnNhd ℂ M.surfaceImpedance rightHalfPlane :=
  M.surfaceImpedance_holomorphic.analyticOnNhd rightHalfPlane_open

theorem reflection_analytic :
    AnalyticOnNhd ℂ M.reflection lowerHalfPlane :=
  M.reflection_holomorphic.analyticOnNhd lowerHalfPlane_open

/-! ### Reality symmetry, proved independently of the root convention -/

theorem surfaceImpedance_conj {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    M.surfaceImpedance (conj s) = conj (M.surfaceImpedance s) := by
  have hc : 0 ≤ (conj s).re := by simpa using hs
  have hc0 : conj s ≠ 0 := by simpa using hs0
  let p := backedPressure M.d (M.propagation s)
  let u := backedVelocity M.d (M.storage s) (M.propagation s)
  have h : Solution (M.inertia s) (M.storage s) M.d p u :=
    M.normalized_solution hs hs0
  have hn : NontrivialSolution M.d p u := M.normalized_nontrivial s
  have hconj :
      Solution (M.inertia (conj s)) (M.storage (conj s)) M.d
        (fun x => conj (p x)) (fun x => conj (u x)) := by
    rw [M.inertia_conj hs, M.storage_conj hs]
    exact h.conjugate
  have hnconj : NontrivialSolution M.d
      (fun x => conj (p x)) (fun x => conj (u x)) := by
    refine ⟨M.d, ⟨M.d_pos.le, le_rfl⟩, Or.inl ?_⟩
    change conj (backedPressure M.d (M.propagation s) M.d) ≠ 0
    simp [backedPressure_end]
  have he := M.impedance_of_solution hs hs0 h hn
  have hec := M.impedance_of_solution hc hc0 hconj hnconj
  rw [← hec, ← he]
  simp

theorem laplaceReflection_conj {s : ℂ} (hs : 0 ≤ s.re) :
    M.laplaceReflection (conj s) = conj (M.laplaceReflection s) := by
  by_cases hs0 : s = 0
  · simp [hs0]
  · have hc : 0 ≤ (conj s).re := by simpa using hs
    have hc0 : conj s ≠ 0 := by simpa using hs0
    rw [M.laplaceReflection_eq hc hc0, M.laplaceReflection_eq hs hs0,
      M.surfaceImpedance_conj hs hs0, reflectionTransform_conj]

theorem reflection_symmetry {w : ℂ} (hw : w ∈ closedLowerHalfPlane) :
    M.reflection (-conj w) = conj (M.reflection w) := by
  rw [reflection, reflection, rotate_symmetry]
  exact M.laplaceReflection_conj (rotate_closed hw)

theorem real_frequency_symmetry (w : ℝ) :
    M.reflection (-(w : ℂ)) = conj (M.reflection (w : ℂ)) := by
  have hw : (w : ℂ) ∈ closedLowerHalfPlane := by
    change (w : ℂ).im ≤ 0
    simp
  simpa using M.reflection_symmetry hw

/-! ### First-order normalization at zero

This is the coefficient used by the passive sum rule. It follows
from the regular pressure-velocity quotient and the static thermal
mass, without the second-order Rayleigh expansion.
-/

def reflectionSlope (w : ℂ) : ℂ :=
  (-2 * Complex.I * (M.ambientImpedance : ℂ)) *
    M.reducedVelocity (Complex.I * w) / M.incident (Complex.I * w)

theorem reflectionSlope_continuousOn :
    ContinuousOn M.reflectionSlope closedLowerHalfPlane := by
  have hrot : ContinuousOn (fun w : ℂ => Complex.I * w)
      closedLowerHalfPlane :=
    continuousOn_const.mul continuousOn_id
  have hmaps : MapsTo (fun w : ℂ => Complex.I * w)
      closedLowerHalfPlane closedRightHalfPlane :=
    fun _ hw => rotate_closed hw
  have hv := M.reducedVelocity_continuousOn.comp hrot hmaps
  have hi := M.incident_continuousOn.comp hrot hmaps
  unfold reflectionSlope
  exact (continuousOn_const.mul hv).div hi
    (fun _ hw => M.incident_ne (rotate_closed hw))

theorem reflectionSlope_zero :
    M.reflectionSlope 0 = -2 * Complex.I * (M.staticDelay : ℂ) := by
  have hr : (M.rho : ℂ) ≠ 0 := by exact_mod_cast M.rho_pos.ne'
  have hc : (M.c : ℂ) ≠ 0 := by exact_mod_cast M.c_pos.ne'
  rw [reflectionSlope, mul_zero, M.reducedVelocity_zero, M.incident_zero]
  unfold ambientImpedance staticDelay
  push_cast
  field_simp [hr, hc]

theorem reflection_first_order_identity {w : ℂ}
    (hw : w ∈ closedLowerHalfPlane) :
    M.reflection w - 1 = w * M.reflectionSlope w := by
  have hi := M.incident_ne (s := Complex.I * w) (rotate_closed hw)
  unfold reflection laplaceReflection reflectionSlope
  field_simp [hi]
  simp only [incident, entranceVelocity]
  ring

theorem reflection_derivative_zero :
    HasDerivWithinAt M.reflection
      (-2 * Complex.I * (M.staticDelay : ℂ)) closedLowerHalfPlane 0 := by
  have hzero : (0 : ℂ) ∈ closedLowerHalfPlane := by
    change (0 : ℂ).im ≤ 0
    simp
  have hc : ContinuousWithinAt M.reflectionSlope closedLowerHalfPlane 0 :=
    M.reflectionSlope_continuousOn 0 hzero
  rw [← M.reflectionSlope_zero, hasDerivWithinAt_iff_tendsto_slope]
  have ht :
      Tendsto M.reflectionSlope
        (𝓝[closedLowerHalfPlane \ {0}] (0 : ℂ))
        (𝓝 (M.reflectionSlope 0)) :=
    hc.mono (fun _ hz => hz.1)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 0 := hz.2
  rw [slope_def_field, M.reflection_zero, sub_zero,
    M.reflection_first_order_identity hz.1]
  exact (mul_div_cancel_left₀ _ hn).symm

/-- The Laplace-plane passivity conclusion before any sum rule is used. -/
theorem laplace_passivity :
    DifferentiableOn ℂ M.inertia rightHalfPlane ∧
    DifferentiableOn ℂ M.storage rightHalfPlane ∧
    DifferentiableOn ℂ M.surfaceImpedance rightHalfPlane ∧
    DifferentiableOn ℂ M.laplaceReflection rightHalfPlane ∧
    (∀ s ∈ rightHalfPlane,
      0 < (M.permeability s).re ∧
      0 < (M.inertia s).re ∧
      0 < (M.storage s).re ∧
      M.entranceVelocity s ≠ 0 ∧
      0 < (M.surfaceImpedance s).re ∧
      ‖M.laplaceReflection s‖ < 1) := by
  refine ⟨M.inertia_holomorphic, M.storage_holomorphic,
    M.surfaceImpedance_holomorphic, M.laplaceReflection_holomorphic, ?_⟩
  intro s hs
  change 0 < s.re at hs
  have hn := complex_ne_zero_of_re_pos hs
  exact ⟨M.permeability_re_pos hs.le, M.inertia_re_pos hs.le,
    M.storage_re_pos hs.le hn, M.entranceVelocity_ne hs.le hn,
    M.surfaceImpedance_re_pos hs.le hn,
    M.laplaceReflection_norm_lt_one hs.le hn⟩

end Slab

/-! ## The external passive sum rule and the Blaschke deficit -/

/-- A Schur function on the lower frequency half-plane. -/
def LowerSchur (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F lowerHalfPlane ∧
    ∀ z ∈ lowerHalfPlane, ‖F z‖ ≤ 1

/-- Absence of a nonconstant zero-free inner divisor. This formulation
includes the possible exponential inner factor at infinity. Boundary
values of the divisor are taken vertically from below. -/
def NoSingularInnerFactor (F : ℂ → ℂ) : Prop :=
  ∀ G H : ℂ → ℂ,
    LowerSchur G →
    LowerSchur H →
    (∀ z ∈ lowerHalfPlane, G z ≠ 0) →
    (∀ᵐ x : ℝ ∂volume,
      Tendsto (fun y : ℝ => ‖G ((x : ℂ) - Complex.I * (y : ℂ))‖)
        (𝓝[>] (0 : ℝ)) (𝓝 1)) →
    (∀ z ∈ lowerHalfPlane, F z = G z * H z) →
    ∃ c : ℂ, ∀ z ∈ lowerHalfPlane, G z = c

/-- An order-`m` zero contributes the copies `0, ..., m - 1`.
The explicit derivative test avoids choosing an enumeration of zeros. -/
abbrev ZeroCopy (F : ℂ → ℂ) :=
  {t : ℂ × ℕ //
    t.1 ∈ lowerHalfPlane ∧
    F t.1 = 0 ∧
    ∀ j : ℕ, 0 < j → j ≤ t.2 → iteratedDeriv j F t.1 = 0}

def zeroLocation {F : ℂ → ℂ} (i : ZeroCopy F) : ℂ :=
  i.val.1

def blaschkeTerm {F : ℂ → ℂ} (i : ZeroCopy F) : ℝ :=
  (1 / zeroLocation i).im

def blaschkeSum (F : ℂ → ℂ) : ℝ :=
  ∑' i : ZeroCopy F, blaschkeTerm i

def blaschkeDeficit (F : ℂ → ℂ) : ℝ :=
  Real.pi * blaschkeSum F

def weightedLogLoss (F : ℂ → ℂ) (w : ℝ) : ℝ :=
  -Real.log ‖F (w : ℂ)‖ / w ^ 2

def absorptionIntegral (F : ℂ → ℂ) : ℝ :=
  ∫ w in Ioi (0 : ℝ), weightedLogLoss F w

theorem lower_zero_ne {z : ℂ} (hz : z ∈ lowerHalfPlane) :
    z ≠ 0 := by
  change z.im < 0 at hz
  intro h
  subst z
  simp at hz

theorem reciprocal_im_identity (z : ℂ) :
    (1 / z).im = -z.im / ‖z‖ ^ 2 := by
  rw [one_div, Complex.inv_im, Complex.sq_norm]

theorem reciprocal_im_pos {z : ℂ} (hz : z ∈ lowerHalfPlane) :
    0 < (1 / z).im := by
  rw [reciprocal_im_identity]
  exact div_pos (neg_pos.mpr hz)
    (pow_pos (norm_pos_iff.mpr (lower_zero_ne hz)) 2)

theorem blaschkeTerm_pos {F : ℂ → ℂ} (i : ZeroCopy F) :
    0 < blaschkeTerm i :=
  reciprocal_im_pos i.property.1

theorem blaschkeSum_nonneg (F : ℂ → ℂ) :
    0 ≤ blaschkeSum F := by
  exact tsum_nonneg (fun i => (blaschkeTerm_pos i).le)

theorem blaschkeDeficit_nonneg (F : ℂ → ℂ) :
    0 ≤ blaschkeDeficit F :=
  mul_nonneg Real.pi_pos.le (blaschkeSum_nonneg F)

theorem zeroCopy_of_zero {F : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ lowerHalfPlane) (hF : F z = 0) :
    ∃ i : ZeroCopy F, zeroLocation i = z := by
  have ht : ∀ j : ℕ, 0 < j → j ≤ 0 → iteratedDeriv j F z = 0 := by
    intro j hj hj0
    exact (not_lt_of_ge hj0 hj).elim
  exact ⟨⟨(z, 0), hz, hF, ht⟩, rfl⟩

theorem blaschkeSum_pos_of_zero {F : ℂ → ℂ}
    (hs : Summable (fun i : ZeroCopy F => blaschkeTerm i))
    {z : ℂ} (hz : z ∈ lowerHalfPlane) (hF : F z = 0) :
    0 < blaschkeSum F := by
  obtain ⟨i, _⟩ := zeroCopy_of_zero hz hF
  exact lt_of_lt_of_le (blaschkeTerm_pos i)
    (hs.le_tsum i (fun j _ => (blaschkeTerm_pos j).le))

theorem blaschkeDeficit_pos_of_zero {F : ℂ → ℂ}
    (hs : Summable (fun i : ZeroCopy F => blaschkeTerm i))
    {z : ℂ} (hz : z ∈ lowerHalfPlane) (hF : F z = 0) :
    0 < blaschkeDeficit F :=
  mul_pos Real.pi_pos (blaschkeSum_pos_of_zero hs hz hF)

theorem blaschkeSum_zero_of_zeroFree {F : ℂ → ℂ}
    (hf : ∀ z ∈ lowerHalfPlane, F z ≠ 0) :
    blaschkeSum F = 0 := by
  have he : (fun i : ZeroCopy F => blaschkeTerm i) = fun _ => 0 := by
    funext i
    exact (hf i.val.1 i.property.1 i.property.2.1).elim
  unfold blaschkeSum
  rw [he]
  simp

theorem blaschkeDeficit_zero_of_zeroFree {F : ℂ → ℂ}
    (hf : ∀ z ∈ lowerHalfPlane, F z ≠ 0) :
    blaschkeDeficit F = 0 := by
  rw [blaschkeDeficit, blaschkeSum_zero_of_zeroFree hf, mul_zero]

/-- The hypotheses supplied to the passive reflection sum rule.
The derivative normalization is the frequency-domain expansion
`F(w) = 1 - 2 i τ w + o(w)` from the closed lower half-plane. -/
structure PassiveReflection (F : ℂ → ℂ) (τ : ℝ) : Prop where
  delay_pos : 0 < τ
  holomorphic : DifferentiableOn ℂ F lowerHalfPlane
  strict_contraction : ∀ w ∈ lowerHalfPlane, ‖F w‖ < 1
  boundary_continuity : ContinuousOn F closedLowerHalfPlane
  symmetry : ∀ w ∈ closedLowerHalfPlane, F (-conj w) = conj (F w)
  normalization : F 0 = 1
  derivative :
    HasDerivWithinAt F (-2 * Complex.I * (τ : ℂ)) closedLowerHalfPlane 0

/-- The outside Herglotz--Nevanlinna / canonical-factorization input.

The integral uses the real logarithm. The a.e. nonvanishing conclusion
makes its convention at zero immaterial. The remainder `S` is the
nonnegative singular-inner contribution, in integral units. -/
def PassiveSumRule : Prop :=
  ∀ (F : ℂ → ℂ) (τ : ℝ), PassiveReflection F τ →
    (∀ᵐ w : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), F (w : ℂ) ≠ 0) ∧
    IntegrableOn (weightedLogLoss F) (Ioi (0 : ℝ)) ∧
    Summable (fun i : ZeroCopy F => blaschkeTerm i) ∧
    ∃ S : ℝ, 0 ≤ S ∧
      (NoSingularInnerFactor F → S = 0) ∧
      absorptionIntegral F + blaschkeDeficit F + S = Real.pi * τ

namespace Slab

variable (M : Slab)

theorem passiveReflection :
    PassiveReflection M.reflection M.staticDelay where
  delay_pos := M.staticDelay_pos
  holomorphic := M.reflection_holomorphic
  strict_contraction := fun _ hw => M.reflection_norm_lt_one hw
  boundary_continuity := M.reflection_continuousOn
  symmetry := fun _ hw => M.reflection_symmetry hw
  normalization := M.reflection_zero
  derivative := M.reflection_derivative_zero

def causalBudget : ℝ :=
  Real.pi * M.phi * M.gamma * M.d / M.c

theorem causalBudget_eq :
    M.causalBudget = Real.pi * M.staticDelay := by
  unfold causalBudget staticDelay
  ring

theorem causalBudget_pos : 0 < M.causalBudget := by
  rw [M.causalBudget_eq]
  exact mul_pos Real.pi_pos M.staticDelay_pos

theorem weightedLogLoss_nonneg {w : ℝ} (hw : 0 < w) :
    0 ≤ weightedLogLoss M.reflection w := by
  have hn := M.real_frequency_norm_lt_one hw.ne'
  have hl : Real.log ‖M.reflection (w : ℂ)‖ ≤ 0 :=
    Real.log_nonpos (norm_nonneg _) hn.le
  exact div_nonneg (neg_nonneg.mpr hl) (sq_nonneg _)

theorem absorptionIntegral_nonneg :
    0 ≤ absorptionIntegral M.reflection := by
  unfold absorptionIntegral
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    (fun _ hw => M.weightedLogLoss_nonneg hw)

theorem sum_rule_data (hRule : PassiveSumRule) :
    (∀ᵐ w : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      M.reflection (w : ℂ) ≠ 0) ∧
    IntegrableOn (weightedLogLoss M.reflection) (Ioi (0 : ℝ)) ∧
    Summable (fun i : ZeroCopy M.reflection => blaschkeTerm i) ∧
    ∃ S : ℝ, 0 ≤ S ∧
      (NoSingularInnerFactor M.reflection → S = 0) ∧
      absorptionIntegral M.reflection +
        blaschkeDeficit M.reflection + S = M.causalBudget := by
  rw [M.causalBudget_eq]
  exact hRule M.reflection M.staticDelay M.passiveReflection

theorem weightedLogLoss_integrable (hRule : PassiveSumRule) :
    IntegrableOn (weightedLogLoss M.reflection) (Ioi (0 : ℝ)) :=
  (M.sum_rule_data hRule).2.1

theorem blaschke_summable (hRule : PassiveSumRule) :
    Summable (fun i : ZeroCopy M.reflection => blaschkeTerm i) :=
  (M.sum_rule_data hRule).2.2.1

theorem causal_sum_with_deficit (hRule : PassiveSumRule) :
    absorptionIntegral M.reflection ≤
      M.causalBudget - blaschkeDeficit M.reflection := by
  obtain ⟨_, _, _, S, hS, _, he⟩ := M.sum_rule_data hRule
  linarith

/-- Theorem 6.1(4), equation (eq:causal_sum). -/
theorem causal_sum (hRule : PassiveSumRule) :
    (∫ w in Ioi (0 : ℝ),
      -Real.log ‖M.reflection (w : ℂ)‖ / w ^ 2) ≤
      Real.pi * M.phi * M.gamma * M.d / M.c := by
  change absorptionIntegral M.reflection ≤ M.causalBudget
  have h := M.causal_sum_with_deficit hRule
  have hn := blaschkeDeficit_nonneg M.reflection
  linarith

theorem deficit_bounded (hRule : PassiveSumRule) :
    blaschkeDeficit M.reflection ≤ M.causalBudget := by
  have h := M.causal_sum_with_deficit hRule
  have hn := M.absorptionIntegral_nonneg
  linarith

theorem causal_sum_strict_of_zero (hRule : PassiveSumRule)
    {z : ℂ} (hz : z ∈ lowerHalfPlane) (hzero : M.reflection z = 0) :
    absorptionIntegral M.reflection < M.causalBudget := by
  have hp := blaschkeDeficit_pos_of_zero
    (M.blaschke_summable hRule) hz hzero
  have h := M.causal_sum_with_deficit hRule
  linarith

/-- Exact Blaschke correction when there is no singular inner factor. -/
theorem causal_sum_blaschke_equality (hRule : PassiveSumRule)
    (hinner : NoSingularInnerFactor M.reflection) :
    (∫ w in Ioi (0 : ℝ),
      -Real.log ‖M.reflection (w : ℂ)‖ / w ^ 2) =
      Real.pi * M.phi * M.gamma * M.d / M.c -
        Real.pi * (∑' i : ZeroCopy M.reflection,
          (1 / zeroLocation i).im) := by
  change absorptionIntegral M.reflection =
    M.causalBudget - blaschkeDeficit M.reflection
  obtain ⟨_, _, _, S, _, hS, he⟩ := M.sum_rule_data hRule
  have hz := hS hinner
  linarith

theorem causal_sum_equality_of_zeroFree (hRule : PassiveSumRule)
    (hinner : NoSingularInnerFactor M.reflection)
    (hzero : ∀ z ∈ lowerHalfPlane, M.reflection z ≠ 0) :
    absorptionIntegral M.reflection = M.causalBudget := by
  have he : absorptionIntegral M.reflection =
      M.causalBudget - blaschkeDeficit M.reflection :=
    M.causal_sum_blaschke_equality hRule hinner
  rw [blaschkeDeficit_zero_of_zeroFree hzero, sub_zero] at he
  exact he

/-- Under the stated absence of a singular inner factor, saturation
of the causal budget is equivalent to absence of lower-half-plane zeros. -/
theorem causal_sum_equality_iff (hRule : PassiveSumRule)
    (hinner : NoSingularInnerFactor M.reflection) :
    absorptionIntegral M.reflection = M.causalBudget ↔
      ∀ z ∈ lowerHalfPlane, M.reflection z ≠ 0 := by
  constructor
  · intro he z hz hzero
    exact (M.causal_sum_strict_of_zero hRule hz hzero).ne he
  · exact M.causal_sum_equality_of_zeroFree hRule hinner

/-- Combined passivity and causal-integral conclusion. All modal,
ODE, analytic and reflection-transform steps precede the invocation
of the outside sum rule. -/
theorem theorem_6_1_part_4_passivity (hRule : PassiveSumRule) :
    AnalyticOnNhd ℂ M.surfaceImpedance rightHalfPlane ∧
    (∀ s ∈ rightHalfPlane, 0 < (M.surfaceImpedance s).re) ∧
    AnalyticOnNhd ℂ M.reflection lowerHalfPlane ∧
    (∀ w ∈ lowerHalfPlane, ‖M.reflection w‖ < 1) ∧
    (∀ w : ℝ, 0 < w → ‖M.reflection (w : ℂ)‖ < 1) ∧
    HasDerivWithinAt M.reflection
      (-2 * Complex.I * (M.staticDelay : ℂ)) closedLowerHalfPlane 0 ∧
    IntegrableOn (weightedLogLoss M.reflection) (Ioi (0 : ℝ)) ∧
    Summable (fun i : ZeroCopy M.reflection => blaschkeTerm i) ∧
    (∀ i : ZeroCopy M.reflection, 0 < blaschkeTerm i) ∧
    absorptionIntegral M.reflection ≤
      Real.pi * M.phi * M.gamma * M.d / M.c ∧
    (NoSingularInnerFactor M.reflection →
      absorptionIntegral M.reflection =
        Real.pi * M.phi * M.gamma * M.d / M.c -
          Real.pi * (∑' i : ZeroCopy M.reflection,
            (1 / zeroLocation i).im)) := by
  refine ⟨M.surfaceImpedance_analytic, ?_, M.reflection_analytic,
    fun _ hw => M.reflection_norm_lt_one hw,
    fun _ hw => M.real_frequency_norm_lt_one hw.ne',
    M.reflection_derivative_zero, M.weightedLogLoss_integrable hRule,
    M.blaschke_summable hRule, fun i => blaschkeTerm_pos i,
    M.causal_sum hRule, ?_⟩
  · intro s hs
    change 0 < s.re at hs
    exact M.surfaceImpedance_re_pos hs.le (complex_ne_zero_of_re_pos hs)
  · intro hinner
    exact M.causal_sum_blaschke_equality hRule hinner

end Slab

end Thermoviscous.Passivity
