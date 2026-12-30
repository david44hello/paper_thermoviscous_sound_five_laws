-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis
@[expose] public section
noncomputable section
namespace Thermoviscous.LayerTail

open Filter Set MeasureTheory Asymptotics
open scoped Topology

/-!
Corollary 6.2, the continued effective-fluid high-frequency tail.

The comparison argument needs only a measurable reflection and its
limiting magnitude. A second proof starts from the surface impedance.
The modal route below supplies a sufficient extra spectral condition
for the backing contribution to vanish.

The cutoff limit holds for a fixed effective-fluid response. Uniformity
over changing pore geometries and the scattering error of the physical
interface are outside this module. No passive sum rule is used here.

-/

/-- The printed limiting reflection coefficient, with α = α∞. -/
def rInf (φ α : ℝ) : ℝ :=
  (Real.sqrt α - φ) / (Real.sqrt α + φ)

theorem rInf_mem {φ α : ℝ} (hφ : 0 < φ) (hφ₁ : φ < 1) (hα : 1 ≤ α) :
    rInf φ α ∈ Ioo (0 : ℝ) 1 := by
  have hs : 1 ≤ Real.sqrt α := by
    simpa using Real.sqrt_le_sqrt hα
  have hd : 0 < Real.sqrt α + φ :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hφ
  unfold rInf
  exact ⟨div_pos (sub_pos.mpr (hφ₁.trans_le hs)) hd,
    (div_lt_one hd).mpr (by linarith)⟩

theorem leadingCoefficient_pos {φ α : ℝ}
    (hφ : 0 < φ) (hφ₁ : φ < 1) (hα : 1 ≤ α) :
    0 < -Real.log (rInf φ α) := by
  obtain ⟨hr, hr₁⟩ := rInf_mem hφ hφ₁ hα
  exact neg_pos.mpr (Real.log_neg hr hr₁)

def weightedLoss (R : ℝ → ℂ) (ω : ℝ) : ℝ :=
  -Real.log ‖R ω‖ / ω ^ 2

def tail (R : ℝ → ℂ) (Ω : ℝ) : ℝ :=
  ∫ ω in Ioi Ω, weightedLoss R ω

/-! ## The inverse-square comparison -/

theorem comparison_kernel (a : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    IntegrableOn (fun ω : ℝ => a / ω ^ 2) (Ioi Ω) volume ∧
    (∫ ω in Ioi Ω, a / ω ^ 2) = a / Ω := by
  have he : (∫ ω in Ioi Ω, (ω ^ 2)⁻¹) = Ω⁻¹ := by
    calc
      _ = ∫ ω in Ioi Ω, ω ^ (-2 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
        have hw : 0 < ω := hΩ.trans hω
        have htwo : ω ^ (2 : ℝ) = ω ^ (2 : ℕ) := by
          simp
        rw [Real.rpow_neg hw.le, htwo]
      _ = Ω⁻¹ := by
        rw [integral_Ioi_rpow_of_lt] <;>
          norm_num [Real.rpow_neg hΩ.le, hΩ, hΩ.le]
  have hi : Integrable (fun ω : ℝ => (ω ^ 2)⁻¹)
      (volume.restrict (Ioi Ω)) := by
    by_contra hn
    exact (inv_pos.mpr hΩ).ne ((integral_undef hn).symm.trans he)
  simp only [div_eq_mul_inv]
  exact ⟨hi.const_mul a, by rw [integral_const_mul, he]⟩

/-- Integrability is a conclusion of the comparison, so the convention
that an undefined Bochner integral is zero cannot supply the estimate. -/
theorem tail_comparison {R : ℝ → ℂ} {Ω a b : ℝ}
    (hΩ : 0 < Ω) (hm : Measurable R)
    (h : ∀ ω, Ω < ω →
      0 ≤ -Real.log ‖R ω‖ ∧ a ≤ -Real.log ‖R ω‖ ∧ -Real.log ‖R ω‖ ≤ b) :
    IntegrableOn (weightedLoss R) (Ioi Ω) volume ∧
    a / Ω ≤ tail R Ω ∧ tail R Ω ≤ b / Ω := by
  obtain ⟨hia, hea⟩ := comparison_kernel a hΩ
  obtain ⟨hib, heb⟩ := comparison_kernel b hΩ
  have hh : ∀ᵐ ω ∂volume.restrict (Ioi Ω),
      0 ≤ weightedLoss R ω ∧ a / ω ^ 2 ≤ weightedLoss R ω ∧
      weightedLoss R ω ≤ b / ω ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
    obtain ⟨h₀, h₁, h₂⟩ := h ω hω
    exact ⟨div_nonneg h₀ (sq_nonneg ω),
      div_le_div_of_nonneg_right h₁ (sq_nonneg ω),
      div_le_div_of_nonneg_right h₂ (sq_nonneg ω)⟩
  have hmeas : Measurable (weightedLoss R) := by
    unfold weightedLoss
    fun_prop
  have hi : Integrable (weightedLoss R) (volume.restrict (Ioi Ω)) := by
    refine Integrable.mono' hib hmeas.aestronglyMeasurable ?_
    filter_upwards [hh] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2.2
  refine ⟨hi, ?_, ?_⟩
  · rw [← hea]
    exact integral_mono_ae hia hi (hh.mono fun _ hω => hω.2.1)
  · rw [← heb]
    exact integral_mono_ae hi hib (hh.mono fun _ hω => hω.2.2)

/-- The logarithm is continuous at the positive limiting magnitude.
The comparison holds simultaneously at every frequency above Ω. -/
theorem eventually_tail_bounds {R : ℝ → ℂ} {r ε : ℝ}
    (hm : Measurable R) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hR : Tendsto (fun ω => ‖R ω‖) atTop (𝓝 r)) (hε : 0 < ε) :
    ∀ᶠ Ω in atTop, 0 < Ω ∧
      IntegrableOn (weightedLoss R) (Ioi Ω) volume ∧
      (-Real.log r - ε) / Ω ≤ tail R Ω ∧
      tail R Ω ≤ (-Real.log r + ε) / Ω := by
  have hp : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr.1 hr.2)
  have hl : Tendsto (fun ω => -Real.log ‖R ω‖) atTop (𝓝 (-Real.log r)) :=
    ((Real.continuousAt_log hr.1.ne').tendsto.comp hR).neg
  obtain ⟨hlo, hhi⟩ := tendsto_order.1 hl
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((hlo 0 hp).and ((hlo _ (sub_lt_self _ hε)).and
      (hhi _ (lt_add_of_pos_right _ hε))))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop M]
    with Ω hΩ hMΩ
  refine ⟨hΩ, tail_comparison hΩ hm ?_⟩
  intro ω hω
  obtain ⟨h₀, h₁, h₂⟩ := hM ω (hMΩ.trans hω.le)
  exact ⟨h₀.le, h₁.le, h₂.le⟩

theorem scaled_tail_limit {R : ℝ → ℂ} {r : ℝ}
    (hm : Measurable R) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hR : Tendsto (fun ω => ‖R ω‖) atTop (𝓝 r)) :
    Tendsto (fun Ω => Ω * tail R Ω) atTop (𝓝 (-Real.log r)) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  filter_upwards [eventually_tail_bounds hm hr hR (half_pos hε)] with Ω h
  have hl := (div_le_iff₀ h.1).mp h.2.2.1
  have hu := (le_div_iff₀ h.1).mp h.2.2.2
  rw [Real.dist_eq, abs_lt, mul_comm Ω]
  constructor <;> linarith only [hl, hu, hε]

/-- Corollary 6.2 in ratio form, with the printed R∞ as input. -/
theorem tail_asymptotic {R : ℝ → ℂ} {φ α : ℝ}
    (hφ : 0 < φ) (hφ₁ : φ < 1) (hα : 1 ≤ α)
    (hm : Measurable R)
    (hR : Tendsto (fun ω => ‖R ω‖) atTop (𝓝 (rInf φ α))) :
    (∀ᶠ Ω in atTop, IntegrableOn (weightedLoss R) (Ioi Ω) volume) ∧
    Tendsto (fun Ω => tail R Ω / (-Real.log (rInf φ α) / Ω))
      atTop (𝓝 1) := by
  have hr := rInf_mem hφ hφ₁ hα
  have hp := leadingCoefficient_pos hφ hφ₁ hα
  refine ⟨?_, ?_⟩
  · exact (eventually_tail_bounds hm hr hR zero_lt_one).mono
      fun _ h => h.2.1
  · have h := (scaled_tail_limit hm hr hR).div_const (-Real.log (rInf φ α))
    rw [div_self hp.ne'] at h
    refine h.congr' (Eventually.of_forall fun Ω => ?_)
    change Ω * tail R Ω / (-Real.log (rInf φ α)) =
      tail R Ω / (-Real.log (rInf φ α) / Ω)
    rw [div_div_eq_mul_div, mul_comm Ω]

/-- For ωhom(ℓ) ∼ c/ℓ, the ratio to (ℓ/d)(φγd/c) has a finite
positive limit. This also gives the printed big-O bound. -/
theorem cutoff_scale {R : ℝ → ℂ} {φ α γ c d : ℝ} {Ω : ℝ → ℝ}
    (hφ : 0 < φ) (hφ₁ : φ < 1) (hα : 1 ≤ α)
    (hγ : 0 < γ) (hc : 0 < c) (hd : 0 < d)
    (hm : Measurable R)
    (hR : Tendsto (fun ω => ‖R ω‖) atTop (𝓝 (rInf φ α)))
    (hcut : Tendsto (fun ℓ => Ω ℓ / (c / ℓ)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun ℓ => tail R (Ω ℓ) / ((ℓ / d) * (φ * γ * d / c)))
      (𝓝[>] 0) (𝓝 (-Real.log (rInf φ α) / (φ * γ))) ∧
    (fun ℓ => tail R (Ω ℓ)) =O[𝓝[>] (0 : ℝ)]
      (fun ℓ => (ℓ / d) * (φ * γ * d / c)) := by
  have hprod : Tendsto (fun ℓ => Ω ℓ * ℓ) (𝓝[>] 0) (𝓝 c) := by
    have h := hcut.mul_const c
    rw [one_mul] at h
    refine h.congr' (Eventually.of_forall fun ℓ => ?_)
    change Ω ℓ / (c / ℓ) * c = Ω ℓ * ℓ
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ hc.ne']
  have htop : Tendsto Ω (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have h₀ : Tendsto (fun ℓ : ℝ => ℓ) (𝓝[>] 0) (𝓝 0) :=
      nhdsWithin_le_nhds
    have hb := h₀.const_mul b
    rw [mul_zero] at hb
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_order.1 hb).2 _ (half_pos hc),
      (tendsto_order.1 hprod).1 _ (half_lt_self hc)] with ℓ hℓ hlo hhi
    exact le_of_mul_le_mul_right (hlo.trans hhi).le (show 0 < ℓ from hℓ)
  let B := fun ℓ : ℝ => (ℓ / d) * (φ * γ * d / c)
  let C := -Real.log (rInf φ α) / (φ * γ)
  have hlim : Tendsto (fun ℓ => tail R (Ω ℓ) / B ℓ) (𝓝[>] 0) (𝓝 C) := by
    have ht := (scaled_tail_limit hm (rInf_mem hφ hφ₁ hα) hR).comp htop
    have h := (ht.div hprod hc.ne').mul_const (c / (φ * γ))
    have he : -Real.log (rInf φ α) / c * (c / (φ * γ)) = C := by
      unfold C
      field_simp
    rw [he] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      htop.eventually (eventually_gt_atTop (0 : ℝ))] with ℓ hℓ hΩ
    have hp : 0 < ℓ := hℓ
    have hq : 0 < Ω ℓ := hΩ
    change Ω ℓ * tail R (Ω ℓ) / (Ω ℓ * ℓ) * (c / (φ * γ)) =
      tail R (Ω ℓ) / ((ℓ / d) * (φ * γ * d / c))
    field_simp
  refine ⟨hlim, Asymptotics.IsBigO.of_bound (‖C‖ + 1) ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_order.1 hlim.norm).2 _ (lt_add_one _)] with ℓ hℓ hb
  have hp : 0 < ℓ := hℓ
  have hB : 0 < B ℓ := by unfold B; positivity
  change ‖tail R (Ω ℓ) / B ℓ‖ < ‖C‖ + 1 at hb
  rw [norm_div] at hb
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hB.ne')).mp hb).le

/-! ## Reflection from the high-frequency impedance -/

def reflection (Zs : ℝ → ℂ) (Z₀ ω : ℝ) : ℂ :=
  (Zs ω - (Z₀ : ℂ)) / (Zs ω + (Z₀ : ℂ))

theorem reflection_limit {Zs : ℝ → ℂ} {Z₀ φ α : ℝ}
    (hZ₀ : 0 < Z₀) (hφ : 0 < φ) (hα : 1 ≤ α)
    (hZs : Tendsto Zs atTop (𝓝 ((Z₀ * Real.sqrt α / φ : ℝ) : ℂ))) :
    Tendsto (reflection Zs Z₀) atTop (𝓝 (rInf φ α : ℂ)) := by
  let z := Z₀ * Real.sqrt α / φ
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr (zero_lt_one.trans_le hα)
  have hz : 0 < z := by unfold z; positivity
  have he : (z - Z₀) / (z + Z₀) = rInf φ α := by
    unfold rInf
    rw [div_eq_div_iff (add_pos hz hZ₀).ne' (add_pos hs hφ).ne']
    unfold z
    field_simp
  have hd : (z : ℂ) + (Z₀ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos hz hZ₀).ne'
  rw [← he, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add]
  exact (hZs.sub_const (Z₀ : ℂ)).div (hZs.add_const (Z₀ : ℂ)) hd

theorem tail_of_impedance {Zs : ℝ → ℂ} {Z₀ φ α : ℝ}
    (hZ₀ : 0 < Z₀) (hφ : 0 < φ) (hφ₁ : φ < 1) (hα : 1 ≤ α)
    (hm : Measurable Zs)
    (hZs : Tendsto Zs atTop (𝓝 ((Z₀ * Real.sqrt α / φ : ℝ) : ℂ))) :
    let R := reflection Zs Z₀
    Tendsto R atTop (𝓝 (rInf φ α : ℂ)) ∧
    (∀ᶠ Ω in atTop, IntegrableOn (weightedLoss R) (Ioi Ω) volume) ∧
    Tendsto (fun Ω => tail R Ω / (-Real.log (rInf φ α) / Ω))
      atTop (𝓝 1) := by
  intro R
  have hr := reflection_limit hZ₀ hφ hα hZs
  have hn := hr.norm
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (rInf_mem hφ hφ₁ hα).1] at hn
  have hmR : Measurable R := by
    unfold R reflection
    fun_prop
  exact ⟨hr, tail_asymptotic hφ hφ₁ hα hmR hn⟩

/-- With exp(+iωt), the round-trip propagation factor is exp(-2ikd). -/
def roundTrip (k : ℝ → ℂ) (d ω : ℝ) : ℂ :=
  Complex.exp (-2 * Complex.I * k ω * (d : ℂ))

/-- The exponential representation of -i Zc cot(kd). -/
def slabImpedance (Zc k : ℝ → ℂ) (d ω : ℝ) : ℂ :=
  Zc ω * ((1 + roundTrip k d ω) / (1 - roundTrip k d ω))

theorem slab_impedance_limit {Zc k : ℝ → ℂ} {d : ℝ} {z : ℂ}
    (hd : 0 < d) (hZc : Tendsto Zc atTop (𝓝 z))
    (hk : Tendsto (fun ω => (k ω).im) atTop atBot) :
    Tendsto (slabImpedance Zc k d) atTop (𝓝 z) := by
  have hb : Tendsto (fun ω => (k ω).im * (2 * d)) atTop atBot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [hk.eventually (eventually_le_atBot (b / (2 * d)))]
      with ω hω
    exact (le_div_iff₀ (by positivity : 0 < 2 * d)).mp hω
  have hq : Tendsto (roundTrip k d) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (Real.tendsto_exp_atBot.comp hb).congr' ?_
    filter_upwards with ω
    change Real.exp ((k ω).im * (2 * d)) =
      ‖Complex.exp (-2 * Complex.I * k ω * (d : ℂ))‖
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have h₁ : Tendsto (fun _ : ℝ => (1 : ℂ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have hf := (h₁.add hq).div (h₁.sub hq) (by simp)
  unfold slabImpedance
  simpa only [Pi.div_def, add_zero, sub_zero, div_one, mul_one] using
    hZc.mul hf

theorem measurable_slabImpedance {Zc k : ℝ → ℂ} (d : ℝ)
    (hZc : Measurable Zc) (hk : Measurable k) :
    Measurable (slabImpedance Zc k d) := by
  have ha : Measurable (fun ω => -2 * Complex.I * k ω * (d : ℂ)) := by
    fun_prop
  have hq : Measurable (roundTrip k d) :=
    Complex.continuous_exp.measurable.comp ha
  unfold slabImpedance
  fun_prop

/-! ## A sufficient spectral condition for the impedance limit

The normalized viscous weights are aᵢ α∞/φ and the thermal weights
are bᵢ/φ. Rates include the corresponding diffusivity.

InfiniteFirstMoment for the thermal spectrum is an extra input.
The printed mass identities alone allow finite-pole spectra, for which
strict attenuation at each frequency need not imply Im k → -∞.
-/

structure Modes where
  weight : ℕ → ℝ
  rate : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  rate_pos : ∀ i, 0 < rate i
  mass : HasSum weight 1

namespace Modes

variable (s : Modes)

def term (ω : ℝ) (i : ℕ) : ℂ :=
  ((s.weight i * s.rate i : ℝ) : ℂ) /
    ((s.rate i : ℂ) + Complex.I * (ω : ℂ))

def response (ω : ℝ) : ℂ := ∑' i, s.term ω i

theorem term_bound (ω : ℝ) (i : ℕ) : ‖s.term ω i‖ ≤ s.weight i := by
  have hd : s.rate i ≤ ‖(s.rate i : ℂ) + Complex.I * (ω : ℂ)‖ := by
    simpa [Complex.mul_re] using
      Complex.re_le_norm ((s.rate i : ℂ) + Complex.I * (ω : ℂ))
  have hn := mul_nonneg (s.nonneg i) (s.rate_pos i).le
  rw [term, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  exact (div_le_iff₀ ((s.rate_pos i).trans_le hd)).mpr
    (mul_le_mul_of_nonneg_left hd (s.nonneg i))

theorem continuous_response : Continuous s.response := by
  have hp : ∀ i, Continuous (fun ω => s.term ω i) := by
    intro i
    unfold term
    refine continuous_const.div
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)) ?_
    intro ω he
    apply (s.rate_pos i).ne'
    simpa [Complex.mul_re] using congrArg Complex.re he
  unfold response
  exact continuous_tsum hp s.mass.summable (fun i ω => s.term_bound ω i)

theorem response_limit : Tendsto s.response atTop (𝓝 0) := by
  have h : Tendsto (fun ω => ∑' i, s.term ω i) atTop
      (𝓝 (∑' _ : ℕ, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := s.term) s.mass.summable ?_ ?_
    · intro i
      have hi : Tendsto (fun ω : ℝ => ω⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero
      have hb := hi.const_mul (s.weight i * s.rate i)
      rw [mul_zero] at hb
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
      have hd : ω ≤ ‖(s.rate i : ℂ) + Complex.I * (ω : ℂ)‖ := by
        simpa [Complex.mul_im, abs_of_pos hω] using
          Complex.abs_im_le_norm ((s.rate i : ℂ) + Complex.I * (ω : ℂ))
      have hn := mul_nonneg (s.nonneg i) (s.rate_pos i).le
      change ‖s.term ω i‖ ≤ s.weight i * s.rate i * ω⁻¹
      rw [← div_eq_mul_inv, term, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hn]
      exact div_le_div_of_nonneg_left hn hω hd
    · exact Eventually.of_forall fun ω i => s.term_bound ω i
  unfold response
  simpa using h

def lossTerm (ω : ℝ) (i : ℕ) : ℝ :=
  s.weight i * s.rate i * ω ^ 2 / (s.rate i ^ 2 + ω ^ 2)

theorem loss_nonneg (ω : ℝ) (i : ℕ) : 0 ≤ s.lossTerm ω i := by
  have hw := s.nonneg i
  have hr := s.rate_pos i
  unfold lossTerm
  positivity

theorem loss_sum (ω : ℝ) :
    HasSum (s.lossTerm ω) (ω * -(s.response ω).im) := by
  have hs : Summable (s.term ω) :=
    Summable.of_norm_bounded s.mass.summable (s.term_bound ω)
  let proj : ℂ →+ ℝ :=
    { toFun := Complex.im
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hi : HasSum (fun i => (s.term ω i).im) (s.response ω).im :=
    hs.hasSum.map proj Complex.continuous_im
  have he : s.lossTerm ω = fun i => ω * -(s.term ω i).im := by
    funext i
    simp only [lossTerm, term, Complex.div_im, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, one_mul, add_zero, zero_add, sub_zero, zero_div]
    ring
  rw [he]
  exact hi.neg.mul_left ω

def InfiniteFirstMoment : Prop :=
  ∀ b : ℝ, ∃ F : Finset ℕ, b ≤ ∑ i ∈ F, s.weight i * s.rate i

theorem loss_growth (h : s.InfiniteFirstMoment) :
    Tendsto (fun ω => ω * -(s.response ω).im) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨F, hF⟩ := h (2 * b)
  filter_upwards [eventually_ge_atTop (∑ i ∈ F, s.rate i)] with ω hω
  calc
    b ≤ (∑ i ∈ F, s.weight i * s.rate i) / 2 := by linarith
    _ = ∑ i ∈ F, s.weight i * s.rate i / 2 := Finset.sum_div _ _ _
    _ ≤ ∑ i ∈ F, s.lossTerm ω i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hr := s.rate_pos i
      have hw := mul_nonneg (s.nonneg i) hr.le
      have hle : s.rate i ≤ ω :=
        (Finset.single_le_sum (f := s.rate)
          (fun j _ => (s.rate_pos j).le) hi).trans hω
      have hs : s.rate i ^ 2 ≤ ω ^ 2 := by
        nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hle)]
      unfold lossTerm
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hs hw]
    _ ≤ ω * -(s.response ω).im := by
      have hs := s.loss_sum ω
      exact (hs.summable.sum_le_tsum F
        (fun i _ => s.loss_nonneg ω i)).trans_eq hs.tsum_eq

end Modes

def thermal (t : Modes) (γ ω : ℝ) : ℂ :=
  1 + ((γ : ℂ) - 1) * t.response ω

theorem thermal_limit (t : Modes) (γ : ℝ) :
    Tendsto (thermal t γ) atTop (𝓝 1) := by
  unfold thermal
  simpa using (tendsto_const_nhds (x := (1 : ℂ))).add
    (t.response_limit.const_mul ((γ : ℂ) - 1))

private theorem positive_root_limit {n : ℝ → ℂ} {x : ℝ}
    (hx : 0 < x) (hbranch : ∀ᶠ ω in atTop, 0 ≤ (n ω).re)
    (hsq : Tendsto (fun ω => n ω ^ 2) atTop (𝓝 ((x : ℂ) ^ 2))) :
    Tendsto n atTop (𝓝 (x : ℂ)) := by
  have hb := (hsq.sub_const ((x : ℂ) ^ 2)).norm.div_const x
  rw [sub_self, norm_zero, zero_div] at hb
  have hz : Tendsto (fun ω => n ω - (x : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hbranch] with ω hω
    have hp : x ≤ ‖n ω + (x : ℂ)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, Complex.ofReal_re]
      exact le_add_of_nonneg_left hω
    change ‖n ω - (x : ℂ)‖ ≤ ‖n ω ^ 2 - (x : ℂ) ^ 2‖ / x
    rw [le_div_iff₀ hx, show n ω ^ 2 - (x : ℂ) ^ 2 =
      (n ω - x) * (n ω + x) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  simpa only [sub_add_cancel, zero_add] using hz.add_const (x : ℂ)

/-- The dimensionless phase index is n = c k / ω. -/
def waveNumber (n : ℝ → ℂ) (c ω : ℝ) : ℂ :=
  ((ω / c : ℝ) : ℂ) * n ω

def characteristic (n : ℝ → ℂ) (t : Modes) (Z₀ φ γ ω : ℝ) : ℂ :=
  (Z₀ : ℂ) * n ω / ((φ : ℂ) * thermal t γ ω)

/-- The modal dispersion equation is n²(1-fν) = α∞ β.
Its imaginary part gives a lower bound on attenuation from thermal
loss alone. The viscous contribution has the favorable sign. -/
theorem propagation_limits (v t : Modes) {n : ℝ → ℂ} {α γ c : ℝ}
    (ha : 0 < α) (hg : 1 < γ) (hc : 0 < c)
    (ht : t.InfiniteFirstMoment)
    (hbranch : ∀ᶠ ω in atTop, 0 ≤ (n ω).re)
    (hdisp : ∀ᶠ ω in atTop,
      n ω ^ 2 * (1 - v.response ω) = (α : ℂ) * thermal t γ ω) :
    Tendsto n atTop (𝓝 (Real.sqrt α : ℂ)) ∧
    Tendsto (fun ω => (waveNumber n c ω).im) atTop atBot := by
  have hp : Tendsto (fun ω => 1 - v.response ω) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub v.response_limit
  have hs : Tendsto (fun ω => n ω ^ 2) atTop (𝓝 (α : ℂ)) := by
    have h := ((thermal_limit t γ).const_mul (α : ℂ)).div hp one_ne_zero
    rw [mul_one, div_one] at h
    refine h.congr' ?_
    filter_upwards [hdisp, hp.eventually (isOpen_ne.mem_nhds one_ne_zero)]
      with ω he hne
    exact (div_eq_iff hne).mpr he.symm
  have hn : Tendsto n atTop (𝓝 (Real.sqrt α : ℂ)) := by
    apply positive_root_limit (Real.sqrt_pos.mpr ha) hbranch
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha.le]
    exact hs
  have hnr : Tendsto (fun ω => (n ω).re) atTop (𝓝 (Real.sqrt α)) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hn
  have hsr : Tendsto (fun ω => (n ω ^ 2).re) atTop (𝓝 α) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hs
  have hvr : Tendsto (fun ω => (v.response ω).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.tendsto _).comp v.response_limit
  let A := fun ω => 2 * (n ω).re * (1 - (v.response ω).re)
  have hA : Tendsto A atTop (𝓝 (2 * Real.sqrt α)) := by
    simpa only [A, sub_zero, mul_one] using
      (hnr.const_mul 2).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hvr)
  have hineq : ∀ᶠ ω in atTop,
      A ω * (ω * (n ω).im) ≤
        -(α * (γ - 1)) * (ω * -(t.response ω).im) := by
    filter_upwards [hdisp, (tendsto_order.1 hsr).1 0 ha] with ω he hr
    have hv : 0 ≤ ω * -(v.response ω).im :=
      hasSum_le (fun i => v.loss_nonneg ω i) hasSum_zero (v.loss_sum ω)
    calc
      _ ≤ A ω * (ω * (n ω).im) +
          (n ω ^ 2).re * (ω * -(v.response ω).im) :=
        le_add_of_nonneg_right (mul_nonneg hr.le hv)
      _ = ω * (n ω ^ 2 * (1 - v.response ω)).im := by
        simp only [A, pow_two, Complex.mul_im, Complex.mul_re,
          Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
        ring
      _ = _ := by
        rw [he]
        simp [thermal, Complex.mul_im, Complex.mul_re]
        ring
  refine ⟨hn, tendsto_atBot.2 fun b => ?_⟩
  let K := 2 * Real.sqrt α * (b * c) - 1
  have hag : 0 < α * (γ - 1) := mul_pos ha (sub_pos.mpr hg)
  have hA₀ : 0 < 2 * Real.sqrt α := by positivity
  have hK : K < 2 * Real.sqrt α * (b * c) := sub_lt_self _ one_pos
  filter_upwards [hineq, (tendsto_order.1 hA).1 0 hA₀,
    (tendsto_order.1 (hA.mul_const (b * c))).1 K hK,
    (t.loss_growth ht).eventually (eventually_ge_atTop (-K / (α * (γ - 1))))]
    with ω hi hpos hB hT
  have hk : -(α * (γ - 1)) * (ω * -(t.response ω).im) ≤ K := by
    rw [neg_mul, mul_comm (α * (γ - 1))]
    linarith only [(div_le_iff₀ hag).mp hT]
  have hle : ω * (n ω).im ≤ b * c :=
    le_of_mul_le_mul_left ((hi.trans hk).trans hB.le) hpos
  rw [waveNumber, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, div_mul_eq_mul_div]
  exact (div_le_iff₀ hc).mpr hle

/-- The modal route to the complete tail statement.
The outside data are the normalized spectra, divergent first thermal
moment, measurable phase index on the physical branch, and dispersion.
The high-frequency characteristic and surface impedances are derived. -/
theorem tail_from_modes (v t : Modes) {n : ℝ → ℂ} {Z₀ φ α γ c d : ℝ}
    (hZ₀ : 0 < Z₀) (hφ : 0 < φ) (hφ₁ : φ < 1) (hα : 1 ≤ α)
    (hg : 1 < γ) (hc : 0 < c) (hd : 0 < d)
    (ht : t.InfiniteFirstMoment) (hm : Measurable n)
    (hbranch : ∀ᶠ ω in atTop, 0 ≤ (n ω).re)
    (hdisp : ∀ᶠ ω in atTop,
      n ω ^ 2 * (1 - v.response ω) = (α : ℂ) * thermal t γ ω) :
    let k := waveNumber n c
    let Zc := characteristic n t Z₀ φ γ
    let R := reflection (slabImpedance Zc k d) Z₀
    Tendsto R atTop (𝓝 (rInf φ α : ℂ)) ∧
    (∀ᶠ Ω in atTop, IntegrableOn (weightedLoss R) (Ioi Ω) volume) ∧
    Tendsto (fun Ω => tail R Ω / (-Real.log (rInf φ α) / Ω))
      atTop (𝓝 1) := by
  intro k Zc R
  obtain ⟨hn, hk⟩ :=
    propagation_limits v t (zero_lt_one.trans_le hα) hg hc ht hbranch hdisp
  have hZc : Tendsto Zc atTop (𝓝 ((Z₀ * Real.sqrt α / φ : ℝ) : ℂ)) := by
    have hβ := (thermal_limit t γ).const_mul (φ : ℂ)
    rw [mul_one] at hβ
    rw [Complex.ofReal_div, Complex.ofReal_mul]
    exact (hn.const_mul (Z₀ : ℂ)).div hβ (Complex.ofReal_ne_zero.mpr hφ.ne')
  have hZs := slab_impedance_limit hd hZc hk
  have hmt : Measurable t.response := t.continuous_response.measurable
  have hmZ : Measurable Zc := by
    unfold Zc characteristic thermal
    fun_prop
  have hmk : Measurable k := by
    unfold k waveNumber
    fun_prop
  exact tail_of_impedance hZ₀ hφ hφ₁ hα
    (measurable_slabImpedance d hmZ hmk) hZs

end Thermoviscous.LayerTail
