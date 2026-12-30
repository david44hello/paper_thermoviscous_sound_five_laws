-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.SlitEscape
@[expose] public section
noncomputable section
namespace Thermoviscous.WideSlit

open Filter Thermoviscous.SlitEscape
open scoped Topology
open Complex (I)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-!
## The wide slit in Remark 4.3

The model boundary is the explicit function `SlitEscape.slit`, evaluated
at the prescribed dimensionless half-width `1 / t ^ 6`. The derivative
is with respect to the real Prandtl parameter at one, holding this
half-width fixed.

The proof uses the exponential representation of the hyperbolic
quotient. Both the exponential and its product with the half-width
tend to zero. The latter estimate controls the differentiated quotient.

The three conclusions are `wide_tail`, `prime_wide_tail` and
`wide_prSlope`. They require no narrow-slit expansion, averaged
coefficient data or hypotheses about the optimization problem.
-/

/-! ## The reciprocal width -/

private theorem side_pos : ∀ᶠ t in side, 0 < t :=
  self_mem_nhdsWithin

private theorem width_top :
    Tendsto (fun t : ℝ => 1 / t ^ 6) side atTop := by
  have ht : Tendsto (fun t : ℝ => t) side (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h6 : Tendsto (fun t : ℝ => t ^ 6) side (𝓝 0) := by
    simpa using ht.pow 6
  refine tendsto_atTop.2 fun b => ?_
  have hb := h6.const_mul b
  rw [mul_zero] at hb
  filter_upwards [side_pos, (tendsto_order.1 hb).2 _ zero_lt_one]
    with t ht' hbt
  exact (le_div_iff₀ (pow_pos ht' 6)).2 (le_of_lt hbt)

private theorem scaled_width_top {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ => r / Real.sqrt p) atTop atTop := by
  have hs := Real.sqrt_pos.mpr hp
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b * Real.sqrt p)] with r hr
  exact (le_div_iff₀ hs).2 hr

/-! ## Exact exponential representation -/

private def slitRay : ℂ := 1 + I

private def rayExp (x : ℝ) : ℂ :=
  Complex.exp (-2 * (slitRay * (x : ℂ)))

private def expRatio (w : ℂ) : ℂ :=
  (1 - w) / (1 + w)

/-- Multiplication of numerator and denominator by exp(-z)
removes the growing exponential from the quotient. -/
private theorem hyperbolic_ratio (z : ℂ) :
    Complex.sinh z / Complex.cosh z =
      expRatio (Complex.exp (-2 * z)) := by
  have h₁ : Complex.exp (-z) * Complex.exp z = 1 := by
    rw [← Complex.exp_add, show -z + z = 0 by ring, Complex.exp_zero]
  have h₂ : Complex.exp (-z) * Complex.exp (-z) =
      Complex.exp (-2 * z) := by
    rw [← Complex.exp_add, show -z + -z = -2 * z by ring]
  change ((Complex.exp z - Complex.exp (-z)) / 2) /
    ((Complex.exp z + Complex.exp (-z)) / 2) =
      (1 - Complex.exp (-2 * z)) / (1 + Complex.exp (-2 * z))
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [← mul_div_mul_left _ _ (Complex.exp_ne_zero (-z)),
    mul_sub, mul_add, h₁, h₂]

/-- The factor left after extracting the reciprocal width and
the reciprocal complex direction. -/
private def slitCore (p r : ℝ) : ℂ :=
  (Real.sqrt p : ℂ) * expRatio (rayExp (r / Real.sqrt p))

private theorem wide_factor (p t : ℝ) :
    wide p t = slitCore p (1 / t ^ 6) *
      (slitRay⁻¹ * ((t ^ 6 : ℝ) : ℂ)) := by
  let x := (1 / t ^ 6) / Real.sqrt p
  change (Complex.sinh (slitRay * (x : ℂ)) /
    Complex.cosh (slitRay * (x : ℂ))) / (slitRay * (x : ℂ)) = _
  rw [hyperbolic_ratio]
  change expRatio (rayExp x) / (slitRay * (x : ℂ)) =
    ((Real.sqrt p : ℂ) * expRatio (rayExp x)) *
      (slitRay⁻¹ * ((t ^ 6 : ℝ) : ℂ))
  have hi : (x : ℂ)⁻¹ =
      (Real.sqrt p : ℂ) * ((t ^ 6 : ℝ) : ℂ) := by
    dsimp only [x]
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one,
      inv_div, div_div_eq_mul_div, div_one]
  rw [div_eq_mul_inv, mul_inv_rev, hi]
  ring

/-! ## Decay along the physical complex ray -/

private theorem rayExp_norm (x : ℝ) :
    ‖rayExp x‖ = Real.exp (-2 * x) := by
  rw [rayExp, Complex.norm_exp]
  congr 1
  norm_num [slitRay, Complex.mul_re, Complex.mul_im]

private theorem denominator_ne {x : ℝ} (hx : 0 < x) :
    1 + rayExp x ≠ 0 := by
  have hlt : ‖rayExp x‖ < 1 := by
    rw [rayExp_norm, ← Real.exp_zero, Real.exp_lt_exp]
    linarith only [hx]
  intro he
  have hw : rayExp x = -1 := by
    calc
      rayExp x = 1 + rayExp x - 1 := by ring
      _ = -1 := by rw [he, zero_sub]
  rw [hw, norm_neg, norm_one] at hlt
  exact (lt_irrefl _ hlt)

private theorem exp_neg_limit :
    Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := by
  have hb : Tendsto (fun x : ℝ => -x) atTop atBot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (-b)] with x hx
    change -x ≤ b
    linarith only [hx]
  exact Real.tendsto_exp_atBot.comp hb

private theorem rayExp_limit :
    Tendsto rayExp atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := exp_neg_limit.mul exp_neg_limit
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards with x
  change Real.exp (-x) * Real.exp (-x) = ‖rayExp x‖
  rw [rayExp_norm, ← Real.exp_add,
    show -x + -x = -2 * x by ring]

/-- The width factor introduced by parameter differentiation
is absorbed by one of the two decaying exponentials. -/
private theorem weighted_rayExp_bound {x : ℝ} (hx : 0 ≤ x) :
    ‖(x : ℂ) * rayExp x‖ ≤ Real.exp (-x) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx,
    rayExp_norm]
  calc
    x * Real.exp (-2 * x) ≤ Real.exp x * Real.exp (-2 * x) :=
      mul_le_mul_of_nonneg_right
        (by linarith only [Real.add_one_le_exp x])
        (Real.exp_pos _).le
    _ = Real.exp (-x) := by
      rw [← Real.exp_add, show x + -2 * x = -x by ring]

private theorem weighted_rayExp_limit :
    Tendsto (fun x : ℝ => (x : ℂ) * rayExp x) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _)
    ?_ exp_neg_limit
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact weighted_rayExp_bound hx

private theorem complex_const (z : ℂ) :
    Tendsto (fun _ : ℝ => z) atTop (𝓝 z) :=
  tendsto_const_nhds

private theorem ratio_limit :
    Tendsto (fun x : ℝ => expRatio (rayExp x)) atTop (𝓝 1) := by
  have h := ((complex_const 1).sub rayExp_limit).div
    ((complex_const 1).add rayExp_limit) (by simp)
  rw [sub_zero, add_zero, div_one] at h
  exact h

private theorem slitCore_limit {p : ℝ} (hp : 0 < p) :
    Tendsto (slitCore p) atTop (𝓝 (Real.sqrt p : ℂ)) := by
  have h := (ratio_limit.comp (scaled_width_top hp)).const_mul
    (Real.sqrt p : ℂ)
  rw [mul_one] at h
  exact h

/-! ## Recovery of the separate real and imaginary limits -/

/-- The reciprocal of the direction 1+i contributes the two
coefficients 1/2 and -1/2. -/
private theorem tail_of_core {F f : ℝ → ℂ} {s : ℝ}
    (hf : Tendsto f atTop (𝓝 (s : ℂ)))
    (he : ∀ t : ℝ, 0 < t →
      F t = f (1 / t ^ 6) * (slitRay⁻¹ * ((t ^ 6 : ℝ) : ℂ))) :
    WideTail F (s / 2) := by
  have hz : Tendsto (fun t => F t / ((t ^ 6 : ℝ) : ℂ))
      side (𝓝 ((s : ℂ) / slitRay)) := by
    refine ((hf.comp width_top).div_const slitRay).congr' ?_
    filter_upwards [side_pos] with t ht
    have hn : ((t ^ 6 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 6 ht.ne')
    change f (1 / t ^ 6) / slitRay = F t / ((t ^ 6 : ℝ) : ℂ)
    rw [he t ht, ← mul_assoc, mul_div_cancel_right₀ _ hn,
      div_eq_mul_inv]
  have hr : ((s : ℂ) / slitRay).re = s / 2 := by
    norm_num [slitRay, Complex.div_re, Complex.normSq_apply]
  have hi : ((s : ℂ) / slitRay).im = -(s / 2) := by
    norm_num [slitRay, Complex.div_im, Complex.normSq_apply]
  constructor
  · have h := (Complex.continuous_re.tendsto _).comp hz
    rw [hr] at h
    simpa only [Function.comp_def, Complex.div_ofReal_re] using h
  · have h := (Complex.continuous_im.tendsto _).comp hz
    rw [hi] at h
    simpa only [Function.comp_def, Complex.div_ofReal_im] using h

/-- The wide-slit input for every fixed positive Prandtl parameter. -/
theorem wide_tail {p : ℝ} (hp : 0 < p) :
    WideTail (wide p) (Real.sqrt p / 2) := by
  refine tail_of_core (slitCore_limit hp) ?_
  intro t _
  exact wide_factor p t

/-! ## Real parameter differentiation at one -/

private theorem replace_derivative
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {x : 𝕜} {v w : E}
    (h : HasDerivAt f v x) (he : v = w) :
    HasDerivAt f w x := by
  rw [← he]
  exact h

/-- Rationalizing the difference quotient establishes the derivative
of the positive square root at the parameter used by `prime`. -/
private theorem sqrt_derivative_one :
    HasDerivAt Real.sqrt (1 / 2) 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hq : Tendsto (fun q : ℝ => q) (𝓝[≠] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto Real.sqrt (𝓝[≠] (1 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hq
  have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≠] 1) (𝓝 1) :=
    tendsto_const_nhds
  have hl := hc.div (hs.add hc) (by norm_num)
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hl
  refine hl.congr' ?_
  have hne : ∀ᶠ q : ℝ in 𝓝[≠] 1, q ≠ 1 :=
    self_mem_nhdsWithin
  filter_upwards [hne, hq.eventually (Ioi_mem_nhds zero_lt_one)]
    with q hq1 hq0
  have hp : 0 < q := hq0
  change 1 / (Real.sqrt q + 1) = slope Real.sqrt 1 q
  rw [slope_def_field, Real.sqrt_one,
    div_eq_div_iff (by positivity : Real.sqrt q + 1 ≠ 0)
      (sub_ne_zero.mpr hq1)]
  nlinarith only [Real.sq_sqrt hp.le]

private theorem argument_derivative (r : ℝ) :
    HasDerivAt (fun q : ℝ => r / Real.sqrt q) (-r / 2) 1 := by
  refine replace_derivative
    ((hasDerivAt_const (1 : ℝ) r).div sqrt_derivative_one
      (by simp)) ?_
  rw [Real.sqrt_one]
  ring

/-- For fixed width r the derivative of the exponent
-2(1+i)r/√q at q=1 is (1+i)r. -/
private theorem exponent_derivative (r : ℝ) :
    HasDerivAt (fun q : ℝ =>
      (-2 : ℂ) * (slitRay * ((r / Real.sqrt q : ℝ) : ℂ)))
      (slitRay * (r : ℂ)) 1 := by
  have hc : HasDerivAt (fun q : ℝ => ((r / Real.sqrt q : ℝ) : ℂ))
      ((-r / 2 : ℝ) : ℂ) 1 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      (argument_derivative r)
  refine replace_derivative
    ((hc.const_mul slitRay).const_mul (-2 : ℂ)) ?_
  norm_num [Complex.ofReal_div, Complex.ofReal_neg]
  ring

private theorem rayExp_derivative (r : ℝ) :
    HasDerivAt (fun q : ℝ => rayExp (r / Real.sqrt q))
      (slitRay * ((r : ℂ) * rayExp r)) 1 := by
  refine replace_derivative
    ((Complex.hasDerivAt_exp _).comp (1 : ℝ)
      (exponent_derivative r)) ?_
  simp only [Real.sqrt_one, div_one, rayExp]
  ring

private theorem expRatio_derivative {w : ℂ} (hw : 1 + w ≠ 0) :
    HasDerivAt expRatio (-2 / (1 + w) ^ 2) w := by
  have hc := hasDerivAt_const w (1 : ℂ)
  have hi := hasDerivAt_id' w
  have hn : HasDerivAt (fun z : ℂ => 1 - z) (0 - 1) w :=
    hc.sub hi
  have hd : HasDerivAt (fun z : ℂ => 1 + z) (0 + 1) w :=
    hc.add hi
  refine replace_derivative (hn.div hd hw) ?_
  ring

/-- The entire contribution from differentiating the hyperbolic
quotient, before multiplication by the reciprocal complex width. -/
private def ratioPr (r : ℝ) : ℂ :=
  (-2 / (1 + rayExp r) ^ 2) * (slitRay * ((r : ℂ) * rayExp r))

private theorem ratioPr_derivative {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun q : ℝ => expRatio (rayExp (r / Real.sqrt q)))
      (ratioPr r) 1 := by
  have hn : 1 + rayExp (r / Real.sqrt 1) ≠ 0 := by
    rw [Real.sqrt_one, div_one]
    exact denominator_ne hr
  have hd := (expRatio_derivative hn).comp (1 : ℝ) (rayExp_derivative r)
  refine replace_derivative hd ?_
  simp only [ratioPr, Real.sqrt_one, div_one]

private def slitCorePr (r : ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * expRatio (rayExp r) + ratioPr r

private theorem slitCore_derivative {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun q : ℝ => slitCore q r) (slitCorePr r) 1 := by
  have hs : HasDerivAt (fun q : ℝ => (Real.sqrt q : ℂ))
      ((1 / 2 : ℝ) : ℂ) 1 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      sqrt_derivative_one
  refine replace_derivative (hs.mul (ratioPr_derivative hr)) ?_
  simp only [slitCorePr, Real.sqrt_one, div_one, Complex.ofReal_one,
    one_mul]

private theorem wide_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun q : ℝ => wide q t)
      (slitCorePr (1 / t ^ 6) *
        (slitRay⁻¹ * ((t ^ 6 : ℝ) : ℂ))) 1 := by
  have hr : 0 < 1 / t ^ 6 := by positivity
  simp only [wide_factor]
  exact (slitCore_derivative hr).mul_const _

/-- Exact parameter derivative with the exponentially small term
retained. Here r is the dimensionless physical half-width. -/
theorem prime_wide_formula {t : ℝ} (ht : 0 < t) :
    let r := ((1 / t ^ 6 : ℝ) : ℂ)
    let u := 1 + I
    let e := Complex.exp (-2 * (u * r))
    prime wide t =
      (((1 / 2 : ℝ) : ℂ) * ((1 - e) / (1 + e)) +
        (-2 / (1 + e) ^ 2) * (u * (r * e))) *
          (u⁻¹ * ((t ^ 6 : ℝ) : ℂ)) :=
  (wide_derivative ht).deriv

/-- The derivative used in the model exists at every positive t. -/
theorem wide_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun q : ℝ => wide q t) (prime wide t) 1 := by
  have hd := wide_derivative ht
  unfold prime
  rw [hd.deriv]
  exact hd

/-! ## The differentiated wide-slit tail -/

private theorem ratioPr_limit :
    Tendsto ratioPr atTop (𝓝 0) := by
  have hd := ((complex_const 1).add rayExp_limit).pow 2
  have hf := (complex_const (-2)).div hd (by norm_num)
  have h := hf.mul (weighted_rayExp_limit.const_mul slitRay)
  simp only [mul_zero] at h
  exact h

private theorem slitCorePr_limit :
    Tendsto slitCorePr atTop (𝓝 (((1 / 2 : ℝ) : ℂ))) := by
  have h := (ratio_limit.const_mul ((1 / 2 : ℝ) : ℂ)).add
    ratioPr_limit
  rw [mul_one, add_zero] at h
  exact h

/-- Only the derivative of the square-root prefactor survives
in the normalized limit. -/
theorem prime_wide_tail :
    WideTail (prime wide) (1 / 4) := by
  rw [show (1 : ℝ) / 4 = (1 / 2 : ℝ) / 2 by norm_num]
  refine tail_of_core (s := 1 / 2) slitCorePr_limit ?_
  intro t ht
  exact (wide_derivative ht).deriv

/-! ## The punctured real difference quotient -/

private theorem prSlope_of_derivative {F : ℝ → ℂ} {j : ℂ}
    (hd : HasDerivAt F j 1) : PrSlope F j := by
  unfold PrSlope
  refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
  filter_upwards with q
  change (q - 1)⁻¹ • (F q - F 1) =
    (F q - F 1) / ((q - 1 : ℝ) : ℂ)
  rw [Algebra.smul_def]
  change (((q - 1)⁻¹ : ℝ) : ℂ) * (F q - F 1) =
    (F q - F 1) / ((q - 1 : ℝ) : ℂ)
  rw [Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

/-- The parameter slope at every positive reciprocal-width parameter. -/
theorem wide_prSlope_of_pos {t : ℝ} (ht : 0 < t) :
    PrSlope (fun q => wide q t) (prime wide t) :=
  prSlope_of_derivative (wide_hasDerivAt ht)

/-- The wide-slit slope in the precise form of
`SlitEscape.DerivativeData.thickSlope`. -/
theorem wide_prSlope :
    ∀ᶠ t in side, PrSlope (fun q => wide q t) (prime wide t) :=
  side_pos.mono fun _ ht => wide_prSlope_of_pos ht

end Thermoviscous.WideSlit
