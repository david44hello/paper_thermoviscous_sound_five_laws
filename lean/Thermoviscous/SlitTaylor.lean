-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Thermoviscous.SlitEscape
@[expose] public section
noncomputable section
namespace Thermoviscous.SlitTaylor

open Filter Thermoviscous.SlitEscape
open scoped Topology
open Complex (I)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-!
The narrow-slit analytical inputs for Remark 4.3.

The model boundary is the definition of `SlitEscape.slit`, with the
thermal argument divided by the positive square root of the Prandtl
number. The analytical starting point is the complex exponential series.

The proof retains an exact seventh-order remainder with a continuous
coefficient. The Prandtl derivative is calculated on the original
hyperbolic quotient before substituting the expansion.

The three conclusions are `narrow_taylor`, `prime_narrow_taylor` and
`narrow_prSlope`. No wide-slit estimate enters these results.


-/

private theorem side_pos : ∀ᶠ t in side, 0 < t :=
  self_mem_nhdsWithin

private theorem side_zero :
    Tendsto (fun t : ℝ => t) side (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem side_const (a : ℝ) :
    Tendsto (fun _ : ℝ => a) side (𝓝 a) :=
  tendsto_const_nhds

/-! ## The exponential series and its eighth-order tail -/

open Complex NormedSpace in
private theorem exp_sum (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ))
      (Complex.exp z) := by
  simpa only [exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp z

private def expTail (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / ((n + 8).factorial : ℂ)

/-- The tail after factoring out the eighth power is continuous at zero.
The absolute exponential series at one supplies a common majorant. -/
private theorem expTail_cont : ContinuousAt expTail 0 := by
  let f (z : ℂ) (n : ℕ) :=
    z ^ n / ((n + 8).factorial : ℂ)
  have hs : Summable (fun n : ℕ =>
      ‖(1 : ℂ) ^ (n + 8) / ((n + 8).factorial : ℂ)‖) :=
    ((hasSum_nat_add_iff' 8).mpr (exp_sum 1)).summable.norm
  change Tendsto (fun z : ℂ => ∑' n : ℕ, f z n) (𝓝 0)
    (𝓝 (∑' n : ℕ, f 0 n))
  refine tendsto_tsum_of_dominated_convergence
    (f := f) hs ?_ ?_
  · intro n
    have hi : Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) :=
      tendsto_id
    exact (hi.pow n).div_const ((n + 8).factorial : ℂ)
  · have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 :=
      (continuous_norm.tendsto (0 : ℂ)).eventually
        (Iio_mem_nhds (by simp))
    filter_upwards [hsmall] with z hz
    intro n
    simp only [f, one_pow, norm_div, norm_pow, norm_one]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    simpa only [one_pow] using
      pow_le_pow_left₀ (norm_nonneg z) hz.le n

private theorem expTail_neg_cont :
    ContinuousAt (fun z : ℂ => expTail (-z)) 0 := by
  have hn : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, neg_zero] using
      (tendsto_id : Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0)).neg
  change Tendsto (fun z : ℂ => expTail (-z)) (𝓝 0)
    (𝓝 (expTail (-0)))
  rw [neg_zero]
  exact expTail_cont.tendsto.comp hn

private theorem exp_split (z : ℂ) :
    Complex.exp z =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 +
        z ^ 5 / 120 + z ^ 6 / 720 + z ^ 7 / 5040 +
        z ^ 8 * expTail z := by
  have he := ((hasSum_nat_add_iff' 8).mpr (exp_sum z)).tsum_eq
  have ht : z ^ 8 * expTail z =
      Complex.exp z -
        ∑ n ∈ Finset.range 8, z ^ n / (n.factorial : ℂ) := by
    rw [expTail, ← tsum_mul_left, ← he]
    apply tsum_congr
    intro n
    rw [pow_add]
    ring
  have hp :
      (∑ n ∈ Finset.range 8, z ^ n / (n.factorial : ℂ)) =
        1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 +
          z ^ 5 / 120 + z ^ 6 / 720 + z ^ 7 / 5040 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [ht, hp]
  ring

/-! ## Exact division of the hyperbolic series -/

private def oddTail (z : ℂ) : ℂ :=
  (expTail z - expTail (-z)) / 2

private def evenTail (z : ℂ) : ℂ :=
  (expTail z + expTail (-z)) / 2

private theorem oddTail_cont : ContinuousAt oddTail 0 := by
  exact (expTail_cont.sub expTail_neg_cont).div_const 2

private theorem evenTail_cont : ContinuousAt evenTail 0 := by
  exact (expTail_cont.add expTail_neg_cont).div_const 2

private theorem sinh_split (z : ℂ) :
    Complex.sinh z =
      z + z ^ 3 / 6 + z ^ 5 / 120 + z ^ 7 / 5040 +
        z ^ 8 * oddTail z := by
  rw [Complex.sinh, exp_split z, exp_split (-z)]
  unfold oddTail
  ring

private theorem cosh_split (z : ℂ) :
    Complex.cosh z =
      1 + z ^ 2 / 2 + z ^ 4 / 24 + z ^ 6 / 720 +
        z ^ 8 * evenTail z := by
  rw [Complex.cosh, exp_split z, exp_split (-z)]
  unfold evenTail
  ring

private def slitCore (z : ℂ) : ℂ :=
  (Complex.sinh z / Complex.cosh z) / z

private def slitPoly (z : ℂ) : ℂ :=
  1 - z ^ 2 / 3 + 2 * z ^ 4 / 15 - 17 * z ^ 6 / 315

private theorem slitPoly_cont : ContinuousAt slitPoly 0 := by
  unfold slitPoly
  fun_prop

/-- The terms of degree eight and higher left by polynomial division,
after removing the common eighth power. -/
private def divisionTail (z : ℂ) : ℂ :=
  (17 / 315) * (1 / 2 + z ^ 2 / 24 + z ^ 4 / 720) -
    (2 / 15) * (1 / 24 + z ^ 2 / 720) + 1 / 2160

private theorem divisionTail_cont : ContinuousAt divisionTail 0 := by
  unfold divisionTail
  fun_prop

private def residual (z : ℂ) : ℂ :=
  oddTail z +
    z * (divisionTail z - evenTail z * slitPoly z)

private theorem residual_cont : ContinuousAt residual 0 := by
  exact oddTail_cont.add
    (continuousAt_id.mul
      (divisionTail_cont.sub (evenTail_cont.mul slitPoly_cont)))

/-- The cancellation is a polynomial identity after the two exponential
tails have been separated. It holds even at the origin. -/
private theorem sinh_factor (z : ℂ) :
    Complex.sinh z =
      z * Complex.cosh z * slitPoly z + z ^ 8 * residual z := by
  rw [sinh_split, cosh_split]
  unfold residual divisionTail slitPoly
  ring

private def slitRem (z : ℂ) : ℂ :=
  residual z / Complex.cosh z

private theorem slitRem_cont : ContinuousAt slitRem 0 := by
  exact residual_cont.div
    (Complex.hasDerivAt_cosh 0).continuousAt (by simp)

private theorem slitCore_eq {z : ℂ}
    (hz : z ≠ 0) (hc : Complex.cosh z ≠ 0) :
    slitCore z = slitPoly z + z ^ 7 * slitRem z := by
  rw [slitCore, sinh_factor, slitRem]
  field_simp [hz, hc]

/-! ## Restriction to the physical slit argument -/

private def ray (p t : ℝ) : ℂ :=
  (1 + I) * ((t / Real.sqrt p : ℝ) : ℂ)

private def direction (p : ℝ) : ℂ :=
  (1 + I) / (Real.sqrt p : ℂ)

private theorem ray_scale (p t : ℝ) :
    ray p t = (t : ℂ) * direction p := by
  rw [ray, direction, Complex.ofReal_div]
  ring

private theorem ray_lim (p : ℝ) :
    Tendsto (ray p) side (𝓝 0) := by
  have hr : Tendsto (fun t : ℝ => t / Real.sqrt p)
      side (𝓝 0) := by
    simpa only [zero_div] using side_zero.div_const (Real.sqrt p)
  have hz := (Complex.continuous_ofReal.tendsto 0).comp hr
  unfold ray
  simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero]
    using hz.const_mul (1 + I)

private theorem ray_regular {p : ℝ} (hp : 0 < p) :
    ∀ᶠ t in side, ray p t ≠ 0 ∧ Complex.cosh (ray p t) ≠ 0 := by
  have hc : Tendsto (fun t => Complex.cosh (ray p t))
      side (𝓝 1) := by
    simpa only [Function.comp_def, Complex.cosh_zero] using
      (Complex.hasDerivAt_cosh 0).continuousAt.tendsto.comp (ray_lim p)
  have hq : (1 + I : ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    norm_num at hh
  filter_upwards [side_pos, hc.eventually (isOpen_ne.mem_nhds one_ne_zero)]
    with t ht hct
  refine ⟨?_, hct⟩
  exact mul_ne_zero hq (Complex.ofReal_ne_zero.mpr
    (div_ne_zero ht.ne' (Real.sqrt_pos.mpr hp).ne'))

private def scaledSquare (p t : ℝ) : ℂ :=
  ((t ^ 2 / p : ℝ) : ℂ)

private theorem ray_powers {p : ℝ} (hp : 0 < p) (t : ℝ) :
    ray p t ^ 2 = 2 * I * scaledSquare p t ∧
    ray p t ^ 4 = -4 * scaledSquare p t ^ 2 ∧
    ray p t ^ 6 = -8 * I * scaledSquare p t ^ 3 := by
  have hq : (1 + I) ^ 2 = 2 * I := by
    apply Complex.ext <;>
      norm_num [pow_two, Complex.mul_re, Complex.mul_im]
  have hi : (2 * I) ^ 2 = -4 := by
    apply Complex.ext <;>
      norm_num [pow_two, Complex.mul_re, Complex.mul_im]
  have h2 : ray p t ^ 2 = 2 * I * scaledSquare p t := by
    rw [ray, scaledSquare, mul_pow, hq, ← Complex.ofReal_pow,
      div_pow, Real.sq_sqrt hp.le]
  have h4 : ray p t ^ 4 = -4 * scaledSquare p t ^ 2 := by
    rw [show ray p t ^ 4 = (ray p t ^ 2) ^ 2 by ring,
      h2, mul_pow, hi]
  refine ⟨h2, h4, ?_⟩
  rw [show ray p t ^ 6 = ray p t ^ 4 * ray p t ^ 2 by ring, h4, h2]
  ring

/-- The four real coefficients in the convention of `SlitEscape.Taylor`. -/
private def jetValue (x u y v t : ℝ) : ℂ :=
  ((x + u * t ^ 4 : ℝ) : ℂ) +
    ((y * t ^ 2 + v * t ^ 6 : ℝ) : ℂ) * I

private theorem slitPoly_ray {p : ℝ} (hp : 0 < p) (t : ℝ) :
    slitPoly (ray p t) =
      jetValue 1 (-8 / (15 * p ^ 2))
        (-2 / (3 * p)) (136 / (315 * p ^ 3)) t := by
  obtain ⟨h2, h4, h6⟩ := ray_powers hp t
  rw [slitPoly, h2, h4, h6, scaledSquare, jetValue]
  push_cast
  have hp' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp [hp']
  ring

/-! ## Recovering the separate real and imaginary limits -/

/-- A continuous coefficient of the seventh power suffices for both
limits. The real remainder retains three powers of t after division,
and the imaginary remainder retains one. -/
private theorem taylor_from_factor (p : ℝ)
    {F : ℝ → ℂ} {R : ℂ → ℂ} {x u y v : ℝ}
    (hR : ContinuousAt R 0)
    (hf : ∀ᶠ t in side,
      F t = jetValue x u y v t + ray p t ^ 7 * R (ray p t)) :
    Taylor F x u y v := by
  let B (t : ℝ) := direction p ^ 7 * R (ray p t)
  have hb : Tendsto B side (𝓝 (direction p ^ 7 * R 0)) :=
    (hR.tendsto.comp (ray_lim p)).const_mul (direction p ^ 7)
  have he : ∀ᶠ t in side,
      F t = jetValue x u y v t + ((t ^ 7 : ℝ) : ℂ) * B t := by
    filter_upwards [hf] with t ht
    rw [ht]
    dsimp only [B]
    rw [ray_scale p t, mul_pow, Complex.ofReal_pow]
    ring
  have hr := (Complex.continuous_re.tendsto _).comp hb
  have hi := (Complex.continuous_im.tendsto _).comp hb
  constructor
  · have hl := (side_const u).add ((side_zero.pow 3).mul hr)
    rw [zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul, add_zero] at hl
    refine hl.congr' ?_
    filter_upwards [side_pos, he] with t ht het
    change u + t ^ 3 * (B t).re = ((F t).re - x) / t ^ 4
    rw [het]
    simp only [jetValue, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp [ht.ne']
    ring
  · have hl := (side_const v).add (side_zero.mul hi)
    rw [zero_mul, add_zero] at hl
    refine hl.congr' ?_
    filter_upwards [side_pos, he] with t ht het
    change v + t * (B t).im =
      ((F t).im - y * t ^ 2) / t ^ 6
    rw [het]
    simp only [jetValue, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp [ht.ne']
    ring

/-- The narrow component of `SlitData p` for every positive p. -/
theorem narrow_taylor {p : ℝ} (hp : 0 < p) :
    Taylor (narrow p) 1 (-8 / (15 * p ^ 2))
      (-2 / (3 * p)) (136 / (315 * p ^ 3)) := by
  refine taylor_from_factor p slitRem_cont ?_
  filter_upwards [ray_regular hp] with t ht
  change slitCore (ray p t) = _
  rw [slitCore_eq ht.1 ht.2, slitPoly_ray hp t]

/-! ## The Prandtl derivative of the actual quotient -/

private theorem replace_derivative {f : ℝ → ℂ} {a b : ℂ}
    (h : HasDerivAt f a 1) (he : a = b) :
    HasDerivAt f b 1 := by
  rw [← he]
  exact h

private theorem ray_derivative (t : ℝ) :
    HasDerivAt (fun q : ℝ => ray q t) (-ray 1 t / 2) 1 := by
  have hs : HasDerivAt Real.sqrt (1 / 2) 1 := by
    simpa [one_div] using
      Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0)
  have hr : HasDerivAt (fun q : ℝ => t / Real.sqrt q)
      (-t / 2) 1 := by
    have he : -t / 2 =
        (0 * Real.sqrt 1 - t * (1 / 2)) / Real.sqrt 1 ^ 2 := by
      rw [Real.sqrt_one]
      ring
    rw [he]
    exact (hasDerivAt_const (1 : ℝ) t).div hs (by simp)
  have hc : HasDerivAt
      (fun q : ℝ => ((t / Real.sqrt q : ℝ) : ℂ))
      ((-t / 2 : ℝ) : ℂ) 1 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 1 hr
  refine replace_derivative (hc.const_mul (1 + I)) ?_
  rw [ray, Real.sqrt_one, div_one]
  push_cast
  ring

/-- At q = 1 the argument has derivative -z/2. Applying the quotient
rule twice gives this expression entirely in terms of the original
slit response and the argument. -/
private def prValue (z : ℂ) : ℂ :=
  (slitCore z - 1 + z ^ 2 * slitCore z ^ 2) / 2

private theorem narrow_derivative {t : ℝ}
    (hz : ray 1 t ≠ 0) (hc : Complex.cosh (ray 1 t) ≠ 0) :
    HasDerivAt (fun q : ℝ => narrow q t)
      (prValue (ray 1 t)) 1 := by
  have h := ((Complex.hasDerivAt_sinh (ray 1 t)).div
    (Complex.hasDerivAt_cosh (ray 1 t)) hc).div
      (hasDerivAt_id' (ray 1 t)) hz
  have hc' := h.comp (1 : ℝ) (ray_derivative t)
  change HasDerivAt (slitCore ∘ fun q => ray q t) _ _
  refine replace_derivative hc' ?_
  unfold prValue slitCore
  rw [Pi.div_apply]
  field_simp [hz, hc]
  ring

private theorem slope_of_derivative {F : ℝ → ℂ} {a : ℂ}
    (h : HasDerivAt F a 1) :
    PrSlope F (deriv F 1) := by
  unfold PrSlope
  rw [h.deriv]
  refine (hasDerivAt_iff_tendsto_slope.mp h).congr' ?_
  filter_upwards with q
  change (q - 1)⁻¹ • (F q - F 1) =
    (F q - F 1) / ((q - 1 : ℝ) : ℂ)
  rw [Algebra.smul_def]
  change (((q - 1)⁻¹ : ℝ) : ℂ) * (F q - F 1) =
    (F q - F 1) / ((q - 1 : ℝ) : ℂ)
  rw [Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

/-- The narrow difference-quotient component of `DerivativeData`. -/
theorem narrow_prSlope :
    ∀ᶠ t in side,
      PrSlope (fun q => narrow q t) (prime narrow t) := by
  filter_upwards [ray_regular (p := 1) zero_lt_one] with t ht
  exact slope_of_derivative (narrow_derivative ht.1 ht.2)

/-! ## Expansion of the Prandtl derivative -/

private def prPoly (z : ℂ) : ℂ :=
  z ^ 2 / 3 - 4 * z ^ 4 / 15 + 17 * z ^ 6 / 105

/-- The higher-degree terms in the square of the slit polynomial,
after removing the common sixth power. -/
private def squareTail (z : ℂ) : ℂ :=
  -34 / 315 +
    (2 / 15 - 17 * z ^ 2 / 315) *
      (-2 / 3 + z ^ 2 * (2 / 15 - 17 * z ^ 2 / 315))

private def prRem (z : ℂ) : ℂ :=
  (slitRem z +
    z ^ 2 * slitRem z * (2 * slitPoly z + z ^ 7 * slitRem z) +
    z * squareTail z) / 2

private theorem prRem_cont : ContinuousAt prRem 0 := by
  have h2 : ContinuousAt (fun z : ℂ => z ^ 2) 0 := by
    fun_prop
  have h7 : ContinuousAt (fun z : ℂ => z ^ 7) 0 := by
    fun_prop
  have hp : ContinuousAt (fun z : ℂ => 2 * slitPoly z) 0 := by
    unfold slitPoly
    fun_prop
  have hk : ContinuousAt (fun z : ℂ => z * squareTail z) 0 := by
    unfold squareTail
    fun_prop
  have hr := slitRem_cont
  have hm := (h2.mul hr).mul (hp.add (h7.mul hr))
  exact ((hr.add hm).add hk).div_const 2

/-- Exact substitution into the derivative formula. This step uses
continuity of the original remainder and requires no derivative of it. -/
private theorem prValue_eq {z : ℂ}
    (hz : z ≠ 0) (hc : Complex.cosh z ≠ 0) :
    prValue z = prPoly z + z ^ 7 * prRem z := by
  unfold prValue
  rw [slitCore_eq hz hc]
  unfold prPoly prRem squareTail slitPoly
  ring

private theorem prPoly_ray (t : ℝ) :
    prPoly (ray 1 t) =
      jetValue 0 (16 / 15) (2 / 3) (-408 / 315) t := by
  obtain ⟨h2, h4, h6⟩ := ray_powers (p := 1) zero_lt_one t
  rw [prPoly, h2, h4, h6, scaledSquare, jetValue]
  push_cast
  ring

/-- The narrow Taylor component of `DerivativeData`, with the
sixth-order imaginary coefficient in the original normalization. -/
theorem prime_narrow_taylor :
    Taylor (prime narrow) 0 (16 / 15) (2 / 3) (-408 / 315) := by
  refine taylor_from_factor 1 prRem_cont ?_
  filter_upwards [ray_regular (p := 1) zero_lt_one] with t ht
  change deriv (fun q : ℝ => narrow q t) 1 = _
  rw [(narrow_derivative ht.1 ht.2).deriv,
    prValue_eq ht.1 ht.2, prPoly_ray t]

end Thermoviscous.SlitTaylor
