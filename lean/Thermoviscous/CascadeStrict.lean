-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Global
public import Thermoviscous.DuctLaw
@[expose] public section
noncomputable section
namespace Thermoviscous.CascadeStrict

open MeasureTheory Set Filter

set_option maxHeartbeats 1200000

/-!
## Temperature coordinates and strict cascade comparisons

The sole additional analytical input is `ACSubstitution`, the generic
one-dimensional Lebesgue substitution theorem for increasing absolutely
continuous primitives, in its integrable-pullback formulation.

The primitive is specified by an integrable density and its indefinite
integral. Strict monotonicity gives injectivity. Absolute continuity gives
the null-set image property needed for the reverse integrability implication.

All coupling identities, inverse identities, rate optimizations, plateau
corrections and strict ceiling comparisons are deductions below.

The dimensional applications use `DuctLaw.Profile.channel_valid`, whose
inputs are the transverse equations, averaged continuity, regularity,
conduction sign and constant total energy flux of the original model.
-/

def ACSubstitution : Prop :=
  ∀ (a b : ℝ) (φ d w : ℝ → ℝ),
    a ≤ b →
    IntervalIntegrable d volume a b →
    (∀ s ∈ Icc a b, (∫ x in a..s, d x) = φ s - φ a) →
    StrictMonoOn φ (Icc a b) →
    IntervalIntegrable (fun x => w (φ x) * d x) volume a b →
    IntervalIntegrable w volume (φ a) (φ b) ∧
      (∫ x in a..b, w (φ x) * d x) =
        (∫ t in φ a..φ b, w t)

section Channel

variable {V : Type*} {r : Global.Baths} (p : Global.Channel V r)

/-! ### Optimization of the signed local rates

Here q is the signed entropy heat, k is the conducted heat and D is
the combined viscous and thermal loss. The acoustic derivative is
-q g - D. The optimization retains both signs of q.

The extrema below concern the scalar relaxation supplied by the
unscaled dissipation inequality. Physical membership in this relaxation
is proved separately from the dimensional equations.
-/

def engineRates (x : ℝ) : Set ℝ :=
  {z | ∃ q k D : ℝ,
    0 ≤ k ∧ p.attenuation x * |q| ≤ D ∧ 0 < k - q ∧
      z = (-q * p.gradient x - D) / (k - q)}

def refrigeratorRates (x : ℝ) : Set ℝ :=
  {z | ∃ q k D : ℝ,
    0 ≤ k ∧ p.attenuation x * |q| ≤ D ∧ 0 < q - k ∧
      z = (q * p.gradient x + D) / (q - k)}

theorem rate_extrema (x : ℝ)
    (hg : 0 ≤ p.gradient x) (hb : 0 ≤ p.attenuation x) :
    IsGreatest (engineRates p x) (p.gain x) ∧
    IsLeast (refrigeratorRates p x) (p.cost x) := by
  constructor
  · constructor
    · unfold Global.Channel.gain
      rcases le_total 0 (p.gradient x - p.attenuation x) with h | h
      · rw [max_eq_left h]
        refine ⟨-1, 0, p.attenuation x, le_rfl, ?_, ?_, ?_⟩ <;>
          simp
      · rw [max_eq_right h]
        refine ⟨0, 1, 0, zero_le_one, ?_, ?_, ?_⟩ <;>
          simp
    · rintro z ⟨q, k, D, hk, hl, hf, rfl⟩
      apply (div_le_iff₀ hf).2
      exact (Global.local_cascade_inequalities
        (d := -q * p.gradient x - D) hg hb hk hl rfl).1
  · constructor
    · unfold Global.Channel.cost
      refine ⟨1, 0, p.attenuation x, le_rfl, ?_, ?_, ?_⟩ <;>
        simp
    · rintro z ⟨q, k, D, hk, hl, hf, rfl⟩
      apply (le_div_iff₀ hf).2
      have h := (Global.local_cascade_inequalities
        (d := -q * p.gradient x - D) hg hb hk hl rfl).2
      unfold Global.Channel.cost
      linarith only [h]

/-! ### The finite H4 coupling and the temperature inverse -/

/-- The finite formula for H4 is used at positive gradient.
The real-valued extension at zero gradient has no physical significance.
The unscaled attenuation remains defined there. -/
def coupling (x : ℝ) : ℝ :=
  p.frequency * Real.sqrt ((p.sectionAt x).prandtl * (p.gamma - 1)) /
    ((p.sectionAt x).soundSpeed * |p.gradient x|)

theorem coupling_eq {x : ℝ} (hg : 0 < p.gradient x) :
    coupling p x = p.attenuation x / (2 * p.gradient x) := by
  unfold coupling Global.Channel.attenuation Global.Slice.rate
    Global.rottRate
  rw [abs_of_pos hg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem lowerCoupling_iff (m : ℝ) :
    p.LowerCoupling m ↔
      ∀ᵐ x ∂volume, x ∈ Ioc 0 p.length →
        0 < p.gradient x → m ≤ coupling p x := by
  unfold Global.Channel.LowerCoupling
  constructor
  · intro h
    filter_upwards [h] with x hx
    intro hi hg
    rw [coupling_eq p hg]
    exact hx hi hg
  · intro h
    filter_upwards [h] with x hx
    intro hi hg
    rw [← coupling_eq p hg]
    exact hx hi hg

/-- Positive derivative almost everywhere implies strict increase
on the entire closed physical interval. -/
theorem strict_of_derivative_pos
    (hd : ∀ᵐ x ∂volume, x ∈ Ioc 0 p.length →
      0 < p.temperatureDerivative x) :
    StrictMonoOn p.temperature (Icc 0 p.length) := by
  intro u hu v hv huv
  have hi : Integrable p.temperatureDerivative
      (volume.restrict (Ioc u v)) :=
    (Global.Interval.integrable_subinterval
      p.temperature_primitive.integrable hu.1 huv.le hv.2).1
  have hp : ∀ᵐ x ∂volume.restrict (Ioc u v),
      0 < p.temperatureDerivative x := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hd] with x hx
    intro hmem
    exact hx ⟨hu.1.trans_lt hmem.1, hmem.2.trans hv.2⟩
  have hn : ∀ᵐ x ∂volume.restrict (Ioc u v),
      0 ≤ p.temperatureDerivative x :=
    hp.mono fun _ hx => hx.le
  have hpos : 0 < ∫ x in Ioc u v, p.temperatureDerivative x := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
    have hf : ∀ᵐ x ∂volume.restrict (Ioc u v), False := by
      filter_upwards [hp, hz] with x hx hzero
      exact hx.ne' hzero
    have hnull : volume (Ioc u v) = 0 := by
      simpa using (ae_iff.mp hf)
    rw [Real.volume_Ioc] at hnull
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne' hnull
  have he := p.temperature_primitive.increment u v hu.1 huv.le hv.2
  rw [intervalIntegral.integral_of_le huv.le] at he
  rw [he] at hpos
  exact sub_pos.mp hpos

/-- Selection is confined to the physical interval, independently of
the continuation of the temperature outside that interval. -/
def position (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ x ∈ Icc 0 p.length, p.temperature x = t then
    Classical.choose h else 0

theorem position_spec {t : ℝ} (ht : t ∈ Icc r.cold r.hot) :
    position p t ∈ Icc 0 p.length ∧
    p.temperature (position p t) = t := by
  have hi : t ∈ Icc (p.temperature 0) (p.temperature p.length) := by
    rw [p.cold_temperature, p.hot_temperature]
    exact ht
  have hex : ∃ x ∈ Icc 0 p.length, p.temperature x = t :=
    intermediate_value_Icc p.length_nonneg
      p.temperature_primitive.continuous.continuousOn hi
  unfold position
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem temperature_mem
    (hs : StrictMonoOn p.temperature (Icc 0 p.length))
    {x : ℝ} (hx : x ∈ Icc 0 p.length) :
    p.temperature x ∈ Icc r.cold r.hot := by
  rw [← p.cold_temperature, ← p.hot_temperature]
  exact ⟨hs.monotoneOn ⟨le_rfl, p.length_nonneg⟩ hx hx.1,
    hs.monotoneOn hx ⟨p.length_nonneg, le_rfl⟩ hx.2⟩

theorem position_temperature
    (hs : StrictMonoOn p.temperature (Icc 0 p.length))
    {x : ℝ} (hx : x ∈ Icc 0 p.length) :
    position p (p.temperature x) = x := by
  have hi := position_spec p (temperature_mem p hs hx)
  exact hs.injOn hi.1 hx hi.2

theorem position_strict
    (hs : StrictMonoOn p.temperature (Icc 0 p.length)) :
    StrictMonoOn (position p) (Icc r.cold r.hot) := by
  intro u hu v hv huv
  have h₁ := position_spec p hu
  have h₂ := position_spec p hv
  by_contra h
  have he := hs.monotoneOn h₂.1 h₁.1 (le_of_not_gt h)
  rw [h₂.2, h₁.2] at he
  exact (not_le.mpr huv) he

def couplingAt (t : ℝ) : ℝ :=
  coupling p (position p t)

def gainDensity (t : ℝ) : ℝ :=
  max (1 - 2 * couplingAt p t) 0 / t

def costDensity (t : ℝ) : ℝ :=
  (1 + 2 * couplingAt p t) / t

/-! ### Identification of the two optimized integrands -/

private theorem clip_mul (s z : ℝ) (hz : 0 ≤ z) :
    max s 0 * z = max (s * z) 0 := by
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs, max_eq_left (mul_nonneg hs hz)]
  · rw [max_eq_right hs, zero_mul,
      max_eq_right (mul_nonpos_of_nonpos_of_nonneg hs hz)]

theorem rates_of_pos {x : ℝ} (hg : 0 < p.gradient x) :
    p.gain x = max (1 - 2 * coupling p x) 0 * p.gradient x ∧
    p.cost x = (1 + 2 * coupling p x) * p.gradient x := by
  have hden : 0 < 2 * p.gradient x := by positivity
  have he : 2 * coupling p x * p.gradient x = p.attenuation x := by
    calc
      _ = coupling p x * (2 * p.gradient x) := by ring
      _ = _ := by
        rw [coupling_eq p hg, div_mul_cancel₀ _ hden.ne']
  constructor
  · unfold Global.Channel.gain
    rw [clip_mul _ _ hg.le, sub_mul, one_mul, he]
  · unfold Global.Channel.cost
    rw [add_mul, one_mul, he]

theorem rates_of_zero {x : ℝ}
    (hz : p.temperatureDerivative x = 0)
    (hb : 0 ≤ p.attenuation x) :
    p.gain x = 0 ∧ p.cost x = p.attenuation x := by
  have hg : p.gradient x = 0 := by
    rw [Global.Channel.gradient, hz, zero_div]
  unfold Global.Channel.gain Global.Channel.cost
  rw [hg, zero_sub, max_eq_right (neg_nonpos.mpr hb), zero_add]
  exact ⟨rfl, rfl⟩

/-- Multiplication by d/d restricts the cost to the nonzero-derivative
set, using the real field's total division convention. -/
def movingCost (x : ℝ) : ℝ :=
  p.cost x * (p.temperatureDerivative x / p.temperatureDerivative x)

def stationaryCost (x : ℝ) : ℝ :=
  if p.temperatureDerivative x = 0 then p.attenuation x else 0

theorem stationaryCost_eq :
    stationaryCost p = fun x => p.cost x - movingCost p x := by
  funext x
  by_cases hz : p.temperatureDerivative x = 0
  · simp [stationaryCost, movingCost, Global.Channel.cost,
      Global.Channel.gradient, hz]
  · simp [stationaryCost, movingCost, hz]

theorem pullback_rates
    (hs : StrictMonoOn p.temperature (Icc 0 p.length))
    {x : ℝ} (hx : x ∈ Icc 0 p.length)
    (hd : 0 ≤ p.temperatureDerivative x)
    (hb : 0 ≤ p.attenuation x) :
    p.gain x =
        gainDensity p (p.temperature x) * p.temperatureDerivative x ∧
    movingCost p x =
        costDensity p (p.temperature x) * p.temperatureDerivative x := by
  simp only [gainDensity, costDensity, couplingAt,
    position_temperature p hs hx]
  rcases hd.eq_or_lt with hz | hp
  · have hzero := hz.symm
    rw [(rates_of_zero p hzero hb).1]
    simp [movingCost, hzero]
  · have hg : 0 < p.gradient x :=
      div_pos hp (p.temperature_pos x hx)
    have he (z : ℝ) :
        z / p.temperature x * p.temperatureDerivative x =
          z * p.gradient x := by
      rw [Global.Channel.gradient, div_mul_eq_mul_div, mul_div_assoc]
    have hm : movingCost p x = p.cost x := by
      simp [movingCost, div_self hp.ne']
    rw [hm, he, he]
    exact rates_of_pos p hg

/-! ### Transfer of integrability and equality of the exponents -/

private theorem transfer (S : ACSubstitution)
    (hs : StrictMonoOn p.temperature (Icc 0 p.length))
    (v w : ℝ → ℝ)
    (hv : IntervalIntegrable v volume 0 p.length)
    (he : ∀ᵐ x ∂volume, x ∈ Ioc 0 p.length →
      v x = w (p.temperature x) * p.temperatureDerivative x) :
    IntervalIntegrable w volume r.cold r.hot ∧
    (∫ x in (0 : ℝ)..p.length, v x) =
      (∫ t in r.cold..r.hot, w t) := by
  let u : ℝ → ℝ :=
    fun x => w (p.temperature x) * p.temperatureDerivative x
  have heq : v =ᵐ[volume.restrict (Ioc 0 p.length)] u := by
    change ∀ᵐ x ∂volume.restrict (Ioc 0 p.length), v x = u x
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact he
  have hu : IntervalIntegrable u volume 0 p.length := by
    constructor
    · have hi : Integrable v (volume.restrict (Ioc 0 p.length)) :=
        hv.1
      exact hi.congr heq
    · simp [Ioc_eq_empty_of_le p.length_nonneg]
  have h := S 0 p.length p.temperature p.temperatureDerivative w
    p.length_nonneg p.temperature_primitive.integrable
    (fun s hs' =>
      p.temperature_primitive.increment 0 s le_rfl hs'.1 hs'.2)
    hs hu
  rw [p.cold_temperature, p.hot_temperature] at h
  refine ⟨h.1, Eq.trans ?_ h.2⟩
  rw [intervalIntegral.integral_of_le p.length_nonneg,
    intervalIntegral.integral_of_le p.length_nonneg]
  exact integral_congr_ae heq

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem movingCost_integrable (h : p.Valid) :
    IntervalIntegrable (movingCost p) volume 0 p.length := by
  have hc : Integrable p.cost (volume.restrict (Ioc 0 p.length)) :=
    h.cost_integrable.1
  have hd : Integrable p.temperatureDerivative
      (volume.restrict (Ioc 0 p.length)) :=
    p.temperature_primitive.integrable.1
  have hm : AEStronglyMeasurable (movingCost p)
      (volume.restrict (Ioc 0 p.length)) :=
    (hc.aemeasurable.mul
      (hd.aemeasurable.div hd.aemeasurable)).aestronglyMeasurable
  constructor
  · apply hc.norm.mono' hm
    filter_upwards with x
    change ‖movingCost p x‖ ≤ ‖p.cost x‖
    by_cases hz : p.temperatureDerivative x = 0
    · simp [movingCost, hz]
    · simp [movingCost, div_self hz]
  · simp [Ioc_eq_empty_of_le p.length_nonneg]

/-- Strict increase alone permits a positive-measure stationary set.
The engine rate vanishes there. The refrigerator retains precisely
the unscaled material attenuation on that set. -/
theorem strict_coordinate_substitution
    (S : ACSubstitution) (h : p.Valid)
    (hs : StrictMonoOn p.temperature (Icc 0 p.length)) :
    IntervalIntegrable (gainDensity p) volume r.cold r.hot ∧
    IntervalIntegrable (costDensity p) volume r.cold r.hot ∧
    IntervalIntegrable (stationaryCost p) volume 0 p.length ∧
    p.gainIntegral = (∫ t in r.cold..r.hot, gainDensity p t) ∧
    p.costIntegral =
      (∫ t in r.cold..r.hot, costDensity p t) +
      (∫ x in (0 : ℝ)..p.length, stationaryCost p x) := by
  have hp :
      ∀ᵐ x ∂volume, x ∈ Ioc 0 p.length →
        p.gain x =
          gainDensity p (p.temperature x) * p.temperatureDerivative x ∧
        movingCost p x =
          costDensity p (p.temperature x) * p.temperatureDerivative x := by
    filter_upwards [p.monotone_gradient, h.attenuation_nonneg]
      with x hd hb
    intro hx
    exact pullback_rates p hs ⟨hx.1.le, hx.2⟩ (hd hx) (hb hx)
  have hm := movingCost_integrable p h
  obtain ⟨ig, eg⟩ := transfer p S hs p.gain (gainDensity p)
    h.gain_integrable (hp.mono fun _ hx hi => (hx hi).1)
  obtain ⟨ic, ec⟩ := transfer p S hs (movingCost p) (costDensity p)
    hm (hp.mono fun _ hx hi => (hx hi).2)
  have hz :
      (∫ x in (0 : ℝ)..p.length, stationaryCost p x) =
        p.costIntegral -
          (∫ x in (0 : ℝ)..p.length, movingCost p x) := by
    rw [stationaryCost_eq p]
    exact intervalIntegral.integral_sub h.cost_integrable hm
  refine ⟨ig, ic, ?_, eg, ?_⟩
  · rw [stationaryCost_eq p]
    exact h.cost_integrable.sub hm
  · rw [← ec, hz]
    ring

/-- Both changes of variables in the manuscript, including the
integrability of the two temperature-coordinate densities. -/
theorem temperature_substitution
    (S : ACSubstitution) (h : p.Valid)
    (hd : ∀ᵐ x ∂volume, x ∈ Ioc 0 p.length →
      0 < p.temperatureDerivative x) :
    IntervalIntegrable (gainDensity p) volume r.cold r.hot ∧
    IntervalIntegrable (costDensity p) volume r.cold r.hot ∧
    p.gainIntegral =
      (∫ t in r.cold..r.hot, max (1 - 2 * couplingAt p t) 0 / t) ∧
    p.costIntegral =
      (∫ t in r.cold..r.hot, (1 + 2 * couplingAt p t) / t) := by
  obtain ⟨ig, ic, _, eg, ec⟩ :=
    strict_coordinate_substitution p S h (strict_of_derivative_pos p hd)
  have hz : (∫ x in (0 : ℝ)..p.length, stationaryCost p x) = 0 := by
    have he : stationaryCost p =ᵐ[volume.restrict (Ioc 0 p.length)]
        (fun _ => (0 : ℝ)) := by
      change ∀ᵐ x ∂volume.restrict (Ioc 0 p.length),
        stationaryCost p x = 0
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hd] with x hx
      intro hi
      simp [stationaryCost, (hx hi).ne']
    rw [intervalIntegral.integral_of_le p.length_nonneg,
      integral_congr_ae he, integral_zero]
  rw [hz, add_zero] at ec
  exact ⟨ig, ic, eg, ec⟩

/-- At and above the engine cutoff the original axial gain integral
is zero, even in the presence of arbitrary temperature plateaus. -/
theorem engine_cutoff (h : p.Valid) {m : ℝ}
    (hm : p.LowerCoupling m) (ha : 1 ≤ 2 * m) :
    p.gainIntegral = 0 ∧
    (0 < p.F p.length → p.engineEfficiency ≤ 0) := by
  have hh : p.LowerCoupling (1 / 2) := by
    unfold Global.Channel.LowerCoupling at hm ⊢
    filter_upwards [hm] with x hx
    intro hi hg
    exact (show (1 : ℝ) / 2 ≤ m by linarith only [ha]).trans
      (hx hi hg)
  have hu := h.gainIntegral_upper hh (by norm_num)
  rw [show 1 - 2 * ((1 : ℝ) / 2) = 0 by norm_num, zero_mul] at hu
  have he := le_antisymm hu p.gainIntegral_nonneg
  refine ⟨he, fun hf => ?_⟩
  simpa only [he, neg_zero, Real.exp_zero, sub_self] using
    h.engine_integral_ceiling hf

end Channel

/-! ### Strict tangents and the two different real powers -/

private theorem strict_exp_zero {x : ℝ} (hx : x ≠ 0) :
    x + 1 < Real.exp x := by
  have hn : Real.exp (x / 2) - 1 ≠ 0 := by
    intro h
    have he := congrArg Real.log (sub_eq_zero.mp h)
    rw [Real.log_exp, Real.log_one] at he
    exact hx (by linarith only [he])
  have hs := sq_pos_of_ne_zero hn
  rw [sub_sq, pow_two (Real.exp (x / 2)), ← Real.exp_add,
    show x / 2 + x / 2 = x by ring] at hs
  linarith only [hs, Real.add_one_le_exp (x / 2)]

private theorem exp_tangent {x y : ℝ} (hne : x ≠ y) :
    Real.exp y * (x - y + 1) < Real.exp x := by
  have h := mul_lt_mul_of_pos_left
    (strict_exp_zero (sub_ne_zero.mpr hne)) (Real.exp_pos y)
  rw [← Real.exp_add, show y + (x - y) = x by ring] at h
  exact h

theorem power_chord {t a : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (ha : 0 < a) (ha1 : a < 1) :
    t ^ a < 1 - a + a * t := by
  have hl := Real.log_neg ht ht1
  have hn₀ : 0 ≠ Real.log t * a :=
    (mul_neg_of_neg_of_pos hl ha).ne'
  have hn₁ : Real.log t ≠ Real.log t * a := by
    apply ne_of_lt
    linarith only [mul_neg_of_neg_of_pos hl (sub_pos.mpr ha1)]
  have h₀ := exp_tangent hn₀
  have h₁ := exp_tangent hn₁
  rw [Real.exp_zero] at h₀
  rw [Real.exp_log ht] at h₁
  rw [Real.rpow_def_of_pos ht]
  linarith only [mul_lt_mul_of_pos_left h₀ (sub_pos.mpr ha1),
    mul_lt_mul_of_pos_left h₁ ha]

/-- The refrigerator exponent is 1+a and a has no upper cutoff. -/
theorem refrigerator_power_tangent {z a : ℝ}
    (hz : 1 < z) (ha : 0 < a) :
    (1 + a) * (z - 1) < z ^ (1 + a) - 1 := by
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hl := Real.log_pos hz
  have hn : Real.log z * (1 + a) ≠ Real.log z := by
    apply ne_of_gt
    linarith only [mul_pos hl ha]
  have h₀ := exp_tangent hl.ne
  have h₁ := exp_tangent hn
  rw [Real.exp_zero, Real.exp_log hz0] at h₀
  rw [Real.exp_log hz0] at h₁
  rw [Real.rpow_def_of_pos hz0]
  linarith only [h₁, mul_lt_mul_of_pos_left h₀ ha]

section Comparisons

variable (r : Global.Baths)

/-- The engine power envelope also lies strictly above the local
Carnot fraction at every nondegenerate finite bath ratio. -/
theorem local_lt_engine_cascade {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) :
    1 - a < (1 - r.ratio ^ (1 - a)) / r.etaC := by
  have h := power_chord r.ratio_pos r.ratio_lt_one
    (sub_pos.mpr ha1) (show 1 - a < 1 by linarith only [ha])
  apply (lt_div_iff₀ r.etaC_pos).2
  unfold Global.Baths.etaC
  linarith only [h]

theorem engine_strict {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (1 - r.ratio ^ (1 - a)) / r.etaC <
      Global.engineCeiling r a := by
  have hd : 0 < 1 - r.etaC * a := by
    unfold Global.Baths.etaC
    linarith only [ha1, mul_pos r.ratio_pos ha]
  have hp : 0 < r.ratio ^ (1 - a) := by
    rw [Real.rpow_def_of_pos r.ratio_pos]
    exact Real.exp_pos _
  have he : r.ratio ^ (1 - a) * r.ratio ^ a = r.ratio := by
    rw [Real.rpow_def_of_pos r.ratio_pos,
      Real.rpow_def_of_pos r.ratio_pos, ← Real.exp_add,
      show Real.log r.ratio * (1 - a) + Real.log r.ratio * a =
        Real.log r.ratio by ring,
      Real.exp_log r.ratio_pos]
  have h := mul_lt_mul_of_pos_left
    (power_chord r.ratio_pos r.ratio_lt_one ha ha1) hp
  unfold Global.engineCeiling
  apply (div_lt_div_iff₀ r.etaC_pos hd).2
  unfold Global.Baths.etaC
  linarith only [he, h]

private theorem cop_cancel :
    (r.hot / r.cold - 1) * r.copC = 1 := by
  unfold Global.Baths.copC
  field_simp [r.cold_pos.ne', (sub_pos.mpr r.cold_lt_hot).ne']

theorem refrigerator_strict {a : ℝ} (ha : 0 < a) :
    (1 / ((r.hot / r.cold) ^ (1 + a) - 1)) / r.copC <
      Global.refrigeratorCeiling a := by
  have hz : 1 < r.hot / r.cold :=
    (one_lt_div r.cold_pos).2 r.cold_lt_hot
  have hp : 0 < 1 + a := by positivity
  have ht := refrigerator_power_tangent hz ha
  have hd := (mul_pos hp (sub_pos.mpr hz)).trans ht
  have hs := mul_lt_mul_of_pos_right ht r.copC_pos
  rw [mul_assoc, cop_cancel r, mul_one] at hs
  unfold Global.refrigeratorCeiling
  rw [div_div, div_lt_div_iff₀ (mul_pos hd r.copC_pos) hp]
  simpa only [one_mul] using hs

theorem zero_loss_equalities :
    (1 - r.ratio ^ (1 - (0 : ℝ))) / r.etaC =
      Global.engineCeiling r 0 ∧
    (1 / ((r.hot / r.cold) ^ (1 + (0 : ℝ)) - 1)) / r.copC =
      Global.refrigeratorCeiling 0 := by
  constructor
  · rw [sub_zero, Real.rpow_one]
    change r.etaC / r.etaC = _
    rw [div_self r.etaC_pos.ne']
    simp [Global.engineCeiling]
  · rw [add_zero, Real.rpow_one, div_div, cop_cancel r]
    simp [Global.refrigeratorCeiling]

theorem engine_threshold_equalities :
    (1 - r.ratio ^ (1 - (1 : ℝ))) / r.etaC = 0 ∧
    Global.engineCeiling r 1 = 0 := by
  simp [Global.engineCeiling]

end Comparisons

/-! ### Application to dimensional Rott profiles -/

section Duct

variable {Y V : Type*} [MeasurableSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [InnerProductSpace ℝ V]
  {r : Global.Baths} {d : DuctLaw.Profile Y V}

/-- The dimensional coupling retains the local material coefficients
and the derivative at the inverse image of the temperature. -/
theorem duct_coupling (b : d.Boundary r)
    {t : ℝ} (ht : t ∈ Icc r.cold r.hot) :
    let x := position (d.channel b) t
    couplingAt (d.channel b) t =
      d.gas.ω *
        Real.sqrt ((d.station x).μ * d.gas.cp / (d.station x).κ *
          (d.gas.gamma - 1)) /
        (Real.sqrt ((d.gas.gamma - 1) * d.gas.cp * t) *
          |deriv d.temperature x / t|) := by
  intro x
  have he : d.temperature x = t :=
    (position_spec (d.channel b) ht).2
  change d.gas.ω *
      Real.sqrt ((d.station x).μ * d.gas.cp / (d.station x).κ *
        (d.gas.gamma - 1)) /
      (Real.sqrt ((d.gas.gamma - 1) * d.gas.cp * d.temperature x) *
        |deriv d.temperature x / d.temperature x|) = _
  rw [he]

/-- The actual logarithmic flux slopes belong to the optimized sets
where their respective fluxes are positive. The loss bound comes
from the transverse velocity test, including at zero derivative. -/
theorem duct_rate_optimization (b : d.Boundary r) (h : d.Model) :
    let p := d.channel b
    ∀ᵐ x ∂volume, x ∈ Ioc 0 d.length →
      IsGreatest (engineRates p x) (p.gain x) ∧
      IsLeast (refrigeratorRates p x) (p.cost x) ∧
      (0 < p.F x → deriv d.power x / p.F x ∈ engineRates p x) ∧
      (0 < p.G x → -deriv d.power x / p.G x ∈ refrigeratorRates p x) := by
  intro p
  have hv : p.Valid := DuctLaw.Profile.channel_valid b h
  filter_upwards [hv.transverse, hv.enthalpy_flux, hv.acoustic_balance,
    p.gradient_nonneg] with x hs he hd hg
  intro hx
  have ht := hs hx
  have hl := ht.unscaled_loss p.frequency_pos
  have hp : deriv d.power x =
      -(p.sectionAt x).entropyHeat * p.gradient x -
        (p.sectionAt x).dissipation := hd hx
  obtain ⟨hmax, hmin⟩ := rate_extrema p x
    (hg hx) (ht.rate_nonneg p.frequency_pos)
  have hF : p.F x =
      (p.sectionAt x).conductionHeat - (p.sectionAt x).entropyHeat := by
    unfold Global.Channel.F
    linarith only [he hx]
  have hG : p.G x =
      (p.sectionAt x).entropyHeat - (p.sectionAt x).conductionHeat := by
    unfold Global.Channel.G
    linarith only [he hx]
  refine ⟨hmax, hmin, ?_, ?_⟩
  · intro hf
    rw [hF] at hf ⊢
    refine ⟨(p.sectionAt x).entropyHeat,
      (p.sectionAt x).conductionHeat, (p.sectionAt x).dissipation,
      ht.conduction_nonneg, hl, hf, ?_⟩
    rw [hp]
  · intro hf
    rw [hG] at hf ⊢
    refine ⟨(p.sectionAt x).entropyHeat,
      (p.sectionAt x).conductionHeat, (p.sectionAt x).dissipation,
      ht.conduction_nonneg, hl, hf, ?_⟩
    rw [hp]
    ring

theorem duct_temperature_ceilings
    (S : ACSubstitution) (b : d.Boundary r) (h : d.Model)
    (hd : ∀ᵐ x ∂volume, x ∈ Ioc 0 d.length →
      0 < deriv d.temperature x) :
    let p := d.channel b
    (0 < p.F d.length →
      p.engineEfficiency ≤
        1 - Real.exp (-(∫ t in r.cold..r.hot,
          max (1 - 2 * couplingAt p t) 0 / t))) ∧
    (0 < p.G 0 →
      p.refrigeratorCOP ≤
        1 / (Real.exp (∫ t in r.cold..r.hot,
          (1 + 2 * couplingAt p t) / t) - 1)) := by
  intro p
  have hv : p.Valid := DuctLaw.Profile.channel_valid b h
  obtain ⟨_, _, eg, ec⟩ := temperature_substitution p S hv hd
  constructor
  · intro hh
    have he := hv.engine_integral_ceiling hh
    rw [eg] at he
    exact he
  · intro hc
    have he := hv.refrigerator_integral_ceiling hc
    rw [ec] at he
    exact he

/-- Strict comparison with the leading global Clausius ceilings
at the Case B value of tortuosity, τ = 1.

The hypotheses on m are the finite H4 lower bound and its positivity.
Only the engine comparison requires 2m < 1. Neither comparison uses
the substitution theorem or excludes temperature plateaus. -/
theorem duct_strict_comparisons
    (b : d.Boundary r) (h : d.Model) {m : ℝ}
    (hm : (d.channel b).LowerCoupling m) (hm0 : 0 < m) :
    let p := d.channel b
    (2 * m < 1 →
      (1 - Real.exp (-p.gainIntegral)) / r.etaC <
        Global.engineCeiling r (Global.globalLoss m 1) ∧
      (0 < p.F d.length →
        p.engineEfficiency / r.etaC <
          Global.engineCeiling r (Global.globalLoss m 1))) ∧
    (1 / (Real.exp p.costIntegral - 1)) / r.copC <
      Global.refrigeratorCeiling (Global.globalLoss m 1) ∧
    (0 < p.G 0 →
      p.refrigeratorCOP / r.copC <
        Global.refrigeratorCeiling (Global.globalLoss m 1)) := by
  intro p
  have hv : p.Valid := DuctLaw.Profile.channel_valid b h
  have ha : 0 < 2 * m := by positivity
  have he : Global.globalLoss m 1 = 2 * m := by
    simp [Global.globalLoss]
  rw [he]
  constructor
  · intro ha1
    have hi :
        (1 - Real.exp (-p.gainIntegral)) / r.etaC <
          Global.engineCeiling r (2 * m) :=
      lt_of_le_of_lt
        (div_le_div_of_nonneg_right
          (hv.engine_exponential_ceiling hm ha1.le) r.etaC_pos.le)
        (engine_strict r ha ha1)
    refine ⟨hi, fun hh => ?_⟩
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right
        (hv.engine_integral_ceiling hh) r.etaC_pos.le) hi
  · have hi :
        (1 / (Real.exp p.costIntegral - 1)) / r.copC <
          Global.refrigeratorCeiling (2 * m) :=
      lt_of_le_of_lt
        (div_le_div_of_nonneg_right
          (hv.refrigerator_exponential_ceiling hm hm0.le) r.copC_pos.le)
        (refrigerator_strict r ha)
    refine ⟨hi, fun hc => ?_⟩
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right
        (hv.refrigerator_integral_ceiling hc) r.copC_pos.le) hi

end Duct

end Thermoviscous.CascadeStrict
