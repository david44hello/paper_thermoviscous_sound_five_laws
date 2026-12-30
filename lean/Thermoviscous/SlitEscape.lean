-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Rott
@[expose] public section
noncomputable section
namespace Thermoviscous.SlitEscape

open Filter Thermoviscous.Rott
open scoped Topology ComplexConjugate

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-!
Remark 4.3, the scale-separated parallel two-slit construction.

The external analytical boundary is `Inputs`. Its hypotheses concern
only individual slit transfer functions and, at Pr = 1, their individual
Prandtl derivatives. The narrow-slit imaginary expansion is retained
through degree six to determine the sign of the surviving dissipation.

The model boundary is the area-weighted Rott response, the printed
continuation at Pr = 1, and the fixed-pressure power and drive equations
in `Rott.Element`. The continuation is also verified by punctured limits.

The argument concerns the dimensionless channel model. Geometric
realization in a simultaneous long-wavelength and small-amplitude limit
is outside this calculation.

-/

abbrev side : Filter ℝ := 𝓝[>] (0 : ℝ)

private theorem tpos : ∀ᶠ t in side, 0 < t :=
  self_mem_nhdsWithin

private theorem tlim : Tendsto (fun t : ℝ => t) side (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem tsq : Tendsto (fun t : ℝ => t ^ 2) side (𝓝 0) := by
  simpa using tlim.pow 2

private theorem rc (a : ℝ) :
    Tendsto (fun _ : ℝ => a) side (𝓝 a) :=
  tendsto_const_nhds

private theorem recover {f : ℝ → ℝ} {a b : ℝ}
    (h : Tendsto (fun t => (f t - a) / t ^ 2) side (𝓝 b)) :
    Tendsto f side (𝓝 a) := by
  have hl := (rc a).add (tsq.mul h)
  rw [zero_mul, add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [tpos] with t ht
  field_simp [ht.ne']; ring

private theorem scaled_pos {f : ℝ → ℝ} {a : ℝ} (n : ℕ)
    (h : Tendsto (fun t => f t / t ^ n) side (𝓝 a)) (ha : 0 < a) :
    ∀ᶠ t in side, 0 < f t := by
  filter_upwards [tpos, h.eventually (Ioi_mem_nhds ha)] with t ht hf
  have he : 0 < f t / t ^ n := hf
  simpa only [zero_mul] using (lt_div_iff₀ (pow_pos ht n)).mp he

/-! ## A small calculus of fourth-order remainders -/

/-- A finite limit of the normalized fourth-order remainder. -/
def Quartic (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ b : ℝ, Tendsto (fun t => (f t - a) / t ^ 4) side (𝓝 b)

namespace Quartic

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem small (h : Quartic f a) :
    Tendsto (fun t => (f t - a) / t ^ 2) side (𝓝 0) := by
  obtain ⟨u, hu⟩ := h
  have hl := tsq.mul hu
  rw [zero_mul] at hl
  refine hl.congr' ?_
  filter_upwards [tpos] with t ht
  field_simp [ht.ne']

theorem lim (h : Quartic f a) : Tendsto f side (𝓝 a) :=
  recover h.small

theorem bound (h : Quartic f a) :
    Asymptotics.IsBigO side (fun t => f t - a) (fun t => t ^ 4) := by
  obtain ⟨u, hu⟩ := h
  refine Asymptotics.IsBigO.of_bound (‖u‖ + 1) ?_
  filter_upwards [tpos, (tendsto_order.1 hu.norm).2 _ (lt_add_one _)]
    with t ht hb
  change ‖(f t - a) / t ^ 4‖ < ‖u‖ + 1 at hb
  rw [norm_div] at hb
  exact ((div_lt_iff₀ (norm_pos_iff.mpr (pow_ne_zero 4 ht.ne'))).mp hb).le

theorem congr (h : Quartic f a)
    (he : ∀ᶠ t in side, f t = g t) (hab : a = b) : Quartic g b := by
  subst b
  obtain ⟨u, hu⟩ := h
  refine ⟨u, hu.congr' ?_⟩
  filter_upwards [he] with t ht
  rw [ht]

theorem const (a : ℝ) : Quartic (fun _ => a) a := by
  refine ⟨0, ?_⟩
  simpa only [sub_self, zero_div] using rc 0

theorem fourth : Quartic (fun t => t ^ 4) 0 := by
  refine ⟨1, (rc 1).congr' ?_⟩
  filter_upwards [tpos] with t ht
  rw [sub_zero, div_self (pow_ne_zero 4 ht.ne')]

theorem add (hf : Quartic f a) (hg : Quartic g b) :
    Quartic (fun t => f t + g t) (a + b) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  refine ⟨u + v, (hu.add hv).congr' ?_⟩
  filter_upwards with t
  ring

theorem sub (hf : Quartic f a) (hg : Quartic g b) :
    Quartic (fun t => f t - g t) (a - b) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  refine ⟨u - v, (hu.sub hv).congr' ?_⟩
  filter_upwards with t
  ring

theorem mul (hf : Quartic f a) (hg : Quartic g b) :
    Quartic (fun t => f t * g t) (a * b) := by
  have hgl := hg.lim
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  refine ⟨u * b + a * v, ((hu.mul hgl).add (hv.const_mul a)).congr' ?_⟩
  filter_upwards with t
  ring

theorem div (hf : Quartic f a) (hg : Quartic g b) (hb : b ≠ 0) :
    Quartic (fun t => f t / g t) (a / b) := by
  have hgl := hg.lim
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  have hl := ((hu.mul_const b).sub (hv.mul_const a)).div
    (hgl.mul_const b) (mul_ne_zero hb hb)
  refine ⟨(u * b - v * a) / (b * b), hl.congr' ?_⟩
  filter_upwards [tpos, hgl.eventually (isOpen_ne.mem_nhds hb)]
    with t ht hgt
  have hn : g t ≠ 0 := hgt
  change ((f t - a) / t ^ 4 * b - (g t - b) / t ^ 4 * a) /
    (g t * b) = (f t / g t - a / b) / t ^ 4
  field_simp [ht.ne', hb, hn]; ring

end Quartic

/-! ## Separate analytical inputs and the parallel response -/

/-- `p` divides the thermal frequency, hence divides the slit argument
by its positive square root. The hyperbolic quotient is tanh(z)/z. -/
def slit (p r : ℝ) : ℂ :=
  let z := (1 + Complex.I) * ((r / Real.sqrt p : ℝ) : ℂ)
  (Complex.sinh z / Complex.cosh z) / z

def narrow (p t : ℝ) : ℂ := slit p t
def wide (p t : ℝ) : ℂ := slit p (1 / t ^ 6)

def mix (a b : ℝ) (F J : ℝ → ℂ) (t : ℝ) : ℂ :=
  (a : ℂ) * F t + (b : ℂ) * J t

def response (a b p : ℝ) : ℝ → ℂ :=
  mix a b (narrow p) (wide p)

def prime (F : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (fun q : ℝ => F q t) 1

def tangent (a b : ℝ) : ℝ → ℂ :=
  mix a b (prime narrow) (prime wide)

/-- Ordinary separate real and imaginary Taylor remainders. -/
structure Taylor (F : ℝ → ℂ) (x x₄ y y₆ : ℝ) : Prop where
  re : Tendsto (fun t => ((F t).re - x) / t ^ 4) side (𝓝 x₄)
  im : Tendsto (fun t => ((F t).im - y * t ^ 2) / t ^ 6) side (𝓝 y₆)

/-- Leading wide-slit expansion in the reciprocal width. -/
structure WideTail (F : ℝ → ℂ) (c : ℝ) : Prop where
  re : Tendsto (fun t => (F t).re / t ^ 6) side (𝓝 c)
  im : Tendsto (fun t => (F t).im / t ^ 6) side (𝓝 (-c))

/-- The derivative hypothesis is expressed by its actual difference quotient. -/
def PrSlope (F : ℝ → ℂ) (j : ℂ) : Prop :=
  Tendsto (fun q : ℝ => (F q - F 1) / ((q - 1 : ℝ) : ℂ))
    (𝓝[≠] (1 : ℝ)) (𝓝 j)

structure SlitData (p : ℝ) : Prop where
  thin : Taylor (narrow p) 1 (-8 / (15 * p ^ 2))
    (-2 / (3 * p)) (136 / (315 * p ^ 3))
  thick : WideTail (wide p) (Real.sqrt p / 2)

structure DerivativeData : Prop where
  thin : Taylor (prime narrow) 0 (16 / 15) (2 / 3) (-408 / 315)
  thick : WideTail (prime wide) (1 / 4)
  thinSlope : ∀ᶠ t in side,
    PrSlope (fun q => narrow q t) (prime narrow t)
  thickSlope : ∀ᶠ t in side,
    PrSlope (fun q => wide q t) (prime wide t)

/-- The entire external analytic input, with no averaged coefficient data. -/
structure Inputs (p : ℝ) : Prop where
  thermal : SlitData 1
  viscous : SlitData p
  atOne : p = 1 → DerivativeData

theorem WideTail.expand {F : ℝ → ℂ} {c : ℝ} (h : WideTail F c) :
    Taylor F 0 0 0 (-c) := by
  constructor
  · have hl := tsq.mul h.re
    rw [zero_mul] at hl
    refine hl.congr' ?_
    filter_upwards [tpos] with t ht
    field_simp [ht.ne']; ring
  · simpa only [zero_mul, sub_zero] using h.im

theorem Taylor.combine {F J : ℝ → ℂ} {x u y v X U Y V : ℝ}
    (hf : Taylor F x u y v) (hj : Taylor J X U Y V) (a b : ℝ) :
    Taylor (mix a b F J) (a * x + b * X) (a * u + b * U)
      (a * y + b * Y) (a * v + b * V) := by
  constructor
  · refine ((hf.re.const_mul a).add (hj.re.const_mul b)).congr' ?_
    filter_upwards with t
    simp only [mix, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  · refine ((hf.im.const_mul a).add (hj.im.const_mul b)).congr' ?_
    filter_upwards with t
    simp only [mix, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    ring

def lead (a p : ℝ) : ℝ := a * (-2 / (3 * p))

def sixth (a b p : ℝ) : ℝ :=
  a * (136 / (315 * p ^ 3)) + b * (-(Real.sqrt p / 2))

theorem SlitData.mean {p : ℝ} (h : SlitData p) (a b : ℝ) :
    Taylor (response a b p) a (a * (-8 / (15 * p ^ 2)))
      (lead a p) (sixth a b p) := by
  have hm := h.thin.combine h.thick.expand a b
  simp only [mul_one, mul_zero, add_zero] at hm
  exact hm

theorem DerivativeData.mean (h : DerivativeData) (a b : ℝ) :
    Taylor (tangent a b) 0 (a * (16 / 15)) (a * (2 / 3))
      (a * (-408 / 315) + b * (-(1 / 4))) := by
  have hm := h.thin.combine h.thick.expand a b
  simp only [mul_zero, add_zero] at hm
  exact hm

theorem DerivativeData.meanSlope (h : DerivativeData) (a b : ℝ) :
    ∀ᶠ t in side, PrSlope (fun q => response a b q t) (tangent a b t) := by
  filter_upwards [h.thinSlope, h.thickSlope] with t hn hw
  unfold PrSlope at hn hw ⊢
  refine ((hn.const_mul (a : ℂ)).add (hw.const_mul (b : ℂ))).congr' ?_
  filter_upwards with q
  simp only [response, mix]
  ring

/-! ## Complex quotient calculations -/

/-- Real part and scaled imaginary part, both with fourth-order errors. -/
structure Shape (F : ℝ → ℂ) (x y : ℝ) : Prop where
  re : Quartic (fun t => (F t).re) x
  im : Quartic (fun t => (F t).im / t ^ 2) y

theorem Taylor.shape {F : ℝ → ℂ} {x u y v : ℝ}
    (h : Taylor F x u y v) : Shape F x y := by
  refine ⟨⟨u, h.re⟩, ⟨v, h.im.congr' ?_⟩⟩
  filter_upwards [tpos] with t ht
  field_simp [ht.ne']

namespace Shape

variable {F J : ℝ → ℂ} {x y u v : ℝ}

theorem one : Shape (fun _ => 1) 1 0 := by
  constructor
  · simpa only [Complex.one_re] using Quartic.const 1
  · simpa only [Complex.one_im, zero_div] using Quartic.const 0

theorem sub (hf : Shape F x y) (hj : Shape J u v) :
    Shape (fun t => F t - J t) (x - u) (y - v) := by
  constructor
  · simpa only [Complex.sub_re] using hf.re.sub hj.re
  · refine (hf.im.sub hj.im).congr ?_ rfl
    filter_upwards with t
    rw [Complex.sub_im]
    ring

theorem scale (hf : Shape F x y) (c : ℝ) :
    Shape (fun t => (c : ℂ) * F t) (c * x) (c * y) := by
  constructor
  · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using (Quartic.const c).mul hf.re
  · refine ((Quartic.const c).mul hf.im).congr ?_ rfl
    filter_upwards with t
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

theorem conjugated (hf : Shape F x y) :
    Shape (fun t => conj (F t)) x (-y) := by
  constructor
  · simpa only [Complex.conj_re] using hf.re
  · refine (hf.im.mul (Quartic.const (-1))).congr ?_ (by ring)
    filter_upwards with t
    rw [Complex.conj_im]
    ring

theorem sq (hf : Shape F x y) :
    Quartic (fun t => Complex.normSq (F t)) (x ^ 2) := by
  refine ((hf.re.mul hf.re).add
    (Quartic.fourth.mul (hf.im.mul hf.im))).congr ?_ (by ring)
  filter_upwards [tpos] with t ht
  rw [Complex.normSq_apply]
  field_simp [ht.ne']

/-- The leading real numerator vanishes in both transfer quotients. -/
theorem imDiv (hf : Shape F x y) (hj : Shape J u v)
    (hx : x = 0) (hu : u ≠ 0) :
    Quartic (fun t => (F t / J t).im / t ^ 2) (y / u) := by
  refine (((hf.im.mul hj.re).sub (hf.re.mul hj.im)).div
    hj.sq (pow_ne_zero 2 hu)).congr ?_ ?_
  · filter_upwards with t
    rw [Complex.div_im]
    ring
  · rw [hx]
    field_simp [hu]; ring

end Shape

/-! ## Rott model including the removable point -/

def model (a b p t : ℝ) : Element :=
  let k := response a b 1 t
  let n := response a b p t
  let j := tangent a b t
  ⟨A k,
   if p = 1 then -(j / (1 - n)).im / 2 else B p k n,
   C p k n,
   if p = 1 then (-k.im - j.im) / (4 * gapSq n) else D p k n,
   r n, Lambda p t⟩

theorem model_off_one (a b p t : ℝ) (hp : p ≠ 1) :
    model a b p t = rott p t (response a b 1 t) (response a b p t) := by
  simp only [model, rott, ite_eq_right hp]

theorem gap_expansion {a b p : ℝ} (hs : a + b = 1) (h : SlitData p) :
    Quartic (fun t => gapSq (response a b p t)) (b ^ 2) := by
  have hc := Shape.one.sub (h.mean a b).shape
  rw [show 1 - a = b by linarith only [hs]] at hc
  exact hc.sq

private theorem extension {F : ℝ → ℂ} {j : ℂ}
    (h : PrSlope F j) (hg : 0 < gapSq (F 1)) :
    Tendsto (fun q => G q (F 1) (F q)) (𝓝[≠] (1 : ℝ))
      (𝓝 (j / (1 - F 1))) ∧
    Tendsto (fun q => D q (F 1) (F q)) (𝓝[≠] (1 : ℝ))
      (𝓝 ((-(F 1).im - j.im) / (4 * gapSq (F 1)))) := by
  unfold PrSlope at h
  have hp : Tendsto (fun q : ℝ => q) (𝓝[≠] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ q : ℝ in 𝓝[≠] 1, q ≠ 1 := self_mem_nhdsWithin
  have hz : Tendsto (fun q : ℝ => q - 1) (𝓝[≠] 1) (𝓝 0) := by
    simpa using hp.sub_const 1
  have hc : Tendsto (fun q : ℝ => ((q - 1 : ℝ) : ℂ))
      (𝓝[≠] 1) (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hz
  have hf : Tendsto F (𝓝[≠] 1) (𝓝 (F 1)) := by
    have hl := (h.mul hc).add (tendsto_const_nhds (x := F 1))
    rw [mul_zero, zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [hne] with q hq
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
      (sub_ne_zero.mpr hq)), sub_add_cancel]
  have hv : Tendsto (fun q => 1 - F q) (𝓝[≠] 1) (𝓝 (1 - F 1)) :=
    (tendsto_const_nhds (x := (1 : ℂ))).sub hf
  have hgap : Tendsto (fun q => gapSq (F q)) (𝓝[≠] 1)
      (𝓝 (gapSq (F 1))) :=
    (Complex.continuous_normSq.tendsto _).comp hv
  constructor
  · have hzero : 1 - F 1 ≠ 0 := Complex.normSq_pos.mp hg
    refine (h.div hv hzero).congr' ?_
    filter_upwards with q
    change (F q - F 1) / ((q - 1 : ℝ) : ℂ) / (1 - F q) =
      G q (F 1) (F q)
    rw [div_div, G, show 1 - q = -(q - 1) by ring,
      Complex.ofReal_neg, neg_mul, div_neg, ← neg_div, neg_sub]
  · have hi := (Complex.continuous_im.tendsto _).comp hf
    have hj := (Complex.continuous_im.tendsto _).comp h
    have hd := (((tendsto_const_nhds (x := (1 : ℝ))).add hp).const_mul
      2).mul hgap
    rw [show (2 : ℝ) * (1 + 1) = 4 by norm_num] at hd
    refine ((hi.neg.sub hj).div hd (by positivity)).congr' ?_
    filter_upwards [hne, hp.eventually (Ioi_mem_nhds zero_lt_one),
      hgap.eventually (Ioi_mem_nhds hg)] with q hq hqp hgq
    have hq0 : 0 < q := hqp
    have hg0 : 0 < gapSq (F q) := hgq
    change (-(F q).im - ((F q - F 1) / ((q - 1 : ℝ) : ℂ)).im) /
      (2 * (1 + q) * gapSq (F q)) = D q (F 1) (F q)
    rw [Complex.div_ofReal_im, Complex.sub_im, D,
      show 1 - q ^ 2 = -(q - 1) * (1 + q) by ring]
    field_simp [sub_ne_zero.mpr hq, hg0.ne']; ring

theorem removable_pr_one {a b : ℝ} (hb : 0 < b)
    (hs : a + b = 1) (h : Inputs 1) :
    ∀ᶠ t in side,
      Tendsto (fun q => G q (response a b 1 t) (response a b q t))
        (𝓝[≠] (1 : ℝ)) (𝓝 (tangent a b t / (1 - response a b 1 t))) ∧
      Tendsto (fun q => D q (response a b 1 t) (response a b q t))
        (𝓝[≠] (1 : ℝ)) (𝓝 ((model a b 1 t).D)) := by
  have hg := (gap_expansion hs h.thermal).lim
  filter_upwards [(h.atOne rfl).meanSlope a b,
    hg.eventually (Ioi_mem_nhds (pow_pos hb 2))] with t ht hgt
  have hgt' : 0 < gapSq (response a b 1 t) := hgt
  simpa only [model, ↓reduceIte] using extension ht hgt'

/-! ## The degree-two and degree-four cancellations in D -/

/-- The common positive sixth-order coefficient, continuous at p = 1. -/
def dSix (a b p : ℝ) : ℝ :=
  (136 * a / (315 * p ^ 2) +
    b * (1 + Real.sqrt p + p) / (2 * (1 + Real.sqrt p) * (1 + p))) /
    (2 * b ^ 2)

theorem dSix_pos {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    0 < dSix a b p := by
  unfold dSix
  positivity

private theorem pr_den {p : ℝ} (hp : 0 < p) (he : p ≠ 1) :
    1 - p ^ 2 ≠ 0 := by
  rw [show 1 - p ^ 2 = (1 - p) * (1 + p) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm he)) (by positivity)

private theorem sixth_identity {a b p : ℝ} (hb : 0 < b)
    (hp : 0 < p) (he : p ≠ 1) :
    (-sixth a b 1 + p * sixth a b p) /
      (2 * (1 - p ^ 2) * b ^ 2) = dSix a b p := by
  have hd := pr_den hp he
  apply (div_eq_iff (mul_ne_zero
    (mul_ne_zero (by norm_num) hd) (pow_ne_zero 2 hb.ne'))).2
  have hs := Real.sqrt_pos.mpr hp
  have hsq := Real.sq_sqrt hp.le
  unfold sixth dSix
  rw [Real.sqrt_one]
  generalize Real.sqrt p = s at hs hsq ⊢
  subst p
  field_simp [hb.ne', hs.ne']; ring

/-- The two individual imaginary remainders are combined only after
their lower-degree terms have been removed. -/
theorem numerator_cancellation {a b p : ℝ} (hp : 0 < p) (h : Inputs p) :
    Tendsto (fun t => (-(response a b 1 t).im +
      p * (response a b p t).im) / t ^ 6) side
      (𝓝 (-sixth a b 1 + p * sixth a b p)) := by
  have hk := (h.thermal.mean a b).im
  have hn := (h.viscous.mean a b).im
  refine (hk.neg.add (hn.const_mul p)).congr' ?_
  filter_upwards [tpos] with t ht
  unfold lead
  field_simp [ht.ne', hp.ne']; ring

theorem dissipation_limit {a b p : ℝ} (hb : 0 < b)
    (hp : 0 < p) (hs : a + b = 1) (h : Inputs p) :
    Tendsto (fun t => (model a b p t).D / t ^ 6) side
      (𝓝 (dSix a b p)) := by
  have hg := (gap_expansion hs h.viscous).lim
  by_cases he : p = 1
  · subst p
    have hk := (h.thermal.mean a b).im
    have hj := ((h.atOne rfl).mean a b).im
    have hl := (hk.neg.sub hj).div (hg.const_mul 4) (by positivity)
    have hc : (-sixth a b 1 -
        (a * (-408 / 315) + b * (-(1 / 4)))) / (4 * b ^ 2) =
        dSix a b 1 := by
      unfold sixth dSix
      rw [Real.sqrt_one]
      field_simp [hb.ne']
      ring
    rw [hc] at hl
    refine hl.congr' ?_
    filter_upwards with t
    change (-(((response a b 1 t).im - lead a 1 * t ^ 2) / t ^ 6) -
      ((tangent a b t).im - a * (2 / 3) * t ^ 2) / t ^ 6) /
        (4 * gapSq (response a b 1 t)) = _
    simp only [model, ↓reduceIte, lead]
    ring
  · have hd := pr_den hp he
    have hl := (numerator_cancellation (a := a) (b := b) hp h).div
      (hg.const_mul (2 * (1 - p ^ 2)))
      (mul_ne_zero (mul_ne_zero (by norm_num) hd) (pow_ne_zero 2 hb.ne'))
    rw [sixth_identity hb hp he] at hl
    refine hl.congr' ?_
    filter_upwards with t
    change ((-(response a b 1 t).im + p * (response a b p t).im) /
      t ^ 6) / (2 * (1 - p ^ 2) * gapSq (response a b p t)) = _
    simp only [model, ite_eq_right he, D]
    ring

/-! ## All five coefficient expansions -/

structure Estimates (E : ℝ → Element) (a b p : ℝ) : Prop where
  thermal : Quartic (fun t => (E t).A / t ^ 2) (a / 3)
  pump : Quartic (fun t => -(E t).B / t ^ 2) (a / (3 * p * b))
  entropy : Quartic (fun t => -(E t).C / t ^ 2) (a / (3 * p * b))
  resistance : Quartic (fun t => (E t).r / t ^ 2) (a / (3 * p * b ^ 2))
  dissipation : Tendsto (fun t => (E t).D / t ^ 6) side (𝓝 (dSix a b p))
  coupling : ∀ t, (E t).lam = t ^ 2 / p

theorem coefficients {a b p : ℝ} (hb : 0 < b)
    (hp : 0 < p) (hs : a + b = 1) (h : Inputs p) :
    Estimates (model a b p) a b p := by
  have hk := (h.thermal.mean a b).shape
  have hn := (h.viscous.mean a b).shape
  have hc := Shape.one.sub hn
  have hh := Shape.one.sub hn.conjugated
  have hba : 1 - a = b := by linarith only [hs]
  rw [hba] at hc hh
  have hg := gap_expansion hs h.viscous
  refine ⟨?_, ?_, ?_, ?_, dissipation_limit hb hp hs h, fun _ => rfl⟩
  · refine (hk.im.mul (Quartic.const (-1 / 2))).congr ?_ ?_
    · filter_upwards with t
      simp only [model, A]
      ring
    · unfold lead
      ring
  · by_cases he : p = 1
    · subst p
      have hj := ((h.atOne rfl).mean a b).shape
      have hq := hj.imDiv hc rfl hb.ne'
      refine (hq.mul (Quartic.const (1 / 2))).congr ?_ ?_
      · filter_upwards with t
        simp only [model, ↓reduceIte]
        ring
      · field_simp [hb.ne']
    · have hm : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
      have hq := (hk.sub hn).imDiv (hc.scale (1 - p))
        (sub_self a) (mul_ne_zero hm hb.ne')
      refine (hq.mul (Quartic.const (1 / 2))).congr ?_ ?_
      · filter_upwards with t
        simp only [model, ite_eq_right he, B, G]
        ring
      · unfold lead
        field_simp [hp.ne', hb.ne', hm]
        ring
  · have hq := (hk.sub hn.conjugated).imDiv (hh.scale (1 + p))
      (sub_self a) (by positivity)
    refine (hq.mul (Quartic.const (-1 / 2))).congr ?_ ?_
    · filter_upwards with t
      simp only [model, C, H]
      ring
    · unfold lead
      field_simp [hp.ne', hb.ne']
      ring
  · have hq := (hn.im.mul (Quartic.const (-1))).div
      ((Quartic.const 2).mul hg) (by positivity)
    refine hq.congr ?_ ?_
    · filter_upwards with t
      simp only [model, r]
      ring
    · unfold lead
      field_simp [hp.ne', hb.ne']

/-! ## Optimization and the one-sided approach to one half -/

def amplitude (e : Element) : ℝ := e.optimum (-1)
def work (e : Element) : ℝ := e.power (-1) (amplitude e)
def drive (e : Element) : ℝ := e.drive (-1) (amplitude e)

/-- The limiting coefficient of `(1/2 - EMP)/t²`. -/
def halfDefect (a b p : ℝ) : ℝ :=
  (dSix a b p * (p * b / 2) ^ 2 / 2 + a / 3) / (a / 6)

theorem halfDefect_pos {a b p : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hp : 0 < p) :
    0 < halfDefect a b p := by
  have hd := dSix_pos ha hb hp
  unfold halfDefect
  positivity

/-- Positive engine operation and uniqueness over both phase signs. -/
def Wins (e : Element) : Prop :=
  0 < e.A ∧ e.B < 0 ∧ e.C < 0 ∧ 0 < e.D ∧ 0 < e.r ∧ 0 < e.drag ∧
  0 < amplitude e ∧ 0 < work e ∧ 0 < drive e ∧
  (∀ v : ℝ, 0 ≤ v → e.power 1 v < 0) ∧
  (∀ s v : ℝ, (s = 1 ∨ s = -1) → 0 ≤ v →
    e.power s v ≤ work e ∧
      (e.power s v = work e ↔ s = -1 ∧ v = amplitude e)) ∧
  3 / 2 - Real.sqrt 2 < e.emp (-1) ∧ e.emp (-1) < 1 / 2

structure Escape (E : ℝ → Element) (a b p : ℝ) : Prop where
  rates : Estimates E a b p
  optimizerError : Quartic (fun t => t ^ 2 * amplitude (E t)) (p * b / 2)
  optimizer : Tendsto (fun t => t ^ 2 * amplitude (E t)) side (𝓝 (p * b / 2))
  workError : Quartic (fun t => work (E t) + a / 3 * t ^ 2) (a / 12)
  workLimit : Tendsto (fun t => work (E t)) side (𝓝 (a / 12))
  driveCorrection : Tendsto (fun t => (drive (E t) - a / 6) / t ^ 2)
    side (𝓝 (dSix a b p * (p * b / 2) ^ 2))
  driveLimit : Tendsto (fun t => drive (E t)) side (𝓝 (a / 6))
  empCorrection : Tendsto (fun t => (1 / 2 - (E t).emp (-1)) / t ^ 2)
    side (𝓝 (halfDefect a b p))
  empLimit : Tendsto (fun t => (E t).emp (-1)) side (𝓝 (1 / 2))
  admissible : ∀ᶠ t in side, Wins (E t)

private theorem optimize {E : ℝ → Element} {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (h : Estimates E a b p) : Escape E a b p := by
  have hd : Quartic (fun t => (E t).drag / t ^ 4)
      (a / (3 * p ^ 2 * b ^ 2)) := by
    refine (h.resistance.mul (Quartic.const (1 / p))).congr ?_ ?_
    · filter_upwards [tpos] with t ht
      rw [Element.drag, h.coupling]
      field_simp [ht.ne', hp.ne']
    · field_simp [hp.ne', hb.ne']
  have hdpos := scaled_pos 4 hd.lim (by positivity)
  have hu : Quartic (fun t => t ^ 2 * amplitude (E t)) (p * b / 2) := by
    have hz := h.pump.div ((Quartic.const 2).mul hd) (by positivity)
    refine hz.congr ?_ ?_
    · filter_upwards [tpos, hdpos] with t ht hdt
      unfold amplitude Element.optimum
      field_simp [ht.ne', hdt.ne']
    · field_simp [ha.ne', hp.ne', hb.ne']
  have hat : Quartic (fun t => (E t).A - a / 3 * t ^ 2) 0 := by
    refine ⟨0, h.thermal.small.congr' ?_⟩
    filter_upwards [tpos] with t ht
    field_simp [ht.ne']; ring
  have hw4 : Quartic (fun t => work (E t) + a / 3 * t ^ 2)
      (a / 12) := by
    refine ((hd.mul (hu.mul hu)).sub hat).congr ?_ ?_
    · filter_upwards [tpos, hdpos] with t ht hdt
      unfold work amplitude
      rw [(E t).power_at_optimum (-1) hdt]
      field_simp [ht.ne']; ring
    · field_simp [hp.ne', hb.ne']; ring
  have hw2 : Tendsto (fun t => (work (E t) - a / 12) / t ^ 2)
      side (𝓝 (-(a / 3))) := by
    have hl := hw4.small.sub (rc (a / 3))
    rw [zero_sub] at hl
    refine hl.congr' ?_
    filter_upwards [tpos] with t ht
    field_simp [ht.ne']; ring
  have hw := recover hw2
  have hlin : Quartic (fun t => -(E t).C * amplitude (E t))
      (a / 6) := by
    refine (h.entropy.mul hu).congr ?_ ?_
    · filter_upwards [tpos] with t ht
      field_simp [ht.ne']
    · field_simp [hp.ne', hb.ne']; ring
  have hq2 : Tendsto (fun t => (drive (E t) - a / 6) / t ^ 2)
      side (𝓝 (dSix a b p * (p * b / 2) ^ 2)) := by
    have hl := hlin.small.add (h.dissipation.mul (hu.lim.pow 2))
    rw [zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [tpos] with t ht
    unfold drive Element.drive
    field_simp [ht.ne']; ring
  have hq := recover hq2
  have hwpos : ∀ᶠ t in side, 0 < work (E t) :=
    hw.eventually (Ioi_mem_nhds (by positivity))
  have hqpos : ∀ᶠ t in side, 0 < drive (E t) :=
    hq.eventually (Ioi_mem_nhds (by positivity))
  have heta : Tendsto (fun t => (E t).emp (-1)) side (𝓝 (1 / 2)) := by
    have hl := hw.div hq (by positivity)
    rw [show a / 12 / (a / 6) = 1 / 2 by
      field_simp [ha.ne']; ring] at hl
    exact hl
  have he2 : Tendsto (fun t => (1 / 2 - (E t).emp (-1)) / t ^ 2)
      side (𝓝 (halfDefect a b p)) := by
    have hl := ((hq2.div_const 2).sub hw2).div hq (by positivity)
    rw [sub_neg_eq_add] at hl
    unfold halfDefect
    refine hl.congr' ?_
    filter_upwards [tpos, hqpos] with t ht hqt
    change (((drive (E t) - a / 6) / t ^ 2) / 2 -
      (work (E t) - a / 12) / t ^ 2) / drive (E t) =
        (1 / 2 - work (E t) / drive (E t)) / t ^ 2
    field_simp [ht.ne', hqt.ne']; ring
  refine ⟨h, hu, hu.lim, hw4, hw, hq2, hq, he2, heta, ?_⟩
  have hceil : 3 / 2 - Real.sqrt 2 < 1 / 2 :=
    lt_trans Air.single_ceiling_lt_tenth (by norm_num)
  have hbeat : ∀ᶠ t in side, 3 / 2 - Real.sqrt 2 < (E t).emp (-1) :=
    heta.eventually (Ioi_mem_nhds hceil)
  filter_upwards [scaled_pos 2 h.thermal.lim (by positivity),
    scaled_pos 2 h.pump.lim (by positivity),
    scaled_pos 2 h.entropy.lim (by positivity),
    scaled_pos 6 h.dissipation (dSix_pos ha hb hp),
    scaled_pos 2 h.resistance.lim (by positivity), hdpos,
    hwpos, hqpos, hbeat, scaled_pos 2 he2 (halfDefect_pos ha hb hp)]
    with t hA hB hC hD hr hd' hw' hq' hbeat' hhalf
  have hb' : (E t).B < 0 := neg_pos.mp hB
  have hc' : (E t).C < 0 := neg_pos.mp hC
  have hv : 0 < amplitude (E t) := by
    apply (E t).optimum_pos (-1) hd'
    simpa only [neg_one_mul] using hB
  have wrong : ∀ v : ℝ, 0 ≤ v → (E t).power 1 v < 0 := by
    intro v hv'
    apply (E t).power_neg_of_wrong_phase 1 hA hd'.le _ hv'
    simpa only [one_mul] using hb'.le
  refine ⟨hA, hb', hc', hD, hr, hd', hv, hw', hq', wrong,
    ?_, hbeat', sub_pos.mp hhalf⟩
  intro s v hs hv'
  rcases hs with hs | hs
  · subst s
    have hlt := lt_trans (wrong v hv') hw'
    refine ⟨hlt.le, ?_⟩
    constructor
    · intro he
      exact False.elim ((ne_of_lt hlt) he)
    · rintro ⟨he, _⟩
      norm_num at he
  · subst s
    refine ⟨(E t).power_le_optimum (-1) v hd', ?_⟩
    change (E t).power (-1) v = (E t).power (-1) ((E t).optimum (-1)) ↔
      (-1 : ℝ) = -1 ∧ v = (E t).optimum (-1)
    rw [(E t).power_eq_optimum_iff (-1) v hd']
    simp

/-- Remark 4.3 for every fixed positive Prandtl number.

The fourth-order errors here are for the scaled coefficients and
scaled optimizer. Thus the unscaled coefficient errors have degree
six, and the unscaled optimizer error has degree two. The work,
drive and efficiency corrections are evaluated at the unique global
standing-wave maximum for all sufficiently small positive t. -/
theorem twoSlit_escape {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : a + b = 1) (hp : 0 < p) (h : Inputs p) :
    Escape (model a b p) a b p :=
  optimize ha hb hp (coefficients hb hp hs h)

/-- The limiting statement in the area-fraction parametrization of
the remark, including the strict escape and approach from below. -/
theorem twoSlit_limit {w p : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hp : 0 < p) (h : Inputs p) :
    Tendsto (fun t => t ^ 2 * amplitude (model w (1 - w) p t))
      side (𝓝 (p * (1 - w) / 2)) ∧
    Tendsto (fun t => work (model w (1 - w) p t))
      side (𝓝 (w / 12)) ∧
    Tendsto (fun t => drive (model w (1 - w) p t))
      side (𝓝 (w / 6)) ∧
    Tendsto (fun t => (model w (1 - w) p t).emp (-1))
      side (𝓝 (1 / 2)) ∧
    (∀ᶠ t in side, Wins (model w (1 - w) p t)) := by
  have he := twoSlit_escape hw (sub_pos.mpr hw') (by ring) hp h
  exact ⟨he.optimizer, he.workLimit, he.driveLimit, he.empLimit, he.admissible⟩

end Thermoviscous.SlitEscape
