-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.BoundaryLayer
@[expose] public section
noncomputable section
namespace Thermoviscous.WallMatch

open Filter MeasureTheory
open scoped Topology ComplexConjugate
open Complex (I)

set_option maxHeartbeats 800000

/- Theorem 7.1, semi-infinite flat-wall model.
The coordinates are ξ = y/δκ and ζ = -y/δs, each increasing into its phase.
Write a = Aₚ, s = √Pr, e = εs, B = g T₀ u∞/(iω), q = 1+i.
The velocity variable below is in B units. Power integrals are in units
κf/(2 T₀ δκ). The starting data are the frozen parallel-flow equations
and the entropy-drive, shear and thermal densities in these units.
The passage from a curved pore to this model is outside the argument.
All integrals on the half-line are limits of ordinary interval integrals. -/

def q : ℂ := 1 + I

lemma q_sq : q ^ 2 = 2 * I := by
  apply Complex.ext <;> norm_num [q, pow_two, Complex.mul_re, Complex.mul_im]

private lemma q_ne : q ≠ 0 := by
  intro h
  have k := congrArg Complex.re h
  norm_num [q] at k

private lemma replaceD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} {v w : E}
    (h : HasDerivAt f v x) (hw : v = w) : HasDerivAt f w x := by
  rw [← hw]
  exact h

private lemma coord (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) ((1 : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)
  simpa using h

def mode (s x : ℝ) : ℂ := Complex.exp (-(q / (s : ℂ)) * (x : ℂ))

def layer (s : ℝ) (z : ℂ) (x : ℝ) := z * mode s x
def layerD (s : ℝ) (z : ℂ) (x : ℝ) := -(q / (s : ℂ)) * layer s z x

lemma mode_zero (s : ℝ) : mode s 0 = 1 := by simp [mode]

lemma layer_zero (s : ℝ) (z : ℂ) : layer s z 0 = z := by
  simp [layer, mode_zero]

lemma mode_d (s x : ℝ) :
    HasDerivAt (mode s) (-(q / (s : ℂ)) * mode s x) x := by
  have h := (coord x).const_mul (-(q / (s : ℂ)))
  refine replaceD ((Complex.hasDerivAt_exp _).comp x h) ?_
  unfold mode
  ring

lemma layer_d (s : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (layer s z) (layerD s z x) x := by
  refine replaceD ((mode_d s x).const_mul z) ?_
  unfold layerD layer
  ring

lemma layer_ode (s : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (layerD s z) ((q / (s : ℂ)) ^ 2 * layer s z x) x := by
  refine replaceD ((layer_d s z x).const_mul (-(q / (s : ℂ)))) ?_
  unfold layerD
  ring

private lemma mode_norm (s x : ℝ) :
    ‖mode s x‖ = Real.exp (-(x / s)) := by
  rw [mode, Complex.norm_exp]
  congr 1
  simp [q, Complex.mul_re, Complex.div_ofReal_re]
  ring

lemma mode_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (mode s) atTop (𝓝 0) := by
  have hb : Tendsto (fun x : ℝ => -(x / s)) atTop atBot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (-b * s)] with x hx
    have hu : -b ≤ x / s := (le_div_iff₀ hs).mpr hx
    change -(x / s) ≤ b
    linarith
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [mode_norm]
  exact Real.tendsto_exp_atBot.comp hb

lemma layer_limit {s : ℝ} (hs : 0 < s) (z : ℂ) :
    Tendsto (layer s z) atTop (𝓝 0) := by
  unfold layer
  simpa only [mul_zero] using (mode_limit hs).const_mul z

lemma layerD_limit {s : ℝ} (hs : 0 < s) (z : ℂ) :
    Tendsto (layerD s z) atTop (𝓝 0) := by
  unfold layerD
  simpa only [mul_zero] using
    (layer_limit hs z).const_mul (-(q / (s : ℂ)))

/-- The resonant particular solution is included at s = 1. -/
def kernel (s x : ℝ) : ℂ :=
  if s = 1 then q * ((x : ℂ) * mode 1 x)
  else (s : ℂ) / ((s : ℂ) - 1) * (mode s x - mode 1 x)

lemma kernel_zero (s : ℝ) : kernel s 0 = 0 := by
  unfold kernel
  split <;> simp [mode_zero]

lemma kernel_d {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (kernel s) (q * (mode s x - kernel s x)) x := by
  by_cases h : s = 1
  · subst s
    unfold kernel
    simp only [↓reduceIte]
    refine replaceD (((coord x).mul (mode_d 1 x)).const_mul q) ?_
    simp only [Complex.ofReal_one, div_one]
    ring
  · have hn : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have h₀ : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    unfold kernel
    simp only [ite_eq_right h]
    refine replaceD (((mode_d s x).sub (mode_d 1 x)).const_mul
      ((s : ℂ) / ((s : ℂ) - 1))) ?_
    simp only [Complex.ofReal_one, div_one]
    field_simp [hn, h₀]
    ring

private lemma resonant_limit :
    Tendsto (fun x : ℝ => (x : ℂ) * mode 1 x) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (mode_limit (show (0 : ℝ) < 2 by norm_num)).norm.const_mul (2 : ℝ)
  rw [norm_zero, mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  change ‖(x : ℂ) * mode 1 x‖ ≤ 2 * ‖mode 2 x‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx,
    mode_norm, mode_norm, div_one]
  calc
    _ ≤ 2 * Real.exp (x / 2) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (x / 2)]) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, show x / 2 + -x = -(x / 2) by ring]

lemma kernel_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (kernel s) atTop (𝓝 0) := by
  unfold kernel
  by_cases h : s = 1
  · subst s
    simp only [↓reduceIte]
    simpa only [mul_zero] using resonant_limit.const_mul q
  · simp only [ite_eq_right h]
    simpa only [sub_zero, mul_zero] using
      ((mode_limit hs).sub (mode_limit zero_lt_one)).const_mul
        ((s : ℂ) / ((s : ℂ) - 1))

def velocity (s : ℝ) (B : ℂ) (x : ℝ) := B - layer s B x
def velocityD (s : ℝ) (B : ℂ) (x : ℝ) := -layerD s B x

theorem velocity_ode (s : ℝ) (B : ℂ) (x : ℝ) :
    HasDerivAt (velocity s B) (velocityD s B x) x ∧
    HasDerivAt (velocityD s B)
      ((q / (s : ℂ)) ^ 2 * (velocity s B x - B)) x := by
  constructor
  · refine replaceD ((hasDerivAt_const x B).sub (layer_d s B x)) ?_
    simp [velocityD]
  · refine replaceD (layer_ode s B x).neg ?_
    unfold velocity
    ring

theorem velocity_edges {s : ℝ} (hs : 0 < s) (B : ℂ) :
    velocity s B 0 = 0 ∧ Tendsto (velocity s B) atTop (𝓝 B) := by
  constructor
  · simp [velocity, layer_zero]
  · unfold velocity
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := B)).sub (layer_limit hs B)

def part (s : ℝ) (z : ℂ) := z / ((1 + s : ℝ) : ℂ)

private lemma mul_part {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    (1 + (s : ℂ)) * part s z = z := by
  have hn : 1 + (s : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + s ≠ 0 by positivity)
  unfold part
  rw [Complex.ofReal_add, Complex.ofReal_one]
  field_simp [hn]

/-- d is the free amplitude of the normalized fluid wall gradient. -/
def gap (s : ℝ) (B d : ℂ) (x : ℝ) :=
  layer 1 d x - part s B * kernel s x

def excess (s : ℝ) (B d : ℂ) (x : ℝ) :=
  -B + (s : ℂ) * layer s (part s B) x - gap s B d x

def fluid (a s : ℝ) (B d : ℂ) (x : ℝ) := (a : ℂ) + excess s B d x
def slope (s : ℝ) (B d : ℂ) (x : ℝ) := q * gap s B d x

private lemma gap_d {s : ℝ} (hs : 0 < s) (B d : ℂ) (x : ℝ) :
    HasDerivAt (gap s B d)
      (-q * (gap s B d x + layer s (part s B) x)) x := by
  refine replaceD ((layer_d 1 d x).sub ((kernel_d hs x).const_mul (part s B))) ?_
  simp only [layerD, gap, layer, Complex.ofReal_one, div_one]
  ring

lemma excess_d {s : ℝ} (hs : 0 < s) (B d : ℂ) (x : ℝ) :
    HasDerivAt (excess s B d) (slope s B d x) x := by
  have hn : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine replaceD (((hasDerivAt_const x (-B)).add
    ((layer_d s (part s B) x).const_mul (s : ℂ))).sub (gap_d hs B d x)) ?_
  unfold layerD slope
  field_simp [hn]
  ring

private lemma slope_d {s : ℝ} (hs : 0 < s) (B d : ℂ) (x : ℝ) :
    HasDerivAt (slope s B d)
      (-q * slope s B d x + layer s (-(q ^ 2) * part s B) x) x := by
  refine replaceD ((gap_d hs B d x).const_mul q) ?_
  unfold slope layer
  ring

lemma excess_ode {s : ℝ} (hs : 0 < s) (B d : ℂ) (x : ℝ) :
    HasDerivAt (slope s B d)
      (2 * I * excess s B d x + 2 * I * velocity s B x) x := by
  have h : (1 + (s : ℂ)) * layer s (part s B) x = layer s B x := by
    unfold layer
    rw [← mul_assoc, mul_part hs.le]
  refine replaceD (slope_d hs B d x) ?_
  rw [← q_sq, excess, velocity, ← h]
  unfold slope layer
  ring

theorem fluid_ode {s : ℝ} (hs : 0 < s) (a : ℝ) (B d : ℂ) (x : ℝ) :
    HasDerivAt (fluid a s B d) (slope s B d x) x ∧
    HasDerivAt (slope s B d)
      (2 * I * (fluid a s B d x - ((a : ℂ) - velocity s B x))) x := by
  constructor
  · refine replaceD ((hasDerivAt_const x (a : ℂ)).add (excess_d hs B d x)) ?_
    rw [zero_add]
  · refine replaceD (excess_ode hs B d x) ?_
    unfold fluid
    ring

theorem far_field {s : ℝ} (hs : 0 < s) (B d : ℂ) :
    Tendsto (excess s B d) atTop (𝓝 (-B)) ∧
    Tendsto (slope s B d) atTop (𝓝 0) := by
  have hg : Tendsto (gap s B d) atTop (𝓝 0) := by
    unfold gap
    simpa only [mul_zero, sub_zero] using
      (layer_limit zero_lt_one d).sub ((kernel_limit hs).const_mul (part s B))
  constructor
  · unfold excess
    simpa only [mul_zero, add_zero, sub_zero] using
      ((tendsto_const_nhds (x := -B)).add
        ((layer_limit hs (part s B)).const_mul (s : ℂ))).sub hg
  · unfold slope
    simpa only [mul_zero] using hg.const_mul q

lemma excess_zero {s : ℝ} (hs : 0 < s) (B d : ℂ) :
    excess s B d 0 = -part s B - d := by
  simp only [excess, gap, layer_zero, kernel_zero, mul_zero, sub_zero]
  linear_combination (mul_part hs.le B)

lemma slope_zero (s : ℝ) (B d : ℂ) : slope s B d 0 = q * d := by
  simp [slope, gap, layer_zero, kernel_zero]

def drop (a s e : ℝ) (B : ℂ) := part e ((a : ℂ) - part s B)
def wallTemp (a s e : ℝ) (B : ℂ) := (e : ℂ) * drop a s e B

/-- Temperature and signed heat-flux transmission determine both amplitudes.
The solid temperature is layer 1 w in its own penetration-depth coordinate. -/
theorem match_iff {s e : ℝ} (hs : 0 < s) (he : 0 ≤ e) (a : ℝ) (B d w : ℂ) :
    (fluid a s B d 0 = layer 1 w 0 ∧
      (e : ℂ) * slope s B d 0 = -layerD 1 w 0) ↔
    d = drop a s e B ∧ w = wallTemp a s e B := by
  have hn : 1 + (e : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + e ≠ 0 by positivity)
  have hd : (1 + (e : ℂ)) * drop a s e B = (a : ℂ) - part s B :=
    mul_part he _
  simp only [fluid, excess_zero hs, layerD, layer_zero, slope_zero,
    Complex.ofReal_one, div_one, neg_mul, neg_neg]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hw : w = (e : ℂ) * d := by
      apply mul_left_cancel₀ q_ne
      rw [← h₂]
      ring
    rw [hw] at h₁
    have h : d = drop a s e B := by
      apply mul_left_cancel₀ hn
      rw [hd]
      linear_combination -h₁
    exact ⟨h, hw.trans (congrArg (fun z : ℂ => (e : ℂ) * z) h)⟩
  · rintro ⟨rfl, rfl⟩
    unfold wallTemp
    constructor
    · linear_combination -hd
    · ring

theorem normal_gradient {s : ℝ} (hs : 0 < s) (a e δ : ℝ) (B : ℂ) :
    deriv (fluid a s B (drop a s e B)) 0 / (δ : ℂ) =
      q / ((δ : ℂ) * ((1 + e : ℝ) : ℂ)) * ((a : ℂ) - part s B) := by
  rw [(fluid_ode hs a B (drop a s e B) 0).1.deriv, slope_zero]
  unfold drop part
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/- The entropy temperature is z = T₁,f - Aₚ. With b = g T₀ u₁/(iω),
the normalized negative entropy flux dotted with the gradient is
Re(2 i z conj b). The gradient loss is the squared derivative norm. -/

def driveDensity (z b : ℂ) : ℝ := (2 * I * z * conj b).re

def drive (T U : ℝ → ℂ) (R : ℝ) :=
  ∫ x in (0 : ℝ)..R, driveDensity (T x) (U x)

def loss (G : ℝ → ℂ) (R : ℝ) := ∫ x in (0 : ℝ)..R, ‖G x‖ ^ 2

private lemma dConj {f : ℝ → ℂ} {v : ℂ} {x : ℝ} (h : HasDerivAt f v x) :
    HasDerivAt (fun y => conj (f y)) (conj v) x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h

private lemma dRe {f : ℝ → ℂ} {v : ℂ} {x : ℝ} (h : HasDerivAt f v x) :
    HasDerivAt (fun y => (f y).re) v.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

private lemma limConj {f : ℝ → ℂ} {v : ℂ} (h : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun x => conj (f x)) atTop (𝓝 (conj v)) :=
  (Complex.continuous_conj.tendsto _).comp h

private lemma limRe {f : ℝ → ℂ} {v : ℂ} (h : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun x => (f x).re) atTop (𝓝 v.re) :=
  (Complex.continuous_re.tendsto _).comp h

private lemma byPrimitive {H f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ x, HasDerivAt H (f x) x) (hl : Tendsto H atTop (𝓝 0)) :
    Tendsto (fun R => ∫ x in (0 : ℝ)..R, f x) atTop (𝓝 (-H 0)) := by
  have h : (fun R => ∫ x in (0 : ℝ)..R, f x) = fun R => H R - H 0 := by
    funext R
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) (hc.intervalIntegrable _ _)
  rw [h, ← zero_sub]
  exact hl.sub (tendsto_const_nhds (x := H 0))

private lemma flux_algebra (r : ℝ) (z v b : ℂ) :
    (conj v * v + conj z * ((q / (r : ℂ)) ^ 2 * z + 2 * I * b)).re =
      ‖v‖ ^ 2 - driveDensity z b := by
  rw [driveDensity, ← q_sq, Complex.sq_norm, Complex.normSq_apply]
  simp only [q, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

/-- The pointwise Green identity integrates the difference of the two
thermal densities without a division by Pr - 1. -/
private lemma green (r : ℝ) {T G U : ℝ → ℂ} {L : ℂ}
    (dt : ∀ x, HasDerivAt T (G x) x)
    (dg : ∀ x, HasDerivAt G ((q / (r : ℂ)) ^ 2 * T x + 2 * I * U x) x)
    (cu : Continuous U) (lt : Tendsto T atTop (𝓝 L)) (lg : Tendsto G atTop (𝓝 0)) :
    Tendsto (fun R => loss G R - drive T U R) atTop
      (𝓝 (-(conj (T 0) * G 0).re)) := by
  have ct : Continuous T := continuous_iff_continuousAt.mpr fun x => (dt x).continuousAt
  have cg : Continuous G := continuous_iff_continuousAt.mpr fun x => (dg x).continuousAt
  have cd : Continuous (fun x => driveDensity (T x) (U x)) := by
    unfold driveDensity
    exact Complex.continuous_re.comp
      (((continuous_const (y := 2 * I)).mul ct).mul (Complex.continuous_conj.comp cu))
  have h : (fun R => loss G R - drive T U R) =
      fun R => ∫ x in (0 : ℝ)..R, ‖G x‖ ^ 2 - driveDensity (T x) (U x) := by
    funext R
    exact (intervalIntegral.integral_sub ((cg.norm.pow 2).intervalIntegrable 0 R)
      (cd.intervalIntegrable 0 R)).symm
  rw [h]
  refine byPrimitive (H := fun x => (conj (T x) * G x).re)
    ((cg.norm.pow 2).sub cd) ?_ ?_
  · intro x
    exact replaceD (dRe ((dConj (dt x)).mul (dg x))) (flux_algebra r _ _ _)
  · simpa only [mul_zero, Complex.zero_re] using limRe ((limConj lt).mul lg)

theorem layer_loss {s : ℝ} (hs : 0 < s) (z : ℂ) :
    Tendsto (loss (layerD s z)) atTop (𝓝 (‖z‖ ^ 2 / s)) := by
  have h := green s (T := layer s z) (G := layerD s z) (U := fun _ => 0)
    (layer_d s z) (by
      intro x
      rw [mul_zero, add_zero]
      exact layer_ode s z x)
    continuous_const (layer_limit hs z) (layerD_limit hs z)
  have hz (R : ℝ) : drive (layer s z) (fun _ => 0) R = 0 := by
    simp [drive, driveDensity]
  have he : -(conj (layer s z 0) * layerD s z 0).re = ‖z‖ ^ 2 / s := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [layerD, layer_zero, q, Complex.mul_re, Complex.mul_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im]
    ring
  simpa only [hz, sub_zero, he] using h

/-- A second primitive proves convergence of the fluid loss separately.
For G' = -qG + P and P' = -rP the mixed primitive J satisfies
J' = -P conj G, including coincident decay rates. -/
private lemma finite_loss {r : ℂ} (hr : 0 < r.re) {G P : ℝ → ℂ}
    (dg : ∀ x, HasDerivAt G (-q * G x + P x) x)
    (dp : ∀ x, HasDerivAt P (-r * P x) x)
    (lg : Tendsto G atTop (𝓝 0)) (lp : Tendsto P atTop (𝓝 0)) :
    ∃ F : ℝ, Tendsto (loss G) atTop (𝓝 F) := by
  let A := r + conj q
  let C := r + conj r
  have ha : A ≠ 0 := by
    intro h
    have k := congrArg Complex.re h
    simp only [A, q, Complex.add_re, Complex.conj_re, Complex.one_re,
      Complex.I_re, Complex.zero_re] at k
    linarith
  have hc : C ≠ 0 := by
    intro h
    have k := congrArg Complex.re h
    simp only [C, Complex.add_re, Complex.conj_re, Complex.zero_re] at k
    linarith
  let J : ℝ → ℂ := fun x => (P x * conj (G x) + P x * conj (P x) / C) / A
  have dj (x : ℝ) : HasDerivAt J (-(P x * conj (G x))) x := by
    have hpp : HasDerivAt (fun t => P t * conj (P t) / C)
        (-(P x * conj (P x))) x := by
      refine replaceD (((dp x).mul (dConj (dp x))).div_const C) ?_
      rw [div_eq_iff hc]
      simp only [C, map_mul, map_neg]
      ring
    refine replaceD ((((dp x).mul (dConj (dg x))).add hpp).div_const A) ?_
    rw [div_eq_iff ha]
    simp only [A, map_mul, map_neg, map_add]
    ring
  have lj : Tendsto J atTop (𝓝 0) := by
    simpa only [J, zero_mul, zero_div, add_zero] using
      ((lp.mul (limConj lg)).add ((lp.mul (limConj lp)).div_const C)).div_const A
  let H : ℝ → ℝ := fun x => -(G x * conj (G x) / ((2 : ℝ) : ℂ) + J x).re
  have lh : Tendsto H atTop (𝓝 0) := by
    simpa only [H, zero_mul, zero_div, zero_add, Complex.zero_re, neg_zero] using
      (limRe (((lg.mul (limConj lg)).div_const ((2 : ℝ) : ℂ)).add lj)).neg
  have cg : Continuous G := continuous_iff_continuousAt.mpr fun x => (dg x).continuousAt
  refine ⟨-H 0, byPrimitive (H := H) (cg.norm.pow 2) ?_ lh⟩
  intro x
  have h := (((dg x).mul (dConj (dg x))).div_const ((2 : ℝ) : ℂ)).add (dj x)
  refine replaceD (dRe h).neg ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [q, Complex.add_re, Complex.add_im, Complex.div_ofReal_re,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im]
  ring

theorem fluid_integrals {s : ℝ} (hs : 0 < s) (B d : ℂ) :
    ∃ F : ℝ, Tendsto (loss (slope s B d)) atTop (𝓝 F) ∧
      Tendsto (drive (excess s B d) (velocity s B)) atTop
        (𝓝 (F + (conj (excess s B d 0) * slope s B d 0).re)) := by
  obtain ⟨lt, lg⟩ := far_field hs B d
  have hr : 0 < (q / (s : ℂ)).re := by
    rw [Complex.div_ofReal_re]
    exact div_pos (by norm_num [q]) hs
  obtain ⟨F, hF⟩ := finite_loss hr (G := slope s B d)
    (P := layer s (-(q ^ 2) * part s B)) (slope_d hs B d)
    (layer_d s _) lg (layer_limit hs _)
  have h := green 1 (T := excess s B d) (G := slope s B d) (U := velocity s B)
    (excess_d hs B d) (by
      intro x
      rw [Complex.ofReal_one, div_one, q_sq]
      exact excess_ode hs B d x)
    (continuous_iff_continuousAt.mpr fun x => (velocity_ode s B x).1.continuousAt)
    lt lg
  refine ⟨F, hF, ?_⟩
  simpa only [sub_sub_cancel, sub_neg_eq_add] using hF.sub h

/-- The dimensional solid weight is 1/e. At e = 0 the wall is held
isothermal and its loss is defined to be zero. -/
def solidLoss (e : ℝ) (d : ℂ) (R : ℝ) :=
  loss (layerD 1 ((e : ℂ) * d)) R / e

lemma solid_limit (e : ℝ) (d : ℂ) :
    Tendsto (solidLoss e d) atTop (𝓝 (e * ‖d‖ ^ 2)) := by
  have h : ‖(e : ℂ) * d‖ ^ 2 / 1 / e = e * ‖d‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_one]
    by_cases he : e = 0
    · simp [he]
    · field_simp [he]
  rw [← h]
  exact (layer_loss zero_lt_one ((e : ℂ) * d)).div_const e

theorem passive_ratio (a s e : ℝ) (ha : a ≠ 0) (he : 0 < e) :
    let d := drop a s e 0
    let F := (a / (1 + e)) ^ 2
    Tendsto (loss (slope s 0 d)) atTop (𝓝 F) ∧
    Tendsto (solidLoss e d) atTop (𝓝 (e * F)) ∧
    0 < F ∧ 0 < e * F ∧ (e * F) / F = e ∧
    Tendsto (fun R => solidLoss e d R / loss (slope s 0 d) R) atTop (𝓝 e) := by
  intro d F
  have hd : ‖d‖ ^ 2 = F := by
    have h : d = ((a / (1 + e) : ℝ) : ℂ) := by
      simp [d, drop, part, Complex.ofReal_div]
    rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hp : 0 < F := sq_pos_of_ne_zero (div_ne_zero ha (by positivity))
  have hl : loss (slope s 0 d) = loss (layerD 1 d) := by
    funext R
    simp [loss, slope, gap, part, layerD, neg_mul]
  have hf : Tendsto (loss (slope s 0 d)) atTop (𝓝 F) := by
    rw [hl, ← hd]
    simpa only [div_one] using layer_loss zero_lt_one d
  have hs : Tendsto (solidLoss e d) atTop (𝓝 (e * F)) := by
    rw [← hd]
    exact solid_limit e d
  have hr := hs.div hf hp.ne'
  rw [mul_div_cancel_right₀ _ hp.ne'] at hr
  exact ⟨hf, hs, hp, mul_pos he hp, mul_div_cancel_right₀ _ hp.ne', hr⟩

/-- The fluid boundary term contains precisely the solid loss e |d|².
Subtracting it leaves a term affine in the advective amplitude B. -/
theorem thermal_balance (a s e : ℝ) (B : ℂ) (hs : 0 < s) (he : 0 ≤ e) :
    let d := drop a s e B
    Tendsto (fun R => drive (excess s B d) (velocity s B) R -
      loss (slope s B d) R - solidLoss e d R) atTop
      (𝓝 (a * (B.re - B.im) / ((1 + e) * (1 + s)) - a ^ 2 / (1 + e))) := by
  intro d
  obtain ⟨F, hF, hQ⟩ := fluid_integrals hs B d
  have h := (hQ.sub hF).sub (solid_limit e d)
  have hw : excess s B d 0 = (e : ℂ) * d - (a : ℂ) := by
    have m := ((match_iff hs he a B d ((e : ℂ) * d)).mpr ⟨rfl, rfl⟩).1
    rw [fluid, layer_zero] at m
    linear_combination m
  have hc : (conj ((e : ℂ) * d - (a : ℂ)) * (q * d)).re - e * ‖d‖ ^ 2 =
      -a * (d.re - d.im) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [q, Complex.mul_re, Complex.mul_im]
    ring
  have ha : -a * (d.re - d.im) =
      a * (B.re - B.im) / ((1 + e) * (1 + s)) - a ^ 2 / (1 + e) := by
    simp only [d, drop, part, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [add_sub_cancel_left, hw, slope_zero, hc, ha] at h
  exact h

open Thermoviscous.BoundaryLayer

theorem net_power (a s c e : ℝ) (B : ℂ) (κ T₀ δ : ℝ)
    (hs : 0 < s) (he : 0 ≤ e) :
    let d := drop a s e B
    Tendsto (fun R => κ / (2*T₀*δ) *
      (drive (excess s B d) (velocity s B) R -
       loss (slope s B d) R - solidLoss e d R -
       c^2 * loss (velocityD s B) R)) atTop
      (𝓝 (κ / (2*T₀*δ) * wall a s c e B.re B.im)) := by
  intro d
  have hv : Tendsto (loss (velocityD s B)) atTop (𝓝 (‖B‖ ^ 2 / s)) := by
    have h := layer_loss hs B
    unfold loss at h ⊢
    simpa only [velocityD, norm_neg] using h
  have ht := thermal_balance a s e B hs he
  have h := (ht.sub (hv.const_mul (c ^ 2))).const_mul (κ / (2*T₀*δ))
  have hw : a * (B.re - B.im) / ((1 + e) * (1 + s)) - a ^ 2 / (1 + e) -
      c ^ 2 * (‖B‖ ^ 2 / s) = wall a s c e B.re B.im := by
    rw [Complex.sq_norm, Complex.normSq_apply, wall]
    ring
  rw [hw] at h
  exact h

end Thermoviscous.WallMatch
