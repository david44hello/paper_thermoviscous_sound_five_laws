-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Rott
public import Thermoviscous.Separation
public import Thermoviscous.Limits

@[expose] public section
noncomputable section
namespace Thermoviscous.ChannelUnits
open Rott Filter Topology Asymptotics
open scoped ComplexConjugate

/- The reduced Rott equations use a pressure phasor chosen real and
positive. C is ρ₀ cₚ T₀ and g is the positive logarithmic gradient.
U is the integral of axial velocity over the gas cross-section. -/
structure Data where
  C : ℝ
  g : ℝ
  ω : ℝ
  area : ℝ
  p : ℝ
  Cpos : 0 < C
  gpos : 0 < g
  ωpos : 0 < ω
  areaPos : 0 < area
  ppos : 0 < p

namespace Data

variable (d : Data)

def scale := d.C*d.g/(d.area*d.ω*d.p)
def z (U : ℂ) : ℂ := (d.scale : ℂ)*U
def K := d.ω*d.p^2/(2*d.C)
def S (U : ℂ) := d.area*d.C*d.g^2/d.ω*(‖U‖/d.area)^2

theorem scale_pos : 0 < d.scale :=
  div_pos (mul_pos d.Cpos d.gpos) (mul_pos (mul_pos d.areaPos d.ωpos) d.ppos)

theorem K_pos : 0 < d.K :=
  div_pos (mul_pos d.ωpos (pow_pos d.ppos 2)) (mul_pos (by norm_num) d.Cpos)

theorem gas (γ p₀ : ℝ) (hg : 1 < γ) (hp : γ*p₀ = (γ-1)*d.C) :
    d.K = (γ-1)/(2*γ*p₀)*d.ω*d.p^2 := by
  have ha : 0 < γ-1 := sub_pos.mpr hg
  have hc := d.Cpos
  unfold K
  rw [mul_assoc 2 γ p₀, hp]
  field_simp

theorem arbitrary_phase (a b : ℝ) :
    ∃ U : ℂ, (d.z U).re = a ∧ (d.z U).im = b := by
  have hs : (d.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d.scale_pos.ne'
  refine ⟨(⟨a,b⟩ : ℂ) / (d.scale : ℂ), ?_⟩
  rw [z, mul_div_cancel₀ _ hs]
  exact ⟨rfl,rfl⟩

theorem phasing (U : ℂ) :
    ((conj (d.p : ℂ)*U).re = 0 ↔ (d.z U).re = 0) ∧
    ((conj (d.p : ℂ)*U).im = 0 ↔ (d.z U).im = 0) := by
  simp [z, Complex.mul_re, Complex.mul_im, d.ppos.ne', d.scale_pos.ne']

theorem impedance (U : ℂ) :
    d.ω*d.p/(d.C*d.g*(‖U‖/d.area)) = 1/‖d.z U‖ := by
  rw [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos d.scale_pos]
  unfold scale
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
  ring

theorem pressure_scale (U : ℂ) :
    d.S U = 2 * d.area * d.K * ‖d.z U‖^2 := by
  have hA := d.areaPos
  have hp := d.ppos
  have hc := d.Cpos
  have hw := d.ωpos
  rw [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos d.scale_pos]
  unfold scale S K
  field_simp

/-- The dimensional transfer law per unit gas volume. -/
def power (U G : ℂ) (A drag : ℝ) : ℝ :=
  d.p*d.g/(2*d.area) * (G*U).re - 2*d.K*A -
  (d.C*d.g^2/d.ω) * drag * (‖U‖/d.area)^2

def drive (U H : ℂ) (D : ℝ) : ℝ :=
  d.p*d.g/(2*d.area) * (H*conj U).re +
  (d.C*d.g^2/d.ω) * D * (‖U‖/d.area)^2

private theorem linear :
    d.p*d.g/(2*d.area) = d.K*d.scale := by
  have hA := d.areaPos
  have hp := d.ppos
  have hc := d.Cpos
  have hw := d.ωpos
  unfold K scale
  field_simp

private theorem quadratic (U : ℂ) :
    d.C*d.g^2/d.ω * (‖U‖/d.area)^2 = 2*d.K*‖d.z U‖^2 := by
  apply mul_left_cancel₀ d.areaPos.ne'
  convert d.pressure_scale U using 1
  · unfold S
    ring
  · ring

theorem transfer (U G H : ℂ) (A D drag : ℝ) :
    d.power U G A drag =
      d.K * ((G * d.z U).re - 2*A - 2*drag*‖d.z U‖^2) ∧
    d.drive U H D =
      d.K * ((H * conj (d.z U)).re + 2*D*‖d.z U‖^2) := by
  have h (F V : ℂ) : (F*d.z V).re = d.scale*(F*V).re := by
    rw [z, mul_left_comm]
    simp [Complex.mul_re]
  have ht : conj (d.z U) = d.z (conj U) := by simp [z]
  unfold power drive
  rw [h,ht,h,d.linear, mul_right_comm _ drag, mul_right_comm _ D,
    d.quadratic]
  constructor <;> ring

/-- For a single pole every complex volume flow can be induced by a
common pressure gradient. The continued G and D are those of
Rott.single_removable. Here the value at Pr = 1 is included. -/
theorem coincidence {x pr : ℝ} (hx : 0 < x) (hp : 0 < pr) (c : ℝ) (U : ℂ) :
    let a := (d.z U).re
    let b := (d.z U).im
    (∃ f g : ℝ, Limits.MomentumEquation pr x f g a b) ∧
    d.power U (pole 1 x) (A (pole 1 x)) (Lambda pr c * r (pole pr x)) =
      d.K * Modes.work c x a b ∧
    d.drive U (H pr (pole 1 x) (pole pr x)) (singleA x) =
      d.K * Modes.drive x a b := by
  obtain ⟨f,g,_,_,hm⟩ := Limits.forcing_for_velocity hp hx (d.z U).re (d.z U).im
  refine ⟨⟨f,g,hm⟩,?_⟩
  rw [single_A, single_H hx hp, single_r pr hx]
  obtain ⟨hw,hq⟩ := d.transfer U (pole 1 x) (pole 1 x)
    (singleA x) (singleA x) (Lambda pr c * (pr / (2*x)))
  rw [hw,hq,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, pole_re, pole_im,
    one_pow, one_mul, singleA, Lambda, Modes.work, Modes.drive]
  have hd : 0 < 1+x^2 := by positivity
  constructor <;> congr 1 <;> field_simp
  ring

theorem traveling_power_order (c : ℝ) (hc : 0 < c) :
    (fun x => d.K * Duality.tw c x) =O[𝓝[>] (0 : ℝ)] (fun x => x) := by
  let a := fun x : ℝ => d.K/(1+x^2)*(1/(4*c^2*(1+x^2))-1)
  have h : ContinuousAt a 0 := by
    unfold a
    fun_prop (disch := positivity)
  have hb := h.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  refine IsBigO.of_bound (‖a 0‖+1) ?_
  filter_upwards [(tendsto_order.1 hb.norm).2 _ (lt_add_one _)] with x hx
  have he : d.K * Duality.tw c x = a x * x := by
    unfold Duality.tw a
    ring
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)

end Data

end Thermoviscous.ChannelUnits
