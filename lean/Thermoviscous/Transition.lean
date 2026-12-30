-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Transition
open Real Filter Topology

def critical (g p : ℝ) := g/((g-1)*p)

private theorem mul_neg_iff_of_pos_left {a b : ℝ} (ha : 0 < a) :
    a * b < 0 ↔ b < 0 := by
  constructor
  · intro h
    exact lt_of_not_ge fun hb => (not_le_of_gt h) (mul_nonneg ha.le hb)
  · intro h
    exact mul_neg_of_pos_of_neg ha h

theorem low_frequency (a b r s : ℝ → ℝ) (g p α k kt φ ν : ℝ)
    (hg : 1 < g) (hp : 0 < p) (hα : 0 < α) (hk : 0 < k)
    (hφ : 0 < φ) (hν : 0 < ν)
    (ha : Tendsto a (𝓝[>] 0) (𝓝 α))
    (hb : Tendsto (fun w => w*b w) (𝓝[>] 0) (𝓝 (φ*ν/k)))
    (hr : Tendsto r (𝓝[>] 0) (𝓝 g))
    (hs : Tendsto (fun w => s w / w) (𝓝[>] 0) (𝓝 ((g-1)*p*kt/(φ*ν)))) :
    Tendsto (fun w => a w*r w-b w*s w) (𝓝[>] 0) (𝓝 (α*g-(g-1)*p*(kt/k))) ∧
    (α*g-(g-1)*p*(kt/k) < 0 ↔ kt/(α*k) > critical g p) ∧
    (kt/(α*k) > critical g p → ∀ᶠ w in 𝓝[>] (0:ℝ), a w*r w-b w*s w < 0) ∧
    (kt/(α*k) < critical g p → ∀ᶠ w in 𝓝[>] (0:ℝ), 0 < a w*r w-b w*s w) := by
  have hprod : φ*ν/k * ((g-1)*p*kt/(φ*ν)) = (g-1)*p*(kt/k) := by
    field_simp
  have hlim : Tendsto (fun w => a w*r w-b w*s w) (𝓝[>] 0)
      (𝓝 (α*g-(g-1)*p*(kt/k))) := by
    have h := (ha.mul hr).sub (hb.mul hs)
    rw [hprod] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : 0 < w := hw
    change a w*r w - (w*b w)*(s w/w) = a w*r w-b w*s w
    field_simp
  have hg' : 0 < g-1 := sub_pos.mpr hg
  have hc : 0 < α*((g-1)*p) := mul_pos hα (mul_pos hg' hp)
  have hscale : α*g-(g-1)*p*(kt/k) =
      α*((g-1)*p)*(critical g p - kt/(α*k)) := by
    unfold critical
    field_simp
  have hneg : α*g-(g-1)*p*(kt/k) < 0 ↔ kt/(α*k) > critical g p := by
    rw [hscale, mul_neg_iff_of_pos_left hc, sub_neg]
  have hpos : 0 < α*g-(g-1)*p*(kt/k) ↔ kt/(α*k) < critical g p := by
    rw [hscale, mul_pos_iff_of_pos_left hc, sub_pos]
  refine ⟨hlim, hneg, ?_, ?_⟩
  · intro h
    have hev : ∀ᶠ z in 𝓝 (α*g-(g-1)*p*(kt/k)), z < 0 :=
      Iio_mem_nhds (hneg.mpr h)
    exact hlim.eventually hev
  · intro h
    have hev : ∀ᶠ z in 𝓝 (α*g-(g-1)*p*(kt/k)), 0 < z :=
      Ioi_mem_nhds (hpos.mpr h)
    exact hlim.eventually hev

theorem attenuation_sign (x y h t : ℝ) (hx : 0 < x) (ht : 0 < t)
    (hsq : x^2 - y^2 = t*h) :
    (1 < |y|/x ↔ h < 0) ∧ (|y|/x < 1 ↔ 0 < h) := by
  have hsum : 0 < x + |y| :=
    add_pos_of_pos_of_nonneg hx (abs_nonneg y)
  have hfactor : (x + |y|) * (x - |y|) = t*h := by
    rw [← hsq, ← sq_abs y]
    ring
  constructor
  · rw [lt_div_iff₀ hx, one_mul, ← sub_neg,
      ← mul_neg_iff_of_pos_left hsum, hfactor, mul_neg_iff_of_pos_left ht]
  · rw [div_lt_iff₀ hx, one_mul, ← sub_pos,
      ← mul_pos_iff_of_pos_left hsum, hfactor, mul_pos_iff_of_pos_left ht]

end Thermoviscous.Transition
