-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Separation

@[expose] public section
noncomputable section
namespace Thermoviscous.PeakScale
open Real Filter Topology Duality

def scale (c : ℝ) : ℝ := √(2*(1-4*c^2)/(3+√(9-16*c^2*(1-4*c^2))))

private lemma scale_aux (t y : ℝ) (ht : 0 < t) (hu : t < 1)
    (hy : y = √(2*(1-t)/(3+√(9-4*t*(1-t)))) ) :
    0 < y ∧ y^2 < 1 ∧ t*(1-y^4) = 1-3*y^2 := by
  let d := √(9-4*t*(1-t))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d^2 = 9-4*t*(1-t) := by
    exact Real.sq_sqrt (by nlinarith [sq_nonneg (2*t-1)])
  have hden : 0 < 3+d := by linarith
  have hnum : 0 < 2*(1-t) := by linarith
  have hq := div_pos hnum hden
  change y = √(2*(1-t)/(3+d)) at hy
  have hy2 : y^2 = 2*(1-t)/(3+d) := by
    rw [hy, Real.sq_sqrt hq.le]
  have hm : y^2*(3+d) = 2*(1-t) :=
    (eq_div_iff hden.ne').mp hy2
  refine ⟨?_, ?_, ?_⟩
  · rw [hy]
    exact Real.sqrt_pos.2 hq
  · rw [hy2, div_lt_iff₀ hden]
    linarith
  · apply mul_right_cancel₀ (pow_ne_zero 2 hden.ne')
    linear_combination
      (t-1) * hd2 +
      (3*(3+d) - t*(y^2*(3+d) + 2*(1-t))) * hm

private lemma tw_scaled (c x : ℝ) (hc : 0 < c) :
    tw c x * (4*c^2*(1+x^2)^2) = x*(1-4*c^2*(1+x^2)) := by
  let t := 4*c^2
  let s := 1+x^2
  have ht : 0 < t := by
    dsimp only [t]
    positivity
  have hs : 0 < s := by
    dsimp only [s]
    positivity
  change x/s*(1/(t*s)-1)*(t*s^2) = x*(1-t*s)
  calc
    _ = (x/s*s) * (1/(t*s)*(t*s) - t*s) := by ring
    _ = _ := by
      rw [div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ (mul_pos ht hs).ne']

/-- Theorem 4.2. The traveling and standing optima are attained
at reciprocal relaxation scales for every 0 < c < 1/2. -/
theorem maxima (c : ℝ) (hc : 0 < c) (hu : c < 1/2) :
    0 < scale c ∧ 0 < tw c (scale c) ∧
    IsGreatest {y | ∃ x : ℝ, 0 < x ∧ y = tw c x} (tw c (scale c)) ∧
    IsGreatest {y | ∃ x : ℝ, 0 < x ∧ y = sw c x} (sw c (1/scale c)) := by
  let t := 4*c^2
  let y := scale c
  have ht : 0 < t := by
    dsimp only [t]
    positivity
  have ht1 : t < 1 := by
    dsimp only [t]
    nlinarith [mul_pos hc (sub_pos.mpr hu)]
  have hform : y = √(2*(1-t)/(3+√(9-4*t*(1-t)))) := by
    dsimp only [y, scale, t]
    rw [show 16*c^2 = 4*(4*c^2) by ring]
  obtain ⟨hy, hy1, he⟩ := scale_aux t y ht ht1 hform
  have hy4 : 0 < 1-y^4 := by
    nlinarith [mul_pos (sub_pos.mpr hy1) (show 0 < 1+y^2 by positivity)]
  have htw (x : ℝ) :
      tw c x * (t*(1+x^2)^2) = x*(1-t*(1+x^2)) :=
    tw_scaled c x hc
  let D := (1-y^4)*(1+y^2)*t
  have hD : 0 < D := by
    dsimp only [D]
    exact mul_pos (mul_pos hy4 (by positivity)) ht
  have hv : tw c y * D = 2*y^3 := by
    calc
      _ = (tw c y * (t*(1+y^2)^2)) * (1-y^2) := by
        dsimp only [D]
        ring
      _ = y*(1-y^2-t*(1-y^4)) := by
        rw [htw y]
        ring
      _ = _ := by
        rw [he]
        ring
  have hvalue : tw c y = 2*y^3/D := (eq_div_iff hD.ne').mpr hv
  have hp : 0 < tw c y := by
    rw [hvalue]
    exact div_pos (by positivity) hD
  have hmax (x : ℝ) (hx : 0 < x) : tw c x ≤ tw c y := by
    have hgap :
        (tw c y - tw c x) * (D*(1+x^2)^2) =
          (x-y)^2 * (2*y^3*x^2+(1-y^2)^2*x+2*y) := by
      calc
        _ = (tw c y * D)*(1+x^2)^2 -
            (tw c x * (t*(1+x^2)^2))*((1-y^4)*(1+y^2)) := by
          dsimp only [D]
          ring
        _ = 2*y^3*(1+x^2)^2 -
            x*((1-y^4)-t*(1-y^4)*(1+x^2))*(1+y^2) := by
          rw [hv, htw x]
          ring
        _ = _ := by
          rw [he]
          ring
    have hnn : 0 ≤ (tw c y - tw c x) * (D*(1+x^2)^2) := by
      rw [hgap]
      positivity
    have hpos : 0 < D*(1+x^2)^2 := by positivity
    apply le_of_not_gt
    intro h
    exact (not_lt_of_ge hnn) (mul_neg_of_neg_of_pos (sub_neg.mpr h) hpos)
  refine ⟨hy, hp, ⟨⟨y, hy, rfl⟩, ?_⟩,
    ⟨⟨1/y, one_div_pos.mpr hy, rfl⟩, ?_⟩⟩
  · rintro z ⟨x, hx, rfl⟩
    exact hmax x hx
  · rintro z ⟨x, hx, rfl⟩
    have hx' : 0 < 1/x := one_div_pos.mpr hx
    have hrec := (Duality.pure_maxima c (1/x) hc hx').2.2
    rw [one_div_one_div] at hrec
    calc
      sw c x = tw c (1/x) := hrec.symm
      _ ≤ tw c y := hmax (1/x) hx'
      _ = sw c (1/y) := (Duality.pure_maxima c y hc hy).2.2

theorem scale_limits :
    Tendsto scale (𝓝[>] 0) (𝓝 (1/√3)) ∧
    Tendsto (fun c => 1/scale c) (𝓝[>] 0) (𝓝 (√3)) := by
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have hzero : scale 0 = 1/√3 := by
    calc
      scale 0 = √((1 : ℝ)/3) := by
        unfold scale
        apply congrArg Real.sqrt
        norm_num [h9]
      _ = 1/√3 := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  have hcont : ContinuousAt scale 0 := by
    unfold scale
    fun_prop (disch := positivity)
  have hl : Tendsto scale (𝓝[>] 0) (𝓝 (1/√3)) := by
    rw [← hzero]
    exact hcont.continuousWithinAt
  refine ⟨hl, ?_⟩
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds
  have hrec : Tendsto (fun c => 1/scale c) (𝓝[>] 0) (𝓝 (1/(1/√3))) :=
    hone.div hl (by positivity)
  rw [one_div_one_div] at hrec
  exact hrec

end Thermoviscous.PeakScale
