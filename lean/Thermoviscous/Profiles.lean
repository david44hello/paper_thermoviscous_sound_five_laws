-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Profiles
open Real Filter Topology

def best (A b c D : ℝ) := b^2/(A*D)/(1+√(1+b*c/(A*D)))^2

theorem limit_best {F : Filter ℝ} {A B C D : ℝ → ℝ} {a b c d : ℝ}
    (hA : Tendsto A F (𝓝 a)) (hB : Tendsto B F (𝓝 b))
    (hC : Tendsto C F (𝓝 c)) (hD : Tendsto D F (𝓝 d))
    (ha : 0 < a) (hd : 0 < d) :
    Tendsto (fun x => best (A x) (B x) (C x) (D x)) F (𝓝 (best a b c d)) := by
  have had : a * d ≠ 0 := (mul_pos ha hd).ne'
  have hrad : Tendsto (fun x => 1 + B x * C x / (A x * D x)) F
      (𝓝 (1 + b * c / (a * d))) :=
    tendsto_const_nhds.add ((hB.mul hC).div (hA.mul hD) had)
  have hden : Tendsto (fun x => 1 + √(1 + B x * C x / (A x * D x))) F
      (𝓝 (1 + √(1 + b * c / (a * d)))) :=
    tendsto_const_nhds.add ((Real.continuous_sqrt.tendsto _).comp hrad)
  unfold best
  exact ((hB.pow 2).div (hA.mul hD) had).div (hden.pow 2) (by positivity)

private lemma best_of_ratios {A b c D x y p : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y)
    (hnum : b^2 / (A * D) = p * (x - y)^2 / x)
    (hrad : 1 + b * c / (A * D) = y / x) :
    best A b c D = p * (√x - √y)^2 := by
  have hu : 0 < √x := Real.sqrt_pos.mpr hx
  have hp : 0 < √x + √y := by positivity
  have hprod : x - y = (√x - √y) * (√x + √y) := by
    nlinarith only [Real.sq_sqrt hx.le, Real.sq_sqrt hy]
  have hsum : 1 + √y / √x = (√x + √y) / √x := by
    rw [add_div, div_self hu.ne']
  have hden : (1 + √(y / x))^2 = (√x + √y)^2 / x := by
    rw [Real.sqrt_div hy, hsum, div_pow, Real.sq_sqrt hx.le]
  unfold best
  rw [hnum, hrad, hden, hprod]
  field_simp [hx.ne', hp.ne']

private lemma sqrt_gap_sq_lt_one {x y : ℝ} (hy : 0 ≤ y)
    (hl : y^2 < x) (hu : x < (1 + y)^2) :
    (√x - y)^2 < 1 := by
  have hx : 0 ≤ x := (sq_nonneg y).trans hl.le
  have hlo := Real.sqrt_lt_sqrt (sq_nonneg y) hl
  rw [Real.sqrt_sq hy] at hlo
  have hhi := Real.sqrt_lt_sqrt hx hu
  rw [Real.sqrt_sq (show 0 ≤ 1 + y by positivity)] at hhi
  have hprod := mul_pos (sub_pos.mpr hhi)
    (show 0 < 1 + (√x - y) by linarith)
  nlinarith only [hprod]

theorem narrow (m n r : ℝ) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r)
    (h : 1 < m*r/n^2) :
    best (m/2) (n/(2*m)) (-n/(2*m)) (r/(2*m^2)) =
      (√(m*r/n^2)-√(m*r/n^2-1))^2 := by
  have hx : 0 < m*r/n^2 := by positivity
  rw [← one_mul ((√(m*r/n^2)-√(m*r/n^2-1))^2)]
  refine best_of_ratios hx (sub_nonneg.mpr h.le) ?_ ?_
  · rw [show m*r/n^2 - (m*r/n^2 - 1) = 1 by ring]
    field_simp
  · field_simp
    ring

private lemma narrow_lt_one {K : ℝ} (h : 1 < K) :
    (√K - √(K - 1))^2 < 1 := by
  have hk : 0 < K - 1 := sub_pos.mpr h
  have hs := Real.sq_sqrt hk.le
  apply sqrt_gap_sq_lt_one (Real.sqrt_nonneg _)
  · linarith
  · nlinarith [Real.sqrt_pos.mpr hk]

theorem boundary (s : ℝ) (hs : 0 < s) :
    let L := (1+s^2)/(1+s)^3*(√(1+s+s^2)-s)^2
    best (1/4) (1/(4*(1+s))) (-(1+s)/(4*(1+s^2))) ((1+s+s^2)/(4*(1+s)*(1+s^2))) = L ∧
    L < 1 := by
  dsimp only
  have hx : 0 < 1+s+s^2 := by positivity
  constructor
  · calc
      _ = (1+s^2)/(1+s)^3*(√(1+s+s^2)-√(s^2))^2 := by
        refine best_of_ratios hx (sq_nonneg s) ?_ ?_
        · rw [show 1+s+s^2-s^2 = 1+s by ring]
          field_simp
        · field_simp
          ring
      _ = _ := by rw [Real.sqrt_sq hs.le]
  · have hgap : (√(1+s+s^2)-s)^2 < 1 := by
      apply sqrt_gap_sq_lt_one hs.le
      · linarith
      · nlinarith
    have hfactor : (1+s^2)/(1+s)^3 < 1 := by
      apply (div_lt_one (show 0 < (1+s)^3 by positivity)).mpr
      nlinarith [sq_nonneg s, pow_pos hs 3]
    calc
      _ < (1+s^2)/(1+s)^3 * 1 :=
        mul_lt_mul_of_pos_left hgap (by positivity)
      _ < 1 := by rw [mul_one]; exact hfactor

end Thermoviscous.Profiles
