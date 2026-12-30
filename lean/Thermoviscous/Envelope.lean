-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Envelope
open Real Filter Topology

def value (l c : ℝ) := c*((1-l)^2-4*c^2)/(8*l*√(c^2+l))

def rad (l : ℝ) := √((√(l*(9*l+2*(1-l)^2))-3*l)/4)

private lemma lt_of_sq_bound {x y : ℝ} (hy : 0 ≤ y) (hxy : x^2 < y^2) :
    x < y := by
  by_contra! hyx
  rw [pow_two, pow_two] at hxy
  exact hxy.not_ge (mul_self_le_mul_self hy hyx)

private lemma sq_increase {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    x^2 < y^2 := by
  rw [pow_two, pow_two]
  exact (mul_lt_mul_of_pos_left hxy hx).trans
    (mul_lt_mul_of_pos_right hxy (hx.trans hxy))

private lemma four_sq_lt {c b : ℝ} (hc : 0 < c) (hu : 2*c < b) :
    4*c^2 < b^2 := by
  rw [show 4*c^2 = (2*c)^2 by ring]
  exact sq_increase (by positivity) hu

private lemma critical_bound {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (he : 8*r^4 + 12*l*r^2 = l*(1-l)^2) :
    12*r^2 < (1-l)^2 := by
  by_contra! hle
  have hmul := mul_le_mul_of_nonneg_left hle hl.le
  have hp : 0 < 8*r^4 := by positivity
  nlinarith only [hmul, he, hp]

theorem critical (l : ℝ) (h : 0 < l) (hh : l < 1) :
    0 < rad l ∧ 2*rad l < 1-l ∧
    8*(rad l)^4 + 12*l*(rad l)^2 = l*(1-l)^2 := by
  have hl : 0 < 1-l := sub_pos.mpr hh
  let t := √(l*(9*l+2*(1-l)^2))
  have ht : t^2 = l*(9*l+2*(1-l)^2) :=
    Real.sq_sqrt (by positivity)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht3 : 3*l < t := by
    apply lt_of_sq_bound ht0
    have hp : 0 < 2*l*(1-l)^2 := by positivity
    nlinarith only [ht, hp]
  have hq : 0 < (t-3*l)/4 :=
    div_pos (sub_pos.mpr ht3) (by norm_num)
  have hr : 0 < rad l := Real.sqrt_pos.mpr hq
  have hr2 : (rad l)^2 = (t-3*l)/4 := Real.sq_sqrt hq.le
  have he : 8*(rad l)^4 + 12*l*(rad l)^2 = l*(1-l)^2 := by
    rw [show (rad l)^4 = ((rad l)^2)^2 by ring, hr2]
    linear_combination ht / 2
  refine ⟨hr, ?_, he⟩
  have hb := critical_bound h hr he
  apply lt_of_sq_bound hl.le
  nlinarith only [hb, sq_nonneg (rad l)]

private lemma square_gap (a z L l : ℝ)
    (he : 8*a^2 + 12*l*a = l*L) :
    a*(L-4*a)^2*(z+l) - z*(L-4*z)^2*(a+l) =
      8*(a-z)^2*(a+l)*(L-4*a-2*z) := by
  linear_combination (z-a)*(L-4*a)*he

private lemma value_strict {l c r : ℝ} (hl : 0 < l)
    (hc : 0 < c) (hu : 2*c < 1-l) (hr : 0 < r)
    (he : 8*r^4 + 12*l*r^2 = l*(1-l)^2) (hne : c ≠ r) :
    value l c < value l r := by
  have hb := critical_bound hl hr he
  have hcu := four_sq_lt hc hu
  have hnr : 0 < (1-l)^2-4*r^2 := by
    nlinarith only [hb, sq_nonneg r]
  have hp : 0 < (1-l)^2-4*r^2-2*c^2 := by
    nlinarith only [hb, hcu, sq_nonneg r]
  have hd : r^2-c^2 ≠ 0 := by
    rw [show r^2-c^2 = (r-c)*(r+c) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hne.symm) (by positivity)
  have he' : 8*(r^2)^2 + 12*l*r^2 = l*(1-l)^2 := by
    rw [show (r^2)^2 = r^4 by ring]
    exact he
  have hgap :
      c^2*((1-l)^2-4*c^2)^2*(r^2+l) <
        r^2*((1-l)^2-4*r^2)^2*(c^2+l) := by
    apply sub_pos.mp
    rw [square_gap (r^2) (c^2) ((1-l)^2) l he']
    exact mul_pos
      (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hd))
        (by positivity)) hp
  have hs :
      c*((1-l)^2-4*c^2)*√(r^2+l) <
        r*((1-l)^2-4*r^2)*√(c^2+l) := by
    apply lt_of_sq_bound
      (mul_nonneg (mul_nonneg hr.le hnr.le) (Real.sqrt_nonneg _))
    simp only [mul_pow,
      Real.sq_sqrt (show 0 ≤ r^2+l by positivity),
      Real.sq_sqrt (show 0 ≤ c^2+l by positivity)]
    exact hgap
  have hden (x : ℝ) : 0 < 8*l*√(x^2+l) := by positivity
  unfold value
  rw [div_lt_div_iff₀ (hden c) (hden r)]
  have move (x y : ℝ) : x*(8*l*y) = 8*l*(x*y) := by ring
  rw [move, move]
  exact mul_lt_mul_of_pos_left hs (by positivity)

theorem global_max (l c : ℝ) (h : 0 < l) (hh : l < 1)
    (hc : 0 < c) (hu : 2*c < 1-l) :
    value l c ≤ value l (rad l) ∧ (value l c = value l (rad l) ↔ c = rad l) := by
  by_cases heq : c = rad l
  · subst c
    simp
  · obtain ⟨hr, _, he⟩ := critical l h hh
    have hv := value_strict h hc hu hr he heq
    exact ⟨hv.le, iff_of_false hv.ne heq⟩

private lemma value_anti {l m c : ℝ} (hl : 0 < l) (hlm : l < m)
    (hc : 0 < c) (hu : 2*c < 1-m) :
    value m c < value l c := by
  have hm : 0 < m := hl.trans hlm
  have hm1 : 0 < 1-m := lt_trans (by positivity) hu
  have hs : (1-m)^2 < (1-l)^2 :=
    sq_increase hm1 (by linarith only [hlm])
  have hnum : 0 < c*((1-m)^2-4*c^2) :=
    mul_pos hc (sub_pos.mpr (four_sq_lt hc hu))
  have hlt : c*((1-m)^2-4*c^2) < c*((1-l)^2-4*c^2) := by
    apply mul_lt_mul_of_pos_left _ hc
    linarith only [hs]
  have hden : 8*l*√(c^2+l) ≤ 8*m*√(c^2+m) := by
    have hle : l ≤ m := hlm.le
    gcongr
  have hdl : 0 < 8*l*√(c^2+l) := by positivity
  have hdm : 0 < 8*m*√(c^2+m) := by positivity
  unfold value
  rw [div_lt_div_iff₀ hdm hdl]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hden hnum.le)
    (mul_lt_mul_of_pos_right hlt hdm)

theorem decreasing : StrictAntiOn (fun l => value l (rad l)) (Set.Ioo 0 1) := by
  intro l hl m hm hlm
  obtain ⟨hc, hu, _⟩ := critical m hm.1 hm.2
  have hu' : 2*rad m < 1-l := by
    linarith only [hu, hlm]
  exact (value_anti hl.1 hlm hc hu).trans_le
    (global_max l (rad m) hl.1 hl.2 hc hu').1

end Thermoviscous.Envelope
