-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Rayleigh
open Real Filter Topology

def coefficient (g c kt α d φ ν k : ℝ) :=
  4*((g-1)*c*kt/(α*d) + φ^2*g^2*ν*d/(3*c*k))

private lemma sqrt_ratio_mono (a kt k : ℝ)
    (ha : 0 < a) (hk : 0 < k) (ht : k ≤ kt) :
    √a ≤ √(a*(kt/k)) := by
  apply Real.sqrt_le_sqrt
  exact le_mul_of_one_le_right ha.le ((one_le_div hk).2 ht)

private lemma floor_algebra (g φ r x y : ℝ)
    (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x*y = g^2*φ^2/3*r) :
    8*g/√3*φ*√r ≤ 4*(x+y) := by
  have hs : (8*g/√3*φ*√r)^2 = 64*(x*y) := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hr,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hxy]
    ring
  have hsq : (8*g/√3*φ*√r)^2 ≤ (4*(x+y))^2 := by
    rw [hs]
    nlinarith only [sq_nonneg (x-y)]
  exact le_of_sq_le_sq hsq (by positivity)

theorem floor_bound (g c kt α d φ ν k : ℝ)
    (hg : 1 < g) (hc : 0 < c) (hα : 0 < α) (hd : 0 < d)
    (hφ : 0 < φ) (hν : 0 < ν) (hk : 0 < k) (ht : k ≤ kt) :
    8*g/√3*φ*√(ν/α*(g-1)) ≤ 8*g/√3*φ*√(ν/α*(g-1)*(kt/k)) ∧
    8*g/√3*φ*√(ν/α*(g-1)*(kt/k)) ≤ coefficient g c kt α d φ ν k := by
  have hg0 : 0 < g := lt_trans zero_lt_one hg
  have hg1 : 0 < g-1 := sub_pos.mpr hg
  have hkt : 0 < kt := hk.trans_le ht
  have hr : 0 < ν/α*(g-1) := by positivity
  constructor
  · exact mul_le_mul_of_nonneg_left
      (sqrt_ratio_mono (ν/α*(g-1)) kt k hr hk ht) (by positivity)
  · unfold coefficient
    apply floor_algebra
    · positivity
    · positivity
    · positivity
    · field_simp

private lemma normalized_algebra (g c d φ s : ℝ)
    (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) :
    Real.pi*φ*g*d/c =
      Real.pi*√3/4*(c/d)/s * (8*g/√3*φ*s*d^2/(2*c^2)) := by
  have h3 : 0 < √(3 : ℝ) := by positivity
  field_simp
  ring

theorem normalized (g c kt α d φ ν k L integral : ℝ)
    (hg : 1 < g) (hc : 0 < c) (hα : 0 < α) (hd : 0 < d)
    (hφ : 0 < φ) (hν : 0 < ν) (hk : 0 < k) (ht : k ≤ kt)
    (hL : L = coefficient g c kt α d φ ν k * d^2/(2*c^2))
    (hsum : integral ≤ Real.pi*φ*g*d/c) :
    0 < L ∧ integral/L ≤ Real.pi*√3/4*(c/d)/√(ν/α*(g-1)*(kt/k)) ∧
    Real.pi*√3/4*(c/d)/√(ν/α*(g-1)*(kt/k)) ≤
      Real.pi*√3/4*(c/d)/√(ν/α*(g-1)) := by
  have hg0 : 0 < g := lt_trans zero_lt_one hg
  have hg1 : 0 < g-1 := sub_pos.mpr hg
  have hr : 0 < ν/α*(g-1) := by positivity
  have hmono := sqrt_ratio_mono (ν/α*(g-1)) kt k hr hk ht
  have hs : 0 < √(ν/α*(g-1)) := Real.sqrt_pos.mpr hr
  have hs' : 0 < √(ν/α*(g-1)*(kt/k)) := hs.trans_le hmono
  have hfloor := (floor_bound g c kt α d φ ν k hg hc hα hd hφ hν hk ht).2
  have hlow : 8*g/√3*φ*√(ν/α*(g-1)*(kt/k))*d^2/(2*c^2) ≤ L := by
    rw [hL]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfloor (sq_nonneg d)) (by positivity)
  have hpos : 0 < L := by
    apply lt_of_lt_of_le _ hlow
    positivity
  refine ⟨hpos, ?_, ?_⟩
  · apply (div_le_iff₀ hpos).2
    calc
      integral ≤ Real.pi*φ*g*d/c := hsum
      _ = Real.pi*√3/4*(c/d)/√(ν/α*(g-1)*(kt/k)) *
          (8*g/√3*φ*√(ν/α*(g-1)*(kt/k))*d^2/(2*c^2)) :=
        normalized_algebra g c d φ _ hc hd hs'
      _ ≤ Real.pi*√3/4*(c/d)/√(ν/α*(g-1)*(kt/k)) * L :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
  · exact div_le_div_of_nonneg_left (by positivity) hs hmono

end Thermoviscous.Rayleigh
