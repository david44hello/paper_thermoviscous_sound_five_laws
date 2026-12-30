-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.BoundaryLayer
open Real Filter Topology

def wall (a s c e u v : ℝ) :=
  a*(u-v)/((1+e)*(1+s)) - c^2/s*(u^2+v^2) - a^2/(1+e)

def peak (a s c e : ℝ) := a^2/(1+e)*(s/(2*c^2*(1+e)*(1+s)^2)-1)

private lemma wall_completed (a s c e u v : ℝ)
    (hs : 0 < s) (hc : 0 < c) (he : 0 ≤ e) :
    wall a s c e u v =
      peak a s c e - c^2/s *
        ((u - a*s/(2*c^2*(1+e)*(1+s)))^2 +
         (v + a*s/(2*c^2*(1+e)*(1+s)))^2) := by
  unfold wall peak
  have he' : 0 < 1 + e := by positivity
  have hs' : 0 < 1 + s := by positivity
  field_simp
  ring

theorem max_wall (a s c e : ℝ) (hs : 0 < s) (hc : 0 < c) (he : 0 ≤ e) :
    IsGreatest (Set.range fun p : ℝ × ℝ => wall a s c e p.1 p.2) (peak a s c e) := by
  let x := a*s/(2*c^2*(1+e)*(1+s))
  refine ⟨?_, ?_⟩
  · refine ⟨(x, -x), ?_⟩
    change wall a s c e x (-x) = peak a s c e
    rw [wall_completed a s c e x (-x) hs hc he]
    simp [x]
  · rintro _ ⟨⟨u, v⟩, rfl⟩
    change wall a s c e u v ≤ peak a s c e
    rw [wall_completed a s c e u v hs hc he]
    exact sub_le_self _ (mul_nonneg
      (div_nonneg (sq_nonneg _) hs.le)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))

private lemma sqrt_sum (s : ℝ) (hs : 0 < s) :
    1/√s + √s = (1+s)/√s := by
  have ht : 0 < √s := Real.sqrt_pos.mpr hs
  apply (eq_div_iff ht.ne').mpr
  rw [add_mul, div_mul_cancel₀ _ ht.ne', Real.mul_self_sqrt hs.le]

private lemma sqrt_sum_lower (s : ℝ) (hs : 0 < s) :
    2 ≤ 1/√s + √s := by
  rw [sqrt_sum s hs, le_div_iff₀ (Real.sqrt_pos.mpr hs)]
  nlinarith [Real.sq_sqrt hs.le, sq_nonneg (√s - 1)]

private lemma onset_square (s c e b : ℝ)
    (hs : 0 < s) (hc : 0 < c) (he : 0 ≤ e) (hb : 0 < b) :
    √2*(1/√s+√s)*√(b*(1+e)) < √b/c ↔
      2*c^2*(1+e)*(1+s)^2 < s := by
  have hsum : (1/√s + √s)^2 = (1+s)^2/s := by
    rw [sqrt_sum s hs, div_pow, Real.sq_sqrt hs.le]
  have hsq :
      (√2*(1/√s+√s)*√(b*(1+e))*c)^2 =
        b*(2*c^2*(1+e)*(1+s)^2)/s := by
    rw [mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      hsum, Real.sq_sqrt (show 0 ≤ b*(1+e) by positivity)]
    ring
  rw [lt_div_iff₀ hc, ← sq_lt_sq₀ (by positivity) (by positivity),
    hsq, Real.sq_sqrt hb.le, div_lt_iff₀ hs]
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h' hb.le)) h
  · intro h
    exact mul_lt_mul_of_pos_left h hb

theorem onset (a s c e g : ℝ) (ha : 0 < a) (hs : 0 < s)
    (hc : 0 < c) (he : 0 ≤ e) (hg : 1 < g) :
    let L := √2*(1/√s+√s)*√(s^2*(g-1)*(1+e))
    (0 < peak a s c e ↔ L < √(s^2*(g-1))/c) ∧
    2*√2*√(s^2*(g-1)*(1+e)) ≤ L := by
  dsimp only
  have hg' : 0 < g - 1 := sub_pos.mpr hg
  have hb : 0 < s^2*(g-1) := by positivity
  constructor
  · rw [onset_square s c e (s^2*(g-1)) hs hc he hb]
    have hfac : 0 < a^2/(1+e) := by positivity
    have hden : 0 < 2*c^2*(1+e)*(1+s)^2 := by positivity
    unfold peak
    rw [mul_pos_iff_of_pos_left hfac, sub_pos, lt_div_iff₀ hden, one_mul]
  · rw [mul_comm (2 : ℝ) (√2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_sum_lower s hs) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)

end Thermoviscous.BoundaryLayer
