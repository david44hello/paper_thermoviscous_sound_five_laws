-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Duality
open Real Filter Topology

def tw (c x : ℝ) := x/(1+x^2)*(1/(4*c^2*(1+x^2))-1)
def sw (c x : ℝ) := x/(1+x^2)*(x^2/(4*c^2*(1+x^2))-1)
def emp (s : ℝ) := s*(1-s)/(2*(2-s))

private lemma greatest_of_square (f : ℝ → ℝ) (m a b : ℝ) (ha : 0 ≤ a)
    (hf : ∀ u, f u = m - a * (u-b)^2) :
    IsGreatest (Set.range f) m := by
  constructor
  · refine ⟨b, ?_⟩
    rw [hf]
    ring
  · rintro _ ⟨u, rfl⟩
    rw [hf]
    exact sub_le_self _ (mul_nonneg ha (sq_nonneg _))

theorem pure_maxima (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    IsGreatest (Set.range fun u : ℝ => (u-x)/(1+x^2)-c^2*u^2/x) (tw c x) ∧
    IsGreatest (Set.range fun v : ℝ => (x*v-x)/(1+x^2)-c^2*v^2/x) (sw c x) ∧
    tw c x = sw c (1/x) := by
  refine ⟨?_, ?_, ?_⟩
  · apply greatest_of_square _ _ (c^2/x) (x/(2*c^2*(1+x^2))) (by positivity)
    intro u
    unfold tw
    field_simp
    ring
  · apply greatest_of_square _ _ (c^2/x) (x^2/(2*c^2*(1+x^2))) (by positivity)
    intro v
    unfold sw
    field_simp
    ring
  · have hi : 1 + (1/x)^2 = (1+x^2)/x^2 := by
      field_simp
      ring
    unfold tw sw
    rw [hi]
    field_simp

theorem standing_emp (s : ℝ) (hs : 0 < s) (hu : s < 1) :
    emp s ≤ 3/2 - √2 ∧ (emp s = 3/2 - √2 ↔ s = 2-√2) := by
  have hd : 0 < 2*(2-s) := by linarith
  have hgap : 3/2 - √2 - emp s = (s - (2-√2))^2 / (2*(2-s)) := by
    apply (eq_div_iff hd.ne').2
    unfold emp
    rw [sub_mul, div_mul_cancel₀ _ hd.ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · apply sub_nonneg.mp
    rw [hgap]
    exact div_nonneg (sq_nonneg _) hd.le
  · rw [eq_comm, ← sub_eq_zero, hgap, div_eq_zero_iff,
      or_iff_left hd.ne', sq_eq_zero_iff, sub_eq_zero]

theorem sw_optimal_efficiency (c x : ℝ) (hc : 0 < c) (hx : 0 < x)
    (h : 4*c^2*(1+x^2)/x^2 < 1) :
    let v := x^2/(2*c^2*(1+x^2))
    sw c x / ((-x*v+x*v^2)/(1+x^2)) = emp (4*c^2*(1+x^2)/x^2) := by
  intro v
  let s := 4*c^2*(1+x^2)/x^2
  let k := x/(1+x^2)/s^2
  change s < 1 at h
  have hs : 0 < s := by
    dsimp only [s]
    positivity
  have hk : 0 < k := by
    dsimp only [k]
    positivity
  have hd : 0 < 2*(2-s) := by linarith
  have hnum : sw c x = k * (s*(1-s)) := by
    dsimp only [sw, k, s]
    field_simp
  have hden : (-x*v+x*v^2)/(1+x^2) = k * (2*(2-s)) := by
    dsimp only [v, k, s]
    field_simp
    ring
  change sw c x / ((-x*v+x*v^2)/(1+x^2)) = emp s
  rw [hnum, hden, emp, div_eq_div_iff (mul_pos hk hd).ne' hd.ne']
  ring

private lemma peak_identity (x : ℝ) :
    √3 * (3*√3*(1+x^2)^2 - 2*x*8) =
      (√3*x-1)^2 * ((√3*x)^2 + 2*(√3*x) + 9) := by
  have hr : (√3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : √3 * (3 * √3) = 9 := by nlinarith [hr]
  calc
    _ = ((√3*x)^2 + 3)^2 - 16*(√3*x) := by
      rw [mul_sub, ← mul_assoc, hn, mul_pow, hr]
      ring
    _ = _ := by ring

theorem asymptotic_peak :
    IsGreatest {y : ℝ | ∃ x : ℝ, 0 < x ∧ y = 2*x/(1+x^2)^2} (3*√3/8) := by
  have hr : 0 < √3 := by positivity
  constructor
  · refine ⟨1/√3, by positivity, ?_⟩
    have hd : (1+(1/√3)^2)^2 ≠ 0 := by positivity
    rw [div_eq_div_iff (by norm_num : (8 : ℝ) ≠ 0) hd]
    have he : √3 * (1/√3) = 1 := by field_simp
    have hp := peak_identity (1/√3)
    rw [he, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul] at hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hr.ne')
  · rintro _ ⟨x, hx, rfl⟩
    rw [div_le_div_iff₀ (by positivity : 0 < (1+x^2)^2)
      (by norm_num : (0 : ℝ) < 8)]
    refine le_of_not_gt fun h => ?_
    have hneg := mul_neg_of_pos_of_neg hr (sub_neg.mpr h)
    rw [peak_identity] at hneg
    apply not_le_of_gt hneg
    positivity

end Thermoviscous.Duality
