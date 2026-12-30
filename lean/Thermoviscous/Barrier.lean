-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Prism

@[expose] public section
noncomputable section
namespace Thermoviscous.Prism
open Real Filter Topology

/-- The sign-determining real part for one common spectrum, using
thermal frequency x and viscous frequency y. -/
def signPart (γ x y a b B C : ℝ) :=
  y^2 * a * (1+(γ-1)*C) - (γ-1)*(y*b)*(x*B)

private theorem slower {w t : ℕ → ℝ} {x y A B C a b c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i) (hx : 0 < x) (h : x ≤ y)
    (dx : Data w t x A B C) (dy : Data w t y a b c) (hon : HasSum w 1) :
    (y*b)*(x*B) ≤ y^2*a*C := by
  have hy := hx.trans_le h
  obtain ⟨hA,hB,hC,_,hn⟩ := normalized hx hon hw ht dx
  obtain ⟨ha,hb,hc,_,hm⟩ := normalized hy hon hw ht dy
  have hmono : c ≤ C := by
    refine hasSum_le ?_ dy.hc dx.hc
    intro i
    unfold integrand
    have hp := hw i
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hp (by positivity)
      (add_le_add_right (pow_le_pow_left₀ hx.le h 2) _)) (sq_nonneg _)
  have hx' : x^2*A ≤ y^2*a := by linarith only [hmono,hn,hm]
  have h1 : (y*b)^2 ≤ y^2*a*C := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((cs hw dy ha).trans (mul_le_mul_of_nonneg_left hmono ha.le)) (sq_nonneg _)
  have h2 : (x*B)^2 ≤ y^2*a*C := by
    rw [mul_pow]
    calc
      _ ≤ x^2*(A*C) := mul_le_mul_of_nonneg_left (cs hw dx hA) (sq_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hx' hC.le
  nlinarith only [h1,h2,sq_nonneg (y*b-x*B)]

/-- Theorem 6.1(2), sufficiency, including the critical Prandtl number.
No smoothness or common finite cutoff on the pore spectrum is needed. -/
theorem universal_barrier {w t : ℕ → ℝ} {γ x y A B C a b c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i) (hon : HasSum w 1)
    (hg : 1 < γ) (hx : 0 < x) (hy : 0 < y)
    (hpr : x/y ≤ γ/(γ-1)) (dx : Data w t x A B C) (dy : Data w t y a b c) :
    0 < signPart γ x y a b B C := by
  have hg1 : 0 < γ-1 := by linarith
  obtain ⟨hA,hB,hC,hCu,_⟩ := normalized hx hon hw ht dx
  obtain ⟨ha,_,_,_,_⟩ := normalized hy hon hw ht dy
  unfold signPart
  rcases le_total x y with h|h
  · have he := mul_le_mul_of_nonneg_left (slower hw ht hx h dx dy hon) hg1.le
    linarith only [he, show 0 < y^2*a by positivity]
  · have hm := mean_order hw ht hy h dx dy ha hA
    have hcross : b*B ≤ a*C := by
      have hcs := cs hw dx hA
      rw [div_le_div_iff₀ ha hA] at hm
      apply le_of_mul_le_mul_left _ hA
      linarith only [mul_le_mul_of_nonneg_right hm hB.le, mul_le_mul_of_nonneg_left hcs ha.le]
    rw [div_le_div_iff₀ hy hg1] at hpr
    have hz : 0 < y^2*a*(1-C) := mul_pos (by positivity) (sub_pos.mpr hCu)
    have hp := mul_nonneg (show 0 ≤ y*a*C by positivity) (sub_nonneg.mpr hpr)
    linarith only [hz, hp, mul_le_mul_of_nonneg_left hcross
      (show 0 ≤ (γ-1)*y*x by positivity)]

/-- Passage from the sign of the real part to the strict ratio. -/
theorem sub_darcy {w t : ℕ → ℝ} {γ x y A B C a b c u v d : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i) (hon : HasSum w 1)
    (hg : 1 < γ) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hd : 0 < d)
    (hpr : x/y ≤ γ/(γ-1)) (dx : Data w t x A B C) (dy : Data w t y a b c)
    (hdisp : u^2-v^2 = d * signPart γ x y a b B C) :
    |v|/u < 1 := by
  have hpos := mul_pos hd (universal_barrier hw ht hon hg hx hy hpr dx dy)
  rw [div_lt_one hu]
  nlinarith [sq_abs v, abs_nonneg v]

end Thermoviscous.Prism
