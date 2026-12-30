-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Attenuation
public import Thermoviscous.Duct

@[expose] public section
noncomputable section
namespace Thermoviscous.Dispersion
open Real Filter Topology

open Prism Attenuation

/-- With positive-frequency convention, k² (Y + iX) = s (B − iC).
For the scaled viscous permeability X − iY, s = φ(ω/c₀)².
The sign of Im k follows from the equation on the positive real branch. -/
theorem wavelength {γ X Y B C s : ℝ} (k : ℂ)
    (hg : 1 < γ) (hs : 0 < s) (hr : 0 < k.re)
    (visc : Viscous X Y) (thermal : Thermal γ B C)
    (h : k^2 * (⟨Y,X⟩ : ℂ) = (s : ℂ) * (⟨B,-C⟩ : ℂ)) :
    k.im < 0 ∧ |k.im|/k.re < √γ := by
  obtain ⟨hx,hy⟩ := viscous_positive visc
  obtain ⟨hb,hc,_⟩ := thermal_sector hg thermal
  have hB : 0 < B := by linarith
  have hd : 0 < X^2+Y^2 := by positivity
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp only [sq,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero] at a b
  have he : k.re^2-(-k.im)^2 = s/(X^2+Y^2)*(Y*B-X*C) := by
    field_simp
    linear_combination Y*a + X*b
  have hi : 2*k.re*(-k.im) = s/(X^2+Y^2)*(Y*C+X*B) := by
    field_simp
    linear_combination X*a - Y*b
  have hn : 0 < -k.im := pos_of_mul_pos_right (hi.symm ▸
    (show 0 < s/(X^2+Y^2)*(Y*C+X*B) by positivity)) (by positivity)
  refine ⟨by linarith, ?_⟩
  simpa using gas_ceiling hg visc thermal (div_pos hs hd) hr hn.le he hi

/-- The normalized prismatic dispersion law after clearing the
nonzero denominator. The viscous frequency is y, the thermal one p y. -/
def prismatic (q : Duct) (γ p y : ℝ) (k : ℂ) : Prop :=
  k^2 * (⟨y^2*q.A y, y*q.B y⟩ : ℂ) =
    (⟨1+(γ-1)*q.C (p*y), -(γ-1)*(p*y)*q.B (p*y)⟩ : ℂ)

theorem ratio_test (q : Duct) (γ p y : ℝ) (k : ℂ)
    (hy : 0 < y) (hk : 0 < k.re) (h : prismatic q γ p y k) :
    (|k.im|/k.re < 1 ↔ 0 < q.test γ p y) ∧
    (1 < |k.im|/k.re ↔ q.test γ p y < 0) := by
  obtain ⟨ha,hb,_,_,_⟩ := normalized hy q.mass q.hw q.ht (q.hresp y hy)
  have hd : 0 < (y^2*q.A y)^2 + (y*q.B y)^2 := by positivity
  unfold prismatic at h
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp only [sq,Complex.mul_re,Complex.mul_im] at a b
  have he : (k.re^2-k.im^2)*((y^2*q.A y)^2+(y*q.B y)^2) = q.test γ p y := by
    unfold Duct.test signPart
    linear_combination (y^2*q.A y)*a + (y*q.B y)*b
  have hneg (a b : ℝ) (hb : 0 < b) : a*b < 0 ↔ a < 0 := by
    constructor
    · exact fun h => lt_of_not_ge (fun ha => h.not_ge (mul_nonneg ha hb.le))
    · exact fun h => mul_neg_of_neg_of_pos h hb
  rw [← he, mul_pos_iff_of_pos_right hd, hneg _ _ hd,
    div_lt_one hk, one_lt_div hk]
  constructor <;> constructor <;> intro h' <;> nlinarith [sq_abs k.im, abs_nonneg k.im]

/-- Theorem 6.1(2) on a family with sharp static tortuosity infimum.
The geometric approximation is uniform neither in frequency nor in the duct. -/
theorem prismatic_iff (family : Set Duct) (γ p : ℝ) (k : Duct → ℝ → ℂ)
    (hg : 1 < γ) (hp : 0 < p)
    (happrox : ∀ a : ℝ, 1 < a → ∃ q ∈ family, q.alpha < a)
    (hs : ∀ q ∈ family, ∀ y : ℝ, 0 < y →
      0 < (k q y).re ∧ prismatic q γ p y (k q y)) :
    (∀ q ∈ family, ∀ y : ℝ, 0 < y → |(k q y).im|/(k q y).re < 1) ↔
       p ≤ γ/(γ-1) := by
  rw [← barrier_iff family hg hp happrox]
  refine forall_congr' fun q => forall_congr' fun hq =>
    forall_congr' fun y => forall_congr' fun hy => ?_
  exact (ratio_test q γ p y (k q y) hy (hs q hq y hy).1 (hs q hq y hy).2).1

end Thermoviscous.Dispersion
