-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Impedance
open Real Filter Topology

def rate (A b c D Z : ℝ) := (b*Z - A*Z^2)/(c*Z+D)
def best (A b c D : ℝ) := b^2/(A*D)/(1+√(1+b*c/(A*D)))^2

theorem positive_denominator (A b c D Z : ℝ) (hA : 0 < A)
    (h : (b-c)^2 < 4*A*D) (_hz : 0 < b*Z - A*Z^2) :
    b*Z - A*Z^2 < c*Z+D := by
  by_contra! hle
  have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 4*A by positivity)
  nlinarith only [h, hmul, sq_nonneg (2*A*Z - (b-c))]

theorem impedance (A b c D : ℝ) (ha : 0 < A) (hd : 0 < D)
    (hb : 0 < b) (h : (b-c)^2 < 4*A*D) :
    IsGreatest {e : ℝ | ∃ Z : ℝ, 0 < Z ∧ 0 < b*Z - A*Z^2 ∧ e = rate A b c D Z}
      (best A b c D) ∧ best A b c D < 1 := by
  have had : 0 < A*D := mul_pos ha hd
  have hratio : -1 < b*c/(A*D) := by
    apply (lt_div_iff₀ had).2
    nlinarith only [h, sq_nonneg (b+c)]
  have hrad : 0 < 1+b*c/(A*D) := by
    linarith only [hratio]
  let t := √(1+b*c/(A*D))
  have ht : 0 < t := Real.sqrt_pos.2 hrad
  have ht2 : t^2 = 1+b*c/(A*D) := Real.sq_sqrt hrad.le
  have ht1 : 0 < 1+t := by positivity
  have hbc : b*c = (t^2-1)*(A*D) := by
    apply (div_eq_iff had.ne').mp
    linarith only [ht2]
  let z := b/(A*(1+t))
  have haz : 0 < A*(1+t) := mul_pos ha ht1
  have hz : 0 < z := div_pos hb haz
  have hbz : b = z*(A*(1+t)) := by
    apply (div_eq_iff haz.ne').mp
    rfl
  have hcz : c*z = D*(t-1) := by
    apply mul_right_cancel₀ haz.ne'
    calc
      c*z*(A*(1+t)) = b*c := by rw [hbz]; ring
      _ = D*(t-1)*(A*(1+t)) := by rw [hbc]; ring
  have hden : 0 < c*z+D := by
    rw [hcz]
    nlinarith only [mul_pos hd ht]
  have hwork : 0 < b*z - A*z^2 := by
    calc
      0 < A*z^2*t := by positivity
      _ = b*z - A*z^2 := by rw [hbz]; ring
  have heta : best A b c D = A*z^2/D := by
    change b^2/(A*D)/(1+t)^2 = A*z^2/D
    rw [hbz]
    field_simp
  have hconst : best A b c D * D = A*z^2 :=
    (eq_div_iff hd.ne').mp heta
  have hlin : best A b c D * c = b - 2*A*z := by
    calc
      best A b c D * c = A*z^2/D*c := by rw [heta]
      _ = A*z*(c*z)/D := by ring
      _ = A*z*(D*(t-1))/D := by rw [hcz]
      _ = b - 2*A*z := by
        apply (div_eq_iff hd.ne').2
        rw [hbz]
        ring
  have hgap (Z : ℝ) :
      best A b c D * (c*Z+D) - (b*Z - A*Z^2) = A*(Z-z)^2 := by
    rw [mul_add, ← mul_assoc, hlin, hconst]
    ring
  have hatt : best A b c D = rate A b c D z := by
    unfold rate
    apply (eq_div_iff hden.ne').2
    apply sub_eq_zero.mp
    simpa using hgap z
  refine ⟨⟨⟨z, hz, hwork, hatt⟩, ?_⟩, ?_⟩
  · rintro e ⟨Z, _, hw, rfl⟩
    have hpos : 0 < c*Z+D :=
      hw.trans (positive_denominator A b c D Z ha h hw)
    unfold rate
    apply (div_le_iff₀ hpos).2
    apply sub_nonneg.mp
    rw [hgap]
    exact mul_nonneg ha.le (sq_nonneg _)
  · rw [hatt]
    unfold rate
    exact (div_lt_one hden).2
      (positive_denominator A b c D z ha h hwork)

end Thermoviscous.Impedance
