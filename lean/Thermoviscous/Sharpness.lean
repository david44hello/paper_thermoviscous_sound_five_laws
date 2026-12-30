-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Attenuation

@[expose] public section
noncomputable section
namespace Thermoviscous.Attenuation
open Real Filter Topology

/-- A single nonzero residue, with all other weights zero. -/
def pole (a : ℝ) (i : ℕ) := if i = 0 then a else 0

def oneViscous (z : ℝ) (hz : 0 < z) :
    Viscous (z/(1+z^2)) (1/(1+z^2)) where
  mass := pole 1
  rate := fun _ => z
  mass_nonneg := by intro i; simp [pole]; split <;> norm_num
  nontrivial := ⟨0, by simp [pole]⟩
  rate_pos := fun _ => hz
  realSum := by
    convert hasSum_single (0 : ℕ)
      (f := fun i => pole 1 i * z / (1+z^2)) (fun i h => by simp [pole,h]) using 1
    simp [pole]
  lossSum := by
    convert hasSum_single (0 : ℕ)
      (f := fun i => pole 1 i / (1+z^2)) (fun i h => by simp [pole,h]) using 1
    simp [pole]

def oneThermal (s : ℝ) (hs : 0 < s) :
    Thermal (s^2) (2*s^2/(1+s^2)) ((s^2-1)*s/(1+s^2)) where
  weight := pole 1
  t := fun _ => s
  weight_nonneg := by intro i; simp [pole]; split <;> norm_num
  total := by
    convert hasSum_single (0 : ℕ) (f := pole 1) (fun i h => by simp [pole,h]) using 1
    simp [pole]
  time_pos := fun _ => hs
  realSum := by
    convert hasSum_single (0 : ℕ)
      (f := fun i => pole 1 i * ((s^2+s^2)/(1+s^2))) (fun i h => by simp [pole,h]) using 1
    simp [pole, two_mul]
  lossSum := by
    convert hasSum_single (0 : ℕ)
      (f := fun i => pole 1 i * ((s^2-1)*s/(1+s^2))) (fun i h => by simp [pole,h]) using 1
    simp [pole]

/-- Every attenuation ratio r strictly between 1 and √γ occurs in the
independent one-pole class. This makes no claim about realizing the
two spectra simultaneously in a particular geometry. -/
theorem realize_ratio (γ r : ℝ) (hg : 1 < γ) (hr : 1 < r) (hu : r < √γ) :
    ∃ X Y B C d : ℝ, Nonempty (Viscous X Y) ∧ Nonempty (Thermal γ B C) ∧
      0 < d ∧ 1-r^2 = d*(Y*B-X*C) ∧ 2*r = d*(Y*C+X*B) := by
  let s := √γ
  have hs : 1 < s := lt_trans hr hu
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have hsq : s^2 = γ := Real.sq_sqrt (by linarith)
  let B := 2*s^2/(1+s^2)
  let C := (s^2-1)*s/(1+s^2)
  let u := (1-r^2)*B + 2*r*C
  let v := 2*r*B - (1-r^2)*C
  have hb : 0 < B := by unfold B; positivity
  have hc : 0 < C := by
    have : 0 < s^2-1 := by nlinarith
    unfold C
    positivity
  have hu0 : 0 < u := by
    have he : u = 2*s*(s-r)*(1+s*r)/(1+s^2) := by
      unfold u B C
      ring
    rw [he]
    have : 0 < s-r := sub_pos.mpr hu
    positivity
  have hv : 0 < v := sub_pos.mpr
    (lt_trans (mul_neg_of_neg_of_pos (by nlinarith : 1-r^2 < 0) hc) (by positivity))
  let z := v/u
  have hz : 0 < z := div_pos hv hu0
  have hden : 0 < B^2+C^2 := by positivity
  refine ⟨z/(1+z^2), 1/(1+z^2), B, C, u*(1+z^2)/(B^2+C^2),
    ⟨oneViscous z hz⟩, ?_, by positivity, ?_, ?_⟩
  · have hp : Thermal (s^2) B C := oneThermal s hs0
    rw [hsq] at hp
    exact ⟨hp⟩
  · have hzu : z*u = v := div_mul_cancel₀ v hu0.ne'
    field_simp
    unfold u v at *
    linear_combination C*hzu
  · have hzu : z*u = v := div_mul_cancel₀ v hu0.ne'
    field_simp
    unfold u v at *
    linear_combination -B*hzu

theorem sharp (γ b : ℝ) (hg : 1 < γ) (hb : b < √γ) :
    ∃ r X Y B C d : ℝ, b < r ∧ Nonempty (Viscous X Y) ∧
      Nonempty (Thermal γ B C) ∧ 0 < d ∧
      1-r^2 = d*(Y*B-X*C) ∧ 2*r = d*(Y*C+X*B) := by
  have hs : 1 < √γ := by
    nlinarith [Real.sqrt_nonneg γ, Real.sq_sqrt (by linarith : 0 ≤ γ)]
  obtain ⟨r, hr, hu⟩ := exists_between (max_lt hs hb)
  obtain ⟨X,Y,B,C,d,rest⟩ := realize_ratio γ r hg (lt_of_le_of_lt (le_max_left _ _) hr) hu
  exact ⟨r,X,Y,B,C,d,lt_of_le_of_lt (le_max_right _ _) hr,rest⟩

end Thermoviscous.Attenuation
