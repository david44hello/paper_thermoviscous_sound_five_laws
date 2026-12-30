-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Attenuation
open Real Filter Topology

/-- Viscous rates in units of ω/ν. The weights carry the porosity factor.
The two coordinates represent the scaled response Y - iX before inversion
of the positive denominator X² + Y² in the effective density. -/
structure Viscous (X Y : ℝ) where
  mass : ℕ → ℝ
  rate : ℕ → ℝ
  mass_nonneg : ∀ i, 0 ≤ mass i
  nontrivial : ∃ i, 0 < mass i
  rate_pos : ∀ i, 0 < rate i
  realSum : HasSum (fun i => mass i * rate i / (1 + rate i ^ 2)) X
  lossSum : HasSum (fun i => mass i / (1 + rate i ^ 2)) Y

/-- Normalized heat spectrum. The thermal factor is B - iC, with
t = ω/(α λ). The baseline 1 is distributed over the probability weights. -/
structure Thermal (γ B C : ℝ) where
  weight : ℕ → ℝ
  t : ℕ → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  total : HasSum weight 1
  time_pos : ∀ i, 0 < t i
  realSum : HasSum (fun i => weight i * ((γ + t i ^ 2) / (1 + t i ^ 2))) B
  lossSum : HasSum (fun i => weight i * ((γ - 1) * t i / (1 + t i ^ 2))) C

theorem viscous_positive {X Y : ℝ} (v : Viscous X Y) : 0 < X ∧ 0 < Y := by
  obtain ⟨i, hi⟩ := v.nontrivial
  have ht := v.rate_pos i
  constructor
  · refine lt_of_lt_of_le ?_ (le_hasSum v.realSum i ?_)
    · positivity
    · intro j _
      have := v.mass_nonneg j
      have := v.rate_pos j
      positivity
  · refine lt_of_lt_of_le ?_ (le_hasSum v.lossSum i ?_)
    · positivity
    · intro j _
      have := v.mass_nonneg j
      positivity

/-- The support line of the thermal disk is tangent at t = √γ. -/
theorem thermal_sector {γ B C : ℝ} (hγ : 1 < γ) (p : Thermal γ B C) :
    1 ≤ B ∧ 0 ≤ C ∧ 2 * √γ * C ≤ (γ - 1) * B := by
  have h : 0 < γ - 1 := by linarith
  refine ⟨hasSum_le ?_ p.total p.realSum, hasSum_le ?_ hasSum_zero p.lossSum,
    hasSum_le ?_ (p.lossSum.mul_left (2 * √γ)) (p.realSum.mul_left (γ - 1))⟩
  · intro i
    have hw := p.weight_nonneg i
    apply le_mul_of_one_le_right hw
    exact (one_le_div (by positivity)).2 (by linarith)
  · intro i
    have hw := p.weight_nonneg i
    have ht := p.time_pos i
    positivity
  · intro i
    have hw := p.weight_nonneg i
    have hsq : 2 * √γ * p.t i ≤ γ + p.t i ^ 2 := by
      nlinarith [sq_nonneg (√γ - p.t i), Real.sq_sqrt (by linarith : 0 ≤ γ)]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hsq hw]

/-- Theorem 6.1(1). For k = x - iy the two equations are the real and
negative imaginary parts of k² = d (Y - iX)(B - iC). In physical units
d = (ω/c₀)² φ/(X² + Y²). The two spectra need not coincide. -/
theorem gas_ceiling {γ B C X Y x y d : ℝ} (hγ : 1 < γ)
    (v : Viscous X Y) (p : Thermal γ B C)
    (hd : 0 < d) (hx : 0 < x) (hy : 0 ≤ y)
    (hre : x^2-y^2 = d*(Y*B-X*C)) (him : 2*x*y = d*(Y*C+X*B)) :
    |(-y)| / x < √γ := by
  obtain ⟨hX, hY⟩ := viscous_positive v
  obtain ⟨hB, hC, hbound⟩ := thermal_sector hγ p
  have h : 0 < γ - 1 := by linarith
  have hs : 0 < √γ := by positivity
  have hb : 0 < B := by linarith
  have hpos : 0 < d * (Y * (2 * √γ * B + (γ - 1) * C) +
      X * ((γ - 1) * B - 2 * √γ * C)) := by
    have := sub_nonneg.mpr hbound
    positivity
  have key : 0 < (√γ*x-y)*(x+√γ*y) := by
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ γ)
    have heq : 2*((√γ*x-y)*(x+√γ*y)) =
        d*(Y * (2 * √γ * B + (γ - 1) * C) + X * ((γ - 1) * B - 2 * √γ * C)) := by
      linear_combination 2*√γ*hre + (γ - 1)*him + 2*x*y*hsq
    linarith only [hpos, heq]
  rw [abs_neg, abs_of_nonneg hy, div_lt_iff₀ hx]
  exact sub_pos.mp (pos_of_mul_pos_left key (by positivity))

end Thermoviscous.Attenuation
