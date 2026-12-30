-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Duct
public import Thermoviscous.Transition

@[expose] public section
noncomputable section
namespace Thermoviscous.Transition
open Real Filter Topology

open Prism

/-- Here y = ω/ν. The two normalized spectral measures may differ.
Multiplying the imaginary density by y removes its pole before passage
to the static limit. -/
def den (q : Duct) (y : ℝ) := y^2*(q.A y)^2+(q.B y)^2

def realDensity (q : Duct) (a y : ℝ) := a*q.A y/den q y
def lossDensity (q : Duct) (a y : ℝ) := a*q.B y/den q y/y
def realHeat (q : Duct) (γ p y : ℝ) := 1+(γ-1)*q.C (p*y)
def lossHeat (q : Duct) (γ p y : ℝ) := (γ-1)*(p*y)*q.B (p*y)

def product (v t : Duct) (a γ p y : ℝ) :=
  realDensity v a y * realHeat t γ p y - lossDensity v a y * lossHeat t γ p y

theorem density (q : Duct) (a : ℝ) :
    Tendsto (realDensity q a) (𝓝[>] 0) (𝓝 (a*q.alpha)) ∧
    Tendsto (fun y => y*lossDensity q a y) (𝓝[>] 0) (𝓝 (a/q.m₁)) := by
  obtain ⟨ha,hb,_⟩ := limits q
  have hm := first_positive q
  have nh : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hden : Tendsto (den q) (𝓝[>] 0) (𝓝 (q.m₁^2)) := by
    change Tendsto (fun y => y^2*(q.A y)^2+(q.B y)^2) (𝓝[>] 0) (𝓝 (q.m₁^2))
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add] using
      ((nh.pow 2).mul (ha.pow 2)).add (hb.pow 2)
  constructor
  · unfold Duct.alpha
    rw [← mul_div_assoc]
    exact (ha.const_mul a).div hden (by positivity)
  · have h := (hb.const_mul a).div hden (by positivity)
    rw [show a*q.m₁/q.m₁^2 = a/q.m₁ by field_simp] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (mul_div_cancel₀ _ (show 0 < y from hy).ne').symm

theorem heat (q : Duct) (γ p : ℝ) (hp : 0 < p) :
    Tendsto (realHeat q γ p) (𝓝[>] 0) (𝓝 γ) ∧
    Tendsto (fun y => lossHeat q γ p y / y) (𝓝[>] 0) (𝓝 ((γ-1)*p*q.m₁)) := by
  obtain ⟨_,hb,hc⟩ := limits q
  have hpy : Tendsto (fun y : ℝ => p*y) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have nh : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using nh.const_mul p
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mul_pos hp hy
  constructor
  · have h := (tendsto_const_nhds (x := (1:ℝ))).add ((hc.comp hpy).const_mul (γ-1))
    rw [show (1:ℝ)+(γ-1)*1 = γ by ring] at h
    exact h
  · refine ((hb.comp hpy).const_mul ((γ-1)*p)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hpos : 0 < y := hy
    simp only [Function.comp_apply,lossHeat]
    field_simp

/-- Theorem 6.1(3). No first-order or second-order response expansion
is required as an input. The frequency is measured in units of ν.
The viscous mass is φ/a, the thermal mass φ, with a = α∞. -/
theorem transition (v t : Duct) (γ p a φ : ℝ) (hg : 1 < γ)
    (hp : 0 < p) (ha : 0 < a) (hφ : 0 < φ) :
    let α := a*v.alpha
    let k := φ/a*v.m₁
    let kt := φ*t.m₁
    Tendsto (product v t a γ p) (𝓝[>] 0) (𝓝 (α*γ-(γ-1)*p*(kt/k))) ∧
    (α*γ-(γ-1)*p*(kt/k) < 0 ↔ kt/(α*k) > critical γ p) ∧
    (kt/(α*k) > critical γ p → ∀ᶠ y in 𝓝[>] (0:ℝ), product v t a γ p y < 0) ∧
    (kt/(α*k) < critical γ p → ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < product v t a γ p y) := by
  intro α k kt
  have hm := first_positive v
  have hm2 : 0 < v.m₂ := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < v.w i := by
      by_contra! h
      have := hasSum_le h v.mass hasSum_zero
      norm_num at this
    exact (div_pos hi (pow_pos (v.ht i) 2)).trans_le
      (le_hasSum v.h₂ i (fun j _ => div_nonneg (v.hw j) (sq_nonneg _)))
  have hα : 0 < α := by unfold α Duct.alpha; positivity
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨h₁,h₂⟩ := density v a
  obtain ⟨h₃,h₄⟩ := heat t γ p hp
  rw [show a/v.m₁ = φ*1/k by unfold k; field_simp] at h₂
  rw [show (γ-1)*p*t.m₁ = (γ-1)*p*kt/(φ*1) by unfold kt; field_simp] at h₄
  exact low_frequency _ _ _ _ γ p α k kt φ 1 hg hp hα hk hφ one_pos h₁ h₂ h₃ h₄

end Thermoviscous.Transition
