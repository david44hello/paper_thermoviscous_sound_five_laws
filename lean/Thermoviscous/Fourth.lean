-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Fourth
open Real Filter Topology

def momentJ (g p m₁ m₂ m₃ m₄ : ℝ) :=
  -g*m₄-(g-1)*p^2*m₂^2+(g-1)*p*(1+p^2)*m₁*m₃

def realPart (g p : ℝ) (A B : ℝ → ℝ) (y : ℝ) :=
  y^2*(A y*(g-(g-1)*(p*y)^2*A (p*y))-(g-1)*p*B y*B (p*y))

private lemma tendsto_expansion {F R : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ y : ℝ, 0 < y → F y = a - y^2*R y)
    (hR : Tendsto R (𝓝[>] 0) (𝓝 b)) :
    Tendsto F (𝓝[>] 0) (𝓝 a) := by
  have hid : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun y : ℝ => a - y^2*R y) (𝓝[>] 0)
      (𝓝 (a - (0 : ℝ)^2*b)) :=
    tendsto_const_nhds.sub ((hid.pow 2).mul hR)
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hF y hy).symm

private lemma scaled_realPart (g p m₁ m₂ : ℝ)
    (hc : g*m₂ = (g-1)*p*m₁^2)
    (A B D E : ℝ → ℝ) (y : ℝ) (hy : 0 < y)
    (ha : A y = m₂ - y^2*D y)
    (hb : B y = m₁ - y^2*E y)
    (hbp : B (p*y) = m₁ - (p*y)^2*E (p*y)) :
    realPart g p A B y / y^4 =
      -g*D y - (g-1)*p^2*A y*A (p*y) +
        (g-1)*p*(E y*m₁ + B y*p^2*E (p*y)) := by
  rw [div_eq_iff (pow_ne_zero 4 hy.ne')]
  unfold realPart
  rw [ha, hb, hbp]
  linear_combination y^2 * hc

theorem fourth_order (g p m₁ m₂ m₃ m₄ : ℝ)
    (hp : 0 < p) (hc : g*m₂ = (g-1)*p*m₁^2)
    (A B D E : ℝ → ℝ)
    (hA : ∀ y : ℝ, 0 < y → A y = m₂ - y^2*D y)
    (hB : ∀ y : ℝ, 0 < y → B y = m₁ - y^2*E y)
    (hD : Tendsto D (𝓝[>] 0) (𝓝 m₄)) (hE : Tendsto E (𝓝[>] 0) (𝓝 m₃)) :
    Tendsto (fun y => realPart g p A B y / y^4) (𝓝[>] 0) (𝓝 (momentJ g p m₁ m₂ m₃ m₄)) := by
  have hA₀ : Tendsto A (𝓝[>] 0) (𝓝 m₂) :=
    tendsto_expansion hA hD
  have hB₀ : Tendsto B (𝓝[>] 0) (𝓝 m₁) :=
    tendsto_expansion hB hE
  have hid : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hscale : Tendsto (fun y : ℝ => p*y) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [mul_zero] using hid.const_mul p
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mul_pos hp hy
  have hlim :
      Tendsto (fun y : ℝ =>
        -g*D y - (g-1)*p^2*A y*A (p*y) +
          (g-1)*p*(E y*m₁ + B y*p^2*E (p*y)))
        (𝓝[>] 0)
        (𝓝 (-g*m₄ - (g-1)*p^2*m₂*m₂ +
          (g-1)*p*(m₃*m₁ + m₁*p^2*m₃))) :=
    ((hD.const_mul (-g)).sub
      ((hA₀.const_mul ((g-1)*p^2)).mul (hA₀.comp hscale))).add
      (((hE.mul_const m₁).add
        ((hB₀.mul_const (p^2)).mul (hE.comp hscale))).const_mul ((g-1)*p))
  have hJ : momentJ g p m₁ m₂ m₃ m₄ =
      -g*m₄ - (g-1)*p^2*m₂*m₂ +
        (g-1)*p*(m₃*m₁ + m₁*p^2*m₃) := by
    unfold momentJ
    ring
  rw [hJ]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (scaled_realPart g p m₁ m₂ hc A B D E y hy
    (hA y hy) (hB y hy) (hB (p*y) (mul_pos hp hy))).symm

def disks (n : ℕ) (unitMoment : ℝ) :=
  ((10:ℝ)^8 + 100*100^n) / ((10:ℝ)^8 + 100) * unitMoment

theorem example_negative :
    let a := disks 1 (1/8)
    let b := disks 2 (1/48)
    let c := disks 3 (11/3072)
    let d := disks 4 (19/30720)
    let p := (7/2)*b/a^2
    (7/5)*b = (7/5-1)*p*a^2 ∧ momentJ (7/5) p a b c d < -1/20 := by
  norm_num [disks, momentJ]

end Thermoviscous.Fourth
