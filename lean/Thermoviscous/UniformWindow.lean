-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.UniformWindow
open Real Filter Topology

def thermal (xr k χ : ℝ) := xr * max 1 (k*χ/(1-χ))
def remainder (xr a b χ : ℝ) := xr*(χ*a+b)

theorem uniform (k a b cap : ℝ) (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 < cap) (hu : cap < 1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ xr χ e : ℝ, 0 < xr → xr < δ → 0 < χ → χ ≤ cap →
        0 ≤ e → e ≤ remainder xr a b χ →
        let x := thermal xr k χ
        let z := (1-e/2)*(1-x^2)
        x ≤ 1/2 ∧ e ≤ 1 ∧ 3/8 ≤ z ∧ z ≤ 1 ∧ 1-z ≤ C*xr := by
  let X := 1+k*cap/(1-cap)
  let E := 1+cap*a+b
  have hden : 0 < 1-cap := by linarith
  have hx : 0 < X := by unfold X; positivity
  have he : 0 < E := by unfold E; positivity
  refine ⟨X+E, min (1/(2*X)) (1/E), by positivity, by positivity, ?_⟩
  intro xr χ e hr hd hχ hc h₀ hu' x z
  have hcap : χ/(1-χ) ≤ cap/(1-cap) :=
    (div_le_div_iff₀ (show 0 < 1-χ by linarith) hden).2 (by linarith only [hc])
  have hX : max 1 (k*χ/(1-χ)) ≤ X := by
    unfold X
    apply max_le
    · exact le_add_of_nonneg_right (by positivity)
    · rw [mul_div_assoc,mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hcap hk.le).trans (le_add_of_nonneg_left zero_le_one)
  have he' : e ≤ xr*E := by
    refine hu'.trans (mul_le_mul_of_nonneg_left ?_ hr.le)
    unfold E
    linarith only [mul_le_mul_of_nonneg_right hc ha]
  have hpos : 0 ≤ x := mul_nonneg hr.le (le_max_of_le_left zero_le_one)
  have hx' : x ≤ xr*X := mul_le_mul_of_nonneg_left hX hr.le
  have hhalf : x ≤ 1/2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*X)).mp (lt_min_iff.mp hd).1
    linarith only [h,hx']
  have hone : e ≤ 1 :=
    he'.trans ((lt_div_iff₀ he).mp (lt_min_iff.mp hd).2).le
  refine ⟨hhalf,hone,?_,?_,?_⟩
  · have h := mul_le_mul (show (1:ℝ)/2 ≤ 1-e/2 by linarith)
      (show (3:ℝ)/4 ≤ 1-x^2 by nlinarith) (by norm_num) (by linarith)
    unfold z
    linarith only [h]
  · unfold z
    nlinarith only [h₀, sq_nonneg x, mul_nonneg (show 0 ≤ 1-e/2 by linarith) (sq_nonneg x)]
  · unfold z
    nlinarith only [mul_nonneg h₀ (sq_nonneg x), h₀, hx',he',
      show x^2 ≤ x by nlinarith]

theorem divergence (xr k : ℝ) (h : 0 < xr) (hk : 0 < k) :
    Tendsto (thermal xr k) (𝓝[<] 1) atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  let c := max b 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd : 1 - xr*k/(2*c) < 1 := sub_lt_self _ (by positivity)
  have hl : ∀ᶠ χ in 𝓝[<] (1:ℝ), 1/2 < χ :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  have hu : ∀ᶠ χ in 𝓝[<] (1:ℝ), 1 - xr*k/(2*c) < χ :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hd)
  filter_upwards [self_mem_nhdsWithin,hl,hu] with χ hχ hχ' hnear
  have hχ1 : χ < 1 := hχ
  have hsmall : 1-χ < xr*k/(2*c) := by linarith
  rw [lt_div_iff₀ (by positivity)] at hsmall
  unfold thermal
  refine (le_max_left b 1).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_max_right 1 (k*χ/(1-χ))) h.le))
  change c ≤ xr*(k*χ/(1-χ))
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
  linarith only [hsmall, mul_lt_mul_of_pos_left hχ' (mul_pos h hk)]

theorem debye (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun T : ℝ => (a*T^3/(b/T+a*T^3))^2 / T^8)
      (𝓝[>] 0) (𝓝 ((a/b)^2)) := by
  have h0 : Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := ((tendsto_const_nhds (x := a)).div
    ((tendsto_const_nhds (x := b)).add ((h0.pow 4).const_mul a))
      (by simpa using hb.ne')).pow 2
  rw [zero_pow (by decide : 4 ≠ 0),mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have ht : 0 < T := hT
  change (a/(b+a*T^4))^2 = _
  field_simp

end Thermoviscous.UniformWindow
