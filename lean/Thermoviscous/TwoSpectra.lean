-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Critical
public import Thermoviscous.StaticLimit

@[expose] public section
noncomputable section
namespace Thermoviscous.Transition
open Filter Topology Prism PrismLimits Asymptotics

/- The two measures are normalized independently. Duct stores a positive
probability spectrum with the first two inverse moments. A shared
spectrum is not required here. Frequencies are measured in units of ν. -/

def wave (v t : Duct) (a γ p ν c : ℝ) (k : ℝ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → 0 < (k y).re ∧
    (k y)^2 = (((ν*y/c)^2 : ℝ):ℂ) *
      (⟨realDensity v a y, -lossDensity v a y⟩:ℂ) *
      (⟨realHeat t γ p y, -lossHeat t γ p y⟩:ℂ)

theorem ratios {v t : Duct} {a γ p ν c : ℝ} {k : ℝ → ℂ}
    (hw : wave v t a γ p ν c k) (hν : 0 < ν) (hc : 0 < c) {y : ℝ} (hy : 0 < y) :
    (1 < |(k y).im|/(k y).re ↔ product v t a γ p y < 0) ∧
    (|(k y).im|/(k y).re < 1 ↔ 0 < product v t a γ p y) := by
  obtain ⟨hr,he⟩ := hw y hy
  apply attenuation_sign _ _ _ ((ν*y/c)^2) hr (by positivity)
  have h := congrArg Complex.re he
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h
  unfold product
  linear_combination h

theorem wave_transition {v t : Duct} {a γ p ν c : ℝ} {k : ℝ → ℂ}
    (hw : wave v t a γ p ν c k) (hν : 0 < ν) (hc : 0 < c)
    (hg : 1 < γ) (hp : 0 < p) (ha : 0 < a) {φ : ℝ} (hφ : 0 < φ) :
    let G := (φ*t.m₁)/(a*v.alpha*(φ/a*v.m₁))
    (critical γ p < G → ∀ᶠ y in 𝓝[>] (0:ℝ), 1 < |(k y).im|/(k y).re) ∧
    (G < critical γ p → ∀ᶠ y in 𝓝[>] (0:ℝ), |(k y).im|/(k y).re < 1) := by
  obtain ⟨_,_,hs,hi⟩ := transition v t γ p a φ hg hp ha hφ
  constructor
  · intro h
    filter_upwards [self_mem_nhdsWithin,hs h] with y hy hed
    exact (ratios hw hν hc hy).1.mpr hed
  · intro h
    filter_upwards [self_mem_nhdsWithin,hi h] with y hy hed
    exact (ratios hw hν hc hy).2.mpr hed

private theorem B_residual (v : Duct)
    (hs : Summable (fun i => v.w i * v.time i ^ 3)) {y : ℝ} (hy : 0 < y) :
    v.B y = v.m₁-y^2*moment v.w v.time 3 y := by
  rw [(v.coordinates y hy).2]
  exact residual v.w v.time v.hw v.time_pos 1 _ (by
    simpa only [Duct.time,pow_one,div_eq_mul_inv] using v.h₁) hs y

/-- The quadratic coefficient of the real dispersive product at G = Gc.
v3, v4 and t3 are moments of the normalized viscous and thermal measures. -/
def quadratic (v t : Duct) (a γ p v3 v4 t3 : ℝ) :=
  a/v.m₁^2 * (-γ*v4 - (γ-1)*p^2*v.m₂*t.m₂ +
    (γ-1)*p*(v3*t.m₁ + p^2*v.m₁*t3))

theorem quadratic_limit (v t : Duct) {a γ p φ v3 v4 t3 : ℝ}
    (hg : 1 < γ) (hp : 0 < p) (ha : 0 < a) (hφ : 0 < φ)
    (he : (φ*t.m₁)/(a*v.alpha*(φ/a*v.m₁)) = critical γ p)
    (hv3 : HasSum (fun i => v.w i * v.time i ^ 3) v3)
    (hv4 : HasSum (fun i => v.w i * v.time i ^ 4) v4)
    (ht3 : HasSum (fun i => t.w i * t.time i ^ 3) t3) :
    Tendsto (fun y => product v t a γ p y / y^2) (𝓝[>] 0)
      (𝓝 (quadratic v t a γ p v3 v4 t3)) := by
  have hm := first_positive v
  have hn : 0 < v.m₂ := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < v.w i := by
      by_contra! h
      have := hasSum_le h v.mass hasSum_zero
      norm_num at this
    exact (div_pos hi (pow_pos (v.ht i) 2)).trans_le
      (le_hasSum v.h₂ i (fun j _ => div_nonneg (v.hw j) (sq_nonneg _)))
  have hcrit : γ*v.m₂ = (γ-1)*p*v.m₁*t.m₁ := by
    have hgp : 0 < γ-1 := sub_pos.mpr hg
    unfold critical Duct.alpha at he
    field_simp at he
    linarith only [he]
  have h0 : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpy : Tendsto (fun y : ℝ => p*y) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using h0.const_mul p, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact mul_pos hp hy
  obtain ⟨hA,hB,_⟩ := limits v
  have hd : Tendsto (den v) (𝓝[>] 0) (𝓝 (v.m₁^2)) := by
    change Tendsto (fun y => y^2*(v.A y)^2+(v.B y)^2) (𝓝[>] 0) (𝓝 (v.m₁^2))
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add] using
      ((h0.pow 2).mul (hA.pow 2)).add (hB.pow 2)
  have h3 := limit _ _ v.hw v.time_pos 3 _ hv3
  have h4 := limit _ _ v.hw v.time_pos 4 _ hv4
  have ht := (limit _ _ t.hw t.time_pos 3 _ ht3).comp hpy
  have hb := (((h4.const_mul (-γ)).sub
    (((hA.const_mul ((γ-1)*p^2))).mul ((limits t).1.comp hpy))).add
      (((h3.mul_const t.m₁).add ((hB.const_mul (p^2)).mul ht)).const_mul ((γ-1)*p)))
  have h := ((tendsto_const_nhds (x := a)).div hd (by positivity)).mul hb
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < y := hy
  have hpy' := mul_pos hp hy'
  have hC : t.C (p*y) = 1-(p*y)^2*t.A (p*y) := by
    linarith only [(normalized hpy' t.mass t.hw t.ht (t.hresp _ hpy')).2.2.2.2]
  have h2 : HasSum (fun i => v.w i * v.time i ^ 2) v.m₂ := by
    simpa only [Duct.time,inv_pow,div_eq_mul_inv] using v.h₂
  have hU : v.A y = v.m₂-y^2*moment v.w v.time 4 y := by
    rw [(v.coordinates y hy').1]
    exact residual v.w v.time v.hw v.time_pos 2 _ h2 hv4.summable y
  have hV := B_residual v hv3.summable hy'
  have hT := B_residual t ht3.summable hpy'
  have hd' : 0 < den v y := by
    have hB' := (normalized hy' v.mass v.hw v.ht (v.hresp _ hy')).2.1
    unfold den
    positivity
  simp only [Pi.div_apply,Function.comp_apply,product,realDensity,realHeat,lossDensity,lossHeat,hC]
  field_simp
  linear_combination -γ*hU + (γ-1)*p*t.m₁*hV + (γ-1)*p*v.B y*hT - hcrit

end Thermoviscous.Transition
