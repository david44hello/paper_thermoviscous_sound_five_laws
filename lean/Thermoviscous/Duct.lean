-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Barrier
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
noncomputable section
namespace Thermoviscous.Prism
open Real Filter Topology

/-- A prismatic duct enters through the common Dirichlet spectrum.
Moments and frequency responses are given by convergent series. -/
structure Duct where
  w : ℕ → ℝ
  t : ℕ → ℝ
  A : ℝ → ℝ
  B : ℝ → ℝ
  C : ℝ → ℝ
  m₁ : ℝ
  m₂ : ℝ
  hw : ∀ i, 0 ≤ w i
  ht : ∀ i, 0 < t i
  mass : HasSum w 1
  h₁ : HasSum (fun i => w i / t i) m₁
  h₂ : HasSum (fun i => w i / (t i)^2) m₂
  hresp : ∀ y : ℝ, 0 < y → Data w t y (A y) (B y) (C y)

def Duct.alpha (q : Duct) := q.m₂/q.m₁^2

def Duct.test (q : Duct) (γ p y : ℝ) :=
  signPart γ (p*y) y (q.A y) (q.B y) (q.B (p*y)) (q.C (p*y))

theorem first_positive (q : Duct) : 0 < q.m₁ := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < q.w i := by
    by_contra! h
    have := hasSum_le h q.mass hasSum_zero
    norm_num at this
  exact (div_pos hi (q.ht i)).trans_le (le_hasSum q.h₁ i
    (fun j _ => div_nonneg (q.hw j) (q.ht j).le))

private theorem kernel_limit (w t : ℕ → ℝ) (m : ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i, 0 < t i) (hm : HasSum (fun i => w i / (t i)^2) m) :
    Tendsto (fun y => ∑' i, integrand w t y i) (𝓝[>] 0) (𝓝 m) := by
  rw [← hm.tsum_eq]
  apply tendsto_tsum_of_dominated_convergence (f := integrand w t) hm.summable
  · intro i
    have hi := ht i
    have hc : ContinuousAt (fun y : ℝ => integrand w t y i) 0 := by
      unfold integrand
      fun_prop (disch := positivity)
    simpa only [integrand, zero_pow (by decide : 2 ≠ 0), add_zero] using
      (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
  · exact Eventually.of_forall fun y i => by
      have hp := ht i
      have hn := hw i
      unfold integrand
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left hn (by positivity) (le_add_of_nonneg_right (sq_nonneg _))

theorem limits (q : Duct) :
    Tendsto q.A (𝓝[>] 0) (𝓝 q.m₂) ∧ Tendsto q.B (𝓝[>] 0) (𝓝 q.m₁) ∧
    Tendsto q.C (𝓝[>] 0) (𝓝 1) := by
  have hA : Tendsto q.A (𝓝[>] 0) (𝓝 q.m₂) := by
    refine (kernel_limit q.w q.t _ q.hw q.ht q.h₂).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (q.hresp y hy).ha.tsum_eq
  have hB : Tendsto q.B (𝓝[>] 0) (𝓝 q.m₁) := by
    have hs : HasSum (fun i => q.t i * q.w i / (q.t i)^2) q.m₁ := by
      convert q.h₁ using 1
      funext i
      have := q.ht i
      field_simp
    refine (kernel_limit (fun i => q.t i * q.w i) q.t _
      (fun i => mul_nonneg (q.ht i).le (q.hw i)) q.ht hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [← (q.hresp y hy).hb.tsum_eq]
    apply tsum_congr
    intro i
    unfold integrand
    rw [mul_div_assoc]
  refine ⟨hA,hB,?_⟩
  have h0 : Tendsto (fun y : ℝ => 1-y^2*q.A y) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0))).pow 2).mul hA)
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hh := (normalized hy q.mass q.hw q.ht (q.hresp y hy)).2.2.2.2
  linarith only [hh]

theorem leading (q : Duct) {γ p : ℝ} (hp : 0 < p) :
    Tendsto (fun y => q.test γ p y / y^2) (𝓝[>] 0)
      (𝓝 (γ*q.m₂ - (γ-1)*p*q.m₁^2)) := by
  obtain ⟨ha, hb, hc⟩ := limits q
  have hm : Tendsto (fun y : ℝ => p*y) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).const_mul p))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mul_pos hp hy
  have h := (ha.mul (tendsto_const_nhds (x := (1:ℝ)) |>.add
    ((hc.comp hm).const_mul (γ-1)))).sub ((hb.mul (hb.comp hm)).const_mul ((γ-1)*p))
  rw [show q.m₂ * (1+(γ-1)*1) - (γ-1)*p*(q.m₁*q.m₁) =
    γ*q.m₂ - (γ-1)*p*q.m₁^2 by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hpos : 0 < y := hy
  simp only [Duct.test,signPart,Function.comp_apply]
  field_simp

/-- The geometric input is a family of spectra whose static
tortuosities approach 1. Strict negativity produces a finite positive
frequency in that family, without requiring any uniform expansion. -/
theorem barrier_iff (family : Set Duct) {γ p : ℝ}
    (hg : 1 < γ) (hp : 0 < p)
    (happrox : ∀ a : ℝ, 1 < a → ∃ q ∈ family, q.alpha < a) :
    (∀ q ∈ family, ∀ y : ℝ, 0 < y → 0 < q.test γ p y) ↔ p ≤ γ/(γ-1) := by
  have hg0 : 0 < γ := by linarith
  have hg1 : 0 < γ-1 := by linarith
  constructor
  · intro hall
    by_contra! h
    have hcrit : 1 < (γ-1)*p/γ := by
      rw [div_lt_iff₀ hg1] at h
      rw [one_lt_div hg0]
      linarith
    obtain ⟨q,hm,hq⟩ := happrox _ hcrit
    have h₁ := first_positive q
    unfold Duct.alpha at hq
    rw [div_lt_div_iff₀ (by positivity) hg0] at hq
    have hneg : γ*q.m₂-(γ-1)*p*q.m₁^2 < 0 := by linarith only [hq]
    have he := (leading (γ := γ) q hp).eventually (gt_mem_nhds hneg)
    have hypos : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y := self_mem_nhdsWithin
    obtain ⟨y,hy,hn⟩ := (hypos.and he).exists
    exact (div_pos (hall q hm y hy) (pow_pos (show 0 < y from hy) 2)).not_ge (le_of_lt hn)
  · intro h q _ y hy
    have hx := mul_pos hp hy
    exact universal_barrier q.hw q.ht q.mass hg hx hy
      (by rwa [mul_div_cancel_right₀ _ hy.ne']) (q.hresp _ hx) (q.hresp _ hy)

end Thermoviscous.Prism
