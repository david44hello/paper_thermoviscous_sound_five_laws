-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Power
public import Thermoviscous.Limits
public import Thermoviscous.Cascade

@[expose] public section
noncomputable section
namespace Thermoviscous.Axial
open Real Filter Topology

open Limits Limits.Wave Set MeasureTheory

theorem common_envelope {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    thetaMax hybrid l = Envelope.value l (Envelope.rad l) := by
  have hr : Envelope.rad l = cOpt hybrid l := by
    unfold Envelope.rad
    rw [← cOpt_closed_form hl,Real.sqrt_sq (cOpt_pos hybrid hl).le]
  rw [thetaMax_eq_envelope hl,hr]
  rfl

theorem decreasing : StrictAntiOn (thetaMax hybrid) (Ioo 0 1) := by
  intro x hx y hy h
  rw [common_envelope hx,common_envelope hy]
  exact Envelope.decreasing hx hy h

theorem optimum_decreasing : StrictAntiOn (lambdaMax hybrid) (Ioi 0) := by
  intro x hx y hy h
  have hm := lambdaMax_mem hybrid (show 0 < x from hx)
  have hn := lambdaMax_mem hybrid (show 0 < y from hy)
  by_contra! hh
  have hp := decreasing.antitoneOn hm hn hh
  rw [thetaMax_lambdaMax hybrid hx,thetaMax_lambdaMax hybrid hy] at hp
  exact h.not_ge hp

theorem efficiency_bound {c l total D : ℝ} (spec : Power.Spectrum c l total)
    (hc : 0 < c) (hl : 0 < l) (hl1 : l < 1) (hd : 0 < D) (he : l*D ≤ total) :
    l ≤ lambdaMax hybrid (c^2*D) := by
  have hmem : l ∈ Ioo (0 : ℝ) 1 := ⟨hl,hl1⟩
  have hs := (Power.axial_envelope spec hc hl hl1 hd he).2
  rw [← common_envelope hmem] at hs
  have hm := optimum_decreasing.antitoneOn
    (show c^2*D ∈ Ioi (0:ℝ) from by show 0 < _; positivity)
    (show thetaMax hybrid l ∈ Ioi (0:ℝ) from thetaMax_pos _ hmem) hs
  rwa [lambdaMax_thetaMax hybrid hmem] at hm

/-- Theorem 5.1(3). J is the primitive of the local ceiling weighted
by the logarithmic temperature gradient. At a node one can use zero
local gain. A lower bound θ₀ can be any positive lower bound on Θ. -/
theorem global_bound (F T J θ : ℝ → ℝ) (L cold hot θ₀ : ℝ)
    (hL : 0 < L) (ht : 0 < cold) (ht' : cold < hot) (hb : 0 < θ₀)
    (hF : AbsolutelyContinuousOnInterval F 0 L)
    (hT : AbsolutelyContinuousOnInterval T 0 L)
    (hJ : AbsolutelyContinuousOnInterval J 0 L)
    (hT₀ : T 0 = Real.log cold) (hT₁ : T L = Real.log hot)
    (hJ₀ : J 0 = 0) (hh : 0 < F L)
    (hlocal : ∀ᵐ x ∂volume.restrict (Icc 0 L),
      0 ≤ deriv T x ∧ deriv F x ≤ deriv J x*F x ∧
        (deriv J x = 0 ∨ (θ₀ ≤ θ x ∧ deriv J x = lambdaMax hybrid (θ x)*deriv T x))) :
    (F L - F 0)/F L ≤ 1-Real.exp (-J L) ∧
      1-Real.exp (-J L) ≤ 1-(cold/hot)^(lambdaMax hybrid θ₀) := by
  have h := Cascade.integrating_factor F J L hL hF hJ (hlocal.mono fun _ hx => hx.2.1)
  rw [hJ₀,neg_zero,Real.exp_zero,mul_one] at h
  apply Cascade.engine _ _ _ _ _ _ hh ht (ht.trans ht') h
  have hcomp : ∀ᵐ x ∂volume.restrict (Icc 0 L),
      deriv J x ≤ deriv (fun t => lambdaMax hybrid θ₀ * T t) x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hdiff := hT.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hlocal,hdiff] with x hx hx'
    intro hmem
    have hi : x ∈ uIcc 0 L := by rwa [uIcc_of_le hL.le]
    rw [((hx' hi).hasDerivAt.const_mul (lambdaMax hybrid θ₀)).deriv]
    obtain ⟨hgrad,_,hgain⟩ := hx hmem
    rcases hgain with hz|⟨hlo,hr⟩
    · rw [hz]; exact mul_nonneg (lambdaMax_mem hybrid hb).1.le hgrad
    · rw [hr]
      exact mul_le_mul_of_nonneg_right
        (optimum_decreasing.antitoneOn hb (hb.trans_le hlo) hlo) hgrad
  have he := Cascade.endpoint_comparison L hL _ _ hJ
    (hT.const_mul (lambdaMax hybrid θ₀)) hcomp
  rw [hJ₀,hT₀,hT₁] at he
  rw [Real.log_div (ht.trans ht').ne' ht.ne']
  linarith only [he]

end Thermoviscous.Axial
