-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Cascade
open Real Filter Topology

open MeasureTheory Set
open scoped Interval

private lemma exp_neg_sub_bound (x y : ℝ) :
    Real.exp (-x) - Real.exp (-y) ≤ Real.exp (-x) * (y - x) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - y))
    (Real.exp_pos (-x)).le
  rw [← Real.exp_add, show -x + (x - y) = -y by ring] at h
  linarith only [h]

private lemma exp_neg_lipschitz (s : Set ℝ) (hs : IsCompact s) :
    ∃ K : NNReal, LipschitzOnWith K (fun x : ℝ => Real.exp (-x)) s := by
  have hc : Continuous (fun x : ℝ => Real.exp (-x)) :=
    Real.continuous_exp.comp continuous_neg
  obtain ⟨M, hM⟩ := (hs.image hc).bddAbove
  have hbound : ∀ x ∈ s, Real.exp (-x) ≤ max M 0 := by
    intro x hx
    have hmem : Real.exp (-x) ∈ (fun t : ℝ => Real.exp (-t)) '' s :=
      ⟨x, hx, rfl⟩
    exact le_trans (hM hmem) (le_max_left _ _)
  have aux : ∀ x ∈ s, ∀ y : ℝ,
      Real.exp (-x) - Real.exp (-y) ≤ max M 0 * |y - x| := by
    intro x hx y
    calc
      Real.exp (-x) - Real.exp (-y)
          ≤ Real.exp (-x) * (y - x) := exp_neg_sub_bound x y
      _ ≤ Real.exp (-x) * |y - x| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
      _ ≤ max M 0 * |y - x| :=
        mul_le_mul_of_nonneg_right (hbound x hx) (abs_nonneg _)
  refine ⟨⟨max M 0, le_max_right _ _⟩, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  change |Real.exp (-x) - Real.exp (-y)| ≤ max M 0 * |x - y|
  apply abs_le.mpr
  constructor
  · linarith only [aux y hy x]
  · rw [abs_sub_comm x y]
    exact aux x hx y

private lemma ac_exp_neg {J : ℝ → ℝ} {L : ℝ}
    (hj : AbsolutelyContinuousOnInterval J 0 L) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (-J x)) 0 L := by
  have hcompact : IsCompact (J '' uIcc 0 L) :=
    isCompact_uIcc.image_of_continuousOn hj.continuousOn
  obtain ⟨K, hk⟩ := exp_neg_lipschitz _ hcompact
  have hmaps : MapsTo J (uIcc 0 L) (J '' uIcc 0 L) :=
    fun x hx => ⟨x, hx, rfl⟩
  exact hk.comp_absolutelyContinuousOnInterval hmaps hj

private lemma ac_product {F G : ℝ → ℝ} {L : ℝ}
    (hf : AbsolutelyContinuousOnInterval F 0 L)
    (hg : AbsolutelyContinuousOnInterval G 0 L) :
    AbsolutelyContinuousOnInterval (fun x => F x * G x) 0 L := by
  exact hf.mul hg

private lemma ac_ae_diff {F : ℝ → ℝ} {L : ℝ} (hl : 0 < L)
    (hf : AbsolutelyContinuousOnInterval F 0 L) :
    ∀ᵐ x ∂volume.restrict (Icc 0 L), DifferentiableAt ℝ F x := by
  rw [← uIcc_of_le hl.le]
  rw [ae_restrict_iff' (show MeasurableSet (uIcc 0 L) from measurableSet_Icc)]
  exact hf.boundedVariationOn.ae_differentiableAt_of_mem_uIcc

private lemma factor_deriv_nonpos {F J : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ F x) (hj : DifferentiableAt ℝ J x)
    (h : deriv F x ≤ deriv J x * F x) :
    deriv (fun t => F t * Real.exp (-J t)) x ≤ 0 := by
  have hd : HasDerivAt (fun t => F t * Real.exp (-J t))
      (deriv F x * Real.exp (-J x) +
        F x * (Real.exp (-J x) * (-deriv J x))) x :=
    hf.hasDerivAt.mul hj.hasDerivAt.neg.exp
  rw [hd.deriv]
  linarith only [mul_le_mul_of_nonneg_right h (Real.exp_pos (-J x)).le]

private lemma ac_endpoint_le {G : ℝ → ℝ} {L : ℝ} (hl : 0 < L)
    (hg : AbsolutelyContinuousOnInterval G 0 L)
    (hd : ∀ᵐ x ∂volume.restrict (Icc 0 L), deriv G x ≤ 0) :
    G L ≤ G 0 := by
  have hioc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), deriv G x ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd] with x hx
    intro hmem
    exact hx ⟨hmem.1.le, hmem.2⟩
  have hint : (∫ x in (0 : ℝ)..L, deriv G x) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hl.le]
    exact integral_nonpos_of_ae hioc
  rw [hg.integral_deriv_eq_sub] at hint
  exact sub_nonpos.mp hint

theorem integrating_factor (F J : ℝ → ℝ) (L : ℝ) (hl : 0 < L)
    (hf : AbsolutelyContinuousOnInterval F 0 L)
    (hj : AbsolutelyContinuousOnInterval J 0 L)
    (h : ∀ᵐ x ∂volume.restrict (Icc 0 L), deriv F x ≤ deriv J x * F x) :
    F L * Real.exp (-J L) ≤ F 0 * Real.exp (-J 0) := by
  apply ac_endpoint_le hl (ac_product hf (ac_exp_neg hj))
  filter_upwards [ac_ae_diff hl hf, ac_ae_diff hl hj, h] with x hfx hjx hx
  exact factor_deriv_nonpos hfx hjx hx

theorem engine (hot cold Tcold Thot rate integral : ℝ)
    (hh : 0 < hot) (ht : 0 < Tcold) (hs : 0 < Thot)
    (hflux : hot * Real.exp (-integral) ≤ cold)
    (hlog : integral ≤ rate * Real.log (Thot/Tcold)) :
    (hot-cold)/hot ≤ 1 - Real.exp (-integral) ∧
    1 - Real.exp (-integral) ≤ 1 - (Tcold/Thot)^rate := by
  constructor
  · apply (div_le_iff₀ hh).mpr
    linarith only [hflux]
  · apply sub_le_sub (le_refl (1 : ℝ))
    rw [Real.rpow_def_of_pos (div_pos ht hs)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_div ht.ne' hs.ne']
    rw [Real.log_div hs.ne' ht.ne'] at hlog
    linarith only [hlog]

theorem refrigerator (hot cold Tcold Thot rate integral : ℝ)
    (hc : 0 < cold) (ht : 0 < Tcold) (hs : Tcold < Thot) (hr : 0 < rate)
    (hflux : cold ≤ hot * Real.exp (-integral))
    (hlog : rate * Real.log (Thot/Tcold) ≤ integral) :
    cold/(hot-cold) ≤ 1/(Real.exp integral-1) ∧
    1/(Real.exp integral-1) ≤ 1/((Thot/Tcold)^rate-1) := by
  have hratio : 1 < Thot / Tcold := (one_lt_div ht).mpr hs
  have hpow : 0 < (Thot / Tcold) ^ rate - 1 := by
    apply sub_pos.mpr
    rw [Real.rpow_def_of_pos (div_pos (ht.trans hs) ht)]
    have hpos := Real.exp_lt_exp.mpr (mul_pos (Real.log_pos hratio) hr)
    rw [Real.exp_zero] at hpos
    exact hpos
  have hle : (Thot / Tcold) ^ rate ≤ Real.exp integral := by
    rw [Real.rpow_def_of_pos (div_pos (ht.trans hs) ht)]
    apply Real.exp_le_exp.mpr
    rw [mul_comm]
    exact hlog
  have hden : (Thot / Tcold) ^ rate - 1 ≤ Real.exp integral - 1 :=
    sub_le_sub hle (le_refl _)
  have hexp : 0 < Real.exp integral - 1 := hpow.trans_le hden
  have hch : cold * Real.exp integral ≤ hot := by
    have hm := mul_le_mul_of_nonneg_right hflux (Real.exp_pos integral).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hm
    exact hm
  have hdiff : 0 < hot - cold := by
    linarith only [mul_pos hc hexp, hch]
  constructor
  · apply (div_le_div_iff₀ hdiff hexp).mpr
    linarith only [hch]
  · exact one_div_le_one_div_of_le hpow hden


theorem endpoint_comparison (L : ℝ) (hL : 0 < L) (u v : ℝ → ℝ)
    (hu : AbsolutelyContinuousOnInterval u 0 L)
    (hv : AbsolutelyContinuousOnInterval v 0 L)
    (h : ∀ᵐ x ∂volume.restrict (Icc 0 L), deriv u x ≤ deriv v x) :
    u L-u 0 ≤ v L-v 0 := by
  have he : ∀ᵐ x ∂volume.restrict (Icc 0 L), deriv (u-v) x ≤ 0 := by
    filter_upwards [h,ac_ae_diff hL hu,ac_ae_diff hL hv] with x h₁ h₂ h₃
    rw [(h₂.hasDerivAt.sub h₃.hasDerivAt).deriv]
    exact sub_nonpos.mpr h₁
  have hh := ac_endpoint_le hL (hu.sub hv) he
  simp only [Pi.sub_apply] at hh
  linarith only [hh]

/-- The signed heat flux is F = U + q, with U minus the entropy flux
and q nonnegative axial conduction. The unscaled loss coefficient k
continues to make sense on a plateau where the gradient g vanishes. -/
theorem signed_rates (F U g k D : ℝ) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hq : U ≤ F) (hd : k*|U| ≤ D) :
    g*U-D ≤ max 0 (g-k)*F ∧ g*U-D ≤ (g+k)*F := by
  have h₁ : g*U-D ≤ (g-k)*U := by
    linarith only [hd,mul_le_mul_of_nonneg_left (le_abs_self U) hk]
  have h₂ : g*U-D ≤ (g+k)*U := by
    linarith only [hd,mul_le_mul_of_nonneg_left (neg_le_abs U) hk]
  refine ⟨?_, h₂.trans (mul_le_mul_of_nonneg_left hq (by positivity))⟩
  rcases le_total 0 (g-k) with h|h
  · rw [max_eq_right h]; exact h₁.trans (mul_le_mul_of_nonneg_left hq h)
  · rw [max_eq_left h,zero_mul]
    rcases le_total 0 U with hu|hu
    · exact h₁.trans (mul_nonpos_of_nonpos_of_nonneg h hu)
    · exact h₂.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hu)

/-- Theorem 3.4(2). T is log background temperature, J and K are the
absolutely continuous primitives of the clipped engine rate and the
refrigerator rate. No interior sign assumption on F is needed. -/
theorem cascade_bounds (F T J K U k D : ℝ → ℝ) (L cold hot b : ℝ)
    (hL : 0 < L) (ht : 0 < cold) (ht' : cold < hot) (hb : 0 ≤ b)
    (hF : AbsolutelyContinuousOnInterval F 0 L)
    (hT : AbsolutelyContinuousOnInterval T 0 L)
    (hJ : AbsolutelyContinuousOnInterval J 0 L)
    (hK : AbsolutelyContinuousOnInterval K 0 L)
    (hT₀ : T 0 = Real.log cold) (hT₁ : T L = Real.log hot)
    (hJ₀ : J 0 = 0) (hK₀ : K 0 = 0)
    (hrates : ∀ᵐ x ∂volume.restrict (Icc 0 L),
      0 ≤ deriv T x ∧ b*deriv T x ≤ k x ∧ U x ≤ F x ∧
      k x * |U x| ≤ D x ∧ deriv F x = deriv T x * U x-D x ∧
      deriv J x = max 0 (deriv T x-k x) ∧ deriv K x = deriv T x+k x) :
    (0 < F L → b ≤ 1 →
      (F L-F 0)/F L ≤ 1-Real.exp (-J L) ∧
      1-Real.exp (-J L) ≤ 1-(cold/hot)^(1-b)) ∧
    (0 < -F 0 →
      (-F 0)/(-F L- -F 0) ≤ 1/(Real.exp (K L)-1) ∧
      1/(Real.exp (K L)-1) ≤ 1/((hot/cold)^(1+b)-1)) := by
  have hboth : ∀ᵐ x ∂volume.restrict (Icc 0 L),
      deriv F x ≤ deriv J x * F x ∧ deriv F x ≤ deriv K x * F x := by
    filter_upwards [hrates] with x h
    obtain ⟨hg,hk,hq,hd,hf,hj,hk'⟩ := h
    rw [hf,hj,hk']
    exact signed_rates _ _ _ _ _ hg ((mul_nonneg hb hg).trans hk) hq hd
  have hh := ht.trans ht'
  constructor
  · intro hfl hu
    have hw := integrating_factor F J L hL hF hJ (hboth.mono fun _ h => h.1)
    rw [hJ₀,neg_zero,Real.exp_zero,mul_one] at hw
    apply engine _ _ _ _ _ _ hfl ht hh hw
    have hcomp : ∀ᵐ x ∂volume.restrict (Icc 0 L),
        deriv J x ≤ deriv (fun t => (1-b)*T t) x := by
      filter_upwards [hrates,ac_ae_diff hL hT] with x h hx
      obtain ⟨hg,hk,_,_,_,hj,_⟩ := h
      rw [hj,(hx.hasDerivAt.const_mul (1-b)).deriv]
      exact max_le (mul_nonneg (sub_nonneg.mpr hu) hg) (by linarith only [hk])
    have he := endpoint_comparison L hL _ _ hJ (hT.const_mul (1-b)) hcomp
    rw [hJ₀,hT₀,hT₁] at he
    rw [Real.log_div hh.ne' ht.ne']
    linarith only [he]
  · intro hf0
    have hw := integrating_factor F K L hL hF hK (hboth.mono fun _ h => h.2)
    rw [hK₀,neg_zero,Real.exp_zero,mul_one] at hw
    refine refrigerator (-F L) (-F 0) cold hot (1+b) (K L) hf0 ht ht'
      (by positivity) (by linarith only [hw]) ?_
    have hcomp : ∀ᵐ x ∂volume.restrict (Icc 0 L),
        deriv (fun t => (1+b)*T t) x ≤ deriv K x := by
      filter_upwards [hrates,ac_ae_diff hL hT] with x h hx
      obtain ⟨_,hk,_,_,_,_,hj⟩ := h
      rw [hj,(hx.hasDerivAt.const_mul (1+b)).deriv]
      linarith only [hk]
    have he := endpoint_comparison L hL _ _ (hT.const_mul (1+b)) hK hcomp
    rw [hK₀,hT₀,hT₁] at he
    rw [Real.log_div hh.ne' ht.ne']
    linarith only [he]

end Thermoviscous.Cascade
