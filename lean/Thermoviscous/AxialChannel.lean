-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Global
public import Thermoviscous.Axial

@[expose] public section
noncomputable section
namespace Thermoviscous.Global.Channel.Valid
open MeasureTheory Filter Set Limits
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {r : Baths} {c : Channel V r}

/-- Theorem 5.1(3). At a productive station the denominator is
the sum of drive and the exergy loss from axial conduction.
At a pressure node only nonproduction is needed. A zero value of θ
codes a missing local pressure, with zero gain in that case. -/
theorem axial_extension (h : Valid c) (hhot : 0 < c.F c.length)
    (θ : ℝ → ℝ) {θ₀ : ℝ} (hmin : 0 < θ₀)
    (hlower : ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length → θ x = 0 ∨ θ₀ ≤ θ x)
    (hlocal : ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length → 0 < c.powerDerivative x →
      θ x ≠ 0 ∧ 0 < c.gradient x ∧
      c.powerDerivative x /
        (-(c.sectionAt x).entropyHeat * c.gradient x +
         (c.sectionAt x).conductionHeat * c.gradient x) ≤ lambdaMax Wave.hybrid (θ x))
    (hi : IntervalIntegrable (fun x => (if θ x = 0 then 0 else lambdaMax Wave.hybrid (θ x)) *
      c.gradient x) volume 0 c.length) :
    let J := ∫ x in (0:ℝ)..c.length,
      (if θ x = 0 then 0 else lambdaMax Wave.hybrid (θ x)) * c.gradient x
    c.engineEfficiency ≤ 1 - Real.exp (-J) ∧
      1 - Real.exp (-J) ≤ 1 - (r.cold/r.hot) ^ lambdaMax Wave.hybrid θ₀ := by
  let K := fun x => (if θ x = 0 then 0 else lambdaMax Wave.hybrid (θ x))*c.gradient x
  intro J
  have hp := (h.engine_flux hhot).1
  have hk : ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length →
      0 ≤ K x ∧ K x ≤ lambdaMax Wave.hybrid θ₀ * c.gradient x := by
    filter_upwards [hlower,c.gradient_nonneg] with x hx hg
    intro he
    have hg' := hg he
    have hpos := (lambdaMax_mem Wave.hybrid hmin).1
    unfold K
    rcases hx he with hz|ht
    · simp [hz, mul_nonneg hpos.le hg']
    · have hθ := hmin.trans_le ht
      rw [ite_eq_right hθ.ne']
      exact ⟨mul_nonneg (lambdaMax_mem Wave.hybrid hθ).1.le hg',
        mul_le_mul_of_nonneg_right (Axial.optimum_decreasing.antitoneOn hmin hθ ht) hg'⟩
  have hdiff : ∀ᵐ x ∂volume, x ∈ Ioc 0 c.length → c.powerDerivative x ≤ K x * c.F x := by
    filter_upwards [hlocal,h.enthalpy_flux,hk] with x hx he hb
    intro hioc
    have hF := hp x ⟨hioc.1.le,hioc.2⟩
    rcases le_or_gt (c.powerDerivative x) 0 with hn|hn
    · exact hn.trans (mul_nonneg (hb hioc).1 hF.le)
    obtain ⟨hz,hd,hr⟩ := hx hioc hn
    have heq : -(c.sectionAt x).entropyHeat * c.gradient x +
        (c.sectionAt x).conductionHeat * c.gradient x = c.F x * c.gradient x := by
      unfold F
      linear_combination (c.gradient x)*(he hioc)
    rw [heq, div_le_iff₀ (mul_pos hF hd)] at hr
    unfold K
    rw [ite_eq_right hz]
    linarith only [hr]
  have hh := (c.F_primitive.upper_from_terminal hhot hi
    (hk.mono fun _ hx hioc => (hx hioc).1) hdiff).2
  have hu : J ≤ lambdaMax Wave.hybrid θ₀ * (Real.log r.hot - Real.log r.cold) := by
    rw [← c.integral_gradient, ← intervalIntegral.integral_const_mul]
    exact Interval.integral_le_ae c.length_nonneg hi (c.gradient_integrable.const_mul _)
      (hk.mono fun _ hx hioc => (hx hioc).2)
  constructor
  · have ht : c.F c.length / Real.exp J ≤ c.F 0 := by
      rw [div_le_iff₀ (Real.exp_pos J),mul_comm]
      exact hh
    unfold engineEfficiency
    rw [c.F_difference, div_le_iff₀ hhot, Real.exp_neg]
    rw [div_eq_mul_inv] at ht
    linarith only [ht]
  · rw [Real.rpow_def_of_pos (div_pos r.cold_pos r.hot_pos),
      Real.log_div r.cold_pos.ne' r.hot_pos.ne']
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    linarith only [hu]

end Thermoviscous.Global.Channel.Valid
