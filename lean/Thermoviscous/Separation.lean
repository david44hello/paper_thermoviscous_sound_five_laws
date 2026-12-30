-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Duality
public import Thermoviscous.PeakLimit
public import Thermoviscous.Modes

@[expose] public section
noncomputable section
namespace Thermoviscous.Separation
open Real Filter Topology

open Duality PeakLimit

/-- The normalized optimal pure-branch powers have the same range.
The reciprocal acts on the positive relaxation scale. -/
theorem same_range (c : ℝ) (hc : 0 < c) :
    {y : ℝ | ∃ x : ℝ, 0 < x ∧ y = sw c x / hybrid c} =
    {y : ℝ | ∃ x : ℝ, 0 < x ∧ y = ratio c x} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨1/x, by positivity, ?_⟩
    change _ = tw c (1/x) / hybrid c
    rw [(pure_maxima c _ hc (one_div_pos.mpr hx)).2.2,one_div_one_div]
  · rintro ⟨x,hx,rfl⟩
    refine ⟨1/x, by positivity, ?_⟩
    change tw c x / hybrid c = _
    rw [(pure_maxima c x hc hx).2.2]

/-- Theorem 4.2(1), asymptotic equality of the optimal power fractions. -/
theorem both_limits :
    Tendsto (fun c => sSup {y : ℝ | ∃ x : ℝ, 0 < x ∧ y = tw c x / hybrid c})
      (𝓝[>] 0) (𝓝 (3*√3/8)) ∧
    Tendsto (fun c => sSup {y : ℝ | ∃ x : ℝ, 0 < x ∧ y = sw c x / hybrid c})
      (𝓝[>] 0) (𝓝 (3*√3/8)) := by
  have h := maximum_limit _ asymptotic_peak
  refine ⟨h, h.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [same_range c hc]

/-- At an optimal traveling-wave amplitude the velocity and the drive
are positive. The leading power coefficient is positive when 2c < 1. -/
theorem travel_optimal (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    let u := x/(2*c^2*(1+x^2))
    0 < u ∧ 0 < Modes.drive x u 0 ∧
    Modes.work c x u 0 = tw c x ∧
    Modes.work c x u 0 / Modes.drive x u 0 = empTW c x := by
  intro u
  have hu : 0 < u := by unfold u; positivity
  have he : Modes.work c x u 0 = tw c x := by
    unfold Modes.work tw u
    field_simp
    ring
  refine ⟨hu,?_,he,?_⟩
  · simp only [Modes.drive,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    positivity
  · rw [he]
    simp only [Modes.drive,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    rfl

theorem travel_positive (c : ℝ) (hc : 0 < c) (hu : c < 1/2) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < tw c x := by
  have he : ContinuousAt (fun x : ℝ => 4*c^2*(1+x^2)) 0 := by fun_prop
  have hlim := he.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have hs : 4*c^2*(1+(0:ℝ)^2) < 1 := by nlinarith
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hs)] with x hx h
  have hx' : 0 < x := hx
  unfold tw
  exact mul_pos (by positivity) (sub_pos.mpr ((one_lt_div (by positivity)).mpr h))

theorem separation_factor : (1/2 : ℝ)/(3/2 - √2) = 3+2*√2 := by
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hpos : 0 < 3/2 - √2 := by nlinarith
  rw [div_eq_iff hpos.ne']
  nlinarith

end Thermoviscous.Separation
