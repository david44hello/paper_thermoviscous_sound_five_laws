-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Reflection
open Real Filter Topology

def absorption (R J : ℝ → ℝ) (Z w : ℝ) := 4*Z*R w/((R w+Z)^2+(J w)^2)

theorem scaled_absorption {R J : ℝ → ℝ} {Z r j : ℝ} (hj : 0 < j)
    (hr : Tendsto R (𝓝[>] 0) (𝓝 r))
    (hi : Tendsto (fun w => w*J w) (𝓝[>] 0) (𝓝 (-j))) :
    Tendsto (fun w => absorption R J Z w / w^2) (𝓝[>] 0) (𝓝 (4*Z*r/j^2)) := by
  have hw : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hZ : Tendsto (fun _ : ℝ => Z) (𝓝[>] 0) (𝓝 Z) :=
    tendsto_const_nhds
  have hn : Tendsto (fun w => 4 * Z * R w) (𝓝[>] 0) (𝓝 (4 * Z * r)) :=
    tendsto_const_nhds.mul hr
  have hd : Tendsto (fun w => (w * (R w + Z))^2 + (w * J w)^2)
      (𝓝[>] 0) (𝓝 (j^2)) := by
    simpa [pow_two] using ((hw.mul (hr.add hZ)).pow 2).add (hi.pow 2)
  refine (hn.div hd (pow_ne_zero 2 hj.ne')).congr' ?_
  filter_upwards with w
  change 4 * Z * R w / ((w * (R w + Z))^2 + (w * J w)^2) =
    absorption R J Z w / w^2
  rw [absorption, div_div]
  congr 1
  ring

private lemma log_bounds {x : ℝ} (hx : 0 < x) :
    1 - x ≤ -Real.log x ∧ -Real.log x ≤ (1 - x) / x := by
  constructor
  · linarith [Real.log_le_sub_one_of_pos hx]
  · have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at hi
    rw [sub_div, one_div, div_self hx.ne']
    exact hi

private lemma reflection_sq_tendsto {R : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun w => (1-(R w)^2)/w^2) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun w => (R w)^2) (𝓝[>] 0) (𝓝 1) := by
  have hw : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun w => (1 - (R w)^2) / w^2 * w^2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using h.mul (hw.pow 2)
  have hd : Tendsto (fun w => 1 - (R w)^2) (𝓝[>] 0) (𝓝 0) := by
    refine hp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hwp
    have hwpos : 0 < w := hwp
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hwpos.ne')
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds
  simpa only [sub_zero, sub_sub_cancel] using hone.sub hd

theorem log_loss {R : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun w => (1-(R w)^2)/w^2) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun w => -Real.log |R w|/w^2) (𝓝[>] 0) (𝓝 (a/2)) := by
  have hs := reflection_sq_tendsto h
  have hpos : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < (R w)^2 :=
    hs.eventually (eventually_gt_nhds zero_lt_one)
  have hu : Tendsto (fun w => ((1 - (R w)^2) / w^2) / (R w)^2)
      (𝓝[>] 0) (𝓝 a) := by
    have hdiv := h.div hs one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards with w
    rfl
  have hl : Tendsto (fun w => -Real.log ((R w)^2) / w^2)
      (𝓝[>] 0) (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu ?_ ?_
    · filter_upwards [hpos] with w hx
      exact div_le_div_of_nonneg_right (log_bounds hx).1 (sq_nonneg w)
    · filter_upwards [hpos] with w hx
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (log_bounds hx).2 (sq_nonneg w)
  have htwo : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[>] 0) (𝓝 2) :=
    tendsto_const_nhds
  refine (hl.div htwo (by norm_num)).congr' ?_
  filter_upwards with w
  change -Real.log ((R w)^2) / w^2 / 2 = -Real.log |R w| / w^2
  rw [Real.log_pow, Real.log_abs]
  norm_num
  ring

end Thermoviscous.Reflection
