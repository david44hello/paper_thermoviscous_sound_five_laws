-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Impedance
public import Thermoviscous.Profiles

@[expose] public section
noncomputable section
namespace Thermoviscous.Standing
open Real Filter Topology

open Impedance

/-- The signed impedance z encodes the pressure phase choice. Include
zero so that an empty positive-work branch has efficiency zero. -/
def feasible (A b c D r ε : ℝ) : Set ℝ :=
  insert 0 {e | ∃ z : ℝ, 0 < b*z-A*z^2-ε*r ∧
    e = (b*z-A*z^2-ε*r)/(c*z+D)}

def efficiency (A b c D r ε : ℝ) := sSup (feasible A b c D r ε)

theorem discriminant (A b c D : ℝ) (hA : 0 < A)
    (h : ∀ z : ℝ, 0 < A*z^2+(c-b)*z+D) : (b-c)^2 < 4*A*D := by
  have hpos := h ((b-c)/(2*A))
  field_simp at hpos
  nlinarith only [hpos]

theorem inactive {A c D r ε : ℝ} (hA : 0 < A) (hr : 0 ≤ r) (he : 0 ≤ ε) :
    efficiency A 0 c D r ε = 0 := by
  have hh : feasible A 0 c D r ε = {0} := by
    ext e
    simp only [feasible,Set.mem_insert_iff,Set.mem_ofPred_eq,Set.mem_singleton_iff]
    refine or_iff_left ?_
    rintro ⟨z,hz,_⟩
    linarith [mul_nonneg hA.le (sq_nonneg z),mul_nonneg he hr]
  rw [efficiency,hh,csSup_singleton]

private theorem upper {A b c D r ε : ℝ} (hA : 0 < A)
    (hb : 0 < b) (hD : 0 < D) (hr : 0 ≤ r) (he : 0 ≤ ε)
    (hd : (b-c)^2 < 4*A*D) :
    best A b c D ∈ upperBounds (feasible A b c D r ε) := by
  intro e he'
  rcases Set.mem_insert_iff.mp he' with h|⟨z,hz,rfl⟩
  · rw [h]
    unfold best
    positivity
  have hh : 0 < b*z-A*z^2 := by linarith only [hz,mul_nonneg he hr]
  have hp := hh.trans (positive_denominator A b c D z hA hd hh)
  have hzp : 0 < z := by
    by_contra! hn
    linarith only [hh,mul_nonpos_of_nonneg_of_nonpos hb.le hn,mul_nonneg hA.le (sq_nonneg z)]
  exact le_trans (div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg he hr)) hp.le)
    ((impedance A b c D hA hD hb hd).1.2 ⟨z,hzp,hh,rfl⟩)

/-- The optimum commutes with the vanishing-drag limit. We sandwich
the moving feasible set's supremum using the fixed zero-drag optimizer. -/
theorem limit_positive {A b c D r : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hD : 0 < D) (hr : 0 ≤ r) (hd : (b-c)^2 < 4*A*D) :
    Tendsto (efficiency A b c D r) (𝓝[>] 0) (𝓝 (best A b c D)) := by
  obtain ⟨z,_,hw,hz⟩ := (impedance A b c D hA hD hb hd).1.1
  have hp := hw.trans (positive_denominator A b c D z hA hd hw)
  have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hwlim : Tendsto (fun ε => b*z-A*z^2-ε*r) (𝓝[>] 0) (𝓝 (b*z-A*z^2)) := by
    simpa using (tendsto_const_nhds (x := b*z-A*z^2)).sub (h0.mul_const r)
  have hlim : Tendsto (fun ε => (b*z-A*z^2-ε*r)/(c*z+D)) (𝓝[>] 0)
      (𝓝 (best A b c D)) := by
    rw [hz]
    exact hwlim.div_const _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hwlim.eventually (lt_mem_nhds hw)] with ε hε he
    exact le_csSup ⟨_,upper hA hb hD hr (le_of_lt (show 0 < ε from hε)) hd⟩
      (Set.mem_insert_of_mem _ ⟨z,he,rfl⟩)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact csSup_le ⟨0,Set.mem_insert _ _⟩
      (upper hA hb hD hr (le_of_lt (show 0 < ε from hε)) hd)

theorem reversed (A b c D r ε : ℝ) :
    efficiency A (-b) (-c) D r ε = efficiency A b c D r ε := by
  have he : feasible A (-b) (-c) D r ε = feasible A b c D r ε := by
    ext e
    simp only [feasible,Set.mem_insert_iff,Set.mem_ofPred_eq]
    apply or_congr_right
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨-z,?_,?_⟩
      · simpa only [mul_neg,neg_mul,neg_sq] using hz
      · simp only [mul_neg,neg_mul,neg_sq]
    · rintro ⟨z,hz,rfl⟩
      refine ⟨-z,?_,?_⟩
      · simpa only [neg_mul_neg,neg_sq] using hz
      · simp only [neg_mul_neg,neg_sq]
  rw [efficiency,efficiency,he]

theorem all_signs {A b c D r : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hr : 0 ≤ r) (hd : (b-c)^2 < 4*A*D) :
    Tendsto (efficiency A b c D r) (𝓝[>] 0) (𝓝 (best A b c D)) := by
  rcases lt_trichotomy b 0 with hn | rfl | hp
  · have h := limit_positive hA (neg_pos.mpr hn) hD hr
      (show (-b - -c)^2 < 4*A*D by linarith only [hd])
    have he : efficiency A (-b) (-c) D r = efficiency A b c D r :=
      funext (reversed A b c D r)
    rwa [he,show best A (-b) (-c) D = best A b c D by simp [best]] at h
  · simp only [best,zero_pow (by decide : 2 ≠ 0),zero_div]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (inactive hA hr (le_of_lt (show 0 < ε from hε))).symm
  · exact limit_positive hA hp hD hr hd

theorem rescale (A B C D t : ℝ) (ht : 0 < t) :
    best (A/t) (B/t) (C/t) (D/t) = best A B C D := by
  have h (x y : ℝ) : (x/t)*(y/t)/((A/t)*(D/t)) = x*y/(A*D) := by
    rw [div_mul_div_comm, div_mul_div_comm,div_div_div_cancel_right₀ (by positivity)]
  unfold best
  rw [sq, sq B, h, h]

end Thermoviscous.Standing
