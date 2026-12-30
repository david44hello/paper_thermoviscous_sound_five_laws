-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.SlabKernel
open Real Filter Topology

def correction (z : ℂ) := (1-z*Complex.cos z/Complex.sin z)/z^2

private theorem small : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 ∧ ‖z‖ ≤ 1 := by
  have hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 := self_mem_nhdsWithin
  have h0 : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝 0) := by simpa using h0.norm
  filter_upwards [hn, hh.eventually (gt_mem_nhds zero_lt_one)] with z hz ht
  exact ⟨hz, ht.le⟩

private theorem vanish (n : ℕ) (f : ℂ → ℂ)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ ‖z‖^(n+2)) :
    Tendsto (fun z => f z / z^n) (𝓝[≠] 0) (𝓝 0) := by
  have h0 : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun z : ℂ => ‖z‖^2) (𝓝[≠] 0) (𝓝 0) := by simpa using h0.norm.pow 2
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [small] with z hz
  rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz.1) _)]
  simpa only [pow_add,mul_comm] using hb z hz.2

/-- The first regular cotangent coefficient after removing the pole. -/
theorem coefficient : Tendsto correction (𝓝[≠] (0:ℂ)) (𝓝 (1/3)) := by
  have h0 : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs := vanish 3 (fun z => Complex.sin z - (z-z^3/6)) (by
    intro z hz
    exact (Complex.sin_bound hz).trans (div_le_self (by positivity) (by norm_num)))
  have hc := vanish 2 (fun z => Complex.cos z - (1-z^2/2)) (by
    intro z hz
    exact (Complex.cos_bound hz).trans (mul_le_of_le_one_right (by positivity) (by norm_num)))
  have hden : Tendsto (fun z => Complex.sin z/z) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
    have h := ((hs.sub_const (1/6)).mul (h0.pow 2)).add_const 1
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at h
    refine h.congr' ?_
    filter_upwards [small] with z hz
    have hne := hz.1
    field_simp
    ring
  have hn : Tendsto (fun z => (Complex.sin z - z*Complex.cos z)/z^3)
      (𝓝[≠] (0:ℂ)) (𝓝 (1/3)) := by
    have h := (hs.sub hc).add_const (1/3)
    rw [sub_zero,zero_add] at h
    refine h.congr' ?_
    filter_upwards [small] with z hz
    have hne := hz.1
    field_simp
    ring
  have h := hn.div hden one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [small, hden.eventually (isOpen_ne.mem_nhds one_ne_zero)] with z hz hdiv
  have hne := hz.1
  have hsin : Complex.sin z ≠ 0 := by
    intro he
    exact hdiv (by rw [he,zero_div])
  change ((Complex.sin z-z*Complex.cos z)/z^3)/(Complex.sin z/z) = _
  unfold correction
  field_simp

end Thermoviscous.SlabKernel
