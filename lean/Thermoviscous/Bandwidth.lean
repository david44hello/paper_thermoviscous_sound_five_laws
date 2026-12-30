-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Fluid

@[expose] public section
noncomputable section
namespace Thermoviscous.Absorption
open Real Filter Topology

open Prism Rayleigh

/-- Theorem 6.1(4) and Corollary 6.2 for a rigid-backed layer.
The frequency integral uses the all-frequency continuation of the
effective fluid. The reflection sum rule is an external input.
The slab impedance limits and absorption normalization are conclusions. -/
theorem from_spectra (v t : Duct) (ρ c γ φ a ν α d : ℝ) (z : ℝ → ℂ)
    (hρ : 0 < ρ) (hc : 0 < c) (hg : 1 < γ) (hφ : 0 < φ)
    (ha : 0 < a) (hν : 0 < ν) (hα : 0 < α) (hd : 0 < d)
    (ht : φ/a*v.m₁ ≤ φ*t.m₁) (hne : ∀ ω : ℝ, 0 < ω → z ω ≠ 0)
    (hdisp : ∀ ω : ℝ, 0 < ω → (z ω)^2 =
      (ω:ℂ)*mass v ρ φ a ν ω*compliance t ρ c γ φ ν α ω*(d:ℂ)^2) :
    let Z := fun ω => impedance (compliance t ρ c γ φ ν α ω) (z ω) d ω
    let R := fun ω => (Z ω).re
    let J := fun ω => (Z ω).im
    let k := φ/a*v.m₁
    let kt := φ*t.m₁
    let K := coefficient γ c kt α d φ ν k
    let L := K*d^2/(2*c^2)
    Tendsto (fun ω => (1-(amplitude R J (ρ*c) ω)^2)/(ω/c*d)^2) (𝓝[>] 0) (𝓝 K) ∧
    8*γ/√3*φ*√(ν/α*(γ-1)) ≤ 8*γ/√3*φ*√(ν/α*(γ-1)*(kt/k)) ∧
    8*γ/√3*φ*√(ν/α*(γ-1)*(kt/k)) ≤ K ∧
    Tendsto (normalizedLoss R J (ρ*c)) (𝓝[>] 0) (𝓝 L) ∧ 0 < L ∧
    (PassiveSumRule R J ρ c φ γ d →
      area R J (ρ*c)/L ≤ Real.pi*√3/4*(c/d)/√(ν/α*(γ-1)*(kt/k)) ∧
      Real.pi*√3/4*(c/d)/√(ν/α*(γ-1)*(kt/k)) ≤ Real.pi*√3/4*(c/d)/√(ν/α*(γ-1))) := by
  intro Z R J k kt K L
  have hv := first_positive v
  have hk : 0 < k := by unfold k; positivity
  have hg1 : 0 < γ-1 := by linarith
  obtain ⟨hC,hB,hP⟩ := fluid_limits t v ρ c γ φ a ν α hφ ha hν hα
  have hz := thickness_limit hC hP hdisp hne
  obtain ⟨hR,hJ⟩ := leading_impedance _ _ _ d _ _ _ hd (by positivity) hC hB hP hz hdisp
  have hh : ((γ-1)*kt/(ρ*c^2*α))/(d*(φ*γ/(ρ*c^2))^2)+(d*(ρ*ν/k))/3 =
      intercept ρ c γ kt α d φ ν k := by
    unfold intercept
    field_simp
  have hj : 1/(d*(φ*γ/(ρ*c^2))) = pole ρ c γ d φ := by
    unfold pole
    field_simp
  rw [hh] at hR
  rw [hj] at hJ
  have h := absorption_limit hρ hg hc hα hd hφ hν hk ht hR hJ
  obtain ⟨hf,hs⟩ := floor_bound _ _ _ _ _ _ _ _ hg hc hα hd hφ hν hk ht
  have hpos : 0 < K := lt_of_lt_of_le (by positivity) (hf.trans hs)
  refine ⟨?_,hf,hs,?_,by unfold L; positivity,?_⟩
  · have hh' := h.mul_const (c^2/d^2)
    rw [show coefficient γ c kt α d φ ν k *d^2/c^2*(c^2/d^2) = K by unfold K; field_simp] at hh'
    refine hh'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω hw
    have hw' : 0 < ω := hw
    change (1-(amplitude R J (ρ*c) ω)^2)/ω^2*(c^2/d^2) =
      (1-(amplitude R J (ρ*c) ω)^2)/(ω/c*d)^2
    field_simp
  · have hlim := Reflection.log_loss h
    rw [show coefficient γ c kt α d φ ν k*d^2/c^2/2 = L by unfold L K; ring] at hlim
    exact hlim
  · intro hsum
    exact (bandwidth hρ hg hc hα hd hφ hν hk ht hR hJ hsum).2.2

end Thermoviscous.Absorption
