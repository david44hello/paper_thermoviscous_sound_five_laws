-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Standing
public import Thermoviscous.Pin
public import Thermoviscous.Moment

@[expose] public section
noncomputable section
namespace Thermoviscous.Standing
open Real Filter Topology

open Impedance Pin

/-- The constant forcing has nonzero trace. In the Dirichlet spectral
form domain criterion this says its weighted eigenvalue sum diverges. -/
def nonzeroTrace (S : Spectrum) : Prop :=
  ¬ Summable (fun i => S.weight i * S.eigen i)

theorem dispersed (S : Spectrum) (hs : nonzeroTrace S) :
    ∃ i j, 0 < S.weight i ∧ 0 < S.weight j ∧ S.tau i ≠ S.tau j := by
  obtain ⟨i, hi⟩ := S.exists_positive_weight
  by_contra! he
  apply hs
  have h : (fun j => S.weight j * S.eigen j) = fun j => S.weight j * S.eigen i := by
    funext j
    rcases (S.weight_nonneg j).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    · have hx := he i j hi h
      have hji : S.eigen i = S.eigen j := inv_injective hx
      rw [hji]
  rw [h]
  exact (S.mass.mul_right _).summable

theorem strict_kurtosis (S : Spectrum) (hs : nonzeroTrace S) : 1 < S.kurtosis := by
  have h₁ : HasSum (fun i => S.weight i*S.tau i) (S.moment 1) := by
    have he : S.momentTerm 1 = fun i => S.weight i*S.tau i := by
      funext i
      simp [Spectrum.momentTerm]
    rw [← he]
    exact S.hasSum_moment 1
  exact Moment.strict_moments S.weight S.tau _ _ _ S.weight_nonneg S.tau_pos
    (dispersed S hs) h₁ (S.hasSum_moment 2) (S.hasSum_moment 3)

theorem limit_rescaled {F : Filter ℝ} {A B C D t : ℝ → ℝ} {a b c d : ℝ}
    (ht : ∀ᶠ x in F, 0 < t x) (hA : Tendsto (fun x => A x/t x) F (𝓝 a))
    (hB : Tendsto (fun x => B x/t x) F (𝓝 b))
    (hC : Tendsto (fun x => C x/t x) F (𝓝 c))
    (hD : Tendsto (fun x => D x/t x) F (𝓝 d)) (ha : 0 < a) (hd : 0 < d) :
    Tendsto (fun x => best (A x) (B x) (C x) (D x)) F (𝓝 (best a b c d)) := by
  have hh := Profiles.limit_best hA hB hC hD ha hd
  refine hh.congr' ?_
  filter_upwards [ht] with x hx
  exact rescale (A x) (B x) (C x) (D x) (t x) hx

/-- Strict positivity of thermal loss implies the discriminant condition.
The vanishing-drag limit is taken at fixed frequency. -/
theorem efficiency_limit (A b c D r : ℝ) (ha : 0 < A) (hd : 0 < D)
    (hr : 0 ≤ r) (hloss : ∀ z, 0 < A*z^2+(c-b)*z+D) :
    Tendsto (efficiency A b c D r) (𝓝[>] 0) (𝓝 (best A b c D)) :=
  all_signs ha hd hr (discriminant _ _ _ _ ha hloss)

/-- Theorem 4.4(1). The low-frequency coefficients come from the
same probability spectrum at x and x/Pr, also when Pr is exactly 1. -/
theorem narrow_channel (S : Spectrum) (hs : nonzeroTrace S) (p : ℝ) (hp : 0 < p) :
    1 < S.kurtosis ∧ Moment.eta S.kurtosis < 1 ∧
    Tendsto (fun x => best (S.A x) (S.B p x) (S.C p x) (S.D p x))
      (𝓝[>] 0) (𝓝 (Moment.eta S.kurtosis)) := by
  have h := strict_kurtosis S hs
  refine ⟨h,(Moment.subunit _ h).2,?_⟩
  obtain ⟨ha,hb,hc,hd⟩ := S.leading_coefficients p hp
  have h₁ := S.moment_pos 1
  have h₃ := S.moment_pos 3
  have he := Profiles.narrow _ _ _ h₁ (S.moment_pos 2) h₃ h
  change best _ _ _ _ = Moment.eta S.kurtosis at he
  rw [← he]
  rw [← neg_div] at hc
  exact limit_rescaled (t := fun x => x) self_mem_nhdsWithin ha hb hc hd
    (by positivity) (by positivity)

/-- Theorem 4.4(2) for the smooth-wall leading coefficients. The
common length scale must be positive eventually and may tend to zero. -/
theorem high_channel (s : ℝ) (hs : 0 < s) (A B C D t : ℝ → ℝ)
    (ht : ∀ᶠ x in atTop, 0 < t x)
    (hA : Tendsto (fun x => A x/t x) atTop (𝓝 (1/4)))
    (hB : Tendsto (fun x => B x/t x) atTop (𝓝 (1/(4*(1+s)))))
    (hC : Tendsto (fun x => C x/t x) atTop (𝓝 (-(1+s)/(4*(1+s^2)))))
    (hD : Tendsto (fun x => D x/t x) atTop (𝓝 ((1+s+s^2)/(4*(1+s)*(1+s^2))))) :
    let L := (1+s^2)/(1+s)^3*(√(1+s+s^2)-s)^2
    Tendsto (fun x => best (A x) (B x) (C x) (D x)) atTop (𝓝 L) ∧ L < 1 := by
  intro L
  obtain ⟨he,hu⟩ := Profiles.boundary _ hs
  refine ⟨?_,hu⟩
  change best _ _ _ _ = L at he
  rw [← he]
  exact limit_rescaled ht hA hB hC hD (by norm_num) (by positivity)

end Thermoviscous.Standing
