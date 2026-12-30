-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Duct
public import Thermoviscous.Fourth
public import Thermoviscous.PrismLimits

@[expose] public section
noncomputable section
namespace Thermoviscous.Prism
open Real Filter Topology

open PrismLimits Fourth

/-- The rates stored in a duct are eigenvalues. The arguments of the
inverse moments are relaxation times. -/
def Duct.time (q : Duct) (i : ℕ) := (q.t i)⁻¹

theorem Duct.time_pos (q : Duct) (i : ℕ) : 0 < q.time i := inv_pos.mpr (q.ht i)

theorem Duct.finite_moments (q : Duct) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i, δ ≤ q.t i) (n : ℕ) :
    Summable (fun i => q.w i * q.time i ^ n) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (q.mass.mul_right (δ⁻¹ ^ n)).summable
  · exact fun i => mul_nonneg (q.hw i) (pow_nonneg (q.time_pos i).le _)
  · intro i
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (q.time_pos i).le
      (inv_anti₀ hδ (hgap i)) n) (q.hw i)

theorem Duct.coordinates (q : Duct) (y : ℝ) (hy : 0 < y) :
    q.A y = moment q.w q.time 2 y ∧ q.B y = moment q.w q.time 1 y := by
  obtain ⟨ha, hb, _⟩ := q.hresp y hy
  rw [← ha.tsum_eq, ← hb.tsum_eq]
  constructor
  · apply tsum_congr
    intro i
    unfold integrand time
    have ht := q.ht i
    field_simp
  · apply tsum_congr
    intro i
    unfold integrand time
    have ht := q.ht i
    field_simp

/-- The next coefficient at a duct's own critical Prandtl number.
The expansions use actual infinite sums, including at a negative J. -/
theorem at_critical (q : Duct) {γ p m₃ m₄ : ℝ} (hp : 0 < p)
    (hcrit : γ*q.m₂ = (γ-1)*p*q.m₁^2)
    (h₃ : HasSum (fun i => q.w i * q.time i ^ 3) m₃)
    (h₄ : HasSum (fun i => q.w i * q.time i ^ 4) m₄) :
    Tendsto (fun y => q.test γ p y / y^4) (𝓝[>] 0)
      (𝓝 (momentJ γ p q.m₁ q.m₂ m₃ m₄)) := by
  have hm1 : HasSum (fun i => q.w i * q.time i ^ 1) q.m₁ := by
    simpa only [Duct.time,pow_one,div_eq_mul_inv] using q.h₁
  have hm2 : HasSum (fun i => q.w i * q.time i ^ 2) q.m₂ := by
    simpa only [Duct.time,inv_pow,div_eq_mul_inv] using q.h₂
  have hA : ∀ y : ℝ, 0 < y → q.A y = q.m₂-y^2*moment q.w q.time 4 y := by
    intro y hy
    rw [(q.coordinates y hy).1]
    exact residual q.w q.time q.hw q.time_pos 2 _ hm2 h₄.summable y
  have hB : ∀ y : ℝ, 0 < y → q.B y = q.m₁-y^2*moment q.w q.time 3 y := by
    intro y hy
    rw [(q.coordinates y hy).2]
    exact residual q.w q.time q.hw q.time_pos 1 _ hm1 h₃.summable y
  have h := fourth_order _ _ _ _ _ _ hp hcrit _ _ _ _ hA hB
    (limit _ _ q.hw q.time_pos 4 m₄ h₄) (limit _ _ q.hw q.time_pos 3 m₃ h₃)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hpy := mul_pos hp (show 0 < y from hy)
  have he := (normalized hpy q.mass q.hw q.ht (q.hresp _ hpy)).2.2.2.2
  have hC : q.C (p*y) = 1-(p*y)^2*q.A (p*y) := by linarith only [he]
  unfold Duct.test signPart Fourth.realPart
  rw [hC]
  ring

theorem critical_negative (q : Duct) {γ p m₃ m₄ : ℝ} (hp : 0 < p)
    (hcrit : γ*q.m₂ = (γ-1)*p*q.m₁^2)
    (h₃ : HasSum (fun i => q.w i * q.time i ^ 3) m₃)
    (h₄ : HasSum (fun i => q.w i * q.time i ^ 4) m₄)
    (hj : momentJ γ p q.m₁ q.m₂ m₃ m₄ < 0) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), q.test γ p y < 0 := by
  have h := at_critical q hp hcrit h₃ h₄
  filter_upwards [self_mem_nhdsWithin, h.eventually (gt_mem_nhds hj)] with y hy hn
  have hpos : 0 < y := hy
  have := (div_lt_iff₀ (show 0 < y^4 by positivity)).mp hn
  simpa only [zero_mul] using this

end Thermoviscous.Prism
