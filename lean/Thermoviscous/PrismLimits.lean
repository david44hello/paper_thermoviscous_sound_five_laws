-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.PrismLimits
open Real Filter Topology

def moment (w t : ℕ → ℝ) (n : ℕ) (y : ℝ) :=
  ∑' i, w i*(t i)^n/(1+(y*t i)^2)

private lemma moment_bounds (w t : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i, 0 < t i) (n : ℕ) (y : ℝ) (i : ℕ) :
    0 ≤ w i*(t i)^n/(1+(y*t i)^2) ∧
    w i*(t i)^n/(1+(y*t i)^2) ≤ w i*(t i)^n := by
  have ha : 0 ≤ w i * (t i)^n :=
    mul_nonneg (hw i) (pow_nonneg (ht i).le n)
  have hd : 1 ≤ 1 + (y*t i)^2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  exact ⟨div_nonneg ha (by positivity), div_le_self ha hd⟩

private lemma moment_hasSum (w t : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i, 0 < t i) (n : ℕ)
    (hs : Summable (fun i => w i*(t i)^n)) (y : ℝ) :
    HasSum (fun i => w i*(t i)^n/(1+(y*t i)^2)) (moment w t n y) := by
  have hsum : Summable (fun i => w i*(t i)^n/(1+(y*t i)^2)) :=
    Summable.of_nonneg_of_le
      (fun i => (moment_bounds w t hw ht n y i).1)
      (fun i => (moment_bounds w t hw ht n y i).2)
      hs
  exact hsum.hasSum

theorem limit (w t : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i, 0 < t i) (n : ℕ) (m : ℝ)
    (h : HasSum (fun i => w i*(t i)^n) m) :
    Tendsto (moment w t n) (𝓝[>] 0) (𝓝 m) := by
  rw [← h.tsum_eq]
  unfold moment
  refine tendsto_tsum_of_dominated_convergence h.summable ?_ ?_
  · intro i
    have hc : Continuous (fun y : ℝ => w i*(t i)^n/(1+(y*t i)^2)) := by
      apply Continuous.div
      · exact continuous_const
      · fun_prop
      · intro y
        positivity
    have h0 : Tendsto (fun y : ℝ => w i*(t i)^n/(1+(y*t i)^2))
        (𝓝 0) (𝓝 (w i*(t i)^n)) := by
      simpa using hc.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  · exact Filter.Eventually.of_forall fun y i => by
      obtain ⟨hpos, hle⟩ := moment_bounds w t hw ht n y i
      rw [Real.norm_eq_abs, abs_of_nonneg hpos]
      exact hle

theorem residual (w t : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i, 0 < t i) (n : ℕ) (m : ℝ)
    (h : HasSum (fun i => w i*(t i)^n) m)
    (hs : Summable (fun i => w i*(t i)^(n+2))) (y : ℝ) :
    moment w t n y = m - y^2*moment w t (n+2) y := by
  have hnext := moment_hasSum w t hw ht (n+2) hs y
  have hsub := h.sub (hnext.mul_left (y^2))
  have heq : (fun i => w i*(t i)^n/(1+(y*t i)^2)) =
      (fun i => w i*(t i)^n - y^2*(w i*(t i)^(n+2)/(1+(y*t i)^2))) := by
    funext i
    have hd : 0 < 1 + (y*t i)^2 := by positivity
    rw [pow_add]
    field_simp
    ring
  change (∑' i, w i*(t i)^n/(1+(y*t i)^2)) =
    m - y^2*moment w t (n+2) y
  rw [heq]
  exact hsub.tsum_eq

end Thermoviscous.PrismLimits
