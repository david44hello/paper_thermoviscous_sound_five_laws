-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Moment
open Real Filter Topology

private lemma sum_pos_of_term {f : ℕ → ℝ} {s : ℝ}
    (h : HasSum f s) (hn : ∀ n, 0 ≤ f n)
    (i : ℕ) (hi : 0 < f i) : 0 < s := by
  refine lt_of_lt_of_le hi (ge_of_tendsto h.tendsto_sum_nat ?_)
  filter_upwards [eventually_gt_atTop i] with n hin
  exact Finset.single_le_sum (f := f) (fun j _ => hn j)
    (Finset.mem_range.mpr hin)

theorem strict_moments (w t : ℕ → ℝ) (a b d : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i)
    (hs : ∃ i j, 0 < w i ∧ 0 < w j ∧ t i ≠ t j)
    (h1 : HasSum (fun i => w i * t i) a)
    (h2 : HasSum (fun i => w i * (t i)^2) b)
    (h3 : HasSum (fun i => w i * (t i)^3) d) :
    1 < a*d/b^2 := by
  obtain ⟨i, j, hwi, hwj, hij⟩ := hs
  have ha : 0 < a :=
    sum_pos_of_term h1 (fun n => mul_nonneg (hw n) (ht n).le)
      i (mul_pos hwi (ht i))
  have hb : 0 < b :=
    sum_pos_of_term h2 (fun n => mul_nonneg (hw n) (sq_nonneg (t n)))
      i (mul_pos hwi (pow_pos (ht i) 2))
  let c := b / a
  have hca : c * a = b := div_mul_cancel₀ b ha.ne'
  have hvar : HasSum (fun n => w n * t n * (t n - c)^2)
      (d - 2 * c * b + c^2 * a) := by
    have heq : (fun n => w n * t n * (t n - c)^2) =
        (fun n => w n * (t n)^3 - (2 * c) * (w n * (t n)^2) +
          c^2 * (w n * t n)) := by
      funext n
      ring
    rw [heq]
    exact (h3.sub (h2.mul_left (2 * c))).add (h1.mul_left (c^2))
  obtain ⟨r, hwr, htr⟩ : ∃ r, 0 < w r ∧ t r ≠ c := by
    by_cases hi : t i = c
    · exact ⟨j, hwj, fun hj => hij (hi.trans hj.symm)⟩
    · exact ⟨i, hwi, hi⟩
  have hv : 0 < d - 2 * c * b + c^2 * a :=
    sum_pos_of_term hvar
      (fun n => mul_nonneg (mul_nonneg (hw n) (ht n).le)
        (sq_nonneg (t n - c)))
      r (mul_pos (mul_pos hwr (ht r))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr htr)))
  have hid : (d - 2 * c * b + c^2 * a) * a = a * d - b^2 := by
    rw [← hca]
    ring
  have hpos := mul_pos hv ha
  rw [hid] at hpos
  apply (lt_div_iff₀ (pow_pos hb 2)).2
  rw [one_mul]
  exact sub_pos.mp hpos

def eta (k : ℝ) := (√k - √(k-1))^2

theorem subunit (k : ℝ) (hk : 1 < k) : 0 < eta k ∧ eta k < 1 := by
  have hk₀ : 0 ≤ k := by linarith
  have hk₁ : 0 < k - 1 := sub_pos.mpr hk
  have h₁ : (√k)^2 = k := Real.sq_sqrt hk₀
  have h₂ : (√(k - 1))^2 = k - 1 := Real.sq_sqrt hk₁.le
  have hlt : √(k - 1) < √k :=
    Real.sqrt_lt_sqrt hk₁.le (by linarith)
  have hp : 0 < √(k - 1) := Real.sqrt_pos.2 hk₁
  have hdiff : 0 < √k - √(k - 1) := sub_pos.mpr hlt
  unfold eta
  refine ⟨pow_pos hdiff 2, ?_⟩
  nlinarith [mul_pos hdiff hp]

private lemma eta_ratio (n : ℝ) (hn : 0 < n) :
    eta ((n + 1) / n) = (n + 2 - 2 * √(n + 1)) / n := by
  have he : (n + 1) / n - 1 = 1 / n := by
    rw [add_div, div_self hn.ne']
    ring
  have h₁ : (√((n + 1) / n))^2 = (n + 1) / n :=
    Real.sq_sqrt (by positivity)
  have h₂ : (√(1 / n))^2 = 1 / n :=
    Real.sq_sqrt (by positivity)
  have hprod : n * √((n + 1) / n) * √(1 / n) = √(n + 1) := by
    have hsq : (n * √((n + 1) / n) * √(1 / n))^2 = n + 1 := by
      rw [mul_pow, mul_pow, h₁, h₂]
      field_simp
    have hnn : 0 ≤ n * √((n + 1) / n) * √(1 / n) := by
      positivity
    exact (Real.sqrt_sq hnn).symm.trans (congrArg Real.sqrt hsq)
  unfold eta
  rw [he, sub_sq, h₁, h₂, ← hprod]
  field_simp
  ring

theorem plates : eta (85/84) = (43-√85)/42 := by
  have h := eta_ratio 84 (by norm_num)
  rw [show (84 : ℝ) + 1 = 85 by norm_num] at h
  rw [h]
  ring

theorem tube : eta (33/32) = (17-√33)/16 := by
  have h := eta_ratio 32 (by norm_num)
  rw [show (32 : ℝ) + 1 = 33 by norm_num] at h
  rw [h]
  ring

end Thermoviscous.Moment
