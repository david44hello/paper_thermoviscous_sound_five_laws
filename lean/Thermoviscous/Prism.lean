-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Thermoviscous.Prism
open Real Filter Topology

def integrand (w t : ℕ → ℝ) (x : ℝ) (n : ℕ) := w n / ((t n)^2 + x^2)

structure Data (w t : ℕ → ℝ) (x A B C : ℝ) : Prop where
  ha : HasSum (integrand w t x) A
  hb : HasSum (fun i => t i * integrand w t x i) B
  hc : HasSum (fun i => (t i)^2 * integrand w t x i) C

private lemma sum_mono {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (h : ∀ i, f i ≤ g i) :
    a ≤ b := by
  have hlimf : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, f i)
      atTop (𝓝 a) := hf
  have hlimg : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, g i)
      atTop (𝓝 b) := hg
  apply le_of_tendsto_of_tendsto hlimf hlimg
  exact Filter.Eventually.of_forall fun s =>
    Finset.sum_le_sum fun i _ => h i

private lemma integrand_nonneg {w t : ℕ → ℝ} {x : ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : ℕ) :
    0 ≤ integrand w t x i := by
  unfold integrand
  exact div_nonneg (hw i) (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma sum_pos_of_term {f : ℕ → ℝ} {a : ℝ}
    (hf : HasSum f a) (h : ∀ j, 0 ≤ f j) {i : ℕ}
    (hi : 0 < f i) : 0 < a := by
  have hlim : Tendsto (fun s : Finset ℕ => ∑ j ∈ s, f j)
      atTop (𝓝 a) := hf
  refine lt_of_lt_of_le hi (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_ge_atTop ({i} : Finset ℕ)] with s hs
  have his : i ∈ s := Finset.singleton_subset_iff.mp hs
  exact Finset.single_le_sum (f := f) (fun j _ => h j) his

theorem cs {w t : ℕ → ℝ} {x A B C : ℝ} (hw : ∀ i, 0 ≤ w i)
    (d : Data w t x A B C) (hA : 0 < A) :
    B^2 ≤ A*C := by
  let m := B / A
  have hm : m * A = B := div_mul_cancel₀ B hA.ne'
  have hs : 2 * m * B ≤ C + m^2 * A := by
    refine sum_mono (d.hb.mul_left (2 * m))
      (d.hc.add (d.ha.mul_left (m^2))) ?_
    intro i
    change 2 * m * (t i * integrand w t x i) ≤
      (t i)^2 * integrand w t x i + m^2 * integrand w t x i
    apply sub_nonneg.mp
    calc
      0 ≤ (t i - m)^2 * integrand w t x i :=
        mul_nonneg (sq_nonneg _) (integrand_nonneg hw i)
      _ = _ := by ring
  have hmb : m * B ≤ C := by
    rw [pow_two m, mul_assoc m m A, hm] at hs
    linarith only [hs]
  calc
    B^2 = A * (m * B) := by
      rw [← mul_assoc, mul_comm A m, hm, pow_two]
    _ ≤ A * C := mul_le_mul_of_nonneg_left hmb hA.le

private lemma mean_term {r u m x y : ℝ}
    (hr : 0 ≤ r) (hu : 0 < u) (hm : 0 ≤ m)
    (hy : 0 < y) (h : y ≤ x) :
    m * (r / (u^2 + x^2)) +
        ((m^2 + y^2) / (m^2 + x^2)) * (u * (r / (u^2 + y^2))) ≤
      u * (r / (u^2 + x^2)) +
        ((m^2 + y^2) / (m^2 + x^2)) * m * (r / (u^2 + y^2)) := by
  have hx : 0 < x := hy.trans_le h
  have hxy : 0 ≤ x^2 - y^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hy.le h 2)
  have hux : 0 < u^2 + x^2 := by positivity
  have huy : 0 < u^2 + y^2 := by positivity
  have hmx : 0 < m^2 + x^2 := by positivity
  apply sub_nonneg.mp
  calc
    0 ≤ r * (u - m)^2 * (u + m) * (x^2 - y^2) /
        ((u^2 + x^2) * (m^2 + x^2) * (u^2 + y^2)) := by
          positivity
    _ = _ := by
      field_simp
      ring

theorem mean_order {w t : ℕ → ℝ} {x y A B C a b c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i)
    (hy : 0 < y) (h : y ≤ x)
    (dx : Data w t x A B C) (dy : Data w t y a b c)
    (ha : 0 < a) (hA : 0 < A) :
    b/a ≤ B/A := by
  have hb : 0 ≤ b := by
    refine sum_mono (f := fun _ : ℕ => (0 : ℝ)) hasSum_zero dy.hb ?_
    intro i
    exact mul_nonneg (ht i).le (integrand_nonneg hw i)
  let m := b / a
  let q := (m^2 + y^2) / (m^2 + x^2)
  have hm : 0 ≤ m := div_nonneg hb ha.le
  have hma : m * a = b := div_mul_cancel₀ b ha.ne'
  have hs : m * A + q * b ≤ B + q * m * a := by
    refine sum_mono ((dx.ha.mul_left m).add (dy.hb.mul_left q))
      (dx.hb.add (dy.ha.mul_left (q * m))) ?_
    intro i
    exact mean_term (hw i) (ht i) hm hy h
  rw [mul_assoc q m a, hma] at hs
  change m ≤ B / A
  apply (le_div_iff₀ hA).mpr
  exact le_of_add_le_add_right hs

theorem normalized {w t : ℕ → ℝ} {x A B C : ℝ} (hx : 0 < x)
    (hon : HasSum w 1) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i)
    (d : Data w t x A B C) :
    0 < A ∧ 0 < B ∧ 0 < C ∧ C < 1 ∧ C + x^2*A = 1 := by
  have hnorm : C + x^2 * A = 1 := by
    have hs : HasSum
        (fun i => (t i)^2 * integrand w t x i +
          x^2 * integrand w t x i) (C + x^2 * A) :=
      d.hc.add (d.ha.mul_left (x^2))
    have hfun : (fun i => (t i)^2 * integrand w t x i +
        x^2 * integrand w t x i) = w := by
      funext i
      rw [← add_mul, integrand]
      have hden : 0 < (t i)^2 + x^2 := by positivity
      field_simp
    rw [hfun] at hs
    exact hs.unique hon
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra! hn
    have hwzero : w = fun _ => 0 := by
      funext j
      exact le_antisymm (hn j) (hw j)
    rw [hwzero] at hon
    have he : (1 : ℝ) = 0 := hon.unique hasSum_zero
    norm_num at he
  have hip : 0 < integrand w t x i := by
    unfold integrand
    exact div_pos hi (by positivity)
  have hA : 0 < A :=
    sum_pos_of_term d.ha (fun j => integrand_nonneg hw j) hip
  have hB : 0 < B :=
    sum_pos_of_term d.hb
      (fun j => mul_nonneg (ht j).le (integrand_nonneg hw j))
      (i := i) (mul_pos (ht i) hip)
  have hC : 0 < C :=
    sum_pos_of_term d.hc
      (fun j => mul_nonneg (sq_nonneg _) (integrand_nonneg hw j))
      (i := i) (mul_pos (sq_pos_of_pos (ht i)) hip)
  have hC1 : C < 1 := by
    calc
      C < C + x^2 * A := lt_add_of_pos_right _ (by positivity)
      _ = 1 := hnorm
  exact ⟨hA, hB, hC, hC1, hnorm⟩

end Thermoviscous.Prism
