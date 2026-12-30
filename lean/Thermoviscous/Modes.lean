-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Modes
open Real Filter Topology

/-- Real and imaginary components of the normalized modal velocity, with pressure real. -/
def work (c x u v : ℝ) : ℝ :=
  (u + x*v - x) / (1+x^2) - c^2*(u^2+v^2)/x

def drive (x u v : ℝ) : ℝ := (u - x*v + x*(u^2+v^2))/(1+x^2)

def optimum (c l x : ℝ) : ℝ :=
  x*((1-l)^2-4*c^2)/(4*(c^2+(c^2+l)*x^2))

private lemma scaled_gap (c l x d u v : ℝ)
    (hd : d = c^2+(c^2+l)*x^2) (hdpos : 0 < d) (hx : 0 < x) :
    4*d*x*(1+x^2) * (optimum c l x - (work c x u v - l * drive x u v)) =
      (2*d*u - x*(1-l))^2 + (2*d*v - x^2*(1+l))^2 := by
  unfold optimum work drive
  rw [← hd]
  have hden : 0 < 1+x^2 := by positivity
  field_simp
  rw [hd]
  ring

theorem exact_max (c l x : ℝ) (hc : 0 < c) (hl : 0 ≤ l) (hx : 0 < x) :
    IsGreatest (Set.range fun p : ℝ × ℝ =>
      work c x p.1 p.2 - l * drive x p.1 p.2) (optimum c l x) := by
  let d := c^2+(c^2+l)*x^2
  have hd : 0 < d := by
    unfold d
    positivity
  have hscale : 0 < 4*d*x*(1+x^2) := by positivity
  constructor
  · let u := x*(1-l)/(2*d)
    let v := x^2*(1+l)/(2*d)
    refine ⟨(u, v), ?_⟩
    change work c x u v - l * drive x u v = optimum c l x
    have h2d : 2*d ≠ 0 := by positivity
    have hu : 2*d*u = x*(1-l) := by
      rw [mul_comm]
      exact (eq_div_iff h2d).mp rfl
    have hv : 2*d*v = x^2*(1+l) := by
      rw [mul_comm]
      exact (eq_div_iff h2d).mp rfl
    have hz : 4*d*x*(1+x^2) *
        (optimum c l x - (work c x u v - l * drive x u v)) = 0 := by
      rw [scaled_gap c l x d u v rfl hd hx, hu, hv, sub_self, sub_self]
      norm_num
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hscale.ne')).symm
  · rintro _ ⟨⟨u, v⟩, rfl⟩
    change work c x u v - l * drive x u v ≤ optimum c l x
    have hgap : 0 ≤ 4*d*x*(1+x^2) *
        (optimum c l x - (work c x u v - l * drive x u v)) := by
      rw [scaled_gap c l x d u v rfl hd hx]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    by_contra! hlt
    exact (not_lt_of_ge hgap) (mul_neg_of_pos_of_neg hscale (sub_neg.mpr hlt))

theorem best_frequency (c l x : ℝ) (hc : 0 < c) (hl : 0 ≤ l) (hx : 0 < x)
    (h : 2*c < 1-l) :
    optimum c l x ≤ ((1-l)^2-4*c^2)/(8*c*√(c^2+l)) ∧
    (optimum c l x = ((1-l)^2-4*c^2)/(8*c*√(c^2+l)) ↔ x = c/√(c^2+l)) := by
  let s := √(c^2+l)
  let a := (1-l)^2-4*c^2
  let d := c^2+(c^2+l)*x^2
  have hs : 0 < s := by
    unfold s
    positivity
  have hs2 : s^2 = c^2+l := Real.sq_sqrt (by positivity)
  have ha : 0 < a := by
    calc
      0 < (1-l-2*c)*(1-l+2*c) :=
        mul_pos (sub_pos.mpr h) (by linarith)
      _ = a := by
        unfold a
        ring
  have hd : 0 < 4*d := by
    unfold d
    positivity
  have hb : 0 < 8*c*s := by positivity
  have hid : a*(4*d) - x*a*(8*c*s) = 4*a*(x*s-c)^2 := by
    unfold d
    rw [← hs2]
    ring
  change x*a/(4*d) ≤ a/(8*c*s) ∧
    (x*a/(4*d) = a/(8*c*s) ↔ x = c/s)
  constructor
  · rw [div_le_div_iff₀ hd hb, ← sub_nonneg, hid]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · rw [div_eq_div_iff hd.ne' hb.ne', eq_div_iff hs.ne']
    constructor
    · intro heq
      have hz : 4*a*(x*s-c)^2 = 0 := by
        rw [← hid, heq, sub_self]
      by_contra hne
      exact (mul_ne_zero (by positivity : 4*a ≠ 0)
        (pow_ne_zero 2 (sub_ne_zero.mpr hne))) hz
    · intro heq
      apply Eq.symm
      apply sub_eq_zero.mp
      rw [hid, heq, sub_self]
      norm_num

theorem power_sum (c l total : ℝ) (w x u v : ℕ → ℝ)
    (hc : 0 < c) (hl : 0 ≤ l) (h : 2*c < 1-l)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i) (hone : HasSum w 1)
    (hsum : HasSum (fun i => w i * (work c (x i) (u i) (v i) -
      l * drive (x i) (u i) (v i))) total) :
    total ≤ ((1-l)^2-4*c^2)/(8*c*√(c^2+l)) := by
  let B := ((1-l)^2-4*c^2)/(8*c*√(c^2+l))
  have hB : HasSum (fun i => w i * B) B := by
    simpa only [one_mul] using hone.mul_right B
  have hle : ∀ i, w i * (work c (x i) (u i) (v i) -
      l * drive (x i) (u i) (v i)) ≤ w i * B := by
    intro i
    apply mul_le_mul_of_nonneg_left _ (hw i)
    have hm := exact_max c l (x i) hc hl (hx i)
    have hmode : work c (x i) (u i) (v i) -
        l * drive (x i) (u i) (v i) ≤ optimum c l (x i) :=
      hm.2 ⟨(u i, v i), rfl⟩
    exact hmode.trans (best_frequency c l (x i) hc hl (hx i) h).1
  change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, w i *
    (work c (x i) (u i) (v i) - l * drive (x i) (u i) (v i)))
    atTop (𝓝 total) at hsum
  change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, w i * B)
    atTop (𝓝 B) at hB
  refine le_of_tendsto_of_tendsto hsum hB ?_
  exact Filter.Eventually.of_forall fun s =>
    Finset.sum_le_sum fun i _ => hle i

end Thermoviscous.Modes
