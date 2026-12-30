-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Harmonic
@[expose] public section
noncomputable section
namespace Thermoviscous.Crossover

open Filter Topology
open Thermoviscous.Harmonic
open scoped ComplexConjugate

/-!
Theorem 7.1(3), the high-capacity end of the harmonic-cell model.

The dimensional conventions are those of the harmonic cell model.

H is the complex Hilbert space of periodic temperatures including the
constant mode, with a fixed Hilbert norm. A represents conductivity,
F represents omega times fluid capacity, S represents omega times a
positive reference solid capacity. The actual solid capacity is t times
the reference capacity. In particular the Hilbert norm does not depend
on t. The forms are bounded, Hermitian and positive semidefinite.

For the usual H¹ realization, positivity of the material coefficients
gives coercivity of A + F + S. The kernel of S consists of temperatures
zero almost everywhere in the solid. Its identification with the
zero-extended fluid Dirichlet space uses the usual Sobolev restriction,
trace and extension results. Those analytic identifications, continuity
of the two physical loads, the Darcy model and homogenization are the
external inputs. No convergence of cell solutions is an input.

The central result is Forms.strong. Forms.weak gives convergence against
every continuous linear functional. Forms.storage gives vanishing of
the capacity-weighted solid temperature energy. Model.best_limit and
Model.normalized_limit treat the actual maximum over complex velocities.

The endpoint is a harmonic fluid Dirichlet problem at the given frequency,
with the original background-gradient corrector retained. The final
comment explains the distinction from the static numerical endpoint
printed in the paper.
-/

set_option maxHeartbeats 1000000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem self_zero {x : H} (h : inner ℂ x x = 0) : x = 0 := by
  have h' := congrArg Complex.re h
  rw [Auxiliary.inner_diag, Complex.ofReal_re, Complex.zero_re] at h'
  exact norm_eq_zero.mp (by nlinarith only [h'])

/- Elementary Hilbert-space approximation. We include the argument to
make explicit where completeness enters and to avoid any closed-range
hypothesis on solid mass. -/

private theorem minimizing_re (z y : H)
    (h : ∀ a : ℝ, ‖z‖ ^ 2 ≤ ‖z - (a : ℂ) • y‖ ^ 2) :
    (inner ℂ z y).re = 0 := by
  by_cases hy : y = 0
  · subst y
    simp
  have hp := norm_pos_iff.mpr hy
  let b := (inner ℂ z y).re
  have he :
      ‖z - ((b / ‖y‖ ^ 2 : ℝ) : ℂ) • y‖ ^ 2 =
        ‖z‖ ^ 2 - b ^ 2 / ‖y‖ ^ 2 := by
    rw [Auxiliary.norm_sub_sq_complex, inner_smul_right,
      Auxiliary.re_real_mul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    unfold b
    field_simp
    ring
  have hh := h (b / ‖y‖ ^ 2)
  rw [he] at hh
  change b = 0
  by_contra hb
  have hpos := div_pos (sq_pos_of_ne_zero hb) (pow_pos hp 2)
  linarith only [hh, hpos]

private theorem denseSeq [CompleteSpace H] (W : Submodule ℂ H) (f : H)
    (h : ∀ z : H, (∀ y ∈ W, inner ℂ z y = 0) → inner ℂ z f = 0) :
    ∃ w : ℕ → H, (∀ n, w n ∈ W) ∧ Tendsto w atTop (𝓝 f) := by
  let E : Set ℝ := {s | ∃ y ∈ W, ‖f - y‖ ^ 2 = s}
  have hn : E.Nonempty := ⟨‖f - 0‖ ^ 2, 0, W.zero_mem, rfl⟩
  have hb : BddBelow E := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact sq_nonneg _
  let d := sInf E
  have low (y : H) (hy : y ∈ W) : d ≤ ‖f - y‖ ^ 2 :=
    csInf_le hb ⟨y, hy, rfl⟩
  let b : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have blim : Tendsto b atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have approx (n : ℕ) : ∃ y ∈ W, ‖f - y‖ ^ 2 < d + b n := by
    have ht : sInf E < d + b n :=
      lt_add_of_pos_right _ (by unfold b; positivity)
    obtain ⟨s, ⟨y, hy, he⟩, hs⟩ := exists_lt_of_csInf_lt hn ht
    exact ⟨y, hy, he.trans_lt hs⟩
  choose w hw hupper using approx
  let e : ℕ → H := fun n => f - w n
  have upper (n : ℕ) : ‖e n‖ ^ 2 < d + b n := hupper n
  have hC : CauchySeq e := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (blim.eventually (Iio_mem_nhds
        (show 0 < ε ^ 2 / 4 by positivity)))
    refine ⟨N, ?_⟩
    intro i hi j hj
    let a : ℂ := ((1 / 2 : ℝ) : ℂ)
    have ha : a + a = 1 := by norm_num [a]
    have han : ‖a‖ = 1 / 2 := by
      unfold a
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hm := low _ (W.smul_mem a (W.add_mem (hw i) (hw j)))
    have he : a • (e i + e j) = f - a • (w i + w j) := by
      rw [show e i + e j = (f + f) - (w i + w j) by
        unfold e
        abel]
      rw [smul_sub, smul_add, ← add_smul, ha, one_smul]
    rw [← he, norm_smul, han, mul_pow] at hm
    have hs := Auxiliary.norm_sub_sq_complex (e i) (-(e j))
    rw [sub_neg_eq_add, inner_neg_right, Complex.neg_re, norm_neg] at hs
    have bi : b i < ε ^ 2 / 4 := hN i hi
    have bj : b j < ε ^ 2 / 4 := hN j hj
    have hsq : ‖e i - e j‖ ^ 2 < ε ^ 2 := by
      nlinarith only [hm, hs, Auxiliary.norm_sub_sq_complex (e i) (e j),
        upper i, upper j, bi, bj]
    rw [dist_eq_norm]
    nlinarith only [hsq, hε]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
  have hd : Tendsto (fun n => d + b n) atTop (𝓝 d) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := d)).add blim
  have hzd : ‖z‖ ^ 2 ≤ d :=
    le_of_tendsto_of_tendsto (hz.norm.pow 2) hd
      (Eventually.of_forall fun n => (upper n).le)
  have minimal (y : H) (hy : y ∈ W) : ‖z‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
    refine hzd.trans (ge_of_tendsto
      ((hz.sub (tendsto_const_nhds (x := y))).norm.pow 2) ?_)
    refine Eventually.of_forall fun n => ?_
    change d ≤ ‖f - w n - y‖ ^ 2
    rw [show f - w n - y = f - (w n + y) by abel]
    exact low _ (W.add_mem (hw n) hy)
  have orth (y : H) (hy : y ∈ W) : inner ℂ z y = 0 := by
    have hr := minimizing_re z y
      (fun a => minimal _ (W.smul_mem (a : ℂ) hy))
    have hi := minimizing_re z (Complex.I • y)
      (fun a => minimal _ (W.smul_mem (a : ℂ) (W.smul_mem Complex.I hy)))
    rw [inner_smul_right] at hi
    apply Complex.ext
    · exact hr
    · simpa [Complex.mul_re] using hi
  have hf := h z orth
  have hl : Tendsto (fun n => inner ℂ z (e n)) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
    refine Eventually.of_forall fun n => ?_
    change 0 = inner ℂ z (f - w n)
    rw [inner_sub_right, hf, orth _ (hw n), sub_self]
  have hp : Tendsto (fun n => inner ℂ z (e n)) atTop
      (𝓝 (inner ℂ z z)) := tendsto_const_nhds.inner hz
  have hzero := self_zero (tendsto_nhds_unique hp hl)
  subst z
  refine ⟨w, hw, ?_⟩
  simpa only [e, sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := f)).sub hz

/-- Riesz representative of a bounded nonnegative Hermitian form. -/
structure Form (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  op : H →L[ℂ] H
  symm : ∀ x y : H, inner ℂ x (op y) = inner ℂ (op x) y
  nonneg : ∀ x : H, 0 ≤ (inner ℂ x (op x)).re

def Form.q (B : Form H) (x : H) : ℝ := (inner ℂ x (B.op x)).re

theorem Form.diagonal (B : Form H) (x : H) :
    inner ℂ x (B.op x) = ((B.q x : ℝ) : ℂ) := by
  have hi := congrArg Complex.im
    ((B.symm x x).trans (Auxiliary.inner_reverse (B.op x) x))
  rw [Complex.conj_im] at hi
  apply Complex.ext
  · exact (Complex.ofReal_re _).symm
  · rw [Complex.ofReal_im]
    linarith only [hi]

/-- Each individual form may have a kernel. Only their sum is coercive. -/
structure Forms (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  A : Form H
  F : Form H
  S : Form H
  k : ℝ
  pos : 0 < k
  coercive : ∀ x : H, k * ‖x‖ ^ 2 ≤ A.q x + F.q x + S.q x

namespace Forms

variable (C : Forms H)

def base : H →L[ℂ] H := C.A.op + Complex.I • C.F.op

def op (t : ℝ) : H →L[ℂ] H :=
  C.base + (Complex.I * (t : ℂ)) • C.S.op

theorem op_apply (t : ℝ) (x : H) :
    C.op t x = C.base x + (Complex.I * (t : ℂ)) • C.S.op x := rfl

theorem parts (t : ℝ) (x : H) :
    (inner ℂ x (C.op t x)).re = C.A.q x ∧
    (inner ℂ x (C.op t x)).im = C.F.q x + t * C.S.q x := by
  change
    (inner ℂ x ((C.A.op x + Complex.I • C.F.op x) +
      (Complex.I * (t : ℂ)) • C.S.op x)).re = _ ∧
    (inner ℂ x ((C.A.op x + Complex.I • C.F.op x) +
      (Complex.I * (t : ℂ)) • C.S.op x)).im = _
  simp only [inner_add_right, inner_smul_right, C.A.diagonal,
    C.F.diagonal, C.S.diagonal]
  constructor <;> simp [Complex.mul_re, Complex.mul_im]

/-- The test and trial space is ker R. R = 0 gives the full problem.
R = S gives the harmonic fluid Dirichlet problem. -/
def State (R : H →L[ℂ] H) (t : ℝ) (f x : H) : Prop :=
  R x = 0 ∧ ∀ v : H, R v = 0 →
    inner ℂ v (C.op t x) = inner ℂ v f

variable {R : H →L[ℂ] H} {t : ℝ} {f g x y : H}

theorem state_add (hx : C.State R t f x) (hy : C.State R t g y) :
    C.State R t (f + g) (x + y) := by
  refine ⟨by rw [map_add, hx.1, hy.1, add_zero], ?_⟩
  intro v hv
  rw [map_add, inner_add_right, inner_add_right, hx.2 v hv, hy.2 v hv]

theorem state_smul (u : ℂ) (hx : C.State R t f x) :
    C.State R t (u • f) (u • x) := by
  refine ⟨by rw [map_smul, hx.1, smul_zero], ?_⟩
  intro v hv
  rw [map_smul, inner_smul_right, inner_smul_right, hx.2 v hv]

/-- Uniform coercive estimate from the real and imaginary tests.
The constant is deliberately independent of the upper solid capacity. -/
theorem estimate (ht : 1 ≤ t)
    (h : inner ℂ x (C.op t x) = inner ℂ x f) :
    C.k * ‖x‖ ≤ 2 * ‖f‖ := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [(C.parts t x).1] at hr
  rw [(C.parts t x).2] at hi
  have hs : 0 ≤ (t - 1) * C.S.q x :=
    mul_nonneg (sub_nonneg.mpr ht) (C.S.nonneg x)
  have br := (le_abs_self _).trans (Complex.abs_re_le_norm (inner ℂ x f))
  have bi := (le_abs_self _).trans (Complex.abs_im_le_norm (inner ℂ x f))
  have he : C.k * ‖x‖ ^ 2 ≤ 2 * (‖x‖ * ‖f‖) := by
    linarith only [C.coercive x, hr, hi, hs, br, bi,
      norm_inner_le_norm (𝕜 := ℂ) x f]
  by_cases hx : x = 0
  · subst x
    simp
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  nlinarith only [he]

theorem stable (ht : 1 ≤ t)
    (hx : C.State R t f x) (hy : C.State R t g y) :
    C.k * ‖x - y‖ ≤ 2 * ‖f - g‖ := by
  have hz : R (x - y) = 0 := by rw [map_sub, hx.1, hy.1, sub_self]
  apply C.estimate ht
  rw [map_sub, inner_sub_right, inner_sub_right,
    hx.2 _ hz, hy.2 _ hz]

theorem unique (ht : 1 ≤ t)
    (hx : C.State R t f x) (hy : C.State R t f y) : x = y := by
  have h := C.stable ht hx hy
  rw [sub_self, norm_zero, mul_zero] at h
  by_contra hne
  exact (not_lt_of_ge h)
    (mul_pos C.pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

private def loads (R : H →L[ℂ] H) (t : ℝ) : Submodule ℂ H where
  carrier := {f | ∃ x, C.State R t f x}
  zero_mem' := ⟨0, map_zero R, fun v _ => by rw [map_zero]⟩
  add_mem' := by
    rintro f g ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, C.state_add hx hy⟩
  smul_mem' := by
    rintro u f ⟨x, hx⟩
    exact ⟨u • x, C.state_smul u hx⟩

def solve (R : H →L[ℂ] H) (t : ℝ) (f : H) : H :=
  Classical.epsilon (C.State R t f)

variable [CompleteSpace H]

/-- Existence on either test space, proved by density of solvable loads
and the uniform estimate. No inverse or solution family is assumed. -/
theorem solve_spec (R : H →L[ℂ] H)
    (hR : ∀ v w : H, inner ℂ v (R w) = inner ℂ (R v) w)
    (ht : 1 ≤ t) (f : H) :
    C.State R t f (C.solve R t f) := by
  unfold solve
  apply Classical.epsilon_spec
  obtain ⟨w, hw, hwf⟩ := denseSeq (C.loads R t) f (by
    intro z hz
    have hr : R z = 0 := by
      apply self_zero
      rw [← hR z (R z)]
      apply hz
      change ∃ x, C.State R t (R (R z)) x
      refine ⟨0, map_zero R, ?_⟩
      intro v hv
      rw [map_zero, inner_zero_right, hR v (R z), hv, inner_zero_left]
    have ho : inner ℂ z (C.op t z) = 0 :=
      hz _ (show ∃ x, C.State R t (C.op t z) x from
        ⟨z, hr, fun _ _ => rfl⟩)
    have he := C.estimate (x := z) (f := (0 : H)) ht
      (by rw [ho, inner_zero_right])
    rw [norm_zero, mul_zero] at he
    have hz0 : z = 0 := by
      by_contra hne
      exact (not_lt_of_ge he) (mul_pos C.pos (norm_pos_iff.mpr hne))
    rw [hz0, inner_zero_left])
  have hex : ∀ n, ∃ x, C.State R t (w n) x := hw
  choose u hu using hex
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hwf.cauchySeq
      (C.k * ε / 2) (by have := C.pos; positivity)
    refine ⟨N, ?_⟩
    intro i hi j hj
    have hd := hN i hi j hj
    rw [dist_eq_norm] at hd ⊢
    by_contra! hle
    linarith only [C.stable ht (hu i) (hu j), hd,
      mul_le_mul_of_nonneg_left hle C.pos.le]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, ?_, ?_⟩
  · have hl : Tendsto (fun n => R (u n)) atTop (𝓝 (0 : H)) :=
      (tendsto_const_nhds (x := (0 : H))).congr'
        (Eventually.of_forall fun n => (hu n).1.symm)
    exact tendsto_nhds_unique ((R.continuous.tendsto z).comp hz) hl
  · intro v hv
    have hl : Tendsto (fun n => inner ℂ v (C.op t (u n))) atTop
        (𝓝 (inner ℂ v (C.op t z))) :=
      tendsto_const_nhds.inner (((C.op t).continuous.tendsto z).comp hz)
    have hf : Tendsto (fun n => inner ℂ v (w n)) atTop
        (𝓝 (inner ℂ v f)) := tendsto_const_nhds.inner hwf
    exact tendsto_nhds_unique hl
      (hf.congr' (Eventually.of_forall fun n => ((hu n).2 v hv).symm))

theorem full (ht : 1 ≤ t) (f : H) :
    C.op t (C.solve 0 t f) = f := by
  have h := C.solve_spec 0 (by simp) ht f
  apply sub_eq_zero.mp
  apply self_zero
  rw [inner_sub_right, h.2 _ rfl, sub_self]

/-- Characterization of the endpoint without any solid mass term. -/
theorem wall (f : H) :
    C.S.op (C.solve C.S.op 1 f) = 0 ∧
    ∀ v : H, C.S.op v = 0 →
      inner ℂ v (f - C.base (C.solve C.S.op 1 f)) = 0 := by
  have h := C.solve_spec C.S.op C.S.symm le_rfl f
  refine ⟨h.1, ?_⟩
  intro v hv
  have he := h.2 v hv
  rw [C.op_apply, h.1, smul_zero, add_zero] at he
  rw [inner_sub_right, he, sub_self]

/-- The wall residual belongs to the closure of the solid range.
The range itself need not be closed. -/
theorem residual (f : H) (ε : ℝ) (hε : 0 < ε) :
    ∃ z : H, ‖(f - C.base (C.solve C.S.op 1 f)) - C.S.op z‖ < ε := by
  let r := f - C.base (C.solve C.S.op 1 f)
  obtain ⟨w, hw, hl⟩ := denseSeq
    (LinearMap.range C.S.op.toLinearMap) r (by
      intro v hv
      have hs : C.S.op v = 0 := by
        apply self_zero
        rw [← C.S.symm v (C.S.op v)]
        exact hv _ ⟨C.S.op v, rfl⟩
      exact (C.wall f).2 v hs)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hl ε hε).exists
  obtain ⟨z, hz⟩ : ∃ z, C.S.op z = w n := hw n
  refine ⟨z, ?_⟩
  rw [dist_comm, dist_eq_norm] at hn
  rw [hz]
  exact hn

/-- Strong convergence in the fixed Hilbert norm as the solid capacity
grows through arbitrary positive real values tending to infinity. -/
theorem strong (f : H) :
    Tendsto (fun t : ℝ => C.solve 0 t f) atTop
      (𝓝 (C.solve C.S.op 1 f)) := by
  let d := C.solve C.S.op 1 f
  let r := f - C.base d
  have hd (t : ℝ) : C.op t d = C.base d := by
    rw [C.op_apply, show C.S.op d = 0 from (C.wall f).1,
      smul_zero, add_zero]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hk := mul_pos C.pos hε
  obtain ⟨z, hz⟩ := C.residual f (C.k * ε / 4) (by positivity)
  change ‖r - C.S.op z‖ < C.k * ε / 4 at hz
  let w : ℝ → H := fun t => (Complex.I * (t : ℂ))⁻¹ • z
  have hw : Tendsto w atTop (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_inv_atTop_zero :
            Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
    simpa only [w, mul_inv_rev, Complex.ofReal_inv, zero_mul,
      zero_smul] using
      (hi.mul_const Complex.I⁻¹).smul (tendsto_const_nhds (x := z))
  have hb : Tendsto (fun t => C.base (w t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using
      (C.base.continuous.tendsto 0).comp hw
  have hlim : Tendsto
      (fun t => 2 * ‖(r - C.S.op z) - C.base (w t)‖ + C.k * ‖w t‖)
      atTop (𝓝 (2 * ‖r - C.S.op z‖)) := by
    simpa only [sub_zero, norm_zero, mul_zero, add_zero] using
      (((tendsto_const_nhds (x := r - C.S.op z)).sub hb).norm.const_mul 2).add
        (hw.norm.const_mul C.k)
  have hsmall : 2 * ‖r - C.S.op z‖ < C.k * ε := by
    linarith only [hz, hk]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hlim.eventually (Iio_mem_nhds hsmall)] with t ht hbound
  change 2 * ‖(r - C.S.op z) - C.base (w t)‖ + C.k * ‖w t‖ <
    C.k * ε at hbound
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hn : Complex.I * (t : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht0.ne')
  have hw' : (Complex.I * (t : ℂ)) • C.S.op (w t) = C.S.op z := by
    unfold w
    rw [map_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]
  let e := C.solve 0 t f - d
  have he : C.op t (e - w t) = (r - C.S.op z) - C.base (w t) := by
    unfold e
    rw [map_sub, map_sub, C.full ht f, hd t, C.op_apply t (w t), hw']
    unfold r
    abel
  have hest := C.estimate ht (congrArg (inner ℂ (e - w t)) he)
  have htri : ‖e‖ ≤ ‖e - w t‖ + ‖w t‖ := by
    simpa only [sub_add_cancel] using norm_add_le (e - w t) (w t)
  rw [dist_eq_norm]
  change ‖e‖ < ε
  by_contra! hle
  linarith only [hest, hbound,
    mul_le_mul_of_nonneg_left htri C.pos.le,
    mul_le_mul_of_nonneg_left hle C.pos.le]

theorem weak (f : H) (L : H →L[ℂ] ℂ) :
    Tendsto (fun t : ℝ => L (C.solve 0 t f)) atTop
      (𝓝 (L (C.solve C.S.op 1 f))) :=
  (L.continuous.tendsto _).comp (C.strong f)

/-- The rescaled solid term converges to the wall reaction.
In particular its limit can be nonzero. -/
theorem reaction (f : H) :
    Tendsto (fun t : ℝ =>
      (Complex.I * (t : ℂ)) • C.S.op (C.solve 0 t f))
      atTop (𝓝 (f - C.base (C.solve C.S.op 1 f))) := by
  have h := (tendsto_const_nhds (x := f)).sub
    ((C.base.continuous.tendsto _).comp (C.strong f))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  change f - C.base (C.solve 0 t f) =
    (Complex.I * (t : ℂ)) • C.S.op (C.solve 0 t f)
  rw [sub_eq_iff_eq_add]
  have he := C.full ht f
  rw [C.op_apply] at he
  exact he.symm.trans (add_comm _ _)

/-- The vanishing statement is stronger than the elementary boundedness
of t times the solid quadratic form. -/
theorem storage (f : H) :
    Tendsto (fun t : ℝ => t * C.S.q (C.solve 0 t f))
      atTop (𝓝 0) := by
  have h := (C.strong f).inner (𝕜 := ℂ) (C.reaction f)
  rw [(C.wall f).2 _ (C.wall f).1] at h
  have hi := (Complex.continuous_im.tendsto 0).comp h
  simpa [Function.comp_def, inner_smul_right, C.S.diagonal,
    Complex.mul_re, Complex.mul_im] using hi

theorem conduction (f : H) :
    Tendsto (fun t : ℝ => C.A.q (C.solve 0 t f)) atTop
      (𝓝 (C.A.q (C.solve C.S.op 1 f))) := by
  have h := C.strong f
  exact (Complex.continuous_re.tendsto _).comp
    (h.inner ((C.A.op.continuous.tendsto _).comp h))

end Forms

/-! ### Dimensional harmonic model and maximization -/

/-- The reference Parameters are held fixed except for solid capacity. -/
def scaled (P : Parameters) (t : ℝ) (ht : 0 < t) : Parameters :=
  { P with cs := t * P.cs, cs_pos := mul_pos ht P.cs_pos }

def fraction (P : Parameters) (t : ℝ) : ℝ :=
  t * P.Cs / (P.Cf + t * P.Cs)

theorem scaled_chi (P : Parameters) (t : ℝ) (ht : 0 < t) :
    (scaled P t ht).chi = fraction P t := by
  change t * P.cs * P.Vs / (P.Cf + t * P.cs * P.Vs) = _
  simp only [fraction, Parameters.Cs, mul_assoc]

theorem fraction_limit (P : Parameters) :
    Tendsto (fraction P) atTop (𝓝[<] 1) := by
  have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have hd : Tendsto (fun t : ℝ => t⁻¹ * P.Cf + P.Cs) atTop
      (𝓝 P.Cs) := by
    simpa only [zero_mul, zero_add] using
      (hi.mul_const P.Cf).add (tendsto_const_nhds (x := P.Cs))
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h := (tendsto_const_nhds (x := P.Cs)).div hd P.Cs_pos.ne'
    rw [div_self P.Cs_pos.ne'] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change P.Cs / (t⁻¹ * P.Cf + P.Cs) =
      t * P.Cs / (P.Cf + t * P.Cs)
    have hf := P.Cf_pos
    have hs := P.Cs_pos
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change fraction P t < 1
    rw [← scaled_chi P t ht]
    exact (scaled P t ht).chi_lt_one

/-- m represents the fluid average, a the normalized advective profile.
The latter includes the fixed conductive corrector from Harmonic.Cell. -/
structure Model (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  P : Parameters
  C : Forms H
  m : H
  a : H

def drag (P : Parameters) : ℝ := P.mu * P.volume / (2 * P.k0)

def signal (P : Parameters) (p b : ℂ) : ℂ :=
  ((P.g * P.volume / 2 : ℝ) : ℂ) * p -
    (((2 * P.T0)⁻¹ : ℝ) : ℂ) * (P.pressureLoad p * conj b)

def loss (P : Parameters) (p s : ℂ) : ℝ :=
  (P.pressureLoad p * conj s).re / (2 * P.T0)

private theorem scalar_work (P : Parameters) (p u s b v : ℂ) :
    P.g * P.volume / 2 * (conj u * (p - (P.cf : ℂ) * v)).re -
        P.viscous u -
        (P.pressureLoad p * conj (s + u * b) -
          (P.K : ℂ) * u * conj v).re / (2 * P.T0) =
      (conj u * signal P p b).re - drag P * ‖u‖ ^ 2 - loss P p s := by
  have ht := P.T0_pos
  have hk := P.k0_pos
  unfold signal drag loss Parameters.viscous Parameters.K
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

private theorem parabola (A : ℝ) (hA : 0 < A) (b : ℂ) (l : ℝ) :
    IsGreatest (Set.range fun u : ℂ =>
      (conj u * b).re - A * ‖u‖ ^ 2 - l)
      (‖b‖ ^ 2 / (4 * A) - l) := by
  constructor
  · refine ⟨(⟨b.re / (2 * A), b.im / (2 * A)⟩ : ℂ), ?_⟩
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sq_norm, Complex.normSq_apply]
    field_simp
    ring
  · rintro _ ⟨u, rfl⟩
    rw [sub_le_sub_iff_right]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sq_norm, Complex.normSq_apply]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (2 * A * u.re - b.re),
      sq_nonneg (2 * A * u.im - b.im)]

namespace Model

variable (D : Model H)

def pressure (p : ℂ) : H := D.P.pressureLoad p • D.m

def velocity : H := (-(D.P.K : ℂ)) • D.a

def force (p u : ℂ) : H := D.pressure p + u • D.velocity

def work (p u : ℂ) (x : H) : ℝ :=
  D.P.g * D.P.volume / 2 *
    (conj u * (p - (D.P.cf : ℂ) * inner ℂ D.a x)).re -
    D.P.viscous u - D.C.A.q x / (2 * D.P.T0)

theorem force_pair (p u : ℂ) (v : H) :
    inner ℂ v (D.force p u) =
      D.P.pressureLoad p * conj (inner ℂ D.m v) -
        (D.P.K : ℂ) * u * conj (inner ℂ D.a v) := by
  unfold force pressure velocity
  rw [inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, Auxiliary.inner_reverse v D.m,
    Auxiliary.inner_reverse v D.a]
  ring

/-- Direct bridge to the uncentered equation and work in Harmonic.lean.
The four hypotheses identify the Riesz representatives with the
dimensional integrals at the indicated capacity. -/
theorem harmonic_bridge {G M : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (t : ℝ) (ht : 0 < t) (B : Cell (scaled D.P t ht) H G M)
    (hg : ∀ v x : H, inner ℂ v (D.C.A.op x) =
      inner ℂ (B.grad v) (B.grad x))
    (hc : ∀ v x : H, inner ℂ v (D.C.F.op x) +
      (t : ℂ) * inner ℂ v (D.C.S.op x) =
        (D.P.omega : ℂ) * inner ℂ (B.mass v) (B.mass x))
    (hm : ∀ v : H, B.fluid v = inner ℂ D.m v)
    (ha : ∀ v : H, B.adv v = inner ℂ D.a v)
    (p u : ℂ) (x : H) :
    (B.IsHarmonic p u x ↔ D.C.State 0 t (D.force p u) x) ∧
    B.drive p u x - D.P.viscous u - B.thermal x = D.work p u x := by
  have he (v : H) :
      inner ℂ v (D.C.op t x) =
        inner ℂ (B.grad v) (B.grad x) +
          D.P.iw * inner ℂ (B.mass v) (B.mass x) := by
    change inner ℂ v ((D.C.A.op x + Complex.I • D.C.F.op x) +
      (Complex.I * (t : ℂ)) • D.C.S.op x) = _
    simp only [inner_add_right, inner_smul_right, hg, Parameters.iw]
    rw [mul_assoc Complex.I (D.P.omega : ℂ), ← hc v x]
    ring
  constructor
  · constructor
    · intro h
      refine ⟨rfl, ?_⟩
      intro v _
      rw [he, D.force_pair, ← hm, ← ha]
      exact h v
    · intro h v
      have hv := h.2 v rfl
      rw [he, D.force_pair, ← hm, ← ha] at hv
      exact hv
  · unfold Cell.drive
    rw [map_sub, map_smul, map_smul, B.adv_one, smul_eq_mul,
      smul_eq_mul, mul_one, ha]
    unfold Cell.thermal work Form.q
    rw [hg, Auxiliary.inner_diag, Complex.ofReal_re]
    rfl

/-- Exact cancellation of all quadratic thermal advection terms, by
testing the actual harmonic equation on the actual temperature. -/
theorem work_affine {R : H →L[ℂ] H} {t : ℝ} {p u : ℂ} {X Y : H}
    (h : D.C.State R t (D.force p u) (X + u • Y)) :
    D.work p u (X + u • Y) =
      (conj u * signal D.P p (inner ℂ D.m Y)).re -
        drag D.P * ‖u‖ ^ 2 - loss D.P p (inner ℂ D.m X) := by
  have he := h.2 _ h.1
  rw [D.force_pair] at he
  have hr := (D.C.parts t (X + u • Y)).1.symm.trans
    (congrArg Complex.re he)
  have hm : inner ℂ D.m (X + u • Y) =
      inner ℂ D.m X + u * inner ℂ D.m Y := by
    rw [inner_add_right, inner_smul_right]
  rw [hm] at hr
  rw [work, hr]
  exact scalar_work D.P p u (inner ℂ D.m X) (inner ℂ D.m Y)
    (inner ℂ D.a (X + u • Y))

def values (R : H →L[ℂ] H) (t : ℝ) (p : ℂ) : Set ℝ :=
  {w | ∃ (u : ℂ) (x : H),
    D.C.State R t (D.force p u) x ∧ D.work p u x = w}

def best (R : H →L[ℂ] H) (t : ℝ) (p : ℂ) : ℝ :=
  ‖signal D.P p (inner ℂ D.m (D.C.solve R t D.velocity))‖ ^ 2 /
    (4 * drag D.P) -
  loss D.P p (inner ℂ D.m (D.C.solve R t (D.pressure p)))

variable [CompleteSpace H]

/-- The same maximum formula works for the unconstrained temperatures
and the zero-solid-temperature subspace. The velocity is unrestricted. -/
theorem maximum (R : H →L[ℂ] H)
    (hR : ∀ v w : H, inner ℂ v (R w) = inner ℂ (R v) w)
    {t : ℝ} (ht : 1 ≤ t) (p : ℂ) :
    IsGreatest (D.values R t p) (D.best R t p) := by
  let X := D.C.solve R t (D.pressure p)
  let Y := D.C.solve R t D.velocity
  have hx : D.C.State R t (D.pressure p) X :=
    D.C.solve_spec R hR ht _
  have hy : D.C.State R t D.velocity Y :=
    D.C.solve_spec R hR ht _
  have hu (u : ℂ) : D.C.State R t (D.force p u) (X + u • Y) :=
    D.C.state_add hx (D.C.state_smul u hy)
  have hA : 0 < drag D.P :=
    div_pos (mul_pos D.P.mu_pos D.P.volume_pos)
      (mul_pos (by norm_num) D.P.k0_pos)
  obtain ⟨⟨u, hmax⟩, hbound⟩ := parabola _ hA
    (signal D.P p (inner ℂ D.m Y)) (loss D.P p (inner ℂ D.m X))
  constructor
  · exact ⟨u, X + u • Y, hu u, (D.work_affine (hu u)).trans hmax⟩
  · rintro _ ⟨v, x, h, rfl⟩
    rw [D.C.unique ht h (hu v), D.work_affine (hu v)]
    exact hbound ⟨v, rfl⟩

theorem full_maximum {t : ℝ} (ht : 1 ≤ t) (p : ℂ) :
    IsGreatest (D.values 0 t p) (D.best 0 t p) :=
  D.maximum 0 (by simp) ht p

theorem wall_maximum (p : ℂ) :
    IsGreatest (D.values D.C.S.op 1 p) (D.best D.C.S.op 1 p) :=
  D.maximum D.C.S.op D.C.S.symm le_rfl p

/-- Convergence of maxima follows from the two response vectors and
the exact quadratic optimization. Pointwise convergence alone would
not justify taking a maximum over the whole complex plane. -/
theorem best_limit (p : ℂ) :
    Tendsto (fun t : ℝ => D.best 0 t p) atTop
      (𝓝 (D.best D.C.S.op 1 p)) := by
  have hx : Tendsto
      (fun t : ℝ => inner ℂ D.m (D.C.solve 0 t (D.pressure p)))
      atTop (𝓝 (inner ℂ D.m (D.C.solve D.C.S.op 1 (D.pressure p)))) :=
    tendsto_const_nhds.inner (D.C.strong _)
  have hy : Tendsto
      (fun t : ℝ => inner ℂ D.m (D.C.solve 0 t D.velocity))
      atTop (𝓝 (inner ℂ D.m (D.C.solve D.C.S.op 1 D.velocity))) :=
    tendsto_const_nhds.inner (D.C.strong _)
  have hs : Continuous (signal D.P p) := by
    unfold signal
    fun_prop
  have hl : Continuous (loss D.P p) := by
    unfold loss
    fun_prop
  exact ((((hs.tendsto _).comp hy).norm.pow 2).div_const
    (4 * drag D.P)).sub ((hl.tendsto _).comp hx)

/-- Bare Darcy pressure power for the entire cell, including its volume. -/
def bare (p : ℂ) : ℝ :=
  ‖p‖ ^ 2 * D.P.g ^ 2 * D.P.k0 / (8 * D.P.mu) * D.P.volume

/-- The normalization used in the crossover diagnostics of the paper. -/
theorem normalized_limit (p : ℂ) (hp : p ≠ 0) (hg : D.P.g ≠ 0) :
    Tendsto (fun t : ℝ =>
      D.best 0 t p / (fraction D.P t ^ 2 * D.bare p)) atTop
      (𝓝 (D.best D.C.S.op 1 p / D.bare p)) := by
  have hb : 0 < D.bare p := by
    have hn := norm_pos_iff.mpr hp
    have hg' := sq_pos_of_ne_zero hg
    have hk := D.P.k0_pos
    have hm := D.P.mu_pos
    have hv := D.P.volume_pos
    unfold bare
    positivity
  have hχ := (tendsto_nhdsWithin_iff.mp (fraction_limit D.P)).1
  have hd := (hχ.pow 2).mul_const (D.bare p)
  rw [one_pow, one_mul] at hd
  exact (D.best_limit p).div hd hb.ne'

end Model

/-!
Interpretation of the endpoint.

The factor x_conj diverges because S is multiplied by t. The estimates
using 1 - x_conj² cease to give a positive lower factor. Here coercivity
is instead obtained from the sum of the real and imaginary tests.

For a physical H¹ realization, strong convergence gives disappearance
of solid gradient dissipation and convergence of the interfacial trace
to zero. The theorem allows a nonzero limiting wall heat flux, represented
by the reaction. It gives neither a boundary-layer profile nor a skin
depth or a universal crossover rate. These would require more PDE
information. In particular there is no assumption of a positive spectral
gap for S on the orthogonal complement of its kernel.

The literal identification of the fixed-frequency normalized endpoint
with 1 - 4 c² k₀'/k₀ is false in general. Even a straight prismatic duct
with the Darcy profile supplies a strict discrepancy.

Here is the calculation in the dimensional conventions above. Write B
for the positive transverse Dirichlet Laplacian, use fluid averages for
the L² scalar product, and put

  w = B⁻¹ 1,   m = average(w),   β = omega cf / kf,
  z = (B + i β)⁻¹ 1,           R = average(z) / m.

Then k₀ = k₀' = phi m. The normalized advection profile is w/m.
The pressure temperature is i omega p z / kf. The velocity temperature
per unit superficial velocity is

  -cf T₀ g (w - z) / (phi kf m i β),

by (B + i β)⁻¹ w = (w - z)/(i β). Consequently the linear coefficient
in the reduced velocity quadratic is g |Y| p conj(R)/2. Its pressure
loss divided by |Y| P₀ is 4 c² Re R, where
c² = mu omega²/(kf T₀ g²). The exact normalized maximum is therefore

  |R|² - 4 c² Re R.

The real energy test gives ‖grad z‖² = Re average(z), while
‖grad w‖² = m and the mixed gradient pairing is average(z).
Cauchy-Schwarz implies |R|² ≤ Re R. Moreover

  ‖grad(w - z)‖² = m - Re average(z) > 0

for β > 0, since equality would give w = z by the Dirichlet condition
and then i β w = 0, contradicting B w = 1. Thus Re R < 1. Whenever
0 < 2c < 1 the normalized maximum is strictly less than 1 - 4 c²,
even at the limiting isothermal wall. The static value is recovered
in a further low-frequency limit at fixed c.

This calculation explains why the numerical movement toward the static
value at very small positive x_r can be a useful physical description.
It does not establish monotonicity in solid capacity, and the Hilbert
space convergence theorem makes no such assertion. For general cells,
a conductivity corrector in the background gradient can also survive
the high-capacity limit. An independently prescribed uniform background
gradient requires its own identification.
-/

end Thermoviscous.Crossover
