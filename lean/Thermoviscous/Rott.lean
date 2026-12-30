-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis
@[expose] public section
noncomputable section
namespace Thermoviscous.Rott

open Filter
open scoped ComplexConjugate Topology

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-!
Theorem 4.2 and the following bimodal example, using the transfer
conventions in the proof of Theorem 4.4.

The starting data are the reduced Rott spectral response and the printed
power and entropy-drive laws. The physical derivation of those laws from
the transverse boundary value problem, and geometric realization of the
two-atom spectral measure, are outside this calculation.

All numerical certificates below use rational expressions in ℝ.
The common positive scale in namespace Air keeps the optimization
calculation independent of the large complex quotient expressions.

-/

/-! ## Modal response and Rott coefficients -/

/-- One spectral atom, with relaxation parameter `l` and frequency `x`. -/
def pole (l x : ℝ) : ℂ :=
  (l : ℂ) / ((l : ℂ) + Complex.I * (x : ℂ))

theorem pole_re (l x : ℝ) :
    (pole l x).re = l ^ 2 / (l ^ 2 + x ^ 2) := by
  simp only [pole, Complex.div_re, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, one_mul, add_zero, zero_add,
    sub_zero, zero_div]
  ring

theorem pole_im (l x : ℝ) :
    (pole l x).im = -(l * x) / (l ^ 2 + x ^ 2) := by
  simp only [pole, Complex.div_im, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, one_mul, add_zero, zero_add,
    sub_zero, zero_div]
  ring

/-- Squared modulus of the viscous complement. -/
def gapSq (n : ℂ) : ℝ := Complex.normSq (1 - n)

theorem gapSq_parts (n : ℂ) :
    gapSq n = (1 - n.re) ^ 2 + n.im ^ 2 := by
  simp only [gapSq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

/-- The thermal and viscous arguments are respectively `k` and `n`. -/
def G (p : ℝ) (k n : ℂ) : ℂ :=
  (k - n) / (((1 - p : ℝ) : ℂ) * (1 - n))

def H (p : ℝ) (k n : ℂ) : ℂ :=
  (k - conj n) / (((1 + p : ℝ) : ℂ) * (1 - conj n))

def A (k : ℂ) : ℝ := -k.im / 2

def B (p : ℝ) (k n : ℂ) : ℝ := -(G p k n).im / 2

def C (p : ℝ) (k n : ℂ) : ℝ := (H p k n).im / 2

def D (p : ℝ) (k n : ℂ) : ℝ :=
  (-k.im + p * n.im) / (2 * (1 - p ^ 2) * gapSq n)

def r (n : ℂ) : ℝ := -n.im / (2 * gapSq n)

/-- H4 gives `c² = Λ Pr` for the finite-gradient channel model. -/
def Lambda (p c : ℝ) : ℝ := c ^ 2 / p

theorem Lambda_mul_pr {p : ℝ} (hp : 0 < p) (c : ℝ) :
    Lambda p c * p = c ^ 2 := by
  unfold Lambda
  exact div_mul_cancel₀ _ hp.ne'

/-- A fixed-frequency element with the printed dimensionless coefficients. -/
structure Element where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  r : ℝ
  lam : ℝ

def rott (p c : ℝ) (k n : ℂ) : Element :=
  ⟨A k, B p k n, C p k n, D p k n, r n, Lambda p c⟩

/-! ## Fixed-pressure amplitude optimization -/

namespace Element

def drag (E : Element) : ℝ := E.lam * E.r

/--
The amplitude `v` is the reciprocal of the gradient-rescaled impedance.
The phase sign `s` is +1 or -1 for the two standing-wave branches.
-/
def power (E : Element) (s v : ℝ) : ℝ :=
  s * E.B * v - E.A - E.drag * v ^ 2

def drive (E : Element) (s v : ℝ) : ℝ :=
  s * E.C * v + E.D * v ^ 2

def efficiency (E : Element) (s v : ℝ) : ℝ :=
  E.power s v / E.drive s v

/--
Changing from impedance to amplitude multiplies both printed rates
normalized by S by `v²`. The resulting common dimensional multiplier
is independent of amplitude at fixed pressure.
-/
theorem impedance_to_amplitude (E : Element) (s : ℝ)
    {v : ℝ} (hv : 0 < v) :
    E.power s v =
      v ^ 2 * (s * E.B * (1 / v) - E.A * (1 / v) ^ 2 - E.drag) ∧
    E.drive s v =
      v ^ 2 * (s * E.C * (1 / v) + E.D) := by
  unfold power drive
  constructor <;> field_simp [hv.ne']

theorem impedance_efficiency (E : Element) (s : ℝ)
    {v : ℝ} (hv : 0 < v) :
    E.efficiency s v =
      (s * E.B * (1 / v) - E.A * (1 / v) ^ 2 - E.drag) /
        (s * E.C * (1 / v) + E.D) := by
  unfold efficiency
  rw [(E.impedance_to_amplitude s hv).1,
    (E.impedance_to_amplitude s hv).2]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hv.ne')

/-- The unconstrained vertex. It is admissible when `s * E.B > 0`. -/
def optimum (E : Element) (s : ℝ) : ℝ :=
  s * E.B / (2 * E.drag)

def emp (E : Element) (s : ℝ) : ℝ :=
  E.efficiency s (E.optimum s)

theorem stationary (E : Element) (s : ℝ) (hd : 0 < E.drag) :
    s * E.B = 2 * E.drag * E.optimum s := by
  unfold optimum
  symm
  rw [mul_comm (2 * E.drag)]
  exact div_mul_cancel₀ _ (by positivity)

theorem optimum_pos (E : Element) (s : ℝ)
    (hd : 0 < E.drag) (hb : 0 < s * E.B) :
    0 < E.optimum s := by
  unfold optimum
  exact div_pos hb (by positivity)

/-- Exact square completion, before imposing the sign of the amplitude. -/
theorem power_square (E : Element) (s v : ℝ)
    (hd : 0 < E.drag) :
    E.power s (E.optimum s) - E.power s v =
      E.drag * (v - E.optimum s) ^ 2 := by
  unfold power
  rw [E.stationary s hd]
  ring

theorem power_at_optimum (E : Element) (s : ℝ)
    (hd : 0 < E.drag) :
    E.power s (E.optimum s) =
      E.drag * E.optimum s ^ 2 - E.A := by
  unfold power
  rw [E.stationary s hd]
  ring

theorem power_at_optimum_closed (E : Element) (s : ℝ)
    (hd : 0 < E.drag) :
    E.power s (E.optimum s) =
      (s * E.B) ^ 2 / (4 * E.drag) - E.A := by
  rw [E.power_at_optimum s hd]
  unfold optimum
  field_simp [hd.ne']
  ring

theorem power_le_optimum (E : Element) (s v : ℝ)
    (hd : 0 < E.drag) :
    E.power s v ≤ E.power s (E.optimum s) := by
  rw [← sub_nonneg, E.power_square s v hd]
  exact mul_nonneg hd.le (sq_nonneg _)

theorem power_lt_optimum (E : Element) (s v : ℝ)
    (hd : 0 < E.drag) (hne : v ≠ E.optimum s) :
    E.power s v < E.power s (E.optimum s) := by
  rw [← sub_pos, E.power_square s v hd]
  have hv : v - E.optimum s ≠ 0 := sub_ne_zero.mpr hne
  exact mul_pos hd (by positivity)

theorem power_eq_optimum_iff (E : Element) (s v : ℝ)
    (hd : 0 < E.drag) :
    E.power s v = E.power s (E.optimum s) ↔ v = E.optimum s := by
  constructor
  · intro he
    by_contra hne
    exact (ne_of_lt (E.power_lt_optimum s v hd hne)) he
  · intro he
    rw [he]

theorem power_neg_of_wrong_phase (E : Element) (s : ℝ)
    (ha : 0 < E.A) (hd : 0 ≤ E.drag) (hb : s * E.B ≤ 0)
    {v : ℝ} (hv : 0 ≤ v) :
    E.power s v < 0 := by
  have hlin := mul_nonpos_of_nonpos_of_nonneg hb hv
  have hquad := mul_nonneg hd (sq_nonneg v)
  unfold power
  linarith only [ha, hlin, hquad]

/--
For a single pole the coefficient relations are `B = A`, `C = -A`
and `D = A`. At the vertex the remaining efficiency inequality is
another square completion.
-/
theorem single_ceiling_square (E : Element)
    (hb : E.B = E.A) (hc : E.C = -E.A) (hd : E.D = E.A)
    (hr : 0 < E.drag) :
    (3 / 2 - Real.sqrt 2) * E.drive 1 (E.optimum 1) -
        E.power 1 (E.optimum 1) =
      E.A / 4 * ((2 - Real.sqrt 2) * E.optimum 1 - 2) ^ 2 := by
  have hs : E.A = 2 * E.drag * E.optimum 1 := by
    simpa only [one_mul, hb] using E.stationary 1 hr
  have hw : E.power 1 (E.optimum 1) =
      E.A * (E.optimum 1 / 2 - 1) := by
    unfold power
    rw [one_mul, hb, hs]
    ring
  have hq : E.drive 1 (E.optimum 1) =
      E.A * E.optimum 1 * (E.optimum 1 - 1) := by
    unfold drive
    rw [one_mul, hc, hd]
    ring
  rw [hw, hq]
  have hsqrt : Real.sqrt 2 ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  linear_combination -(E.A * E.optimum 1 ^ 2 / 4) * hsqrt

theorem single_emp_le (E : Element)
    (ha : 0 < E.A) (hb : E.B = E.A)
    (hc : E.C = -E.A) (hd : E.D = E.A)
    (hr : 0 < E.drag)
    (hw : 0 < E.power 1 (E.optimum 1)) :
    E.emp 1 ≤ 3 / 2 - Real.sqrt 2 := by
  have hs : E.A = 2 * E.drag * E.optimum 1 := by
    simpa only [one_mul, hb] using E.stationary 1 hr
  have hw' : E.power 1 (E.optimum 1) =
      E.A * (E.optimum 1 / 2 - 1) := by
    unfold power
    rw [one_mul, hb, hs]
    ring
  have hv : 2 < E.optimum 1 := by
    by_contra! hn
    have hbad : E.power 1 (E.optimum 1) ≤ 0 := by
      rw [hw']
      exact mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
    exact (not_lt_of_ge hbad) hw
  have hq : 0 < E.drive 1 (E.optimum 1) := by
    have he : E.drive 1 (E.optimum 1) =
        E.A * E.optimum 1 * (E.optimum 1 - 1) := by
      unfold drive
      rw [one_mul, hc, hd]
      ring
    rw [he]
    exact mul_pos (mul_pos ha (by linarith)) (by linarith)
  unfold emp efficiency
  apply (div_le_iff₀ hq).2
  rw [← sub_nonneg, E.single_ceiling_square hb hc hd hr]
  exact mul_nonneg (by positivity) (sq_nonneg _)

end Element

/-! ## Single-pole cancellation -/

section SinglePole

private theorem complex_ofReal_ne_zero {a : ℝ} (ha : a ≠ 0) :
    (a : ℂ) ≠ 0 := by
  intro he
  have hh := congrArg Complex.re he
  simp only [Complex.ofReal_re, Complex.zero_re] at hh
  exact ha hh

theorem pole_denom_ne (l : ℝ) {x : ℝ} (hx : 0 < x) :
    (l : ℂ) + Complex.I * (x : ℂ) ≠ 0 := by
  intro he
  have hh := congrArg Complex.im he
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im,
    mul_zero, one_mul, zero_add] at hh
  exact hx.ne' hh

theorem one_sub_pole_ne (l : ℝ) {x : ℝ} (hx : 0 < x) :
    1 - pole l x ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  unfold pole at he
  have hh := (eq_div_iff (pole_denom_ne l hx)).mp he
  rw [one_mul] at hh
  have hi := congrArg Complex.im hh
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, one_mul, zero_add] at hi
  exact hx.ne' hi

/-- The viscous single pole can be written with numerator `Pr`. -/
theorem pole_rescale (x : ℝ) {p : ℝ} (hp : 0 < p) :
    pole 1 (x / p) = pole p x := by
  have hp' : (p : ℂ) ≠ 0 := complex_ofReal_ne_zero hp.ne'
  have he :
      (1 : ℂ) + Complex.I * ((x : ℂ) / (p : ℂ)) =
        ((p : ℂ) + Complex.I * (x : ℂ)) / (p : ℂ) := by
    field_simp [hp']
  unfold pole
  rw [Complex.ofReal_one, Complex.ofReal_div, he, one_div, inv_div]

theorem conj_pole (p x : ℝ) :
    conj (pole p x) = pole (-p) x := by
  apply Complex.ext
  · simp only [Complex.conj_re, pole_re, neg_sq]
  · simp only [Complex.conj_im, pole_im, neg_sq]
    ring

theorem pole_gapSq (p : ℝ) {x : ℝ} (hx : 0 < x) :
    gapSq (pole p x) = x ^ 2 / (p ^ 2 + x ^ 2) := by
  have hden : 0 < p ^ 2 + x ^ 2 := by positivity
  rw [gapSq_parts, pole_re, pole_im]
  field_simp [hden.ne']
  ring

/-- The cancellation in G also holds for negative `p` away from 1. -/
theorem single_G {p x : ℝ} (hx : 0 < x) (hp : p ≠ 1) :
    G p (pole 1 x) (pole p x) = pole 1 x := by
  have ha : (1 : ℂ) + Complex.I * (x : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_one] using pole_denom_ne 1 hx
  have hb := pole_denom_ne p hx
  have hc : ((1 - p : ℝ) : ℂ) ≠ 0 :=
    complex_ofReal_ne_zero (sub_ne_zero.mpr hp.symm)
  unfold G
  apply (div_eq_iff (mul_ne_zero hc (one_sub_pole_ne p hx))).2
  simp only [pole, Complex.ofReal_sub, Complex.ofReal_one]
  field_simp [ha, hb]
  ring

theorem single_H {p x : ℝ} (hx : 0 < x) (hp : 0 < p) :
    H p (pole 1 x) (pole p x) = pole 1 x := by
  have he : H p (pole 1 x) (pole p x) =
      G (-p) (pole 1 x) (conj (pole p x)) := by
    simp only [H, G, sub_neg_eq_add]
  rw [he, conj_pole]
  exact single_G hx (by linarith)

def singleA (x : ℝ) : ℝ := x / (2 * (1 + x ^ 2))

theorem single_A (x : ℝ) :
    A (pole 1 x) = singleA x := by
  have hden : 0 < 1 + x ^ 2 := by positivity
  unfold A singleA
  rw [pole_im, one_pow]
  field_simp [hden.ne']

theorem single_B {p x : ℝ} (hx : 0 < x) (hp : p ≠ 1) :
    B p (pole 1 x) (pole p x) = singleA x := by
  unfold B
  rw [single_G hx hp]
  exact single_A x

theorem single_C {p x : ℝ} (hx : 0 < x) (hp : 0 < p) :
    C p (pole 1 x) (pole p x) = -singleA x := by
  unfold C
  rw [single_H hx hp, ← single_A x]
  unfold A
  ring

theorem single_r (p : ℝ) {x : ℝ} (hx : 0 < x) :
    r (pole p x) = p / (2 * x) := by
  have hden : 0 < p ^ 2 + x ^ 2 := by positivity
  unfold r
  rw [pole_im, pole_gapSq p hx]
  field_simp [hden.ne', hx.ne']

/-- The numerator factorization is valid even at the removable point. -/
theorem single_D_numerator (p : ℝ) {x : ℝ} (hx : 0 < x) :
    -(pole 1 x).im + p * (pole p x).im =
      singleA x * (2 * (1 - p ^ 2) * gapSq (pole p x)) := by
  have hden : 0 < p ^ 2 + x ^ 2 := by positivity
  have hden' : 0 < 1 + x ^ 2 := by positivity
  unfold singleA
  rw [pole_im, pole_im, pole_gapSq p hx, one_pow]
  field_simp [hden.ne', hden'.ne']
  ring

theorem single_D {p x : ℝ} (hx : 0 < x)
    (hp : 0 < p) (hp1 : p ≠ 1) :
    D p (pole 1 x) (pole p x) = singleA x := by
  have hp2 : 1 - p ^ 2 ≠ 0 := by
    rw [show 1 - p ^ 2 = (1 - p) * (1 + p) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hp1.symm) (by positivity)
  have hg : 0 < gapSq (pole p x) := by
    rw [pole_gapSq p hx]
    positivity
  have hden : 2 * (1 - p ^ 2) * gapSq (pole p x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hp2) hg.ne'
  unfold D
  apply (div_eq_iff hden).2
  exact single_D_numerator p hx

theorem single_Lambda_r {p x : ℝ} (c : ℝ)
    (hp : 0 < p) (hx : 0 < x) :
    Lambda p c * r (pole 1 (x / p)) = c ^ 2 / (2 * x) := by
  rw [pole_rescale x hp, single_r p hx]
  unfold Lambda
  field_simp [hp.ne', hx.ne']

/--
At Pr = 1 the quotient definitions of G and D require continuation.
Their actual punctured limits follow from the identities above.
-/
theorem single_removable {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun p : ℝ =>
        (G p (pole 1 x) (pole 1 (x / p)),
         D p (pole 1 x) (pole 1 (x / p))))
      (𝓝[≠] (1 : ℝ)) (𝓝 (pole 1 x, singleA x)) := by
  have hpos : Set.Ioi (0 : ℝ) ∈ 𝓝[≠] (1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  have hconst :
      Tendsto (fun _ : ℝ => (pole 1 x, singleA x))
        (𝓝[≠] (1 : ℝ)) (𝓝 (pole 1 x, singleA x)) :=
    tendsto_const_nhds
  refine hconst.congr' ?_
  filter_upwards [hpos, self_mem_nhdsWithin] with p hp hp1
  have hp' : 0 < p := hp
  have hp1' : p ≠ 1 := hp1
  simp only [pole_rescale x hp', single_G hx hp1',
    single_D hx hp' hp1']

/-- The continuously extended single-pole element. -/
def singlePole (p c x : ℝ) : Element :=
  ⟨singleA x, singleA x, -singleA x, singleA x,
    p / (2 * x), Lambda p c⟩

theorem singlePole_reduction {p x : ℝ} (c : ℝ)
    (hp : 0 < p) (hx : 0 < x) (hp1 : p ≠ 1) :
    rott p c (pole 1 x) (pole 1 (x / p)) = singlePole p c x := by
  rw [pole_rescale x hp]
  unfold rott singlePole
  rw [single_A x, single_B hx hp1, single_C hx hp,
    single_D hx hp hp1, single_r p hx]

theorem singlePole_drag {p x : ℝ} (c : ℝ)
    (hp : 0 < p) (hx : 0 < x) :
    (singlePole p c x).drag = c ^ 2 / (2 * x) := by
  change Lambda p c * (p / (2 * x)) = _
  unfold Lambda
  field_simp [hp.ne', hx.ne']

theorem singlePole_rates {p x : ℝ} (c s v : ℝ)
    (hp : 0 < p) (hx : 0 < x) :
    (singlePole p c x).power s v =
        s * singleA x * v - singleA x - c ^ 2 / (2 * x) * v ^ 2 ∧
    (singlePole p c x).drive s v =
        s * (-singleA x) * v + singleA x * v ^ 2 := by
  constructor
  · unfold Element.power
    rw [singlePole_drag c hp hx]
    rfl
  · rfl

/-- The conventional branch gives the single-mode EMP ceiling. -/
theorem singlePole_emp_ceiling {p c x : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hx : 0 < x)
    (hw : 0 < (singlePole p c x).power 1
      ((singlePole p c x).optimum 1)) :
    (singlePole p c x).emp 1 ≤ 3 / 2 - Real.sqrt 2 := by
  have ha : 0 < (singlePole p c x).A := by
    change 0 < x / (2 * (1 + x ^ 2))
    positivity
  have hr : 0 < (singlePole p c x).drag := by
    rw [singlePole_drag c hp hx]
    positivity
  exact (singlePole p c x).single_emp_le ha rfl rfl rfl hr hw

end SinglePole

/-! ## The two-pole spectral measure in ordinary air -/

namespace Air

def pr : ℝ := 71 / 100
def coupling : ℝ := 1 / 20
def freq : ℝ := 17 / 2

def weight₁ : ℝ := 9 / 10
def weight₂ : ℝ := 1 / 10
def rate₁ : ℝ := 1000
def rate₂ : ℝ := 1 / 10000

theorem spectral_data :
    0 < weight₁ ∧ 0 < weight₂ ∧ weight₁ + weight₂ = 1 ∧
    0 < rate₂ ∧ rate₂ < rate₁ ∧
    0 < pr ∧ pr < 1 ∧ 0 < coupling ∧ coupling < 1 / 2 ∧
    0 < freq := by
  norm_num [weight₁, weight₂, rate₁, rate₂, pr, coupling, freq]

def mix (z₁ z₂ : ℂ) : ℂ :=
  (weight₁ : ℂ) * z₁ + (weight₂ : ℂ) * z₂

/-- The two atoms carry precisely the area weights of the bimodal example. -/
def f (x : ℝ) : ℂ :=
  mix (pole rate₁ x) (pole rate₂ x)

def kappa : ℂ := f freq
def nu : ℂ := f (freq / pr)

def model : Element := rott pr coupling kappa nu

theorem f_re (x : ℝ) :
    (f x).re =
      weight₁ * (rate₁ ^ 2 / (rate₁ ^ 2 + x ^ 2)) +
      weight₂ * (rate₂ ^ 2 / (rate₂ ^ 2 + x ^ 2)) := by
  simp only [f, mix, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, pole_re, zero_mul, sub_zero]

theorem f_im (x : ℝ) :
    (f x).im =
      weight₁ * (-(rate₁ * x) / (rate₁ ^ 2 + x ^ 2)) +
      weight₂ * (-(rate₂ * x) / (rate₂ ^ 2 + x ^ 2)) := by
  simp only [f, mix, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, pole_im, zero_mul, add_zero]

theorem viscous_frequency :
    freq / pr = 850 / 71 := by
  norm_num [freq, pr]

theorem kappa_value :
    kappa.re = 260100000040000289 / 289020880290002890 ∧
    kappa.im = -221119002487100 / 28902088029000289 := by
  unfold kappa
  rw [f_re, f_im]
  constructor <;>
    norm_num [weight₁, weight₂, rate₁, rate₂, freq]

theorem nu_value :
    nu.re = 1311164100101648180849 / 1457057802601661292490 ∧
    nu.im = -1569825207290670766 / 145705780260166129249 := by
  unfold nu
  rw [viscous_frequency, f_re, f_im]
  constructor <;>
    norm_num [weight₁, weight₂, rate₁, rate₂]

theorem gap_value :
    gapSq nu =
      147773187232938004769 / 14570578026016612924900 := by
  rw [gapSq_parts, nu_value.1, nu_value.2]
  norm_num

theorem gap_pos : 0 < gapSq nu := by
  rw [gap_value]
  norm_num

theorem viscous_complement_ne : 1 - nu ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  rw [Complex.sub_im, Complex.one_im, Complex.zero_im, nu_value.2] at hi
  norm_num at hi

theorem transfer_denominators :
    ((1 - pr : ℝ) : ℂ) * (1 - nu) ≠ 0 ∧
    ((1 + pr : ℝ) : ℂ) * (1 - conj nu) ≠ 0 ∧
    2 * (1 - pr ^ 2) * gapSq nu ≠ 0 := by
  have hm : (1 : ℝ) - pr ≠ 0 := by norm_num [pr]
  have hp : (1 : ℝ) + pr ≠ 0 := by norm_num [pr]
  have hn : 1 - conj nu ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    rw [Complex.sub_im, Complex.one_im, Complex.conj_im,
      Complex.zero_im, nu_value.2] at hi
    norm_num at hi
  refine ⟨mul_ne_zero (complex_ofReal_ne_zero hm) viscous_complement_ne,
    mul_ne_zero (complex_ofReal_ne_zero hp) hn, ?_⟩
  rw [gap_value]
  norm_num [pr]

/-!
The exact common coefficient scale is σ. The five scaled integers
`a`, `b`, `h`, `d`, `j` represent A, -B/2, -C, D, Λr respectively.

The choice of -B/2 makes the optimal amplitude exactly `b / j`.
-/

def scale : ℝ :=
  25 / 251232568572489167563786478199081073

def a : ℝ := 38441717359160838404184261954094
def b : ℝ := 266548820842522769985741289499620
def h : ℝ := 534300631575105786045784819380760
def d : ℝ := 1125960532583553792495244656400
def j : ℝ := 18795039905243824668133292136641

theorem scale_pos : 0 < scale := by norm_num [scale]
theorem a_pos : 0 < a := by norm_num [a]
theorem b_pos : 0 < b := by norm_num [b]
theorem h_pos : 0 < h := by norm_num [h]
theorem d_pos : 0 < d := by norm_num [d]
theorem j_pos : 0 < j := by norm_num [j]

/-! ### Exact complex division certificates -/

theorem G_value :
    (G pr kappa nu).re =
      scale * 136856374104744370376855811920000 ∧
    (G pr kappa nu).im = scale * (4 * b) := by
  constructor <;>
    simp only [G, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im,
      kappa_value.1, kappa_value.2, nu_value.1, nu_value.2] <;>
    norm_num [pr, scale, b]

theorem H_value :
    (H pr kappa nu).re =
      scale * 118735720524875629970283771920000 ∧
    (H pr kappa nu).im = -(scale * (2 * h)) := by
  constructor <;>
    simp only [H, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im,
      kappa_value.1, kappa_value.2, nu_value.1, nu_value.2] <;>
    norm_num [pr, scale, h]

theorem A_value : model.A = scale * a := by
  change A kappa = _
  unfold A
  rw [kappa_value.2]
  norm_num [scale, a]

theorem B_value : model.B = -(2 * scale * b) := by
  change B pr kappa nu = _
  unfold B
  rw [G_value.2]
  ring

theorem C_value : model.C = -(scale * h) := by
  change C pr kappa nu = _
  unfold C
  rw [H_value.2]
  ring

theorem D_value : model.D = scale * d := by
  change D pr kappa nu = _
  unfold D
  rw [gap_value, kappa_value.2, nu_value.2]
  norm_num [pr, scale, d]

theorem r_value :
    model.r = 4617132962619619900 / 8692540425466941457 := by
  change r nu = _
  unfold r
  rw [gap_value, nu_value.2]
  norm_num

theorem Lambda_value : model.lam = 1 / 284 := by
  change Lambda pr coupling = _
  norm_num [Lambda, pr, coupling]

theorem drag_value : model.drag = scale * j := by
  unfold Element.drag
  rw [Lambda_value, r_value]
  norm_num [scale, j]

theorem A_pos : 0 < model.A := by
  rw [A_value]
  exact mul_pos scale_pos a_pos

theorem B_neg : model.B < 0 := by
  rw [B_value]
  exact neg_neg_of_pos (mul_pos (mul_pos (by norm_num) scale_pos) b_pos)

theorem C_neg : model.C < 0 := by
  rw [C_value]
  exact neg_neg_of_pos (mul_pos scale_pos h_pos)

theorem D_pos : 0 < model.D := by
  rw [D_value]
  exact mul_pos scale_pos d_pos

theorem r_pos : 0 < model.r := by
  rw [r_value]
  norm_num

theorem drag_pos : 0 < model.drag := by
  rw [drag_value]
  exact mul_pos scale_pos j_pos

/-- The strict thermal discriminant inequality holds in this example. -/
theorem thermal_discriminant :
    (model.B - model.C) ^ 2 < 4 * model.A * model.D := by
  rw [A_value, B_value, C_value, D_value]
  have hs : 0 < scale ^ 2 := pow_pos scale_pos 2
  have hn : (h - 2 * b) ^ 2 < 4 * a * d := by
    norm_num [a, b, h, d]
  calc
    _ = scale ^ 2 * (h - 2 * b) ^ 2 := by ring
    _ < scale ^ 2 * (4 * a * d) := mul_lt_mul_of_pos_left hn hs
    _ = _ := by ring

/-! ### Exact optimum and admissible engine operation -/

/-- Dimensionless positive amplitude on the reversed branch. -/
def vStar : ℝ := model.optimum (-1)

theorem vStar_formula :
    vStar = -model.B / (2 * model.lam * model.r) := by
  unfold vStar Element.optimum Element.drag
  rw [neg_one_mul, mul_assoc]

theorem vStar_value : vStar = b / j := by
  unfold vStar Element.optimum
  rw [B_value, drag_value]
  have hs := scale_pos
  have hj := j_pos
  field_simp [hs.ne', hj.ne']

theorem vStar_pos : 0 < vStar := by
  rw [vStar_value]
  exact div_pos b_pos j_pos

theorem vStar_bounds :
    14181870 / 1000000 < vStar ∧
    vStar < 14181871 / 1000000 := by
  rw [vStar_value]
  constructor <;> norm_num [b, j]

theorem reverse_square (v : ℝ) :
    model.power (-1) vStar - model.power (-1) v =
      scale * j * (v - vStar) ^ 2 := by
  rw [← drag_value]
  exact model.power_square (-1) v drag_pos

theorem reverse_maximum (v : ℝ) :
    model.power (-1) v ≤ model.power (-1) vStar :=
  model.power_le_optimum (-1) v drag_pos

theorem reverse_strict_maximum (v : ℝ) (hne : v ≠ vStar) :
    model.power (-1) v < model.power (-1) vStar :=
  model.power_lt_optimum (-1) v drag_pos hne

theorem reverse_unique_maximum (v : ℝ) :
    model.power (-1) v = model.power (-1) vStar ↔ v = vStar :=
  model.power_eq_optimum_iff (-1) v drag_pos

theorem conventional_power_neg {v : ℝ} (hv : 0 ≤ v) :
    model.power 1 v < 0 := by
  apply model.power_neg_of_wrong_phase 1 A_pos drag_pos.le _ hv
  simpa only [one_mul] using B_neg.le

theorem reverse_drive_pos {v : ℝ} (hv : 0 < v) :
    0 < model.drive (-1) v := by
  unfold Element.drive
  rw [neg_one_mul]
  exact add_pos (mul_pos (neg_pos.mpr C_neg) hv)
    (mul_pos D_pos (pow_pos hv 2))

/--
For dimensional volume-flow amplitude U, take
`u₀ = |Ω⊥| ω |p₁| / (ρ₀ cₚ T₀ |g|)`, so that `v = U / u₀`.
The power multiplier `P₀` is the positive fixed-pressure scale.
-/
theorem dimensional_amplitude_strict_maximum
    {u₀ P₀ U : ℝ} (hu : 0 < u₀) (hP : 0 < P₀)
    (hne : U ≠ u₀ * vStar) :
    P₀ * model.power (-1) (U / u₀) <
      P₀ * model.power (-1) ((u₀ * vStar) / u₀) := by
  have he : u₀ * vStar / u₀ = vStar := by
    apply (div_eq_iff hu.ne').2
    ring
  rw [he]
  apply mul_lt_mul_of_pos_left _ hP
  apply reverse_strict_maximum
  intro he'
  apply hne
  rw [(div_eq_iff hu.ne').mp he']
  ring

/-!
A second common scale clears the optimal-amplitude denominator in
both rates. The efficiency certificate then uses only integer
polynomials in the five scaled coefficients.
-/

def peakScale : ℝ := scale / j ^ 2

def workNumerator : ℝ := j * (b ^ 2 - a * j)

def driveNumerator : ℝ := b * (h * j + d * b)

theorem peakScale_pos : 0 < peakScale := by
  unfold peakScale
  exact div_pos scale_pos (pow_pos j_pos 2)

theorem workNumerator_pos : 0 < workNumerator := by
  unfold workNumerator
  apply mul_pos j_pos
  norm_num [a, b, j]

theorem driveNumerator_pos : 0 < driveNumerator := by
  unfold driveNumerator
  exact mul_pos b_pos (add_pos (mul_pos h_pos j_pos) (mul_pos d_pos b_pos))

theorem peak_work_value :
    model.power (-1) vStar = peakScale * workNumerator := by
  unfold Element.power
  rw [B_value, A_value, drag_value, vStar_value]
  unfold peakScale workNumerator
  have hj := j_pos
  field_simp [hj.ne']
  ring

theorem peak_drive_value :
    model.drive (-1) vStar = peakScale * driveNumerator := by
  unfold Element.drive
  rw [C_value, D_value, vStar_value]
  unfold peakScale driveNumerator
  have hj := j_pos
  field_simp [hj.ne']

theorem peak_work_pos : 0 < model.power (-1) vStar := by
  rw [peak_work_value]
  exact mul_pos peakScale_pos workNumerator_pos

theorem peak_drive_pos : 0 < model.drive (-1) vStar :=
  reverse_drive_pos vStar_pos

theorem peak_work_bounds :
    37233619 / 100000000 < model.power (-1) vStar ∧
    model.power (-1) vStar < 37233620 / 100000000 := by
  rw [peak_work_value]
  constructor <;>
    norm_num [peakScale, workNumerator, scale, a, b, j]

theorem peak_drive_bounds :
    77655553 / 100000000 < model.drive (-1) vStar ∧
    model.drive (-1) vStar < 77655554 / 100000000 := by
  rw [peak_drive_value]
  constructor <;>
    norm_num [peakScale, driveNumerator, scale, b, h, d, j]

/-- The maximizer is unique even when both phase signs are admitted. -/
theorem standing_wave_maximum {s v : ℝ}
    (hs : s = 1 ∨ s = -1) (hv : 0 ≤ v) :
    model.power s v ≤ model.power (-1) vStar ∧
    (model.power s v = model.power (-1) vStar ↔
      s = -1 ∧ v = vStar) := by
  rcases hs with hs | hs
  · subst s
    have hlt := lt_trans (conventional_power_neg hv) peak_work_pos
    refine ⟨hlt.le, ?_⟩
    constructor
    · intro he
      exact False.elim ((ne_of_lt hlt) he)
    · rintro ⟨he, _⟩
      norm_num at he
  · subst s
    refine ⟨reverse_maximum v, ?_⟩
    simp only [reverse_unique_maximum, true_and]

/-! ### Efficiency at maximum acoustic power -/

def eta : ℝ := model.emp (-1)

theorem eta_rate_ratio :
    eta = model.power (-1) vStar / model.drive (-1) vStar := by
  rfl

theorem eta_value :
    eta = workNumerator / driveNumerator := by
  rw [eta_rate_ratio, peak_work_value, peak_drive_value]
  exact mul_div_mul_left _ _ peakScale_pos.ne'

theorem eta_closed :
    eta = j * (b ^ 2 - a * j) / (b * (h * j + d * b)) := by
  rw [eta_value]
  rfl

/-- Integer cross products suffice for the strict lower bound. -/
theorem eta_lower :
    47947143 / 100000000 < eta := by
  rw [eta_value]
  apply (lt_div_iff₀ driveNumerator_pos).2
  norm_num [workNumerator, driveNumerator, a, b, h, d, j]

/-- Integer cross products suffice for the strict upper bound. -/
theorem eta_upper :
    eta < 47947144 / 100000000 := by
  rw [eta_value]
  apply (div_lt_iff₀ driveNumerator_pos).2
  norm_num [workNumerator, driveNumerator, a, b, h, d, j]

theorem eta_bounds :
    47947143 / 100000000 < eta ∧
    eta < 47947144 / 100000000 :=
  ⟨eta_lower, eta_upper⟩

theorem eta_percent_bounds :
    47947143 / 1000000 < 100 * eta ∧
    100 * eta < 47947144 / 1000000 := by
  constructor
  · linarith only [eta_lower]
  · linarith only [eta_upper]

/-- The percentage differs from 47.95 by less than half a hundredth. -/
theorem eta_rounds_to_47_95 :
    |100 * eta - 4795 / 100| < 1 / 200 := by
  rw [abs_lt]
  constructor <;> linarith only [eta_lower, eta_upper]

theorem eta_pos : 0 < eta := by
  exact lt_trans (by norm_num) eta_lower

theorem eta_lt_half : eta < 1 / 2 := by
  exact lt_trans eta_upper (by norm_num)

/-- An elementary rational comparison with the single-mode ceiling. -/
theorem single_ceiling_lt_tenth :
    (3 : ℝ) / 2 - Real.sqrt 2 < 1 / 10 := by
  have hs : (7 : ℝ) / 5 < Real.sqrt 2 := by
    by_contra! hn
    have hm := mul_le_mul hn hn (Real.sqrt_nonneg 2) (by norm_num)
    have he : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith only [hm, he]
  linarith only [hs]

theorem escapes_single_ceiling :
    3 / 2 - Real.sqrt 2 < eta := by
  exact lt_trans single_ceiling_lt_tenth
    (lt_trans (by norm_num) eta_lower)

/-- Comparison with every positive-power single-pole standing-wave EMP. -/
theorem beats_singlePole {p c x : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hx : 0 < x)
    (hw : 0 < (singlePole p c x).power 1
      ((singlePole p c x).optimum 1)) :
    (singlePole p c x).emp 1 < eta :=
  lt_of_le_of_lt (singlePole_emp_ceiling hp hc hx hw)
    escapes_single_ceiling

/-! ### Phase splitting in the parallel-channel interpretation -/

/--
For common axial pressure forcing the velocity response of one channel
is proportional to its viscous complement. Normalization by the weighted
complement gives unit macroscopic amplitude on the reversed branch.
-/
def localResponse (l : ℝ) : ℂ :=
  -Complex.I * ((1 - pole l (freq / pr)) / (1 - nu))

theorem narrow_response :
    (localResponse rate₁).re =
      60349993965000000 / 511325907380408321 ∧
    (localResponse rate₁).im =
      -7225504100453690 / 511325907380408321 := by
  constructor <;>
    simp only [localResponse, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      pole_re, pole_im, nu_value.1, nu_value.2] <;>
    norm_num [rate₁, freq, pr]

theorem wide_response :
    (localResponse rate₂).re =
      -543149945685000000 / 511325907380408321 ∧
    (localResponse rate₂).im =
      -5048229536900000000 / 511325907380408321 := by
  constructor <;>
    simp only [localResponse, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      pole_re, pole_im, nu_value.1, nu_value.2] <;>
    norm_num [rate₂, freq, pr]

theorem mean_response :
    mix (localResponse rate₁) (localResponse rate₂) = -Complex.I := by
  apply Complex.ext <;>
    simp only [mix, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      narrow_response.1, narrow_response.2,
      wide_response.1, wide_response.2] <;>
    norm_num [weight₁, weight₂]

theorem mean_velocity (v : ℝ) :
    mix ((v : ℂ) * localResponse rate₁)
        ((v : ℂ) * localResponse rate₂) =
      -Complex.I * (v : ℂ) := by
  calc
    _ = (v : ℂ) * mix (localResponse rate₁) (localResponse rate₂) := by
      unfold mix
      ring
    _ = _ := by rw [mean_response]; ring

theorem macroscopic_standing_wave (pressure v : ℝ) :
    (conj (pressure : ℂ) *
      mix ((v : ℂ) * localResponse rate₁)
          ((v : ℂ) * localResponse rate₂)).re = 0 := by
  rw [mean_velocity]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/--
The narrow channel has a positive in-phase component and a quadrature
component smaller than one eighth of it in magnitude. Thus its local
velocity is close to traveling-wave phase. Its quadrature is nonzero.
-/
theorem channel_phase_splitting :
    0 < (localResponse rate₁).re ∧
    (localResponse rate₁).im < 0 ∧
    8 * (-(localResponse rate₁).im) < (localResponse rate₁).re ∧
    (localResponse rate₂).re < 0 ∧
    (localResponse rate₂).im < 0 ∧
    mix (localResponse rate₁) (localResponse rate₂) = -Complex.I := by
  refine ⟨?_, ?_, ?_, ?_, ?_, mean_response⟩
  · rw [narrow_response.1]
    norm_num
  · rw [narrow_response.2]
    norm_num
  · rw [narrow_response.1, narrow_response.2]
    norm_num
  · rw [wide_response.1]
    norm_num
  · rw [wide_response.2]
    norm_num

/-- At positive pressure and optimal amplitude the narrow channel
has strictly positive local in-phase acoustic transport. -/
theorem narrow_in_phase_at_optimum {pressure : ℝ} (hp : 0 < pressure) :
    0 < (conj (pressure : ℂ) *
      ((vStar : ℂ) * localResponse rate₁)).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, zero_mul, sub_zero, add_zero]
  exact mul_pos hp (mul_pos vStar_pos channel_phase_splitting.1)

/-! ### Bimodal example -/

/--
The exact two-pole escape in air. The strict maximum is over both
standing-wave phase branches and all nonnegative amplitudes.
The efficiency is evaluated at that maximum.
-/
theorem twoPole_escape :
    model.B < 0 ∧
    model.C < 0 ∧
    0 < vStar ∧
    vStar = b / j ∧
    0 < model.power (-1) vStar ∧
    0 < model.drive (-1) vStar ∧
    (∀ v : ℝ, 0 ≤ v → model.power 1 v < 0) ∧
    (∀ s v : ℝ, (s = 1 ∨ s = -1) → 0 ≤ v →
      model.power s v ≤ model.power (-1) vStar ∧
      (model.power s v = model.power (-1) vStar ↔
        s = -1 ∧ v = vStar)) ∧
    eta = model.power (-1) vStar / model.drive (-1) vStar ∧
    3 / 2 - Real.sqrt 2 < eta ∧
    47947143 / 100000000 < eta ∧
    eta < 47947144 / 100000000 ∧
    |100 * eta - 4795 / 100| < 1 / 200 := by
  exact ⟨B_neg, C_neg, vStar_pos, vStar_value,
    peak_work_pos, peak_drive_pos,
    fun _ hv => conventional_power_neg hv,
    fun _ _ hs hv => standing_wave_maximum hs hv,
    eta_rate_ratio, escapes_single_ceiling,
    eta_lower, eta_upper, eta_rounds_to_47_95⟩

end Air

end Thermoviscous.Rott
