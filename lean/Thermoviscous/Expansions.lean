-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis
@[expose] public section
noncomputable section
namespace Thermoviscous.Expansions

open Filter Topology
open Complex (I)

/-
The outside inputs are the two scalar spectral resolutions, positivity
of their rates, nonnegativity of their masses, and the static moment
identities in the paper. The spectral theorem producing these data from
the pore geometry is outside this module.

We use the exp(+iωt) convention. Both loss coordinates in the transition
theorem are the negatives of the corresponding imaginary parts.

The summable majorants below use exactly the static inverse moments.
No additional inverse moment or uniform lower bound on the rates is
required for these four limits. The stronger quantitative remainder
estimates in the paper are not asserted here.


-/

/-- A scalar Stieltjes pole with mass `a`, rate `l` and reduced frequency `x`. -/
def pole (a l x : ℝ) : ℂ :=
  (a : ℂ) / ((l : ℂ) + I * (x : ℂ))

/-- The infinite scalar resolvent sum. -/
def modalSum (a l : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑' n, pole (a n) (l n) x

/-- Dynamic permeability, with reduced viscous frequency `w / ν`. -/
def permeability (a l : ℕ → ℝ) (ν w : ℝ) : ℂ :=
  modalSum a l (w / ν)

/-- Dynamic tortuosity. Only its values at positive frequencies are used. -/
def tortuosity (a l : ℕ → ℝ) (φ ν w : ℝ) : ℂ :=
  ((φ * ν : ℝ) : ℂ) /
    (I * (w : ℂ) * permeability a l ν w)

/-- Thermal factor. Here `d` is the thermal diffusivity.
The common normalization by porosity is outside the sum. -/
def thermalFactor (b l : ℕ → ℝ) (g φ d w : ℝ) : ℂ :=
  1 + ((g : ℂ) - 1) / (φ : ℂ) *
    (∑' n, pole (b n * l n) (l n) (w / d))

theorem denominator_ne_zero {l : ℝ} (hl : 0 < l) (x : ℝ) :
    (l : ℂ) + I * (x : ℂ) ≠ 0 := by
  intro h
  apply hl.ne'
  simpa [Complex.mul_re] using congrArg Complex.re h

/-- The zero-frequency inverse moment dominates every frequency. -/
theorem norm_pole_le {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (x : ℝ) :
    ‖pole a l x‖ ≤ a / l := by
  have hden : l ≤ ‖(l : ℂ) + I * (x : ℂ)‖ := by
    simpa [Complex.mul_re, abs_of_pos hl] using
      Complex.abs_re_le_norm ((l : ℂ) + I * (x : ℂ))
  rw [pole, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  exact div_le_div_of_nonneg_left ha hl hden

theorem summable_poles {a l : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hl : ∀ n, 0 < l n)
    (hm : Summable (fun n => a n / l n)) (x : ℝ) :
    Summable (fun n => pole (a n) (l n) x) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hm
  intro n
  exact norm_pole_le (ha n) (hl n) x

theorem hasSum_complex_of_real {a : ℕ → ℝ} {s : ℝ}
    (h : HasSum a s) :
    HasSum (fun n => (a n : ℂ)) (s : ℂ) := by
  exact h.map (algebraMap ℝ ℂ).toAddMonoidHom Complex.continuous_ofReal

theorem frequency_tendsto_zero :
    Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- Dominated convergence for the scalar resolvent.
The majorant is independent of frequency, so `continuous_tsum` gives
continuity of the entire sum, including at zero. -/
theorem modalSum_tendsto {a l : ℕ → ℝ} {m : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hl : ∀ n, 0 < l n)
    (hm : HasSum (fun n => a n / l n) m) (d : ℝ) :
    Tendsto (fun w : ℝ => modalSum a l (w / d))
      (𝓝[>] 0) (𝓝 (m : ℂ)) := by
  have hp : ∀ n, Continuous (fun x : ℝ => pole (a n) (l n) x) := by
    intro n
    unfold pole
    exact continuous_const.div
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
      (fun x => denominator_ne_zero (hl n) x)
  have hc : Continuous (modalSum a l) := by
    unfold modalSum
    exact continuous_tsum hp hm.summable
      (fun n x => norm_pole_le (ha n) (hl n) x)
  have hzero : modalSum a l 0 = (m : ℂ) := by
    simpa only [modalSum, pole, Complex.ofReal_zero, mul_zero, add_zero,
      Complex.ofReal_div] using (hasSum_complex_of_real hm).tsum_eq
  have hdiv : Tendsto (fun w : ℝ => w / d) (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using
      frequency_tendsto_zero.mul_const d⁻¹
  rw [← hzero]
  exact (hc.tendsto 0).comp hdiv

/-- The exact first-order resolvent identity for a single mode. -/
theorem shifted_pole (a : ℝ) {l : ℝ} (hl : 0 < l) (x : ℝ) :
    pole (a * l) l x =
      (a : ℂ) - I * (x : ℂ) * pole a l x := by
  have hn := denominator_ne_zero hl x
  simp only [pole, Complex.ofReal_mul]
  field_simp [hn]
  ring

/-- Sum the resolvent identity before passing to the limit.
The second sum is absolutely convergent by `norm_pole_le`. -/
theorem shifted_hasSum {a l : ℕ → ℝ} {s : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hl : ∀ n, 0 < l n)
    (hs : HasSum a s) (hm : Summable (fun n => a n / l n))
    (x : ℝ) :
    HasSum (fun n => pole (a n * l n) (l n) x)
      ((s : ℂ) - I * (x : ℂ) * modalSum a l x) := by
  have he :
      (fun n => pole (a n * l n) (l n) x) =
        (fun n => (a n : ℂ) - I * (x : ℂ) * pole (a n) (l n) x) := by
    funext n
    exact shifted_pole (a n) (hl n) x
  rw [he]
  exact (hasSum_complex_of_real hs).sub
    ((summable_poles ha hl hm x).hasSum.mul_left (I * (x : ℂ)))

/-- The second inverse moment written as two successive inverse weights. -/
theorem successive_inverse_moment {a l : ℕ → ℝ} {m : ℝ}
    (hl : ∀ n, 0 < l n)
    (hm : HasSum (fun n => a n / (l n) ^ 2) m) :
    HasSum (fun n => a n / l n / l n) m := by
  have he :
      (fun n => a n / l n / l n) =
        (fun n => a n / (l n) ^ 2) := by
    funext n
    have hn := (hl n).ne'
    field_simp
  rw [he]
  exact hm

/-- Exact permeability expansion with an unevaluated convergent remainder.

`K(w) = k - i(w/ν) Q(w)`, where the zero-frequency value of `Q` is the
second viscous inverse moment. -/
theorem permeability_split {a l : ℕ → ℝ} {k m : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hl : ∀ n, 0 < l n)
    (hk : HasSum (fun n => a n / l n) k)
    (hm : HasSum (fun n => a n / (l n) ^ 2) m)
    (ν w : ℝ) :
    permeability a l ν w =
      (k : ℂ) - I * ((w / ν : ℝ) : ℂ) *
        modalSum (fun n => a n / l n) l (w / ν) := by
  have ha' : ∀ n, 0 ≤ a n / l n :=
    fun n => div_nonneg (ha n) (hl n).le
  have hm' := successive_inverse_moment hl hm
  calc
    permeability a l ν w =
        ∑' n, pole (a n / l n * l n) (l n) (w / ν) := by
      change (∑' n, pole (a n) (l n) (w / ν)) = _
      refine tsum_congr ?_
      intro n
      rw [div_mul_cancel₀ _ (hl n).ne']
    _ = _ := (shifted_hasSum ha' hl hk hm'.summable (w / ν)).tsum_eq

/-- Exact inversion after separating the permeability correction.

The singular term is purely imaginary. The second term has a finite
limit as soon as `K` tends to a nonzero static permeability. -/
theorem invert_permeability {K Q : ℂ} {φ ν k w : ℝ}
    (hk : k ≠ 0) (hν : ν ≠ 0) (hw : w ≠ 0) (hK : K ≠ 0)
    (hsplit : K = (k : ℂ) - I * ((w / ν : ℝ) : ℂ) * Q) :
    ((φ * ν : ℝ) : ℂ) / (I * (w : ℂ) * K) =
      ((φ * ν / k / w : ℝ) : ℂ) / I +
        (φ : ℂ) * Q / ((k : ℂ) * K) := by
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  have hw' : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  simp only [Complex.ofReal_div, Complex.ofReal_mul] at hsplit ⊢
  field_simp [Complex.I_ne_zero]
  rw [hsplit]
  field_simp
  ring

/-- Coordinate limits at a real complex limit. -/
theorem coordinate_limits {U : ℝ → ℂ} {u : ℝ}
    (hU : Tendsto U (𝓝[>] 0) (𝓝 (u : ℂ))) :
    Tendsto (fun w => (U w).re) (𝓝[>] 0) (𝓝 u) ∧
    Tendsto (fun w => (U w).im) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto (u : ℂ)).comp hU
  · simpa only [Function.comp_def, Complex.ofReal_im] using
      (Complex.continuous_im.tendsto (u : ℂ)).comp hU

/-- Extract the two viscous limits from a purely imaginary pole and a
regular complex correction. -/
theorem viscous_coordinates {A U : ℝ → ℂ} {c α : ℝ}
    (hU : Tendsto U (𝓝[>] 0) (𝓝 (α : ℂ)))
    (hA : ∀ᶠ w in 𝓝[>] (0 : ℝ),
      A w = ((c / w : ℝ) : ℂ) / I + U w) :
    Tendsto (fun w => (A w).re) (𝓝[>] 0) (𝓝 α) ∧
    Tendsto (fun w => w * (-(A w).im)) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨hr, hi⟩ := coordinate_limits hU
  have hre (x : ℝ) : ((x : ℂ) / I).re = 0 := by
    simp
  have him (x : ℝ) : ((x : ℂ) / I).im = -x := by
    simp
  constructor
  · apply hr.congr'
    filter_upwards [hA] with w he
    simp only [he, Complex.add_re, hre, zero_add]
  · have hc : Tendsto (fun _ : ℝ => c) (𝓝[>] 0) (𝓝 c) :=
      tendsto_const_nhds
    have hlim : Tendsto (fun w => c - w * (U w).im)
        (𝓝[>] 0) (𝓝 c) := by
      simpa only [zero_mul, sub_zero] using
        hc.sub (frequency_tendsto_zero.mul hi)
    apply hlim.congr'
    filter_upwards [hA, self_mem_nhdsWithin] with w he hw
    have hw0 : w ≠ 0 := (show 0 < w from hw).ne'
    simp only [he, Complex.add_im, him]
    field_simp
    ring

/-- The first two inputs to the low-frequency transition theorem.

The mass sequence is the unnormalized viscous spectrum of the paper.
Here `m = ∑ aₙ/λₙ²` and `α = φ m/k²`. -/
theorem viscous_limits {a l : ℕ → ℝ} {φ ν k m α : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hl : ∀ n, 0 < l n)
    (hν : 0 < ν) (hk : 0 < k)
    (hk₀ : HasSum (fun n => a n / l n) k)
    (hm : HasSum (fun n => a n / (l n) ^ 2) m)
    (hα : α = φ * m / k ^ 2) :
    Tendsto (fun w => (tortuosity a l φ ν w).re)
      (𝓝[>] 0) (𝓝 α) ∧
    Tendsto (fun w => w * (-(tortuosity a l φ ν w).im))
      (𝓝[>] 0) (𝓝 (φ * ν / k)) := by
  let K : ℝ → ℂ := permeability a l ν
  let Q : ℝ → ℂ := fun w =>
    modalSum (fun n => a n / l n) l (w / ν)
  let U : ℝ → ℂ := fun w =>
    (φ : ℂ) * Q w / ((k : ℂ) * K w)

  have ha' : ∀ n, 0 ≤ a n / l n :=
    fun n => div_nonneg (ha n) (hl n).le
  have hm' := successive_inverse_moment hl hm

  have hK : Tendsto K (𝓝[>] 0) (𝓝 (k : ℂ)) :=
    modalSum_tendsto ha hl hk₀ ν
  have hQ : Tendsto Q (𝓝[>] 0) (𝓝 (m : ℂ)) :=
    modalSum_tendsto ha' hl hm' ν

  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'

  have hKne : ∀ᶠ w in 𝓝[>] (0 : ℝ), K w ≠ 0 := by
    have hmem : ({0} : Set ℂ)ᶜ ∈ 𝓝 (k : ℂ) :=
      isClosed_singleton.isOpen_compl.mem_nhds hkC
    exact hK.eventually
      (show ∀ᶠ z in 𝓝 (k : ℂ), z ≠ 0 from hmem)

  have hU : Tendsto U (𝓝[>] 0) (𝓝 (α : ℂ)) := by
    have he : (α : ℂ) =
        (φ : ℂ) * (m : ℂ) / ((k : ℂ) * (k : ℂ)) := by
      simp only [hα, pow_two, Complex.ofReal_div, Complex.ofReal_mul]
    rw [he]
    exact (hQ.const_mul (φ : ℂ)).div
      (hK.const_mul (k : ℂ)) (mul_ne_zero hkC hkC)

  apply viscous_coordinates hU
  filter_upwards [hKne, self_mem_nhdsWithin] with w hkw hw
  have hw0 : w ≠ 0 := (show 0 < w from hw).ne'
  have hsplit : K w =
      (k : ℂ) - I * ((w / ν : ℝ) : ℂ) * Q w :=
    permeability_split ha hl hk₀ hm ν w
  exact invert_permeability (φ := φ) hk.ne' hν.ne' hw0 hkw hsplit

/-- A regular thermal expansion gives the real limit and the scaled
negative imaginary limit. The cancellation of frequency is made only
on the positive side of zero. -/
theorem thermal_coordinates {B V : ℝ → ℂ} {g c : ℝ}
    (hV : Tendsto V (𝓝[>] 0) (𝓝 (c : ℂ)))
    (hB : ∀ w : ℝ, B w = (g : ℂ) - I * ((w : ℂ) * V w)) :
    Tendsto (fun w => (B w).re) (𝓝[>] 0) (𝓝 g) ∧
    Tendsto (fun w => (-(B w).im) / w) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨hr, hi⟩ := coordinate_limits hV
  constructor
  · have hg : Tendsto (fun _ : ℝ => g) (𝓝[>] 0) (𝓝 g) :=
      tendsto_const_nhds
    have hlim : Tendsto (fun w => g + w * (V w).im)
        (𝓝[>] 0) (𝓝 g) := by
      simpa only [zero_mul, add_zero] using
        hg.add (frequency_tendsto_zero.mul hi)
    apply hlim.congr'
    refine Filter.Eventually.of_forall fun w => ?_
    simp [hB w, Complex.mul_re, Complex.mul_im]
  · apply hr.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : w ≠ 0 := (show 0 < w from hw).ne'
    simp [hB w, Complex.mul_re, Complex.mul_im]
    field_simp

/-- Exact thermal decomposition before taking any limit.

The coefficient of `-iω` is itself a convergent scalar resolvent sum. -/
theorem thermal_split {b l : ℕ → ℝ} {φ d kt : ℝ}
    (g w : ℝ)
    (hb : ∀ n, 0 ≤ b n) (hl : ∀ n, 0 < l n)
    (hφ : 0 < φ) (hd : 0 < d)
    (htotal : HasSum b φ)
    (hkt : HasSum (fun n => b n / l n) kt) :
    thermalFactor b l g φ d w =
      (g : ℂ) - I * ((w : ℂ) *
        (((g - 1) / (φ * d) : ℝ) : ℂ) * modalSum b l (w / d)) := by
  have hφC : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ.ne'
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  unfold thermalFactor
  rw [(shifted_hasSum hb hl htotal hkt.summable (w / d)).tsum_eq]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul]
  field_simp
  ring

/-- The last two inputs to the transition theorem.

The thermal masses have total `φ`, their first inverse moment is `kt`,
and H1 identifies the Prandtl number as `p = ν / d`. -/
theorem thermal_limits {b l : ℕ → ℝ} {φ ν d p kt : ℝ}
    (g : ℝ)
    (hb : ∀ n, 0 ≤ b n) (hl : ∀ n, 0 < l n)
    (hφ : 0 < φ) (hν : 0 < ν) (hd : 0 < d)
    (hPr : p = ν / d)
    (htotal : HasSum b φ)
    (hkt : HasSum (fun n => b n / l n) kt) :
    Tendsto (fun w => (thermalFactor b l g φ d w).re)
      (𝓝[>] 0) (𝓝 g) ∧
    Tendsto (fun w => (-(thermalFactor b l g φ d w).im) / w)
      (𝓝[>] 0) (𝓝 ((g - 1) * p * kt / (φ * ν))) := by
  let c : ℝ := (g - 1) / (φ * d)
  let V : ℝ → ℂ := fun w =>
    (c : ℂ) * modalSum b l (w / d)

  have hcoef : (g - 1) * p * kt / (φ * ν) = c * kt := by
    dsimp [c]
    rw [hPr]
    field_simp

  have hQ : Tendsto (fun w : ℝ => modalSum b l (w / d))
      (𝓝[>] 0) (𝓝 (kt : ℂ)) :=
    modalSum_tendsto hb hl hkt d

  have hV : Tendsto V (𝓝[>] 0)
      (𝓝 (((g - 1) * p * kt / (φ * ν) : ℝ) : ℂ)) := by
    rw [hcoef, Complex.ofReal_mul]
    exact hQ.const_mul (c : ℂ)

  apply thermal_coordinates hV
  intro w
  calc
    thermalFactor b l g φ d w =
        (g : ℂ) - I * ((w : ℂ) * (c : ℂ) * modalSum b l (w / d)) :=
      thermal_split g w hb hl hφ hd htotal hkt
    _ = (g : ℂ) - I * ((w : ℂ) * V w) := by
      dsimp [V]
      ring

/-- The four spectral limits in the order required by
`Thermoviscous.Transition.low_frequency`.

The viscous and thermal spectra are independent. No common eigenbasis
or equality of the two permeability moments is assumed. -/
theorem low_frequency_inputs
    (a l b t : ℕ → ℝ) (g p α k kt φ ν d m : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hl : ∀ n, 0 < l n)
    (hb : ∀ n, 0 ≤ b n) (ht : ∀ n, 0 < t n)
    (hφ : 0 < φ) (hν : 0 < ν) (hd : 0 < d) (hk : 0 < k)
    (hPr : p = ν / d)
    (hk₀ : HasSum (fun n => a n / l n) k)
    (hm : HasSum (fun n => a n / (l n) ^ 2) m)
    (hα : α = φ * m / k ^ 2)
    (htotal : HasSum b φ)
    (hkt : HasSum (fun n => b n / t n) kt) :
    Tendsto (fun w => (tortuosity a l φ ν w).re)
      (𝓝[>] 0) (𝓝 α) ∧
    Tendsto (fun w => w * (-(tortuosity a l φ ν w).im))
      (𝓝[>] 0) (𝓝 (φ * ν / k)) ∧
    Tendsto (fun w => (thermalFactor b t g φ d w).re)
      (𝓝[>] 0) (𝓝 g) ∧
    Tendsto (fun w => (-(thermalFactor b t g φ d w).im) / w)
      (𝓝[>] 0) (𝓝 ((g - 1) * p * kt / (φ * ν))) := by
  obtain ⟨hreal, hloss⟩ := viscous_limits ha hl hν hk hk₀ hm hα
  obtain ⟨hthermal, hthermalLoss⟩ :=
    thermal_limits g hb ht hφ hν hd hPr htotal hkt
  exact ⟨hreal, hloss, hthermal, hthermalLoss⟩

end Thermoviscous.Expansions
