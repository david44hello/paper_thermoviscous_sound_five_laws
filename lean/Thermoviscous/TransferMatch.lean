-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.StandingWave
public import Thermoviscous.Rott
public import Thermoviscous.Limits
public import Thermoviscous.ChannelUnits

@[expose] public section
noncomputable section
namespace Thermoviscous.TransferMatch

open Filter
open scoped Topology ComplexConjugate
open Standing (channelSpectrum)

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-!
Finite-frequency identification for Theorem 4.4.

The spectral input is the Dirichlet resolution of the constant forcing,
with real orthonormal eigenfunctions and weights |cₙ|² / area. Parseval,
positivity of the first eigenvalue and its minimality are encoded in
Pin.Spectrum. The form-domain obstruction is needed only for strictness.

Throughout, x = ω / α_th, p = Pr and the modal frequency is x τₙ.
The sign convention is exp(+iωt). The two resolvents use exactly the same
weights and eigenvalues, including when their frequencies coincide.

The physical inputs in the last section are the projected transverse
momentum and entropy equations, averaged continuity, the definition of
acoustic intensity, and the entropy flux pairing. Spatial reconstruction
of the Dirichlet basis and regularity of the axial solution are outside
the spectral calculation.
-/

variable (S : Pin.Spectrum) {p x : ℝ}

/-! ## The common spectral measure -/

private theorem complex_sum {a : ℕ → ℝ} {b : ℝ} (h : HasSum a b) :
    HasSum (fun i => (a i : ℂ)) (b : ℂ) := by
  exact h.map (algebraMap ℝ ℂ).toAddMonoidHom Complex.continuous_ofReal

theorem atom (x : ℝ) (n : ℕ) :
    S.pole x n = (S.weight n : ℂ) * Rott.pole (S.eigen n) x := by
  have hn := (S.eigen_pos n).ne'
  have hn' : (S.eigen n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have hd :
      (⟨1, x * S.tau n⟩ : ℂ) =
        ((S.eigen n : ℂ) + Complex.I * (x : ℂ)) / (S.eigen n : ℂ) := by
    apply (eq_div_iff hn').2
    apply Complex.ext <;>
      simp [Pin.Spectrum.tau, Complex.mul_re, Complex.mul_im]
    field_simp [hn]
  rw [Pin.Spectrum.pole, hd, div_div_eq_mul_div, Rott.pole, mul_div_assoc]

theorem response_hasSum (x : ℝ) :
    HasSum (fun n => (S.weight n : ℂ) * Rott.pole (S.eigen n) x)
      (S.response x) := by
  obtain ⟨hr, hi⟩ := S.response_modes x
  have h := (complex_sum hr).add ((complex_sum hi).mul_right Complex.I)
  have pack (z : ℂ) : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := by
    apply Complex.ext <;> simp
  simpa only [pack, atom S] using h

theorem response_tsum (x : ℝ) :
    S.response x =
      ∑' n, (S.weight n : ℂ) * Rott.pole (S.eigen n) x :=
  (response_hasSum S x).tsum_eq.symm

private theorem denominator_rescale (hp : p ≠ 0) (x t a b : ℝ) :
    a / (b * (1 + (x / p * t) ^ 2)) =
      p ^ 2 * (a / (b * (p ^ 2 + (x * t) ^ 2))) := by
  have he : 1 + (x / p * t) ^ 2 =
      (p ^ 2 + (x * t) ^ 2) / p ^ 2 := by
    field_simp
  rw [he, ← mul_div_assoc, div_div_eq_mul_div]
  ring

/-- Pin uses 1 + (xτ/p)², whereas Kurtosis uses p² + (xτ)². -/
theorem kernel_scale (hp : p ≠ 0) (k : ℕ) (x : ℝ) :
    S.kernel k x (x / p) = p ^ 2 * (channelSpectrum S).mix k p x := by
  unfold Pin.Spectrum.kernel Kurtosis.Spectrum.mix
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  exact denominator_rescale hp x (S.tau n) (S.momentTerm k n)
    (1 + (x * S.tau n) ^ 2)

theorem slice_scale (hp : p ≠ 0) (k : ℕ) (x : ℝ) :
    S.damped k (x / p) = p ^ 2 * (channelSpectrum S).slice k p x := by
  unfold Pin.Spectrum.damped Pin.Spectrum.kernel Kurtosis.Spectrum.slice
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  simpa only [Pin.Spectrum.kernelTerm, Pin.Spectrum.momentTerm, channelSpectrum, zero_mul,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_one, one_mul] using
      denominator_rescale hp x (S.tau n) (S.momentTerm k n) 1

/-- Storage and loss are the real and imaginary parts of the complement. -/
theorem complement (hp : p ≠ 0) (x : ℝ) :
    1 - S.response (x / p) =
      (⟨(channelSpectrum S).storage p x,
        (channelSpectrum S).loss p x⟩ : ℂ) := by
  apply Complex.ext
  · rw [Complex.sub_re, Complex.one_re, S.response_real_loss,
      slice_scale S hp]
    change (x / p) ^ 2 * (p ^ 2 * (channelSpectrum S).slice 2 p x) =
      x ^ 2 * (channelSpectrum S).slice 2 p x
    field_simp
  · change (0 : ℝ) - (-(x / p * S.damped 1 (x / p))) =
      p * x * (channelSpectrum S).slice 1 p x
    rw [slice_scale S hp]
    field_simp; ring

theorem loss_im (hp : p ≠ 0) (x : ℝ) :
    (channelSpectrum S).loss p x = -(S.response (x / p)).im := by
  have h := congrArg Complex.im (complement S hp x)
  simpa only [Complex.sub_im, Complex.one_im, zero_sub] using h.symm

theorem gap_eq (hp : p ≠ 0) (x : ℝ) :
    Rott.gapSq (S.response (x / p)) =
      (channelSpectrum S).storage p x ^ 2 +
        (channelSpectrum S).loss p x ^ 2 := by
  rw [Rott.gapSq, complement S hp]
  simp only [Complex.normSq_apply, pow_two]

theorem gap_pos (hp : 0 < p) (hx : 0 < x) :
    0 < Rott.gapSq (S.response (x / p)) := by
  rw [Rott.gapSq, S.normSq_loss]
  exact mul_pos (pow_pos (div_pos hx hp) 2) (S.modulusSq_pos _)

/-! ## Cancellation before division by 1 − Pr -/

/-- This product has a genuine mixed-resolvent numerator at p = 1.
Allowing negative p also gives the conjugated transfer. -/
theorem G_product (hp : p ≠ 0) (x : ℝ) :
    S.G p x * (1 - S.response (x / p)) =
      (⟨(1 + p) * (channelSpectrum S).realMix p x,
        (channelSpectrum S).loss p x -
          (1 + p) * (channelSpectrum S).lossMix p x⟩ : ℂ) := by
  have hi : (channelSpectrum S).loss p x =
      x / p * S.damped 1 (x / p) := by
    rw [loss_im S hp]
    exact neg_neg _
  rw [Pin.Spectrum.G, S.loss_factor,
    mul_left_comm _ _ (S.reducedDen (x / p)),
    div_mul_cancel₀ _ (S.reducedDen_ne _), hi,
    S.split_second 1 x (x / p)]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Pin.Spectrum.dividedNumerator,
      kernel_scale S hp, Kurtosis.Spectrum.realMix,
      Kurtosis.Spectrum.lossMix, zero_mul, sub_zero,
      show (1 : ℕ) + 2 = 3 by decide] <;>
    field_simp; ring

theorem H_product (hp : p ≠ 0) (x : ℝ) :
    S.H p x * conj (1 - S.response (x / p)) =
      (⟨(1 - p) * (channelSpectrum S).realMix p x,
        -(channelSpectrum S).loss p x -
          (1 - p) * (channelSpectrum S).lossMix p x⟩ : ℂ) := by
  simpa only [Pin.Spectrum.H, div_neg, S.response_neg, map_sub,
    map_one, Kurtosis.Spectrum.realMix, Kurtosis.Spectrum.lossMix,
    Kurtosis.Spectrum.loss, Kurtosis.Spectrum.slice,
    Kurtosis.Spectrum.mix, Kurtosis.Spectrum.term,
    neg_sq, neg_mul, show (1:ℝ)-p = 1 + -p by ring] using
      G_product S (neg_ne_zero.mpr hp) x

theorem D_product (hp : p ≠ 0) (x : ℝ) :
    S.D p x * (2 * Rott.gapSq (S.response (x / p))) =
      (channelSpectrum S).lossMix p x := by
  have hm := S.modulusSq_pos (x / p)
  rw [Rott.gapSq, S.normSq_loss, Pin.Spectrum.D,
    Pin.Spectrum.dSlope, kernel_scale S hp]
  unfold Kurtosis.Spectrum.lossMix
  field_simp

theorem resistance_eq (hp : p ≠ 0) (x : ℝ) :
    (channelSpectrum S).resistance p x =
      Rott.r (S.response (x / p)) := by
  rw [Kurtosis.Spectrum.resistance, Rott.r, gap_eq S hp,
    ← loss_im S hp]

/-- The resistance has a different frequency factor from A, B, C and D. -/
theorem resistance_pin (hp : 0 < p) (hx : 0 < x) :
    (channelSpectrum S).resistance p x =
      S.damped 1 (x / p) / (2 * (x / p) * S.modulusSq (x / p)) := by
  have hy := div_pos hx hp
  have hm := S.modulusSq_pos (x / p)
  rw [resistance_eq S hp.ne', Rott.r, Rott.gapSq, S.normSq_loss]
  simp only [Pin.Spectrum.response, neg_neg]
  field_simp

theorem resistance_positive (hp : 0 < p) (hx : 0 < x) :
    0 < Rott.r (S.response (x / p)) := by
  rw [← resistance_eq S hp.ne']
  exact (channelSpectrum S).resistance_pos hp hx

private theorem channel_response (q : Kurtosis.Spectrum)
    (hp : 0 < p) (hx : 0 < x) :
    q.channel p x =
      Kurtosis.response p (q.loss 1 x) (q.loss p x)
        (q.lossMix p x) (q.realMix p x) (q.storage p x) (q.loss p x) := by
  simpa only [Kurtosis.Spectrum.wallNormalized, div_one,
    Kurtosis.Coeff.scale, one_mul] using
      q.channel_eq_wallNormalized (δ := fun _ => 1) hp hx zero_lt_one

/-- Equality of all four actual coefficients, with their factors of 1/2.
There is no restriction excluding the coincident resolvents. -/
theorem channel_eq (hp : 0 < p) (hx : 0 < x) :
    (channelSpectrum S).channel p x =
      (⟨S.A x, S.B p x, S.C p x, S.D p x⟩ : Kurtosis.Coeff) := by
  have hn := S.loss_ne_zero (x / p) (div_pos hx hp).ne'
  have hn' : conj (1 - S.response (x / p)) ≠ 0 := by
    intro h
    apply hn
    simpa using congrArg (fun z : ℂ => conj z) h
  have hg := (eq_div_iff hn).2 (G_product S hp.ne' x)
  have hh := (eq_div_iff hn').2 (H_product S hp.ne' x)
  rw [complement S hp.ne'] at hg hh
  have ha : (channelSpectrum S).loss 1 x = -(S.response x).im := by
    simpa only [div_one] using loss_im S one_ne_zero x
  have hd := (eq_div_iff
    (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (gap_pos S hp hx).ne')).2
      (D_product S hp.ne' x)
  rw [gap_eq S hp.ne'] at hd
  rw [channel_response _ hp hx]
  apply Kurtosis.Coeff.ext <;>
    simp only [Kurtosis.response, Pin.Spectrum.A, Pin.Spectrum.B,
      Pin.Spectrum.C, hg, hh, ha, hd, Complex.div_im,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
      ← pow_two, neg_sq]
  all_goals simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The reduced joint coefficients are the ordinates divided by x. -/
theorem reduced_eq (hp : 0 < p) (hx : 0 < x) :
    ((channelSpectrum S).joint p x).reduced p x =
      (⟨S.A x / x, S.B p x / x, S.C p x / x, S.D p x / x⟩ :
        Kurtosis.Coeff) := by
  have h := channel_eq S hp hx
  unfold Kurtosis.Spectrum.channel at h
  have unscale (q : Kurtosis.Coeff) : (q.scale x).scale x⁻¹ = q := by
    apply Kurtosis.Coeff.ext <;>
      simp only [Kurtosis.Coeff.scale] <;> field_simp
  have he := congrArg (fun q : Kurtosis.Coeff => q.scale x⁻¹) h
  rw [unscale] at he
  rw [he]
  apply Kurtosis.Coeff.ext <;>
    simp only [Kurtosis.Coeff.scale, div_eq_mul_inv] <;> ring

/-! ## Identification with Rott and its removable values -/

def element (p c x : ℝ) : Rott.Element :=
  ⟨S.A x, S.B p x, S.C p x, S.D p x,
    Rott.r (S.response (x / p)), Rott.Lambda p c⟩

def coefficients (E : Rott.Element) : Kurtosis.Coeff :=
  ⟨E.A, E.B, E.C, E.D⟩

theorem G_quotient (hp : 0 < p) (hx : 0 < x) (hne : p ≠ 1) :
    S.G p x = Rott.G p (S.response x) (S.response (x / p)) := by
  simpa only [Rott.G, Complex.ofReal_sub, Complex.ofReal_one] using
    S.G_formula p x hp.ne' hne hx.ne'

theorem H_quotient (hp : 0 < p) (hx : 0 < x) :
    S.H p x = Rott.H p (S.response x) (S.response (x / p)) := by
  simpa only [Rott.H, Complex.ofReal_add, Complex.ofReal_one] using
    S.H_formula p x hp hx.ne'

theorem ordinary_element (c : ℝ) (hp : 0 < p) (hx : 0 < x)
    (hne : p ≠ 1) :
    element S p c x =
      Rott.rott p c (S.response x) (S.response (x / p)) := by
  unfold element Rott.rott
  rw [Pin.Spectrum.B, Pin.Spectrum.C, G_quotient S hp hx hne,
    H_quotient S hp hx, S.D_formula p x hp hne hx.ne']; rfl

theorem all_coefficients (c : ℝ) (hp : 0 < p) (hx : 0 < x) :
    (channelSpectrum S).channel p x = coefficients (element S p c x) ∧
    (channelSpectrum S).resistance p x = (element S p c x).r ∧
    Rott.Lambda p c * (channelSpectrum S).resistance p x =
      (element S p c x).drag := by
  refine ⟨channel_eq S hp hx, resistance_eq S hp.ne' x, ?_⟩
  rw [resistance_eq S hp.ne']; rfl

/-- The raw quotients at p = 1 contain a zero denominator.
Their punctured limits give the continued element used here. -/
theorem continuation (c : ℝ) (hx : 0 < x) :
    Tendsto (fun p : ℝ => Rott.G p (S.response x) (S.response (x / p)))
      (𝓝[≠] (1 : ℝ)) (𝓝 (S.G 1 x)) ∧
    Kurtosis.Coeff.Approaches
      (fun p : ℝ => coefficients
        (Rott.rott p c (S.response x) (S.response (x / p))))
      (𝓝[≠] (1 : ℝ)) ((channelSpectrum S).channel 1 x) ∧
    Tendsto (fun p : ℝ => Rott.r (S.response (x / p)))
      (𝓝[≠] (1 : ℝ)) (𝓝 ((channelSpectrum S).resistance 1 x)) := by
  obtain ⟨hg, hd⟩ := S.removable_pr_one x hx.ne'
  have hg' :
      Tendsto (fun p : ℝ => Rott.G p (S.response x) (S.response (x / p)))
        (𝓝[≠] (1 : ℝ)) (𝓝 (S.G 1 x)) := by
    simpa only [Rott.G, Complex.ofReal_sub, Complex.ofReal_one] using hg
  have ht : Tendsto (fun p : ℝ => p) (𝓝[≠] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun _ : ℝ => x) (𝓝[≠] (1 : ℝ)) (𝓝 x) :=
    tendsto_const_nhds
  have hh :
      Tendsto (fun p : ℝ => Rott.H p (S.response x) (S.response (x / p)))
        (𝓝[≠] (1 : ℝ)) (𝓝 (S.H 1 x)) := by
    refine (S.G_tendsto ht.neg hu (neg_ne_zero.mpr one_ne_zero)).congr' ?_
    filter_upwards [ht.eventually (Ioi_mem_nhds zero_lt_one)] with p hp
    exact H_quotient S hp hx
  rw [channel_eq S zero_lt_one hx, resistance_eq S one_ne_zero]
  refine ⟨hg', ⟨tendsto_const_nhds, ?_, ?_, hd⟩, ?_⟩
  · exact ((Complex.continuous_im.tendsto _).comp hg').neg.div_const 2
  · exact ((Complex.continuous_im.tendsto _).comp hh).div_const 2
  · have hy := hu.div ht one_ne_zero
    have he (y : ℝ) : Rott.r (S.response y) =
        (y * S.damped 1 y) / (2 * (y ^ 2 * S.modulusSq y)) := by
      rw [Rott.r, Rott.gapSq, S.normSq_loss]
      simp [Pin.Spectrum.response]
    simp only [he]
    have hy0 : 0 < x / 1 := by simpa
    have hm := S.modulusSq_pos (x / 1)
    exact (hy.mul (S.damped_tendsto 1 hy)).div
      (((hy.pow 2).mul (S.modulusSq_tendsto hy)).const_mul 2)
      (by positivity)

/-! ## The derivative formulas at coincident frequencies -/

theorem response_derivative (hx : 0 < x) :
    HasDerivAt S.response (-S.dividedNumerator 1 x x) x := by
  have ht : Tendsto (fun y : ℝ => y) (𝓝[≠] x) (𝓝 x) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun y : ℝ => y / x) (𝓝[≠] x) (𝓝 1) := by
    simpa only [div_self hx.ne'] using ht.div_const x
  have hc := ((S.G_tendsto hq ht one_ne_zero).mul_const
    (S.reducedDen x)).neg
  have h1 : S.G 1 x * S.reducedDen x = S.dividedNumerator 1 x x := by
    rw [Pin.Spectrum.G, div_one, div_mul_cancel₀ _ (S.reducedDen_ne _)]
  rw [h1] at hc
  rw [hasDerivAt_iff_tendsto_slope]
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (Ioi_mem_nhds hx)]
    with y hne hy
  have hy0 : 0 < y := hy
  have hnx : y ≠ x := hne
  have hyx : y / x * x = y := div_mul_cancel₀ _ hx.ne'
  have hxy : y / (y / x) = x := by field_simp
  have hf := S.response_difference (y / x) x
  rw [hyx] at hf
  have hs : S.response y - S.response x =
      (y - x) • (-S.dividedNumerator (y / x) y x) := by
    rw [hf, Algebra.smul_def]
    change ((1 - ((y / x : ℝ) : ℂ)) * (x : ℂ)) *
        S.dividedNumerator (y / x) y x =
      ((y - x : ℝ) : ℂ) * (-S.dividedNumerator (y / x) y x)
    have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
    rw [Complex.ofReal_div, Complex.ofReal_sub]
    field_simp; ring
  change -(S.G (y / x) y * S.reducedDen x) =
    (y - x)⁻¹ • (S.response y - S.response x)
  rw [Pin.Spectrum.G, hxy, div_mul_cancel₀ _ (S.reducedDen_ne _),
    hs, inv_smul_smul₀ (sub_ne_zero.mpr hnx)]

theorem derivative_formulas (hx : 0 < x) :
    S.G 1 x = -(x : ℂ) * deriv S.response x / (1 - S.response x) ∧
    S.D 1 x = (x * (deriv S.response x).im - (S.response x).im) /
      (4 * Complex.normSq (1 - S.response x)) := by
  rw [(response_derivative S hx).deriv]
  constructor
  · have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
    rw [Pin.Spectrum.G, div_one, S.loss_factor, neg_mul_neg,
      mul_div_mul_left _ _ hx']
  · rw [S.D_at_one, S.normSq_loss]
    change x * S.kernel 3 x x / (2 * S.modulusSq x) =
      (x * (-(S.kernel 1 x x - x * x * S.kernel 3 x x)) -
        (-(x * S.damped 1 x))) / (4 * (x ^ 2 * S.modulusSq x))
    rw [S.split_first 1 x x]
    have hm := S.modulusSq_pos x
    field_simp; ring

/-! ## Direct summation of the momentum-coupled modal rates -/

private theorem sameSum {u v : ℕ → ℝ} {a b : ℝ}
    (h : HasSum u a) (he : ∀ n, u n = v n) (hs : a = b) :
    HasSum v b := by
  rw [← funext he, ← hs]
  exact h

private theorem slice_hasSum (q : Kurtosis.Spectrum)
    (k : ℕ) (hp : 0 < p) (x : ℝ) :
    HasSum (fun n => q.w n * q.t n ^ k / (p ^ 2 + (x * q.t n) ^ 2))
      (q.slice k p x) := by
  have h := (q.term_summable k hp x).hasSum.add
    ((q.term_summable (k + 2) hp x).hasSum.mul_left (x ^ 2))
  refine sameSum h ?_ (q.resolve_slices k hp x).1.symm
  intro n
  unfold Kurtosis.Spectrum.term
  rw [pow_add]
  field_simp

/-- A single pressure-gradient forcing f + ig drives every eigenmode.
The four sums are in the pressure normalization of Limits. -/
private theorem weighted_sums (q : Kurtosis.Spectrum)
    (hp : 0 < p) (x c f g : ℝ) :
    HasSum (fun n => q.w n * Limits.responseRe p f g (x * q.t n))
      (q.loss p x * f + q.storage p x * g) ∧
    HasSum (fun n => q.w n * Limits.responseIm p f g (x * q.t n))
      (q.loss p x * g - q.storage p x * f) ∧
    HasSum (fun n => q.w n * Limits.poleWork p f g c (x * q.t n))
      ((q.loss p x - (1 + p) * q.lossMix p x) * f +
        (1 + p) * q.realMix p x * g - q.loss 1 x -
        q.loss p x * (Rott.Lambda p c * (f ^ 2 + g ^ 2))) ∧
    HasSum (fun n => q.w n * Limits.poleDrive p f g (x * q.t n))
      ((q.loss p x + (1 - p) * q.lossMix p x) * f +
        (1 - p) * q.realMix p x * g +
        q.lossMix p x * (f ^ 2 + g ^ 2)) := by
  have hi := (slice_hasSum q 1 hp x).mul_left (p * x)
  have hR := (slice_hasSum q 2 hp x).mul_left (x ^ 2)
  have ha := (slice_hasSum q 1 zero_lt_one x).mul_left (1 * x)
  have hG := (q.term_summable 2 hp x).hasSum.mul_left (x ^ 2)
  have hT := (q.term_summable 3 hp x).hasSum.mul_left (x ^ 3)
  have hu := (hi.mul_right f).add (hR.mul_right g)
  have hv := (hi.mul_right g).sub (hR.mul_right f)
  have hw := ((((hi.sub (hT.mul_left (1 + p))).mul_right f).add
    ((hG.mul_left (1 + p)).mul_right g)).sub ha).sub
      (hi.mul_right (Rott.Lambda p c * (f ^ 2 + g ^ 2)))
  have hd := (((hi.add (hT.mul_left (1 - p))).mul_right f).add
    ((hG.mul_left (1 - p)).mul_right g)).add
      (hT.mul_right (f ^ 2 + g ^ 2))
  refine ⟨sameSum hu ?_ rfl, sameSum hv ?_ rfl,
    sameSum hw ?_ rfl, sameSum hd ?_ rfl⟩
  all_goals
    intro n
    simp only [Kurtosis.Spectrum.term, Limits.poleWork, Limits.poleDrive,
      Limits.drive, Limits.responseRe, Limits.responseIm,
      Rott.Lambda, one_pow, one_mul]
    field_simp
  all_goals ring

/-- The common forcing has been multiplied by −i before application
of the viscous complement. This is the normalized mean velocity. -/
def flow (p x f g : ℝ) : ℂ :=
  (1 - S.response (x / p)) * (⟨g, -f⟩ : ℂ)

theorem forcing_exists (hp : 0 < p) (hx : 0 < x) (z : ℂ) :
    ∃ f g : ℝ, z = flow S p x f g := by
  let u := z / (1 - S.response (x / p))
  have hn := S.loss_ne_zero (x / p) (div_pos hx hp).ne'
  refine ⟨-u.im, u.re, ?_⟩
  have hu : (⟨u.re, -(-u.im)⟩ : ℂ) = u := by
    apply Complex.ext <;> simp
  rw [flow, hu]
  exact (mul_div_cancel₀ z hn).symm

theorem flow_norm (p x f g : ℝ) :
    ‖flow S p x f g‖ ^ 2 =
      Rott.gapSq (S.response (x / p)) * (f ^ 2 + g ^ 2) := by
  rw [Complex.sq_norm, flow, map_mul]
  simp only [Rott.gapSq, Complex.normSq_apply]; ring

/-- Power and entropy drive per unit gas volume.
Multiplication by the gas area gives the rates per unit duct length. -/
def powerDensity (d : ChannelUnits.Data) (p c x : ℝ) (U : ℂ) : ℝ :=
  d.power U (S.G p x) (S.A x) (element S p c x).drag

def driveDensity (d : ChannelUnits.Data) (p x : ℝ) (U : ℂ) : ℝ :=
  d.drive U (S.H p x) (S.D p x)

/-- The two dimensional transfer expressions equal the modal sums.
The normalized velocity is d.z U = C g U / (area ω P).
The common pressure scale per volume is d.K = ω P² / (2C). -/
theorem modal_identification (d : ChannelUnits.Data)
    (hp : 0 < p) (hx : 0 < x) (c f g : ℝ) (U : ℂ)
    (hz : d.z U = flow S p x f g) :
    HasSum (fun n => S.weight n *
      Limits.responseRe p f g (x * S.tau n)) (d.z U).re ∧
    HasSum (fun n => S.weight n *
      Limits.responseIm p f g (x * S.tau n)) (d.z U).im ∧
    HasSum (fun n => S.weight n *
      Limits.poleWork p f g c (x * S.tau n))
      (powerDensity S d p c x U / d.K) ∧
    HasSum (fun n => S.weight n *
      Limits.poleDrive p f g (x * S.tau n))
      (driveDensity S d p x U / d.K) := by
  let q := channelSpectrum S
  obtain ⟨hu, hv, hw, hd⟩ := weighted_sums q hp x c f g
  obtain ⟨tw, td⟩ := d.transfer U (S.G p x) (S.H p x)
    (S.A x) (S.D p x) (element S p c x).drag
  have hg : (S.G p x * flow S p x f g).re =
      (q.loss p x - (1 + p) * q.lossMix p x) * f +
        (1 + p) * q.realMix p x * g := by
    rw [flow, ← mul_assoc, G_product S hp.ne']
    simp only [Complex.mul_re]; ring
  have hh : (S.H p x * conj (flow S p x f g)).re =
      (q.loss p x + (1 - p) * q.lossMix p x) * f +
        (1 - p) * q.realMix p x * g := by
    rw [flow, map_mul, ← mul_assoc, H_product S hp.ne']
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have ha : 2 * S.A x = q.loss 1 x := by
    change 2 * (-(S.response x).im / 2) = (channelSpectrum S).loss 1 x
    rw [loss_im S one_ne_zero, div_one]
    ring
  have hr : 2 * (element S p c x).drag * ‖flow S p x f g‖ ^ 2 =
      q.loss p x * (Rott.Lambda p c * (f ^ 2 + g ^ 2)) := by
    have hn := gap_pos S hp hx
    rw [flow_norm]
    change 2 * (Rott.Lambda p c * Rott.r (S.response (x / p))) *
        (Rott.gapSq (S.response (x / p)) * (f ^ 2 + g ^ 2)) =
      (channelSpectrum S).loss p x * (Rott.Lambda p c * (f ^ 2 + g ^ 2))
    rw [Rott.r, loss_im S hp.ne']
    field_simp
  have ht : 2 * S.D p x * ‖flow S p x f g‖ ^ 2 =
      q.lossMix p x * (f ^ 2 + g ^ 2) := by
    change _ = (channelSpectrum S).lossMix p x * _
    rw [flow_norm, ← D_product S hp.ne']
    ring
  unfold powerDensity driveDensity
  rw [tw, td, mul_div_cancel_left₀ _ d.K_pos.ne',
    mul_div_cancel_left₀ _ d.K_pos.ne', hz, hg, hh, ha, hr, ht]
  refine ⟨sameSum hu (fun _ => rfl) ?_,
    sameSum hv (fun _ => rfl) ?_, hw, hd⟩
  · rw [flow, complement S hp.ne', Complex.mul_re]
    dsimp only [q]
    ring
  · rw [flow, complement S hp.ne', Complex.mul_im]
    dsimp only [q]
    ring

/-! ## Recovering the two physical observables -/

def temperatureI (p f g t : ℝ) : ℝ :=
  Limits.temperatureIm t (Limits.responseRe p f g t)
    (Limits.responseIm p f g t)

def entropyPair (p f g t : ℝ) : ℝ :=
  let a := Limits.responseRe p f g t
  let b := Limits.responseIm p f g t
  a - a * Limits.temperatureRe t a b - b * Limits.temperatureIm t a b

theorem mode_equations (hp : 0 < p) (f g t : ℝ) :
    let a := Limits.responseRe p f g t
    let b := Limits.responseIm p f g t
    Limits.MomentumEquation p t f g a b ∧
    Limits.ThermalEquation t a b (Limits.temperatureRe t a b)
      (Limits.temperatureIm t a b) :=
  ⟨Limits.response_solves hp f g t, Limits.temperature_solves _ _ _⟩

private theorem work_split (hp : 0 < p) (c f g t : ℝ) :
    Limits.poleWork p f g c t =
      Limits.responseRe p f g t -
        Rott.Lambda p c *
          (f * Limits.responseRe p f g t + g * Limits.responseIm p f g t) -
        temperatureI p f g t := by
  unfold Limits.poleWork temperatureI Limits.temperatureIm
    Limits.responseRe Limits.responseIm Rott.Lambda
  field_simp; ring

/-- The physical entropy pairing is −g times the entropy heat flux.
The velocity unit is ωP/(Cg) and the fractional temperature unit is P/C.
Their product with Cg/2 gives precisely d.K. -/
theorem entropy_series (d : ChannelUnits.Data)
    (hp : 0 < p) (hx : 0 < x) (c f g : ℝ) (U : ℂ)
    (hz : d.z U = flow S p x f g) :
    HasSum (fun n =>
      (d.area * d.g * d.p / 2) * (d.ω * d.p / (d.C * d.g)) *
        (S.weight n * entropyPair p f g (x * S.tau n)))
      (d.area * driveDensity S d p x U) := by
  have h := (modal_identification S d hp hx c f g U hz).2.2.2
  have hunit :
      (d.area * d.g * d.p / 2) * (d.ω * d.p / (d.C * d.g)) =
        d.area * d.K := by
    have hc := d.Cpos
    have hg := d.gpos
    unfold ChannelUnits.Data.K
    field_simp
  have he (t : ℝ) : entropyPair p f g t = Limits.poleDrive p f g t :=
    Limits.drive_from_temperature t _ _
  refine sameSum (h.mul_left (d.area * d.K)) ?_ ?_
  · intro n
    rw [hunit, he]
  · have hk := d.K_pos
    field_simp

/-- Dimensional momentum forcing P′ = −Λ g P (f + ig). -/
def pressureSlope (d : ChannelUnits.Data) (p c f g : ℝ) : ℂ :=
  ⟨-(Rott.Lambda p c * d.g * d.p * f),
   -(Rott.Lambda p c * d.g * d.p * g)⟩

/-- At a section where the pressure reference is real, the real part of
averaged continuity is U′ᵣ = area ωP/C (mean a − mean Im θ).
The imaginary pressure-compressibility term drops out at this section.

The hypotheses below specify momentum forcing and averaged continuity.
The derivative of acoustic power is a conclusion. -/
theorem acoustic_derivative (d : ChannelUnits.Data)
    (hp : 0 < p) (hx : 0 < x) (c f g : ℝ)
    {P U : ℝ → ℂ} {y : ℝ} {V : ℂ}
    (hP : HasDerivAt P (pressureSlope d p c f g) y)
    (hU : HasDerivAt U V y)
    (href : P y = (d.p : ℂ))
    (hz : d.z (U y) = flow S p x f g)
    (hcont : V.re = d.area * (d.ω * d.p / d.C) *
      ((d.z (U y)).re -
        ∑' n, S.weight n * temperatureI p f g (x * S.tau n))) :
    HasDerivAt (fun t => (conj (P t) * U t).re / 2)
      (d.area * powerDensity S d p c x (U y)) y := by
  obtain ⟨ha, hb, hw, _⟩ :=
    modal_identification S d hp hx c f g (U y) hz
  have hj :
      HasSum (fun n => S.weight n * temperatureI p f g (x * S.tau n))
        ((d.z (U y)).re -
          Rott.Lambda p c * (f * (d.z (U y)).re + g * (d.z (U y)).im) -
          powerDensity S d p c x (U y) / d.K) := by
    have h := (ha.sub
      (((ha.mul_left f).add (hb.mul_left g)).mul_left (Rott.Lambda p c))).sub hw
    refine sameSum h ?_ rfl
    intro n
    rw [work_split hp]
    ring
  have hcP : HasDerivAt (fun t => conj (P t))
      (conj (pressureSlope d p c f g)) y :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hP
  have hreal : HasDerivAt (fun t => (conj (P t) * U t).re)
      (conj (pressureSlope d p c f g) * U y + conj (P y) * V).re y :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hcP.mul hU)
  have he :
      (conj (pressureSlope d p c f g) * U y + conj (P y) * V).re / 2 =
        d.area * powerDensity S d p c x (U y) := by
    have ha0 := d.areaPos
    have hw0 := d.ωpos
    have hp0 := d.ppos
    have hc0 := d.Cpos
    rw [href, Complex.add_re, Complex.mul_re, Complex.mul_re,
      hcont, hj.tsum_eq]
    simp only [pressureSlope, ChannelUnits.Data.z, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    unfold ChannelUnits.Data.scale ChannelUnits.Data.K
    field_simp; ring
  rw [← he]
  exact hreal.div_const 2

/-! ## Standing-wave normalization and the fixed-frequency optimum -/

/-- The gas invariant Λ = ρ ω²/(Cg²) gives both expressions for S.
Here C is ρ cₚ T₀ and the coupling coordinate satisfies c² = Λp. -/
theorem dimensional_scale (d : ChannelUnits.Data) (ρ c : ℝ)
    (hp : 0 < p) (hρ : 0 < ρ)
    (hc : c ^ 2 = p * (ρ * d.ω ^ 2 / (d.C * d.g ^ 2))) (U : ℂ) :
    Rott.Lambda p c = ρ * d.ω ^ 2 / (d.C * d.g ^ 2) ∧
    d.S U = d.area * (d.ω * ρ / Rott.Lambda p c) *
      (‖U‖ / d.area) ^ 2 := by
  have hL : Rott.Lambda p c = ρ * d.ω ^ 2 / (d.C * d.g ^ 2) := by
    rw [Rott.Lambda, hc, mul_div_cancel_left₀ _ hp.ne']
  refine ⟨hL, ?_⟩
  have hw := d.ωpos
  have hg := d.gpos
  have hC := d.Cpos
  have ha := d.areaPos
  rw [hL, ChannelUnits.Data.S]
  field_simp

/-- The amplitude v is positive. The signed impedance used in Kurtosis
is s/v. The Rott amplitude rates have a common multiplier 2K, while
the per-length impedance rates have the common multiplier S. -/
theorem standing_rates (d : ChannelUnits.Data)
    (hp : 0 < p) (hx : 0 < x) (c s : ℝ) (U : ℂ)
    (hs : s = 1 ∨ s = -1) (hu : U ≠ 0)
    (hr : U.re = 0) (hi : U.im = s * ‖U‖) :
    let E := element S p c x
    let q := channelSpectrum S
    let v := ‖d.z U‖
    let Z := d.ω * d.p / (d.C * d.g * (‖U‖ / d.area))
    0 < v ∧ 0 < d.S U ∧ Z = 1 / v ∧
    powerDensity S d p c x U = 2 * d.K * E.power s v ∧
    driveDensity S d p x U = 2 * d.K * E.drive s v ∧
    d.area * powerDensity S d p c x U / d.S U =
      (q.channel p x).work (Rott.Lambda p c * q.resistance p x) (s * Z) ∧
    d.area * driveDensity S d p x U / d.S U =
      (q.channel p x).drive (s * Z) := by
  intro E q v Z
  have hv0 : v = d.scale * ‖U‖ := by
    unfold v ChannelUnits.Data.z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos d.scale_pos]
  have hv : 0 < v := by
    rw [hv0]
    exact mul_pos d.scale_pos (norm_pos_iff.mpr hu)
  have hzR : (d.z U).re = 0 := by
    simp [ChannelUnits.Data.z, Complex.mul_re, hr]
  have hzI : (d.z U).im = s * v := by
    rw [hv0]
    simp [ChannelUnits.Data.z, Complex.mul_im, hi]; ring
  have hZ : Z = 1 / v := d.impedance U
  have hS : d.S U = 2 * d.area * d.K * v ^ 2 := d.pressure_scale U
  have hA := d.areaPos
  have hK := d.K_pos
  have hSpos : 0 < d.S U := by
    rw [hS]
    positivity
  obtain ⟨tw, td⟩ := d.transfer U (S.G p x) (S.H p x)
    (S.A x) (S.D p x) (element S p c x).drag
  have hw : powerDensity S d p c x U = 2 * d.K * E.power s v := by
    rw [powerDensity, tw, Complex.mul_re, hzR, hzI]
    simp only [E, Rott.Element.power, element, Pin.Spectrum.B, v]
    ring
  have hd : driveDensity S d p x U = 2 * d.K * E.drive s v := by
    rw [driveDensity, td, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, hzR, hzI]
    simp only [E, Rott.Element.drive, element, Pin.Spectrum.C, v]
    ring
  have cancelScale (w : ℝ) :
      d.area * (2 * d.K * (v ^ 2 * w)) / d.S U = w := by
    rw [hS]
    field_simp
  obtain ⟨hwv, hdv⟩ := E.impedance_to_amplitude s hv
  refine ⟨hv, hSpos, hZ, hw, hd, ?_, ?_⟩
  · rw [hw, hwv, cancelScale, hZ]
    dsimp only [q]
    rw [channel_eq S hp hx, resistance_eq S hp.ne']
    simp only [Kurtosis.Coeff.work, E, Rott.Element.drag, element]
    rcases hs with rfl | rfl <;> ring
  · rw [hd, hdv, cancelScale, hZ]
    dsimp only [q]
    rw [channel_eq S hp hx]
    simp only [Kurtosis.Coeff.drive, E, element]
    ring

/-- Finite-frequency identification of the efficiency in StandingWave.
The trace criterion supplies the strict discriminant through the actual
spectral moments. No sign hypothesis on B or C is required. -/
theorem finite_efficiency (hs : Standing.nonzeroTrace S)
    (hp : 0 < p) (hx : 0 < x) :
    (channelSpectrum S).eta p x =
      Impedance.best (S.A x) (S.B p x) (S.C p x) (S.D p x) ∧
    (S.B p x - S.C p x) ^ 2 < 4 * S.A x * S.D p x ∧
    0 < Rott.r (S.response (x / p)) := by
  have hm := Standing.channel_moments S hs
  have hv := (channelSpectrum S).channel_valid hm hp hx
  have he := (channelSpectrum S).eta_eq_peak hm hp hx
  rw [channel_eq S hp hx] at hv he
  exact ⟨he, hv.disc, resistance_positive S hp hx⟩

end Thermoviscous.TransferMatch
