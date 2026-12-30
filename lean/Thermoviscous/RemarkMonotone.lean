-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Multiscale
public import Thermoviscous.TransferMatch
public import Thermoviscous.PinRates
public import Thermoviscous.WindowEMP
public import Thermoviscous.SlitTaylor
public import Thermoviscous.LayerTail

@[expose] public section
noncomputable section
namespace Thermoviscous.RemarkMonotone

open Filter Set
open scoped Topology ComplexConjugate
open Standing (channelSpectrum)
open Kurtosis (Coeff boundaryValue)

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

/-!
## Remark 4.5

The frequency coordinate is x = ω / α_th. The dimensionless half-width
of a slit of physical half-width a is a √(x/2). The Prandtl number is p.

The analytical inputs are the classical Dirichlet resolution of the
constant forcing, its form-domain trace criterion, the scalar flat-wall
asymptotics where explicitly requested, and the identification of the
slit resolvent with the stated hyperbolic transfer function.

`Resolves` below spells out that last identification. For the bundle
it includes the stated parallel-channel area averaging equation.
It contains no moments, coefficient signs, efficiency bounds or limits.

The work, drive and optimization conventions are those of Kurtosis and
TransferMatch. In particular, the high-gradient limit follows optimization
at each positive frequency. EMP also involves a separate optimization
over the positive-work coupling window, as in WindowEMP.

The sampled monotonicity bands, decimal optima, empirical Prandtl
cutoffs and computed pin-density crossover are omitted. No inference
of global monotonicity from samples is made.
-/

abbrev rightZero : Filter ℝ := 𝓝[>] (0 : ℝ)

private theorem positive : ∀ᶠ x in rightZero, 0 < x :=
  self_mem_nhdsWithin

private theorem toZero :
    Tendsto (fun x : ℝ => x) rightZero (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem above_limit_precludes_antitone {f : ℝ → ℝ} {a b : ℝ}
    (h₀ : Tendsto f rightZero (𝓝 a))
    (hb : 0 < b) (he : a < f b) :
    ¬ AntitoneOn f (Ioi 0) := by
  intro h
  apply (not_le_of_gt he)
  refine ge_of_tendsto h₀ ?_
  filter_upwards [positive, toZero.eventually (Iio_mem_nhds hb)] with x hx hxb
  exact h hx hb (le_of_lt hxb)

/-! ## Real coordinates of the actual transfer quotients -/

private def u (z : ℂ) : ℝ := 1 - z.re
private def v (z : ℂ) : ℝ := -z.im

def data (S : Pin.Spectrum) (p x : ℝ) : Coeff :=
  ⟨S.A x, S.B p x, S.C p x, S.D p x⟩

private theorem identify (S : Pin.Spectrum)
    (hm : (channelSpectrum S).StrictMoments)
    {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    (data S p x).Valid ∧
      (channelSpectrum S).eta p x = (data S p x).peak := by
  have hv := (channelSpectrum S).channel_valid hm hp hx
  have he := (channelSpectrum S).eta_eq_peak hm hp hx
  rw [TransferMatch.channel_eq S hp hx] at hv he
  exact ⟨hv, he⟩

private theorem coordinates (S : Pin.Spectrum)
    {p x : ℝ} (hp : 0 < p) (hx : 0 < x) (hne : p ≠ 1) :
    let k := S.response x
    let n := S.response (x / p)
    S.B p x = (v k * u n - u k * v n) /
      (2 * (1 - p) * Rott.gapSq n) ∧
    S.C p x = -((v k * u n + u k * v n) /
      (2 * (1 + p) * Rott.gapSq n)) ∧
    S.D p x = (v k - p * v n) /
      (2 * (1 - p ^ 2) * Rott.gapSq n) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Pin.Spectrum.B, TransferMatch.G_quotient S hp hx hne,
      Rott.G, mul_comm ((1 - p : ℝ) : ℂ), ← div_div,
      Complex.div_ofReal_im, Complex.div_im]
    simp only [u, v, Rott.gapSq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      zero_sub, neg_mul_neg, div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [Pin.Spectrum.C, TransferMatch.H_quotient S hp hx,
      Rott.H, mul_comm ((1 + p : ℝ) : ℂ), ← div_div,
      Complex.div_ofReal_im, Complex.div_im]
    simp only [u, v, Rott.gapSq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im, zero_sub, neg_neg,
      neg_mul_neg, div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [S.D_formula p x hp hne hx.ne']
    simp only [v, Rott.gapSq, mul_neg, sub_neg_eq_add]

/-! ## Small positive Prandtl numbers at fixed positive frequency -/

private theorem viscous_vanishes (S : Pin.Spectrum) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun p => S.response (x / p)) rightZero (𝓝 0) := by
  let m : LayerTail.Modes :=
    ⟨S.weight, S.eigen, S.weight_nonneg, S.eigen_pos, S.mass⟩
  have ht : Tendsto (fun p : ℝ => x / p) rightZero atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have h := toZero.const_mul b
    rw [mul_zero] at h
    filter_upwards [positive, h.eventually (Iio_mem_nhds hx)] with p hp hb
    exact (le_div_iff₀ hp).mpr (le_of_lt hb)
  refine (m.response_limit.comp ht).congr' ?_
  filter_upwards with p
  change m.response (x / p) = S.response (x / p)
  rw [TransferMatch.response_tsum S, LayerTail.Modes.response]
  apply tsum_congr
  intro i
  simp only [LayerTail.Modes.term, m, Rott.pole,
    Complex.ofReal_mul, mul_div_assoc]

private theorem plug_coefficients (S : Pin.Spectrum)
    {x : ℝ} (hx : 0 < x) :
    Coeff.Approaches (fun p => data S p x) rightZero
      ⟨S.A x, S.A x, -S.A x, S.A x⟩ := by
  have hn := viscous_vanishes S hx
  have hu : Tendsto (fun p => u (S.response (x / p))) rightZero (𝓝 1) := by
    simpa only [u, Function.comp_def, Complex.zero_re, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((Complex.continuous_re.tendsto _).comp hn)
  have hv : Tendsto (fun p => v (S.response (x / p))) rightZero (𝓝 0) := by
    simpa only [v, Function.comp_def, Complex.zero_im, neg_zero] using
      ((Complex.continuous_im.tendsto _).comp hn).neg
  have hg : Tendsto (fun p => Rott.gapSq (S.response (x / p)))
      rightZero (𝓝 1) := by
    simpa only [Rott.gapSq_parts, u, v, neg_sq, one_pow,
      zero_pow (by decide : 2 ≠ 0), add_zero] using
      (hu.pow 2).add (hv.pow 2)
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) rightZero (𝓝 1) :=
    tendsto_const_nhds
  have hlt : ∀ᶠ p in rightZero, p < 1 :=
    toZero.eventually (Iio_mem_nhds zero_lt_one)
  let k := S.response x
  refine ⟨tendsto_const_nhds, ?_, ?_, ?_⟩
  · have h := ((hu.const_mul (v k)).sub (hv.const_mul (u k))).div
      (((h1.sub toZero).const_mul 2).mul hg) (by norm_num)
    simp only [mul_one, mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [positive, hlt] with p hp hp'
    exact (coordinates S hp hx hp'.ne).1.symm
  · have h := (((hu.const_mul (v k)).add (hv.const_mul (u k))).div
      (((h1.add toZero).const_mul 2).mul hg) (by norm_num)).neg
    simp only [mul_one, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [positive, hlt] with p hp hp'
    exact (coordinates S hp hx hp'.ne).2.1.symm
  · have h := ((tendsto_const_nhds (x := v k)).sub (toZero.mul hv)).div
      (((h1.sub (toZero.pow 2)).const_mul 2).mul hg) (by norm_num)
    simp only [mul_one, mul_zero, sub_zero,
      zero_pow (by decide : 2 ≠ 0)] at h
    refine h.congr' ?_
    filter_upwards [positive, hlt] with p hp hp'
    exact (coordinates S hp hx hp'.ne).2.2.symm

open WindowEMP (capValue curve zOpt kAt gainAt peakValue empValues)

private theorem cap_strict {k : ℝ} (hk : 1 < k) :
    capValue k < capValue 1 := by
  have hk' : 1 < 2 * k := by linarith
  obtain ⟨hz, hz'⟩ := WindowEMP.zOpt_mem hk'
  have hm := WindowEMP.curve_max hk' hz'.le
  rw [← hm.2.mpr rfl]
  refine lt_of_lt_of_le ?_
    (WindowEMP.curve_max (by norm_num : (1 : ℝ) < 2 * 1) hz'.le).1
  unfold curve
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  exact mul_lt_mul_of_pos_left (by linarith) (mul_pos hz (sub_pos.mpr hz'))

/-- The fixed-frequency high-gradient efficiency tends to one.
The limiting EMP is attained asymptotically by allowing the coupling
to vary with p. Both strict overshoots hold for finite positive p
sufficiently close to zero, with no claimed numerical cutoff. -/
theorem small_prandtl (S : Pin.Spectrum)
    (hs : Standing.nonzeroTrace S) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun p => (channelSpectrum S).eta p x) rightZero (𝓝 1) ∧
    Tendsto (fun p => sSup (empValues S p x)) rightZero
      (𝓝 (3 / 2 - Real.sqrt 2)) ∧
    (∀ᶠ p in rightZero, 0 < p ∧ 0 < S.B p x ∧ S.C p x < 0 ∧
      Moment.eta S.kurtosis < (channelSpectrum S).eta p x ∧
      capValue S.kurtosis < sSup (empValues S p x) ∧
      IsGreatest (empValues S p x) (peakValue S p x)) := by
  have hm := Standing.channel_moments S hs
  have hk := Standing.strict_kurtosis S hs
  have ha := S.A_pos x hx
  have hc := plug_coefficients S hx
  have hb : Tendsto (fun p => S.B p x) rightZero (𝓝 (S.A x)) := hc.B
  have hd : Tendsto (fun p => S.C p x) rightZero (𝓝 (-S.A x)) := hc.C
  have he : Tendsto (fun p => S.D p x) rightZero (𝓝 (S.A x)) := hc.D
  have hp := hc.tendsto_peak ha ha
  have hid : (⟨S.A x, S.A x, -S.A x, S.A x⟩ : Coeff).peak = 1 := by
    simp only [Coeff.peak, Coeff.root, pow_two, mul_neg, neg_div,
      div_self (mul_pos ha ha).ne']
    norm_num
  rw [hid] at hp
  have hη : Tendsto (fun p => (channelSpectrum S).eta p x)
      rightZero (𝓝 1) := by
    refine hp.congr' ?_
    filter_upwards [positive] with p hp'
    exact (identify S hm hp' hx).2.symm
  have hd' : Tendsto (fun p => |S.C p x|) rightZero (𝓝 (S.A x)) := by
    simpa only [abs_neg, abs_of_pos ha] using hd.abs
  have hK : Tendsto (fun p => kAt S p x) rightZero (𝓝 1) := by
    simpa only [Pi.div_def, kAt, div_self (mul_pos ha ha).ne'] using
      (he.const_mul (S.A x)).div (hb.mul hd') (mul_pos ha ha).ne'
  have hG : Tendsto (fun p => gainAt S p x) rightZero (𝓝 1) := by
    simpa only [Pi.div_def, gainAt, div_self ha.ne'] using hb.div hd' ha.ne'
  have hband : ∀ᶠ p in rightZero, WindowEMP.Band S p x := by
    filter_upwards [positive, hb.eventually (Ioi_mem_nhds ha),
      hd.eventually (Iio_mem_nhds (neg_neg_of_pos ha)),
      hK.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with p hpr hbp hcp hkp
    have hB : 0 < S.B p x := hbp
    have hK' : 1 / 2 < kAt S p x := hkp
    have hr := TransferMatch.resistance_positive S hpr hx
    refine ⟨hpr, hx, hB, hcp, by linarith only [hK'], ?_⟩
    unfold WindowEMP.widthSq
    positivity
  have ht : Continuous capValue := by
    unfold capValue zOpt
    fun_prop
  have hm' := hG.mul ((ht.tendsto 1).comp hK)
  rw [one_mul] at hm'
  have hemp : Tendsto (fun p => sSup (empValues S p x))
      rightZero (𝓝 (capValue 1)) := by
    refine hm'.congr' ?_
    filter_upwards [hband] with p h
    have hmax := h.best.2.2
    change peakValue S p x = sSup (empValues S p x)
    exact le_antisymm (le_csSup ⟨_, hmax.2⟩ hmax.1)
      (csSup_le ⟨_, hmax.1⟩ (fun _ h' => hmax.2 h'))
  refine ⟨hη, by simpa only [WindowEMP.capValue_one] using hemp, ?_⟩
  filter_upwards [hband,
    hη.eventually (Ioi_mem_nhds (Moment.subunit _ hk).2),
    hemp.eventually (Ioi_mem_nhds (cap_strict hk))] with p h h₁ h₂
  exact ⟨h.pr, h.bpos, h.cneg, h₁, h₂, h.best.2.2⟩

/-! ## The fixed-ratio air bundle

The geometrical half-widths in these spectral units are 3/20 and 300.
The dimensionless half-widths are therefore t times those numbers
at x = 2 t². The area fractions are 49/50 and 1/50.

The single-slit and bundle spectral resolutions are classical analytical
inputs. All three inverse moments are recovered from the transfer
equation and the proved slit Taylor expansion.
-/

def Resolves (S : Pin.Spectrum) (F : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → S.response (2 * t ^ 2) = F t

def bundle : ℝ → ℂ :=
  SlitEscape.mix (49 / 50) (1 / 50)
    (fun t => SlitEscape.slit 1 (3 / 20 * t))
    (fun t => SlitEscape.slit 1 (300 * t))

private theorem frequency_zero :
    Tendsto (fun t : ℝ => 2 * t ^ 2) rightZero rightZero := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (toZero.pow 2).const_mul 2
  · filter_upwards [positive] with t ht
    exact mul_pos (by norm_num) (pow_pos ht 2)

private theorem read_moments {S : Pin.Spectrum} {F : ℝ → ℂ}
    (h : Resolves S F) {a b c : ℝ}
    (hf : SlitEscape.Taylor F 1 a b c) :
    S.moment 1 = -b / 2 ∧ S.moment 2 = -a / 4 ∧
      S.moment 3 = c / 8 := by
  have ht := (tendsto_nhdsWithin_iff.mp frequency_zero).1
  have h₁ : -2 * S.moment 1 = b := by
    refine tendsto_nhds_unique
      ((S.damped_tendsto_moment 1 ht).const_mul (-2))
      (hf.shape.im.lim.congr' ?_)
    filter_upwards [positive] with t ht'
    rw [← h t ht']
    simp only [Pin.Spectrum.response]
    field_simp
  have h₂ : -4 * S.moment 2 = a := by
    refine tendsto_nhds_unique
      ((S.damped_tendsto_moment 2 ht).const_mul (-4))
      (hf.re.congr' ?_)
    filter_upwards [positive] with t ht'
    rw [← h t ht', show (S.response (2 * t ^ 2)).re - 1 =
      -((2 * t ^ 2) ^ 2 * S.damped 2 (2 * t ^ 2)) by
        linarith only [S.response_real_loss (2 * t ^ 2)]]
    field_simp
    ring
  have h₃ : 8 * S.moment 3 = c := by
    refine tendsto_nhds_unique
      ((S.damped_tendsto_moment 3 ht).const_mul 8)
      (hf.im.congr' ?_)
    filter_upwards [positive] with t ht'
    rw [← h t ht', ← h₁, S.moment_decomposition 1 (2 * t ^ 2)]
    simp only [Pin.Spectrum.response, show (1 : ℕ) + 2 = 3 by decide]
    field_simp
    ring
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem dilated_taylor (a : ℝ) (ha : 0 < a) :
    SlitEscape.Taylor (fun t => SlitEscape.slit 1 (a * t)) 1
      (-8 / 15 * a ^ 4) (-2 / 3 * a ^ 2) (136 / 315 * a ^ 6) := by
  have h := SlitTaylor.narrow_taylor (p := 1) one_pos
  have ht : Tendsto (fun t => a * t) rightZero rightZero := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using toZero.const_mul a
    · exact positive.mono fun _ h' => mul_pos ha h'
  constructor
  · have hl := (h.re.comp ht).mul_const (a ^ 4)
    norm_num only [one_pow, mul_one,neg_div] at hl ⊢
    refine hl.congr' ?_
    filter_upwards [positive] with t ht'
    simp only [Function.comp_def, SlitEscape.narrow]
    field_simp
  · have hl := (h.im.comp ht).mul_const (a ^ 6)
    norm_num only [one_pow, mul_one,neg_div] at hl ⊢
    refine hl.congr' ?_
    filter_upwards [positive] with t ht'
    simp only [Function.comp_def, SlitEscape.narrow]
    field_simp

theorem bundle_narrow {S : Pin.Spectrum} (hS : Resolves S bundle) :
    (channelSpectrum S).StrictMoments ∧
    85 / 84 < S.kurtosis ∧
    Moment.eta S.kurtosis < Moment.eta (85 / 84) ∧
    Moment.eta (85 / 84) < 81 / 100 := by
  have h := (dilated_taylor (3 / 20) (by norm_num)).combine
    (dilated_taylor 300 (by norm_num)) (49 / 50) (1 / 50)
  rw [show (49 / 50 : ℝ) * 1 + 1 / 50 * 1 = 1 by norm_num] at h
  obtain ⟨h₁, h₂, h₃⟩ := read_moments hS h
  have hk : (85 / 84 : ℝ) < S.kurtosis := by
    rw [Pin.Spectrum.kurtosis, h₁, h₂, h₃]
    norm_num
  have hk' : 1 < S.kurtosis := by linarith only [hk]
  have hm : (channelSpectrum S).StrictMoments := by
    change S.moment 2 ^ 2 < S.moment 1 * S.moment 3
    rw [h₁, h₂, h₃]
    norm_num
  have hplate : (1 : ℝ) < 85 / 84 := by norm_num
  obtain ⟨hp, hp'⟩ := Moment.subunit _ hplate
  refine ⟨hm, hk, (Multiscale.threshold hk' hp hp').mpr ?_,
    (Multiscale.threshold (b := 81/100) hplate (by norm_num) (by norm_num)).mpr ?_⟩
  · have ht : (1+Moment.eta (85/84))^2 / (4*Moment.eta (85/84)) = 85/84 := by
      have hid : 2*Real.sqrt (85/84)*(Real.sqrt (85/84)-Real.sqrt (85/84-1)) =
          1+Moment.eta (85/84) := by
        unfold Moment.eta
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 85/84),
          Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 85/84-1)]
      rw [← hid,mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
      change _ * Moment.eta (85/84) / _ = _
      field_simp
      ring
    rw [ht]
    exact hk
  · norm_num

/-! ## Finite-frequency slit estimates -/

/-- A bound on the fourth damped moment using only the third moment.
It follows termwise from y ≤ 1 + y² for y = xτ. -/
private theorem fourth_bound (P : Pin.Spectrum) (x : ℝ) :
    x * P.damped 4 x ≤ P.moment 3 := by
  refine hasSum_le ?_ ((P.hasSum_kernel 4 x 0).mul_left x) (P.hasSum_moment 3)
  intro i
  simp only [Pin.Spectrum.kernelTerm, Pin.Spectrum.momentTerm,
    zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, mul_one,
    ← mul_div_assoc]
  rw [div_le_iff₀ (by positivity)]
  have ht : 0 ≤ P.weight i * P.tau i ^ 3 :=
    mul_nonneg (P.weight_nonneg i) (pow_nonneg (P.tau_pos i).le 3)
  have hy : 0 ≤ 1 + (x * P.tau i) ^ 2 - x * P.tau i := by
    nlinarith [sq_nonneg (x * P.tau i - 1 / 2)]
  linarith only [mul_nonneg ht hy]

private theorem thin_bounds {P : Pin.Spectrum}
    (hP : Resolves P (SlitEscape.narrow 1)) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * (2 / 15 - x * (17 / 315)) ≤ u (P.response x) ∧
    u (P.response x) ≤ x ^ 2 * (2 / 15) ∧
    x * (1 / 3 - x ^ 2 * (17 / 315)) ≤ v (P.response x) ∧
    v (P.response x) ≤ x * (1 / 3) := by
  have hm := read_moments hP (SlitTaylor.narrow_taylor (p := 1) one_pos)
  have h₁ : P.moment 1 = 1 / 3 := by
    rw [hm.1]
    norm_num
  have h₂ : P.moment 2 = 2 / 15 := by
    rw [hm.2.1]
    norm_num
  have h₃ : P.moment 3 = 17 / 315 := by
    rw [hm.2.2]
    norm_num
  have hd := P.moment_decomposition 2 x
  change P.moment 2 = P.damped 2 x + x ^ 2 * P.damped 4 x at hd
  have h₄ := fourth_bound P x
  rw [h₂] at hd
  rw [h₃] at h₄
  have hl : 2 / 15 - x * (17 / 315) ≤ P.damped 2 x := by
    linarith only [hd, mul_le_mul_of_nonneg_left h₄ hx.le]
  have hi := P.damped_error 1 x
  change 0 ≤ P.moment 1 - P.damped 1 x ∧
    P.moment 1 - P.damped 1 x ≤ x ^ 2 * P.moment 3 at hi
  rw [h₁, h₃] at hi
  have hr : u (P.response x) = x ^ 2 * P.damped 2 x :=
    P.response_real_loss x
  have hv : v (P.response x) = x * P.damped 1 x := by
    simp only [v, Pin.Spectrum.response, neg_neg]
  rw [hr, hv]
  refine ⟨mul_le_mul_of_nonneg_left hl (sq_nonneg x),
    mul_le_mul_of_nonneg_left ((P.damped_le_moment 2 x).trans_eq h₂)
      (sq_nonneg x), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith only [hi.2]) hx.le
  · exact mul_le_mul_of_nonneg_left (by linarith only [hi.1]) hx.le

/-- The wide transfer is estimated directly on the physical complex ray.
The weak exponential bound exp(2r) ≥ 1 + 2r already suffices. -/
private theorem thick_bounds {r : ℝ} (hr : 300 ≤ r) (hr' : r ≤ 360) :
    0 ≤ (SlitEscape.slit 1 r).re ∧
    (SlitEscape.slit 1 r).re ≤ 9 / 5000 ∧
    13 / 10000 ≤ v (SlitEscape.slit 1 r) ∧
    v (SlitEscape.slit 1 r) ≤ 9 / 5000 := by
  let z : ℂ := (1 + Complex.I) * (r : ℂ)
  let w := Complex.exp (-2 * z)
  have hr₀ : 0 < r := by linarith
  have zr : z.re = r := by simp [z, Complex.mul_re]
  have zi : z.im = r := by simp [z, Complex.mul_im]
  have hz : 300 ≤ ‖z‖ := hr.trans (zr ▸ Complex.re_le_norm z)
  have hw : ‖w‖ ≤ 1 / 600 := by
    have he : (-2 * z).re = -(2 * r) := by
      norm_num [Complex.mul_re, zr, zi]
    dsimp only [w]
    rw [Complex.norm_exp, he, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [Real.add_one_le_exp (2 * r), hr])
  have hd : 1 / 2 ≤ ‖1 + w‖ := by
    have h := norm_sub_le (1 + w) w
    rw [show 1 + w - w = 1 by ring, norm_one] at h
    linarith only [h, hw]
  have hd₀ : 0 < ‖1 + w‖ := by linarith
  have hn := norm_pos_iff.mp hd₀
  have hrat : Complex.sinh z / Complex.cosh z = (1 - w) / (1 + w) := by
    have h₁ : Complex.exp (-z) * Complex.exp z = 1 := by
      rw [← Complex.exp_add, show -z + z = 0 by ring, Complex.exp_zero]
    have h₂ : Complex.exp (-z) * Complex.exp (-z) = w := by
      rw [← Complex.exp_add, show -z + -z = -2 * z by ring]
    change ((Complex.exp z - Complex.exp (-z)) / 2) /
      ((Complex.exp z + Complex.exp (-z)) / 2) = _
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0),
      ← mul_div_mul_left _ _ (Complex.exp_ne_zero (-z)),
      mul_sub, mul_add, h₁, h₂]
  have he : SlitEscape.slit 1 r = ((1 - w) / (1 + w)) / z := by
    simp only [SlitEscape.slit, Real.sqrt_one, div_one]
    change (Complex.sinh z / Complex.cosh z) / z = _
    rw [hrat]
  have err : ‖SlitEscape.slit 1 r - 1 / z‖ ≤ 1 / 20000 := by
    have hsub : (1 - w) / (1 + w) - 1 = -(w + w) / (1 + w) := by
      field_simp [hn]
      ring
    rw [he, ← sub_div, hsub, norm_div, norm_div, norm_neg,
      div_le_iff₀ (show 0 < ‖z‖ by linarith), div_le_iff₀ hd₀]
    have hp := mul_le_mul hz hd (by norm_num) (norm_nonneg z)
    linarith only [hp, norm_add_le w w, hw]
  have hrec : (1 / z).re = 1 / (2 * r) ∧
      (1 / z).im = -(1 / (2 * r)) := by
    constructor <;>
      simp only [Complex.div_re, Complex.div_im, Complex.normSq_apply,
        Complex.one_re, Complex.one_im, zr, zi,
        show r * r + r * r = 2 * r ^ 2 by ring] <;>
      field_simp <;> ring
  have er := abs_le.mp ((Complex.abs_re_le_norm _).trans err)
  have ei := abs_le.mp ((Complex.abs_im_le_norm _).trans err)
  rw [Complex.sub_re, hrec.1] at er
  rw [Complex.sub_im, hrec.2] at ei
  have lo : 1 / 720 ≤ 1 / (2 * r) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hi : 1 / (2 * r) ≤ 1 / 600 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold v
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem bundle_bounds {P S : Pin.Spectrum}
    (hP : Resolves P (SlitEscape.narrow 1)) (hS : Resolves S bundle)
    {t x : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 6 / 5) (hx : x = 2 * t ^ 2) :
    let y := 9 / 400 * x
    let k := S.response x
    1 / 50 + 49 / 50 * (y ^ 2 * (2 / 15 - y * (17 / 315))) -
      1 / 50 * (9 / 5000) ≤ u k ∧
    u k ≤ 1 / 50 + 49 / 50 * (y ^ 2 * (2 / 15)) ∧
    49 / 50 * (y * (1 / 3 - y ^ 2 * (17 / 315))) +
      1 / 50 * (13 / 10000) ≤ v k ∧
    v k ≤ 49 / 50 * (y * (1 / 3)) + 1 / 50 * (9 / 5000) := by
  dsimp only
  subst x
  have ht₀ : 0 < t := by linarith
  have ha : 0 < 3 / 20 * t := by positivity
  have hn := thin_bounds hP (x := 2 * (3 / 20 * t) ^ 2) (by positivity)
  rw [hP _ ha] at hn
  have hw := thick_bounds (r := 300 * t) (by linarith) (by linarith)
  rw [hS t ht₀]
  simp only [bundle, SlitEscape.mix, SlitEscape.narrow, u, v,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    at hn hw ⊢
  obtain ⟨n₁, n₂, n₃, n₄⟩ := hn
  obtain ⟨w₁, w₂, w₃, w₄⟩ := hw
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith only [n₁, n₂, n₃, n₄, w₁, w₂, w₃, w₄]

private theorem air_width :
    1 ≤ 1 / Real.sqrt (71 / 100) ∧
    1 / Real.sqrt (71 / 100) ≤ 6 / 5 ∧
    2 / (71 / 100) = 2 * (1 / Real.sqrt (71 / 100)) ^ 2 := by
  have hs := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 71 / 100)
  have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 71 / 100)
  refine ⟨(le_div_iff₀ hs).mpr ?_, (div_le_iff₀ hs).mpr ?_, ?_⟩
  · nlinarith only [hs, he]
  · nlinarith only [hs, he]
  · rw [div_pow, he]
    ring

/-- The two individual viscous complements have different phases.
The positive imaginary part of their cross product excludes collinearity.
No assertion of exactly pure local traveling-wave phasing is needed. -/
theorem phase_split {P : Pin.Spectrum}
    (hP : Resolves P (SlitEscape.narrow 1)) :
    let t := 1 / Real.sqrt (71 / 100)
    0 < ((1 - SlitEscape.slit 1 (3 / 20 * t)) *
      conj (1 - SlitEscape.slit 1 (300 * t))).im := by
  let t := 1 / Real.sqrt (71 / 100)
  obtain ⟨ht, ht', he⟩ := air_width
  have ht₀ : 0 < t := by dsimp [t]; positivity
  have ha : 0 < 3 / 20 * t := by positivity
  have hn := thin_bounds hP (x := 2 * (3 / 20 * t) ^ 2) (by positivity)
  rw [hP _ ha] at hn
  have hy : 2 * (3 / 20 * t) ^ 2 = 9 / 400 * (2 / (71 / 100)) := by
    rw [he]
    dsimp only [t]
    ring
  rw [hy] at hn
  have hw := thick_bounds (r := 300 * t)
    (by dsimp only [t]; linarith) (by dsimp only [t]; linarith)
  let a := SlitEscape.slit 1 (3 / 20 * t)
  let b := SlitEscape.slit 1 (300 * t)
  have ha₁ : u a ≤ 1 / 100 := by
    change u (SlitEscape.narrow 1 (3 / 20 * t)) ≤ 1 / 100
    linarith only [hn.2.1]
  have ha₂ : 1 / 100 ≤ v a := by
    change 1 / 100 ≤ v (SlitEscape.narrow 1 (3 / 20 * t))
    linarith only [hn.2.2.1]
  have hb₁ : 9 / 10 ≤ u b := by
    unfold u b
    linarith only [hw.2.1]
  have hb₂ : 0 ≤ v b := by
    exact le_trans (by norm_num) hw.2.2.1
  have hb₃ : v b ≤ 1 / 100 := by
    exact hw.2.2.2.trans (by norm_num)
  have h₁ := mul_le_mul ha₂ hb₁ (by norm_num) (by linarith)
  have h₂ := mul_le_mul ha₁ hb₃ hb₂ (by norm_num)
  change 0 < ((1 - a) * conj (1 - b)).im
  have hid : ((1 - a) * conj (1 - b)).im = v a * u b - u a * v b := by
    simp only [u, v, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [hid]
  linarith only [h₁, h₂]

/-- Rational bounds at the two actual resolvent frequencies. -/
private theorem air_box {P S : Pin.Spectrum}
    (hP : Resolves P (SlitEscape.narrow 1)) (hS : Resolves S bundle) :
    2020 / 100000 ≤ u (S.response 2) ∧
    v (S.response 2) ≤ 1474 / 100000 ∧
    u (S.response (2 / (71 / 100))) ≤ 2053 / 100000 ∧
    2071 / 100000 ≤ v (S.response (2 / (71 / 100))) ∧
    v (S.response (2 / (71 / 100))) ≤ 2075 / 100000 := by
  have hk := bundle_bounds hP hS (t := 1) (x := 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ht, ht', he⟩ := air_width
  have hn := bundle_bounds hP hS ht ht' he
  dsimp only at hk hn
  exact ⟨by linarith only [hk.1], by linarith only [hk.2.2.2],
    by linarith only [hn.2.1], by linarith only [hn.2.2.1],
    by linarith only [hn.2.2.2]⟩

/-! ## A signed-impedance witness at t = 1 -/

/-- Evaluating the trial impedance -2 suffices. The comparison with
the high-gradient optimum uses the proved positive-drive bound.
The common positive denominator is retained until the last inequality. -/
theorem air_trial {P S : Pin.Spectrum}
    (hP : Resolves P (SlitEscape.narrow 1)) (hS : Resolves S bundle) :
    S.B (71 / 100) 2 < 0 ∧ S.C (71 / 100) 2 < 0 ∧
    (data S (71 / 100) 2).engine 0 (-2) ∧
    81 / 100 < (channelSpectrum S).eta (71 / 100) 2 := by
  have hp : (0 : ℝ) < 71 / 100 := by norm_num
  have hx : (0 : ℝ) < 2 := by norm_num
  have hm := (bundle_narrow hS).1
  obtain ⟨hvalid, hpeak⟩ := identify S hm hp hx
  obtain ⟨hu, hv, hU, hV, hV'⟩ := air_box hP hS
  obtain ⟨hb, hc, hd⟩ := coordinates S hp hx (by norm_num)
  let k := S.response 2
  let n := S.response (2 / (71 / 100))
  have hg : 0 < Rott.gapSq n := TransferMatch.gap_pos S hp hx
  have hv₀ : 0 < v k := by
    have h := S.A_pos 2 hx
    change 0 < v k / 2 at h
    linarith
  have hU₀ : 0 ≤ u n := by
    change 0 ≤ 1 - (S.response (2 / (71 / 100))).re
    rw [S.response_real_loss]
    exact mul_nonneg (sq_nonneg _) (S.damped_pos 2 _).le
  have hV₀ : 0 < v n := lt_of_lt_of_le (by norm_num) hV
  have hu₀ : 0 < u k := lt_of_lt_of_le (by norm_num) hu
  have hl : (2020 / 100000 : ℝ) * (2071 / 100000) ≤ u k * v n :=
    mul_le_mul hu hV (by norm_num) hu₀.le
  have hh : v k * u n ≤ (1474 / 100000 : ℝ) * (2053 / 100000) :=
    mul_le_mul hv hU hU₀ (by norm_num)
  have hgap : Rott.gapSq n = u n ^ 2 + v n ^ 2 := by
    simp only [Rott.gapSq_parts, u, v, neg_sq]
  have hg' : v k * Rott.gapSq n ≤
      1474 / 100000 * ((2053 / 100000) ^ 2 + (2075 / 100000) ^ 2) := by
    rw [hgap]
    exact mul_le_mul hv
      (add_le_add (pow_le_pow_left₀ hU₀ hU 2)
        (pow_le_pow_left₀ hV₀.le hV' 2))
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
  have hB : S.B (71 / 100) 2 < 0 := by
    rw [hb]
    exact div_neg_of_neg_of_pos (show v k*u n-u k*v n < 0 by linarith only [hl, hh])
      (mul_pos (by norm_num) hg)
  have hC : S.C (71 / 100) 2 < 0 := by
    rw [hc]
    exact neg_neg_of_pos (div_pos
      (add_pos_of_nonneg_of_pos (mul_nonneg hv₀.le hU₀) (mul_pos hu₀ hV₀))
      (mul_pos (by norm_num) hg))
  have eb : S.B (71 / 100) 2 * (2 * (1 - 71 / 100) * Rott.gapSq n) =
      v k * u n - u k * v n :=
    (eq_div_iff (mul_ne_zero (by norm_num) hg.ne')).mp hb
  have ec : -S.C (71 / 100) 2 * (2 * (1 + 71 / 100) * Rott.gapSq n) =
      v k * u n + u k * v n := by
    rw [hc, neg_neg]
    exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hg.ne')
  have ed : S.D (71 / 100) 2 *
      (2 * (1 - (71 / 100) ^ 2) * Rott.gapSq n) =
      v k - 71 / 100 * v n :=
    (eq_div_iff (mul_ne_zero (by norm_num) hg.ne')).mp hd
  let q := data S (71 / 100) 2
  have hdrive : 0 < q.drive (-2) := by
    change 0 < S.C (71 / 100) 2 * (-2) + S.D (71 / 100) 2
    linarith only [hC, S.D_pos (71/100) 2 hx]
  have htrial : 81 / 100 * q.drive (-2) < q.work 0 (-2) := by
    change 81 / 100 * (S.C (71 / 100) 2 * (-2) + S.D (71 / 100) 2) <
      S.B (71 / 100) 2 * (-2) - v k / 2 * (-2) ^ 2 - 0
    by_contra! h
    have hh' := mul_le_mul_of_nonneg_right h hg.le
    have hvk : v k ≤ 1474/100000 := hv
    have hvn : 2071/100000 ≤ v n := hV
    linarith only [hh', eb, ec, ed, hl, hh, hg', hvk, hvn]
  have hwork : 0 < q.work 0 (-2) :=
    lt_trans (mul_pos (by norm_num) hdrive) htrial
  refine ⟨hB, hC, ⟨by norm_num, hwork, hdrive⟩, ?_⟩
  rw [hpeak]
  exact lt_of_lt_of_le ((lt_div_iff₀ hdrive).mpr htrial)
    (hvalid.efficiency_le_peak (le_refl 0) hdrive)

/-! ## The branch crossing and failure of both monotonicities -/

private theorem crossing (S : Pin.Spectrum)
    (hm : (channelSpectrum S).StrictMoments)
    {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (hB : S.B p b < 0) :
    ∃ z ∈ Ioo 0 b, S.B p z = 0 ∧ (channelSpectrum S).eta p z = 0 := by
  have cg : Continuous (S.G p) := by
    refine continuous_iff_continuousAt.mpr ?_
    intro x
    have hid : Tendsto (fun y : ℝ => y) (𝓝 x) (𝓝 x) := tendsto_id
    exact S.G_tendsto (tendsto_const_nhds (x := p)) hid hp.ne'
  have cb : Continuous (S.B p) := by
    exact (Complex.continuous_im.comp cg).neg.div_const 2
  have hsmall : ∀ᶠ x in rightZero, 0 < x ∧ x < b ∧ 0 < S.B p x := by
    filter_upwards [positive, toZero.eventually (Iio_mem_nhds hb),
      S.eventually_standard_branch p hp] with x hx hxb hbc
    exact ⟨hx, hxb, hbc.1⟩
  obtain ⟨a, ha, hab, hBa⟩ := hsmall.exists
  have hmem : (0 : ℝ) ∈ Icc (S.B p b) (S.B p a) := ⟨hB.le, hBa.le⟩
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hab.le cb.continuousOn hmem
  have hz₀ := ha.trans_le hz.1
  have hzb : z < b := by
    refine lt_of_le_of_ne hz.2 ?_
    intro h
    rw [h] at he
    exact hB.ne he
  refine ⟨z, ⟨hz₀, hzb⟩, he, ?_⟩
  rw [(identify S hm hp hz₀).2]
  simp only [data, Coeff.peak, he, zero_pow (by decide : 2 ≠ 0), zero_div]

/-- The actual finite-frequency counterexample in air.

At x = 2 the dimensionless widths are exactly 3/20 and 300.
At x = 2t² they scale together. The low-frequency branch is positive,
an intervening frequency has empty positive-work domain, and the
reversed branch has a peak strictly above the narrow limit.

The flat-wall asymptotic is unnecessary for this counterexample. -/
theorem two_slit_counterexample {P S : Pin.Spectrum}
    (hP : Resolves P (SlitEscape.narrow 1)) (hS : Resolves S bundle) :
    let p : ℝ := 71 / 100
    let f := (channelSpectrum S).eta p
    let e := Moment.eta S.kurtosis
    Tendsto (fun t : ℝ => f (2 * t ^ 2)) rightZero (𝓝 e) ∧
    (∀ᶠ t in rightZero, 0 < S.B p (2 * t ^ 2) ∧ S.C p (2 * t ^ 2) < 0) ∧
    e < 81 / 100 ∧ 81 / 100 < f 2 ∧ f 2 < 1 ∧
    S.B p 2 < 0 ∧ S.C p 2 < 0 ∧
    (∃ z ∈ Ioo 0 2, S.B p z = 0 ∧ f z = 0) ∧
    ¬ AntitoneOn f (Ioi 0) ∧ ¬ MonotoneOn f (Ioi 0) := by
  dsimp only
  have hp : (0 : ℝ) < 71 / 100 := by norm_num
  have hx : (0 : ℝ) < 2 := by norm_num
  obtain ⟨hm, hk, he, he'⟩ := bundle_narrow hS
  obtain ⟨hb, hc, _, hpeak⟩ := air_trial hP hS
  have h₀ : Tendsto ((channelSpectrum S).eta (71 / 100))
      rightZero (𝓝 (Moment.eta S.kurtosis)) :=
    (channelSpectrum S).tendsto_narrow hm hp
  have hlow := he.trans he'
  have hcross := crossing S hm hp hx hb
  refine ⟨h₀.comp frequency_zero,
    frequency_zero.eventually (S.eventually_standard_branch _ hp),
    hlow, hpeak, (channelSpectrum S).eta_lt_one hm hp hx,
    hb, hc, hcross,
    above_limit_precludes_antitone h₀ hx (hlow.trans hpeak), ?_⟩
  intro hmono
  obtain ⟨z, hz, _, hzero⟩ := hcross
  have hle : Moment.eta S.kurtosis ≤ (channelSpectrum S).eta (71 / 100) z := by
    refine le_of_tendsto h₀ ?_
    filter_upwards [positive, toZero.eventually (Iio_mem_nhds hz.1)]
      with x hx' hxz
    exact hmono hx' hz.1 (le_of_lt hxz)
  have hpos := (Moment.subunit S.kurtosis (by linarith only [hk])).1
  linarith only [hle, hzero, hpos]

/-! ## Sparse pins

The implication from concentration alone needs neither a gap estimate
nor a rate of convergence of the ground-state eigenfunction. Strict
one-sided convergence additionally uses the Dirichlet trace obstruction.

`PinRates.SmallHole.weight_limit` supplies the concentration hypothesis
from the classical rescaled eigenfunction convergence and the exact
circular-hole area normalization.
-/

theorem concentration {ι : Type*} {l : Filter ι}
    (F : ι → Pin.Spectrum)
    (hw : Tendsto (fun i => (F i).weight 0) l (𝓝 1))
    (hs : ∀ᶠ i in l, Standing.nonzeroTrace (F i))
    {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    Tendsto (fun i => (F i).kurtosis) l (𝓝[>] (1 : ℝ)) ∧
    Tendsto (fun i => PinRates.optimizedNarrow (F i) p α)
      l (𝓝[<] (1 : ℝ)) ∧
    (∀ᶠ i in l,
      Moment.eta (85 / 84) < PinRates.optimizedNarrow (F i) p α ∧
      PinRates.optimizedNarrow (F i) p α < 1) := by
  have hK : Tendsto (fun i => (F i).kurtosis) l (𝓝[>] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Pin.pin_kurtosis_limit F hw, ?_⟩
    filter_upwards [hs] with i hi
    exact Standing.strict_kurtosis (F i) hi
  have he : Tendsto (fun i => PinRates.optimizedNarrow (F i) p α)
      l (𝓝 1) := by
    refine (Pin.pin_efficiency_limit F hw).congr' ?_
    filter_upwards [hs] with i hi
    exact (PinRates.optimizedNarrow_eq (F i) hi hp hα).symm
  have hu : ∀ᶠ i in l, PinRates.optimizedNarrow (F i) p α < 1 := by
    filter_upwards [hs] with i hi
    rw [PinRates.optimizedNarrow_eq (F i) hi hp hα]
    exact (Moment.subunit _ (Standing.strict_kurtosis (F i) hi)).2
  have hl := (Moment.subunit (85 / 84) (by norm_num)).2
  exact ⟨hK, tendsto_nhdsWithin_iff.mpr ⟨he, hu⟩,
    (he.eventually (Ioi_mem_nhds hl)).and hu⟩

theorem sparse_square_pins {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ι → Pin.Spectrum} {r L : ι → ℝ} {c₀ : ℝ}
    {l : Filter ι} {w : E} {φ : ι → E}
    (h : PinRates.SmallHole F r L c₀ l w φ)
    (hs : ∀ᶠ i in l, Standing.nonzeroTrace (F i))
    {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    Tendsto (fun i => (F i).weight 0) l (𝓝 1) ∧
    Tendsto (fun i => (F i).kurtosis) l (𝓝[>] (1 : ℝ)) ∧
    Tendsto (fun i => PinRates.optimizedNarrow (F i) p α)
      l (𝓝[<] (1 : ℝ)) ∧
    (∀ᶠ i in l,
      Moment.eta (85 / 84) < PinRates.optimizedNarrow (F i) p α ∧
      PinRates.optimizedNarrow (F i) p α < 1) :=
  ⟨h.weight_limit, concentration F h.weight_limit hs hp hα⟩

/-!
The pin statement concerns the iterated optimized narrow-pore limit.
It proves eventual superiority to the plate narrow limit along a
concentrating family, without claiming monotonicity in the hole radius
or identifying a finite porosity at which the ordering changes.

The spectral argument uses no convex-surface viscous area-ratio law.
A quantitative separation of contributions in a finite-gradient
experiment would require an additional physical model.
-/

end Thermoviscous.RemarkMonotone
