-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Pin
public import Thermoviscous.PinRates
public import Thermoviscous.ChannelUnits
public import Thermoviscous.TransferMatch
public import Thermoviscous.Onset
@[expose] public section
noncomputable section
namespace Thermoviscous.DuctSharp

open Filter Topology Asymptotics TransferMatch
open PinRates (rightZero)
open Limits
open scoped ComplexConjugate

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-!
Theorem 3.2, local sharpness in a straight isothermal prismatic duct.

The analytical boundary is the Dirichlet resolution of the constant
function, with Parseval weights and positive spectral gap as encoded
by Pin.Spectrum. The spectrum stays fixed throughout the limit.

The model boundary is the transverse Rott system with averaged
continuity, real positive pressure reference and H4. TransferMatch
identifies the dimensional transfer laws with the forced modal sums,
entropy flux and local acoustic power derivative.

Here x = ω / α_th, p = Pr, and the frequency of mode n is x τₙ.
The logarithmic gradient varies proportionally to ω to hold c fixed.
Both signs use exactly one common complex momentum forcing at each x.

The result concerns local section data. No global axial boundary
conditions or closed-resonator eigenmode existence are assumed.
-/

private theorem x_pos : ∀ᶠ x in rightZero, 0 < x :=
  self_mem_nhdsWithin

private theorem x_limit :
    Tendsto (fun x : ℝ => x) rightZero (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-! ## The two actual dissipations -/

def heatMode (p f g t : ℝ) : ℝ :=
  let a := responseRe p f g t
  let b := responseIm p f g t
  (temperatureRe t a b ^ 2 + temperatureIm t a b ^ 2) / t

def shearMode (p c f g t : ℝ) : ℝ :=
  c ^ 2 * (responseRe p f g t ^ 2 + responseIm p f g t ^ 2) / t

private theorem mode_balance {t : ℝ} (ht : 0 < t) (p c f g : ℝ) :
    poleWork p f g c t =
      poleDrive p f g t - heatMode p f g t - shearMode p c f g t := by
  rw [poleWork_eq ht, Limits.modal_balance]
  simp only [poleDrive, Limits.loss, heatMode, shearMode,
    thermal_loss_from_temperature ht]
  ring

private theorem shear_zero (p f g t : ℝ) :
    shearMode p 0 f g t = 0 := by
  simp [shearMode]

/-- The entropy pairing is the skew pairing of temperature and velocity
divided by the modal frequency. Completing two squares keeps both
velocity components and allows either sign of the drive. -/
private theorem mode_line {t : ℝ} (ht : 0 < t) (p c f g r : ℝ) :
    2 * r * c * poleDrive p f g t ≤
      heatMode p f g t + r ^ 2 * shearMode p c f g t := by
  let a := responseRe p f g t
  let b := responseIm p f g t
  let u := temperatureRe t a b
  let v := temperatureIm t a b
  have he : t * poleDrive p f g t = a * v - b * u := by
    change t * Limits.drive t a b =
      a * temperatureIm t a b - b * temperatureRe t a b
    unfold Limits.drive temperatureIm temperatureRe
    ring
  apply le_of_mul_le_mul_left _ ht
  change t * (2 * r * c * poleDrive p f g t) ≤
    t * ((u ^ 2 + v ^ 2) / t + r ^ 2 * (c ^ 2 * (a ^ 2 + b ^ 2) / t))
  rw [mul_left_comm t (2 * r * c), he, mul_add,
    mul_div_cancel₀ _ ht.ne', mul_left_comm t (r ^ 2),
    mul_div_cancel₀ _ ht.ne']
  apply sub_nonneg.mp
  calc
    0 ≤ (u + r * c * b) ^ 2 + (v - r * c * a) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

private theorem changeSum {u v : ℕ → ℝ} {a : ℝ}
    (h : HasSum u a) (he : ∀ n, u n = v n) :
    HasSum v a := by
  rw [← funext he]
  exact h

section Finite

variable (S : Pin.Spectrum) (d : ChannelUnits.Data) {p c x : ℝ}

/-- The auxiliary zero-drag evaluation separates the two losses.
The following series identities identify each with its Dirichlet energy. -/
def thermal (p x : ℝ) (U : ℂ) : ℝ :=
  driveDensity S d p x U - powerDensity S d p 0 x U

def viscous (p c x : ℝ) (U : ℂ) : ℝ :=
  powerDensity S d p 0 x U - powerDensity S d p c x U

theorem balance (p c x : ℝ) (U : ℂ) :
    powerDensity S d p c x U =
      driveDensity S d p x U - thermal S d p x U -
        viscous S d p c x U := by
  unfold thermal viscous
  ring

theorem loss_sums (hp : 0 < p) (hx : 0 < x) (c f g : ℝ)
    (U : ℂ) (hz : d.z U = flow S p x f g) :
    HasSum (fun n => S.weight n * heatMode p f g (x * S.tau n))
      (thermal S d p x U / d.K) ∧
    HasSum (fun n => S.weight n * shearMode p c f g (x * S.tau n))
      (viscous S d p c x U / d.K) := by
  obtain ⟨_, _, hw, hq⟩ := modal_identification S d hp hx c f g U hz
  have h0 := (modal_identification S d hp hx 0 f g U hz).2.2.1
  simp only [thermal, viscous, sub_div]
  refine ⟨changeSum (hq.sub h0) ?_, changeSum (h0.sub hw) ?_⟩
  · intro n
    change S.weight n * poleDrive p f g (x * S.tau n) -
      S.weight n * poleWork p f g 0 (x * S.tau n) = _
    rw [mode_balance (mul_pos hx (S.tau_pos n)), shear_zero]
    ring
  · intro n
    change S.weight n * poleWork p f g 0 (x * S.tau n) -
      S.weight n * poleWork p f g c (x * S.tau n) = _
    rw [mode_balance (mul_pos hx (S.tau_pos n)),
      mode_balance (mul_pos hx (S.tau_pos n)), shear_zero]
    ring

private theorem quadratic_bound {a T V : ℝ} (hv : 0 ≤ V)
    (h : ∀ r : ℝ, 2 * r * a ≤ T + r ^ 2 * V) :
    a ^ 2 ≤ T * V := by
  rcases hv.eq_or_lt with h0 | hpos
  · subst V
    by_cases ha : a = 0
    · simp [ha]
    have hh := h ((T + 1) / (2 * a))
    have he : 2 * ((T + 1) / (2 * a)) * a = T + 1 := by
      field_simp
    rw [he, mul_zero, add_zero] at hh
    linarith only [hh]
  · have hh := h (a / V)
    have he : 2 * (a / V) * a = 2 * (a ^ 2 / V) := by ring
    have hf : (a / V) ^ 2 * V = a ^ 2 / V := by
      field_simp
    rw [he, hf] at hh
    exact (div_le_iff₀ hpos).mp (by linarith only [hh])

/-- Both drive inequalities and both local ceilings hold for the
finite-frequency transfer data, with no restriction on the flow phase. -/
theorem local_bounds (hp : 0 < p) (hx : 0 < x) (hc : 0 < c) (U : ℂ) :
    let T := thermal S d p x U
    let V := viscous S d p c x U
    let Q := driveDensity S d p x U
    let W := powerDensity S d p c x U
    |Q| ≤ Real.sqrt (T * V) / c ∧
    Real.sqrt (T * V) / c ≤ (T + V) / (2 * c) ∧
    (0 < W → 0 < Q ∧ W / Q ≤ 1 - 2 * c) ∧
    (Q < 0 → W < 0 ∧ (-Q) / (-W) ≤ 1 / (1 + 2 * c)) := by
  intro T V Q W
  obtain ⟨f, g, hz⟩ := forcing_exists S hp hx (d.z U)
  have hq := (modal_identification S d hp hx c f g U hz).2.2.2
  obtain ⟨ht, hv⟩ := loss_sums S d hp hx c f g U hz
  have hv0 : 0 ≤ V := by
    have hh : 0 ≤ V / d.K := by
      refine hasSum_le ?_ hasSum_zero hv
      intro n
      change 0 ≤ S.weight n * shearMode p c f g (x * S.tau n)
      have hn := S.weight_nonneg n
      have htn := mul_pos hx (S.tau_pos n)
      unfold shearMode
      positivity
    simpa only [zero_mul] using (le_div_iff₀ d.K_pos).mp hh
  have line (r : ℝ) : 2 * r * c * Q ≤ T + r ^ 2 * V := by
    have hl : 2 * r * c * (Q / d.K) ≤
        T / d.K + r ^ 2 * (V / d.K) := by
      refine hasSum_le ?_ (hq.mul_left (2 * r * c))
        (ht.add (hv.mul_left (r ^ 2)))
      intro n
      change 2 * r * c * (S.weight n * poleDrive p f g (x * S.tau n)) ≤
        S.weight n * heatMode p f g (x * S.tau n) +
        r ^ 2 * (S.weight n * shearMode p c f g (x * S.tau n))
      rw [mul_left_comm (2 * r * c) (S.weight n),
        mul_left_comm (r ^ 2) (S.weight n), ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (mode_line (mul_pos hx (S.tau_pos n)) p c f g r)
        (S.weight_nonneg n)
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
      div_le_div_iff₀ d.K_pos d.K_pos] at hl
    exact le_of_mul_le_mul_right hl d.K_pos
  have ht0 : 0 ≤ T := by simpa using line 0
  have hs : (c * Real.sqrt 1 * |Q|) ^ 2 ≤ T * V := by
    rw [Real.sqrt_one, mul_one, mul_pow, sq_abs, ← mul_pow]
    apply quadratic_bound hv0
    intro r
    rw [← mul_assoc (2 * r)]
    exact line r
  have hb : W ≤ Q - T - V := (balance S d p c x U).le
  have h := Onset.conclusions (τ := 1) hc le_rfl ht0 hv0 le_rfl hb hs
  simp only [Real.sqrt_one, mul_one] at h
  exact ⟨h.1, h.2.1, fun hw =>
    ⟨(h.2.2.1 hw).1, (h.2.2.1 hw).2.2⟩, h.2.2.2.2.1⟩

end Finite

/-! ## Low-frequency transfer coefficients -/

theorem G_limit (S : Pin.Spectrum) {q : ℝ} (hq : q ≠ 0) :
    Tendsto (S.G q) rightZero (𝓝 1) := by
  have he : S.dividedNumerator q 0 (0 / q) = S.reducedDen (0 / q) := by
    simp only [zero_div, Pin.Spectrum.dividedNumerator,
      Pin.Spectrum.reducedDen, mul_zero, zero_mul, sub_zero,
      S.kernel_zero, S.damped_zero]
  have h0 : S.G q 0 = 1 := by
    rw [Pin.Spectrum.G, he, div_self (S.reducedDen_ne _)]
  have h := S.G_tendsto (tendsto_const_nhds (x := q)) x_limit hq
  rw [h0] at h
  exact h

theorem coefficients (S : Pin.Spectrum) {p : ℝ} (hp : 0 < p) :
    Tendsto (S.G p) rightZero (𝓝 1) ∧
    Tendsto (S.H p) rightZero (𝓝 1) ∧
    Tendsto (fun x => S.A x / x) rightZero (𝓝 (S.moment 1 / 2)) ∧
    Tendsto (fun x => S.D p x / x) rightZero
      (𝓝 (S.moment 3 / (2 * S.moment 1 ^ 2))) ∧
    Tendsto (fun x => Rott.r (S.response (x / p)) * x)
      rightZero (𝓝 (p / (2 * S.moment 1))) := by
  obtain ⟨ha, _, _, hd⟩ := S.leading_coefficients p hp
  refine ⟨G_limit S hp.ne', G_limit S (neg_ne_zero.mpr hp.ne'),
    ha, hd, ?_⟩
  simpa only [PinRates.resistanceAt, div_one, one_mul] using
    PinRates.resistance_limit S hp one_pos

theorem D_order (S : Pin.Spectrum) {p : ℝ} (hp : 0 < p) :
    S.D p =O[rightZero] (fun x : ℝ => x) := by
  have h := (coefficients S hp).2.2.2.1
  refine IsBigO.of_bound (‖S.moment 3 / (2 * S.moment 1 ^ 2)‖ + 1) ?_
  filter_upwards [x_pos, (tendsto_order.1 h.norm).2 _ (lt_add_one _)]
    with x hx hb
  change ‖S.D p x / x‖ < _ at hb
  rw [norm_div] at hb
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hx.ne')).mp hb).le

/-! ## A fixed physical section and a consistent frequency path -/

/-- C = ρ₀ cₚ T₀, P is the positive pressure amplitude, and α is
thermal diffusivity. Area, perimeter and the entire Dirichlet spectrum
refer to the same fixed cross-section. -/
structure Duct where
  S : Pin.Spectrum
  area : ℝ
  perimeter : ℝ
  C : ℝ
  ρ : ℝ
  P : ℝ
  α : ℝ
  pr : ℝ
  c : ℝ
  ha : 0 < area
  hper : 0 < perimeter
  hC : 0 < C
  hρ : 0 < ρ
  hP : 0 < P
  hα : 0 < α
  hp : 0 < pr
  hc : 0 < c

namespace Duct

variable (B : Duct)

/-- The extension to x ≤ 0 only makes the positive dimensional data
total functions on ℝ. All physical evaluations have x > 0. -/
def freq (x : ℝ) : ℝ :=
  B.α * (if 0 < x then x else 1)

theorem freq_pos (x : ℝ) : 0 < B.freq x := by
  unfold freq
  split <;> exact mul_pos B.hα (by positivity)

def units (x : ℝ) : ChannelUnits.Data where
  C := B.C
  g := B.freq x * Real.sqrt (B.pr * B.ρ / B.C) / B.c
  ω := B.freq x
  area := B.area
  p := B.P
  Cpos := B.hC
  gpos := div_pos (mul_pos (B.freq_pos x)
    (Real.sqrt_pos.mpr (div_pos (mul_pos B.hp B.hρ) B.hC))) B.hc
  ωpos := B.freq_pos x
  areaPos := B.ha
  ppos := B.hP

theorem frequency {x : ℝ} (hx : 0 < x) :
    (B.units x).ω / B.α = x := by
  change B.freq x / B.α = x
  rw [freq, ite_eq_left hx, mul_div_cancel_left₀ _ B.hα.ne']

theorem coupling (x : ℝ) :
    B.c ^ 2 = B.pr * (B.ρ * (B.units x).ω ^ 2 /
      ((B.units x).C * (B.units x).g ^ 2)) := by
  change B.c ^ 2 = B.pr * (B.ρ * B.freq x ^ 2 /
    (B.C * (B.freq x * Real.sqrt (B.pr * B.ρ / B.C) / B.c) ^ 2))
  have hp := B.hp
  have hr := B.hρ
  have hC := B.hC
  have hc := B.hc
  have hw := B.freq_pos x
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem narrow :
    Tendsto (fun x => (B.area / B.perimeter) /
      Real.sqrt (2 * B.α / (B.units x).ω)) rightZero (𝓝 0) := by
  have h := (x_limit.div_const 2).sqrt.const_mul (B.area / B.perimeter)
  rw [zero_div, Real.sqrt_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [x_pos] with x hx
  have he : 2 * B.α / (B.units x).ω = 2 / x := by
    change 2 * B.α / B.freq x = 2 / x
    rw [freq, ite_eq_left hx]
    have ha := B.hα
    field_simp
  change B.area / B.perimeter * Real.sqrt (x / 2) =
    B.area / B.perimeter / Real.sqrt (2 * B.α / (B.units x).ω)
  rw [he, Real.sqrt_div hx.le,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
    div_div_eq_mul_div, mul_div_assoc]

/-! ## Exact traveling-wave realization -/

def slope (z : ℝ) : ℝ := B.S.moment 1 / z

def volume (z x : ℝ) : ℂ :=
  ((x * B.slope z : ℝ) : ℂ) / ((B.units x).scale : ℂ)

def workAt (x : ℝ) (U : ℂ) : ℝ :=
  powerDensity B.S (B.units x) B.pr B.c x U

def driveAt (x : ℝ) (U : ℂ) : ℝ :=
  driveDensity B.S (B.units x) B.pr x U

def W (z x : ℝ) : ℝ := B.workAt x (B.volume z x)
def Q (z x : ℝ) : ℝ := B.driveAt x (B.volume z x)

def T (z x : ℝ) : ℝ :=
  thermal B.S (B.units x) B.pr x (B.volume z x)

def V (z x : ℝ) : ℝ :=
  viscous B.S (B.units x) B.pr B.c x (B.volume z x)

theorem target (z x : ℝ) :
    (B.units x).z (B.volume z x) = ((x * B.slope z : ℝ) : ℂ) :=
  mul_div_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (B.units x).scale_pos.ne')

theorem slope_abs {z : ℝ} (hz : z ^ 2 = B.c ^ 2) :
    |B.slope z| = B.S.moment 1 / B.c := by
  have he : |z| = B.c := by
    have hh : |z| ^ 2 = B.c ^ 2 := (sq_abs z).trans hz
    exact (Real.sqrt_sq (abs_nonneg z)).symm.trans
      ((congrArg Real.sqrt hh).trans (Real.sqrt_sq B.hc.le))
  unfold slope
  rw [abs_div, abs_of_pos (B.S.moment_pos 1), he]

theorem impedance {z x : ℝ} (hz : z ^ 2 = B.c ^ 2) (hx : 0 < x) :
    let d := B.units x
    d.ω * d.p / (d.C * d.g * (‖B.volume z x‖ / d.area)) =
      B.c / (x * B.S.moment 1) := by
  intro d
  rw [d.impedance]
  change 1 / ‖(B.units x).z (B.volume z x)‖ = _
  rw [B.target, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos hx, B.slope_abs hz]
  have hc := B.hc
  have hm := B.S.moment_pos 1
  field_simp

/-- Traveling phase concerns the integrated velocity. Each mode solves
both projected equations for the same forcing f + ig. -/
def Traveling (x : ℝ) (U : ℂ) : Prop :=
  let d := B.units x
  (conj (d.p : ℂ) * U).im = 0 ∧
  ∃ f g : ℝ, d.z U = flow B.S B.pr x f g ∧
    (∀ n : ℕ,
      let t := x * B.S.tau n
      let a := responseRe B.pr f g t
      let b := responseIm B.pr f g t
      MomentumEquation B.pr t f g a b ∧
      ThermalEquation t a b (temperatureRe t a b) (temperatureIm t a b)) ∧
    HasSum (fun n => B.S.weight n * responseRe B.pr f g (x * B.S.tau n))
      (d.z U).re ∧
    HasSum (fun n => B.S.weight n * responseIm B.pr f g (x * B.S.tau n))
      (d.z U).im ∧
    HasSum (fun n => B.S.weight n * poleWork B.pr f g B.c (x * B.S.tau n))
      (B.workAt x U / d.K) ∧
    HasSum (fun n => B.S.weight n * poleDrive B.pr f g (x * B.S.tau n))
      (B.driveAt x U / d.K)

theorem realized (z : ℝ) {x : ℝ} (hx : 0 < x) :
    B.Traveling x (B.volume z x) := by
  unfold Traveling
  intro d
  obtain ⟨f, g, hf⟩ := forcing_exists B.S B.hp hx (d.z (B.volume z x))
  refine ⟨(d.phasing _).2.mpr ?_, f, g, hf, ?_,
    modal_identification B.S d B.hp hx B.c f g (B.volume z x) hf⟩
  · change ((B.units x).z (B.volume z x)).im = 0
    rw [B.target, Complex.ofReal_im]
  · intro n
    exact mode_equations B.hp f g (x * B.S.tau n)

/-! ## Cancel the common dimensional rate before taking the limit -/

def unitRate (x : ℝ) : ℝ := (B.units x).K * x

theorem unitRate_pos {x : ℝ} (hx : 0 < x) :
    0 < B.unitRate x :=
  mul_pos (B.units x).K_pos hx

private theorem scaled (z k : ℝ) {x : ℝ} (hx : 0 < x) :
    powerDensity B.S (B.units x) B.pr k x (B.volume z x) / B.unitRate x =
      (B.S.G B.pr x).re * B.slope z - 2 * (B.S.A x / x) -
        2 * Rott.Lambda B.pr k *
          (Rott.r (B.S.response (x / B.pr)) * x) * B.slope z ^ 2 ∧
    B.Q z x / B.unitRate x =
      (B.S.H B.pr x).re * B.slope z +
        2 * (B.S.D B.pr x / x * x ^ 2) * B.slope z ^ 2 := by
  obtain ⟨hw, hq⟩ := (B.units x).transfer (B.volume z x)
    (B.S.G B.pr x) (B.S.H B.pr x) (B.S.A x) (B.S.D B.pr x)
    (element B.S B.pr k x).drag
  have hk := (B.units x).K_pos.ne'
  unfold Q driveAt driveDensity unitRate powerDensity
  rw [hw, hq, B.target, mul_div_mul_left _ _ hk, mul_div_mul_left _ _ hk]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Rott.Element.drag, element, neg_zero, mul_zero,
    sub_zero, add_zero]
  constructor <;> field_simp

/-- For either matched sign the two losses have the same strictly
positive leading coefficient m₁. The drive coefficient is signed. -/
theorem rates {z : ℝ} (hz : z ^ 2 = B.c ^ 2) :
    Tendsto (fun x => B.W z x / B.unitRate x) rightZero
      (𝓝 (B.slope z - 2 * B.S.moment 1)) ∧
    Tendsto (fun x => B.Q z x / B.unitRate x) rightZero (𝓝 (B.slope z)) ∧
    Tendsto (fun x => B.T z x / B.unitRate x) rightZero
      (𝓝 (B.S.moment 1)) ∧
    Tendsto (fun x => B.V z x / B.unitRate x) rightZero
      (𝓝 (B.S.moment 1)) := by
  obtain ⟨hg, hh, ha, hd, hr⟩ := coefficients B.S B.hp
  have hgr := (Complex.continuous_re.tendsto _).comp hg
  have hhr := (Complex.continuous_re.tendsto _).comp hh
  have hw (k : ℝ) :
      Tendsto (fun x =>
        powerDensity B.S (B.units x) B.pr k x (B.volume z x) / B.unitRate x)
        rightZero (𝓝 (B.slope z - B.S.moment 1 -
          2 * Rott.Lambda B.pr k * (B.pr / (2 * B.S.moment 1)) *
            B.slope z ^ 2)) := by
    have h := ((hgr.mul_const (B.slope z)).sub (ha.const_mul 2)).sub
      ((hr.const_mul (2 * Rott.Lambda B.pr k)).mul_const (B.slope z ^ 2))
    rw [Complex.one_re, one_mul,
      show 2 * (B.S.moment 1 / 2) = B.S.moment 1 by ring] at h
    refine h.congr' ?_
    filter_upwards [x_pos] with x hx
    exact (B.scaled z k hx).1.symm
  have hq : Tendsto (fun x => B.Q z x / B.unitRate x)
      rightZero (𝓝 (B.slope z)) := by
    have h := (hhr.mul_const (B.slope z)).add
      (((hd.mul (x_limit.pow 2)).const_mul 2).mul_const (B.slope z ^ 2))
    simp only [Complex.one_re, one_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [x_pos] with x hx
    exact (B.scaled z B.c hx).2.symm
  have h0 := hw 0
  have hzero : Rott.Lambda B.pr 0 = 0 := by simp [Rott.Lambda]
  rw [hzero, mul_zero, zero_mul, zero_mul, sub_zero] at h0
  have hc := B.hc
  have hp := B.hp
  have hm := B.S.moment_pos 1
  have he : 2 * Rott.Lambda B.pr B.c *
      (B.pr / (2 * B.S.moment 1)) * B.slope z ^ 2 = B.S.moment 1 := by
    unfold Rott.Lambda slope
    rw [div_pow, hz]
    field_simp
  have hcoup := hw B.c
  rw [he, show B.slope z - B.S.moment 1 - B.S.moment 1 =
    B.slope z - 2 * B.S.moment 1 by ring] at hcoup
  have ht := hq.sub h0
  have hv := h0.sub hcoup
  rw [show B.slope z - (B.slope z - B.S.moment 1) =
    B.S.moment 1 by ring] at ht
  rw [show B.slope z - B.S.moment 1 -
    (B.slope z - 2 * B.S.moment 1) = B.S.moment 1 by ring] at hv
  refine ⟨hcoup, hq, ?_, ?_⟩
  · simpa only [T, thermal, Q, driveAt, sub_div] using ht
  · simpa only [V, viscous, sub_div] using hv

private theorem ratio {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Tendsto (fun x => f x / B.unitRate x) rightZero (𝓝 a))
    (hg : Tendsto (fun x => g x / B.unitRate x) rightZero (𝓝 b))
    (hb : b ≠ 0) :
    Tendsto (fun x => f x / g x) rightZero (𝓝 (a / b)) := by
  refine (hf.div hg hb).congr' ?_
  filter_upwards [x_pos] with x hx
  change f x / B.unitRate x / (g x / B.unitRate x) = f x / g x
  rw [div_div_div_cancel_right₀ (B.unitRate_pos hx).ne']

/-- Relative saturation of Cauchy–Schwarz and AM–GM separately. -/
theorem drive_sharp {z : ℝ} (hz : z ^ 2 = B.c ^ 2) :
    Tendsto (fun x => B.c * |B.Q z x| /
      Real.sqrt (B.T z x * B.V z x)) rightZero (𝓝 1) ∧
    Tendsto (fun x => 2 * Real.sqrt (B.T z x * B.V z x) /
      (B.T z x + B.V z x)) rightZero (𝓝 1) := by
  obtain ⟨_, hq, ht, hv⟩ := B.rates hz
  have hm := B.S.moment_pos 1
  have h₁ : Tendsto (fun x => B.c * |B.Q z x| / B.unitRate x)
      rightZero (𝓝 (B.S.moment 1)) := by
    have h := hq.norm.const_mul B.c
    rw [Real.norm_eq_abs, B.slope_abs hz, mul_div_cancel₀ _ B.hc.ne'] at h
    refine h.congr' ?_
    filter_upwards [x_pos] with x hx
    change B.c * ‖B.Q z x / B.unitRate x‖ = _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (B.unitRate_pos hx),
      mul_div_assoc]
  have h₂ : Tendsto (fun x => Real.sqrt (B.T z x * B.V z x) / B.unitRate x)
      rightZero (𝓝 (B.S.moment 1)) := by
    have h := (ht.mul hv).sqrt
    rw [← pow_two, Real.sqrt_sq hm.le] at h
    refine h.congr' ?_
    filter_upwards [x_pos, ht.eventually (Ioi_mem_nhds hm),
      hv.eventually (Ioi_mem_nhds hm)] with x hx ht' hv'
    have hs := B.unitRate_pos hx
    have ht0 : 0 < B.T z x := (div_pos_iff_of_pos_right hs).mp ht'
    have hv0 : 0 < B.V z x := (div_pos_iff_of_pos_right hs).mp hv'
    change Real.sqrt (B.T z x / B.unitRate x * (B.V z x / B.unitRate x)) = _
    rw [div_mul_div_comm, Real.sqrt_div (mul_nonneg ht0.le hv0.le),
      ← pow_two, Real.sqrt_sq hs.le]
  have h₃ : Tendsto (fun x => 2 * Real.sqrt (B.T z x * B.V z x) /
      B.unitRate x) rightZero (𝓝 (B.S.moment 1 + B.S.moment 1)) := by
    simpa only [two_mul, add_div] using h₂.add h₂
  have h₄ : Tendsto (fun x => (B.T z x + B.V z x) / B.unitRate x)
      rightZero (𝓝 (B.S.moment 1 + B.S.moment 1)) := by
    simpa only [add_div] using ht.add hv
  constructor
  · simpa only [div_self hm.ne'] using B.ratio h₁ h₂ hm.ne'
  · have hn := (add_pos hm hm).ne'
    simpa only [div_self hn] using B.ratio h₃ h₄ hn

/-! ## Admissibility and limiting local efficiencies -/

theorem engine (hu : B.c < 1 / 2) :
    (∀ᶠ x in rightZero, 0 < B.W B.c x ∧ 0 < B.Q B.c x) ∧
    Tendsto (fun x => B.W B.c x / B.Q B.c x)
      rightZero (𝓝 (1 - 2 * B.c)) := by
  obtain ⟨hw, hq, _, _⟩ := B.rates (z := B.c) rfl
  have hm := B.S.moment_pos 1
  have hc := B.hc
  have hq0 : 0 < B.slope B.c := div_pos hm hc
  have hw0 : 0 < B.slope B.c - 2 * B.S.moment 1 := by
    apply sub_pos.mpr
    unfold slope
    apply (lt_div_iff₀ hc).mpr
    have he : 2 * B.c < 1 := by linarith only [hu]
    linarith only [mul_lt_mul_of_pos_right he hm]
  have he : (B.slope B.c - 2 * B.S.moment 1) / B.slope B.c =
      1 - 2 * B.c := by
    apply (div_eq_iff hq0.ne').2
    unfold slope
    field_simp
  constructor
  · filter_upwards [x_pos, hw.eventually (Ioi_mem_nhds hw0),
      hq.eventually (Ioi_mem_nhds hq0)] with x hx hwx hqx
    have hs := B.unitRate_pos hx
    exact ⟨(div_pos_iff_of_pos_right hs).mp hwx,
      (div_pos_iff_of_pos_right hs).mp hqx⟩
  · rw [← he]
    exact B.ratio hw hq hq0.ne'

theorem refrigerator :
    (∀ᶠ x in rightZero, B.W (-B.c) x < 0 ∧ B.Q (-B.c) x < 0) ∧
    Tendsto (fun x => (-B.Q (-B.c) x) / (-B.W (-B.c) x))
      rightZero (𝓝 (1 / (1 + 2 * B.c))) := by
  obtain ⟨hw, hq, _, _⟩ := B.rates (z := -B.c) (neg_sq B.c)
  have hm := B.S.moment_pos 1
  have hc := B.hc
  have hq0 : B.slope (-B.c) < 0 :=
    div_neg_of_pos_of_neg hm (neg_lt_zero.mpr hc)
  have hw0 : B.slope (-B.c) - 2 * B.S.moment 1 < 0 := by
    linarith only [hq0, hm]
  have he : B.slope (-B.c) / (B.slope (-B.c) - 2 * B.S.moment 1) =
      1 / (1 + 2 * B.c) := by
    apply (div_eq_div_iff hw0.ne (by positivity)).2
    unfold slope
    field_simp
    ring
  constructor
  · filter_upwards [x_pos, hw.eventually (Iio_mem_nhds hw0),
      hq.eventually (Iio_mem_nhds hq0)] with x hx hwx hqx
    have hs := B.unitRate_pos hx
    constructor
    · simpa only [zero_mul] using (div_lt_iff₀ hs).mp hwx
    · simpa only [zero_mul] using (div_lt_iff₀ hs).mp hqx
  · simp only [neg_div_neg_eq]
    rw [← he]
    exact B.ratio hq hw hw0.ne

/-! ## Sharpness within every positive frequency window -/

theorem engine_sharp {ε : ℝ} (hε : 0 < ε) (hu : B.c < 1 / 2) :
    IsLUB {e : ℝ | ∃ (x : ℝ) (U : ℂ),
      0 < x ∧ x < ε ∧ B.Traveling x U ∧
      0 < B.workAt x U ∧ e = B.workAt x U / B.driveAt x U}
      (1 - 2 * B.c) := by
  constructor
  · rintro _ ⟨x, U, hx, _, _, hw, rfl⟩
    exact ((local_bounds B.S (B.units x) B.hp hx B.hc U).2.2.1 hw).2
  · intro b hb
    obtain ⟨hs, ht⟩ := B.engine hu
    apply le_of_tendsto ht
    filter_upwards [x_pos, x_limit.eventually (Iio_mem_nhds hε), hs]
      with x hx hεx h
    exact hb ⟨x, B.volume B.c x, hx, hεx, B.realized B.c hx, h.1, rfl⟩

theorem refrigerator_sharp {ε : ℝ} (hε : 0 < ε) :
    IsLUB {e : ℝ | ∃ (x : ℝ) (U : ℂ),
      0 < x ∧ x < ε ∧ B.Traveling x U ∧
      B.workAt x U < 0 ∧ B.driveAt x U < 0 ∧
      e = (-B.driveAt x U) / (-B.workAt x U)}
      (1 / (1 + 2 * B.c)) := by
  constructor
  · rintro _ ⟨x, U, hx, _, _, _, hq, rfl⟩
    exact ((local_bounds B.S (B.units x) B.hp hx B.hc U).2.2.2 hq).2
  · intro b hb
    obtain ⟨hs, ht⟩ := B.refrigerator
    apply le_of_tendsto ht
    filter_upwards [x_pos, x_limit.eventually (Iio_mem_nhds hε), hs]
      with x hx hεx h
    exact hb ⟨x, B.volume (-B.c) x, hx, hεx,
      B.realized (-B.c) hx, h.1, h.2, rfl⟩

end Duct

end Thermoviscous.DuctSharp
