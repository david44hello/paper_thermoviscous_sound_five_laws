-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.TunedDuct
public import Thermoviscous.PhysicalModes
public import Thermoviscous.PinRates
@[expose] public section
noncomputable section
namespace Thermoviscous.TuningUnits

open Filter Topology PhysicalModes Limits TransferMatch
open Limits.Wave (hybrid)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

/-!
Dimensional realization of the sharpness constructions in 4.1 and 5.1.

The analytical inputs are the Dirichlet spectral resolution and Parseval
normalization represented by Pin.Spectrum, the usual planar change of
variables under a homothety, and the classical small-hole inputs in
PinRates.SmallHole for the circular-pin specialization.

The physical model is the frozen ideal gas, the reduced isothermal Rott
channel equations, and the axial conduction law per unit gas volume.
The transfer identities used below are proved in TransferMatch.

The construction works on dimensional spectral data. Geometric
realization of the original spectra by Dirichlet domains is an analytical
input. The construction makes no assertion about closed resonators,
nonlinear operating states or arbitrary three-dimensional momentum fields.

P denotes the positive acoustic pressure amplitude. The background
pressure is Gas.p₀. The two real forcing coordinates are f and b.
The logarithmic temperature gradient is Gas.g.
-/

/-! ## Independent dimensional controls -/

structure Pore where
  s : Pin.Spectrum
  area : ℝ
  ke : ℝ
  area_pos : 0 < area
  ke_pos : 0 < ke

/-- The invariant in the normalization of ChannelUnits.Data. -/
theorem gas_c_sq (G : Gas) :
    G.c ^ 2 = G.pr * (G.ρ * G.ω ^ 2 / (G.B * G.g ^ 2)) := by
  rw [G.c_sq, G.cs_sq]
  unfold Gas.B
  field_simp [G.gamma_sub_pos.ne', G.hρ.ne', G.hcp.ne',
    G.hT.ne', G.hg.ne']

def strength (G : Gas) : ℝ :=
  (G.γ - 1) * G.pr * G.ω ^ 2 / G.cs ^ 2

theorem strength_pos (G : Gas) : 0 < strength G :=
  div_pos (mul_pos (mul_pos G.gamma_sub_pos G.pr_pos)
    (pow_pos G.hω 2)) (pow_pos G.cs_pos 2)

/-- Set the gradient while keeping the material and frequency fixed. -/
def setGradient (G : Gas) {c : ℝ} (hc : 0 < c) : Gas :=
  { G with
    g := Real.sqrt (strength G) / c
    hg := div_pos (Real.sqrt_pos.mpr (strength_pos G)) hc }

theorem setGradient_c (G : Gas) {c : ℝ} (hc : 0 < c) :
    (setGradient G hc).c = c := by
  change Real.sqrt ((G.γ - 1) * G.pr * G.ω ^ 2 /
    (G.cs ^ 2 * (Real.sqrt (strength G) / c) ^ 2)) = c
  rw [div_mul_eq_div_div]
  change Real.sqrt (strength G / (Real.sqrt (strength G) / c) ^ 2) = c
  rw [div_pow, Real.sq_sqrt (strength_pos G).le,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ (strength_pos G).ne',
    Real.sqrt_sq hc.le]

theorem gradient_fixed (G : Gas) {c : ℝ} (hc : 0 < c) (P : ℝ) :
    (setGradient G hc).ω = G.ω ∧
    (setGradient G hc).pr = G.pr ∧
    (setGradient G hc).α = G.α ∧
    (setGradient G hc).p₀ = G.p₀ ∧
    (setGradient G hc).scale P = G.scale P :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Θ is linear in angular frequency at fixed gas, pressure and ke. -/
def thetaSlope (G : Gas) (P ke : ℝ) : ℝ :=
  2 / ((G.γ - 1) * G.mach P ^ 2) * (ke / G.κ) *
    (G.ν / G.cs ^ 2)

theorem thetaSlope_pos (G : Gas) {P ke : ℝ}
    (hp : 0 < P) (hk : 0 < ke) : 0 < thetaSlope G P ke :=
  mul_pos
    (mul_pos
      (div_pos (by norm_num)
        (mul_pos G.gamma_sub_pos (pow_pos (G.mach_pos hp) 2)))
      (div_pos hk G.hκ))
    (div_pos G.ν_pos (pow_pos G.cs_pos 2))

theorem theta_linear (G : Gas) (P ke : ℝ) :
    G.theta P ke = thetaSlope G P ke * G.ω := by
  unfold Gas.theta thetaSlope
  ring

/-- At prescribed Θ we use frequency as the second control.
The acoustic pressure and every material coefficient stay fixed. -/
def retime (A : Pore) (G : Gas) {P t : ℝ}
    (hp : 0 < P) (ht : 0 < t) : Gas :=
  { G with
    ω := t / thetaSlope G P A.ke
    hω := div_pos ht (thetaSlope_pos G hp A.ke_pos) }

theorem retime_theta (A : Pore) (G : Gas) {P t : ℝ}
    (hp : 0 < P) (ht : 0 < t) :
    (retime A G hp ht).theta P A.ke = t := by
  rw [theta_linear]
  change thetaSlope G P A.ke * (t / thetaSlope G P A.ke) = t
  exact mul_div_cancel₀ _ (thetaSlope_pos G hp A.ke_pos).ne'

theorem simultaneous (A : Pore) (G : Gas) {P t c : ℝ}
    (hp : 0 < P) (ht : 0 < t) (hc : 0 < c) :
    let H := setGradient (retime A G hp ht) hc
    H.c = c ∧ H.theta P A.ke = t ∧
    H.ω = t / thetaSlope G P A.ke ∧
    H.pr = G.pr ∧ H.α = G.α ∧ H.B = G.B ∧ H.p₀ = G.p₀ := by
  intro H
  exact ⟨setGradient_c _ hc, retime_theta A G hp ht,
    rfl, rfl, rfl, rfl, rfl⟩

/-! ## Homothetic rescaling of the actual spectrum -/

def frequency (G : Gas) : ℝ := G.ω / G.α

theorem frequency_pos (G : Gas) : 0 < frequency G :=
  div_pos G.hω G.α_pos

/-- Square of the required linear dilation. -/
def areaFactor (A : Pore) (G : Gas) (q : ℝ) : ℝ :=
  TunedDuct.tuning A.s q / frequency G

theorem areaFactor_pos (A : Pore) (G : Gas) {q : ℝ} (hq : 0 < q) :
    0 < areaFactor A G q :=
  div_pos (div_pos hq (A.s.tau_pos 0)) (frequency_pos G)

def stretch (A : Pore) (G : Gas) (q : ℝ) : ℝ :=
  Real.sqrt (areaFactor A G q)

theorem stretch_pos (A : Pore) (G : Gas) {q : ℝ} (hq : 0 < q) :
    0 < stretch A G q :=
  Real.sqrt_pos.mpr (areaFactor_pos A G hq)

theorem stretch_sq (A : Pore) (G : Gas) {q : ℝ} (hq : 0 < q) :
    stretch A G q ^ 2 = areaFactor A G q :=
  Real.sq_sqrt (areaFactor_pos A G hq).le

/-- In two transverse dimensions the area is multiplied by u²,
the eigenvalues are divided by u² and the L²-normalized constant
projections are multiplied by u. The conductivity per gas volume is
unchanged under this similarity of the fluid and solid together. -/
def resize (A : Pore) (G : Gas) {q : ℝ} (hq : 0 < q) : Pore where
  s :=
    { weight := A.s.weight
      eigen := fun n => A.s.eigen n / areaFactor A G q
      weight_nonneg := A.s.weight_nonneg
      mass := A.s.mass
      fundamental_pos := div_pos A.s.fundamental_pos (areaFactor_pos A G hq)
      minimal := fun n => div_le_div_of_nonneg_right
        (A.s.minimal n) (areaFactor_pos A G hq).le }
  area := areaFactor A G q * A.area
  ke := A.ke
  area_pos := mul_pos (areaFactor_pos A G hq) A.area_pos
  ke_pos := A.ke_pos

theorem homothety (A : Pore) (G : Gas) {q : ℝ} (hq : 0 < q) :
    let u := stretch A G q
    let B := resize A G hq
    0 < u ∧ B.area = u ^ 2 * A.area ∧
    (∀ n, B.s.eigen n = A.s.eigen n / u ^ 2) ∧
    B.s.weight = A.s.weight ∧ B.ke = A.ke := by
  intro u B
  have hs : u ^ 2 = areaFactor A G q := stretch_sq A G hq
  rw [hs]
  exact ⟨stretch_pos A G hq, rfl, fun _ => rfl, rfl, rfl⟩

theorem projection_weight (A : Pore) (G : Gas) {q : ℝ} (hq : 0 < q)
    (n : ℕ) (a : ℝ) (ha : A.s.weight n = a ^ 2 / A.area) :
    (resize A G hq).s.weight n =
      (stretch A G q * a) ^ 2 / (resize A G hq).area := by
  change A.s.weight n =
    (stretch A G q * a) ^ 2 / (areaFactor A G q * A.area)
  rw [ha, mul_pow, stretch_sq A G hq,
    mul_div_mul_left _ _ (areaFactor_pos A G hq).ne']

theorem mode_parameter (A : Pore) (G : Gas) {q : ℝ} (hq : 0 < q)
    (n : ℕ) :
    frequency G * (resize A G hq).s.tau n =
      TunedDuct.tuning A.s q * A.s.tau n := by
  change frequency G *
    (A.s.eigen n / (TunedDuct.tuning A.s q / frequency G))⁻¹ =
      TunedDuct.tuning A.s q * (A.s.eigen n)⁻¹
  rw [inv_div, ← mul_div_assoc, mul_div_cancel₀ _ (frequency_pos G).ne',
    div_eq_mul_inv]

theorem physical_mode (A : Pore) (G : Gas) {q : ℝ} (hq : 0 < q)
    (n : ℕ) :
    G.x ((resize A G hq).s.eigen n) =
      TunedDuct.tuning A.s q * A.s.tau n := by
  rw [← mode_parameter A G hq n]
  unfold Gas.x Gas.rate frequency Pin.Spectrum.tau
  rw [div_mul_eq_div_div]
  exact div_eq_mul_inv _ _

theorem physical_first (A : Pore) (G : Gas) {q : ℝ} (hq : 0 < q) :
    G.ω / (G.α * (resize A G hq).s.eigen 0) = q :=
  (physical_mode A G hq 0).trans (TunedDuct.tuned A.s q)

/-- A nonzero Dirichlet trace of the constant forcing survives scaling.
In particular the construction does not replace the tail by a single pole. -/
theorem resize_trace (A : Pore) (G : Gas) {q : ℝ} (hq : 0 < q)
    (h : Standing.nonzeroTrace A.s) :
    Standing.nonzeroTrace (resize A G hq).s := by
  intro hs
  apply h
  have he :
      (fun n => A.s.weight n * A.s.eigen n) =
      (fun n => ((resize A G hq).s.weight n *
        (resize A G hq).s.eigen n) * areaFactor A G q) := by
    funext n
    change A.s.weight n * A.s.eigen n =
      A.s.weight n * (A.s.eigen n / areaFactor A G q) * areaFactor A G q
    rw [mul_assoc, div_mul_cancel₀ _ (areaFactor_pos A G hq).ne']
  rw [he]
  exact hs.mul_right _

/-! ## Dimensional channel observables -/

structure Run where
  pore : Pore
  G : Gas
  P : ℝ
  hp : 0 < P

namespace Run

variable (R : Run)

def data : ChannelUnits.Data where
  C := R.G.B
  g := R.G.g
  ω := R.G.ω
  area := R.pore.area
  p := R.P
  Cpos := R.G.B_pos
  gpos := R.G.hg
  ωpos := R.G.hω
  areaPos := R.pore.area_pos
  ppos := R.hp

theorem K_eq : R.data.K = R.G.scale R.P :=
  (R.G.scale_eq R.P).symm

def U (f b : ℝ) : ℂ :=
  flow R.pore.s R.G.pr (frequency R.G) f b / (R.data.scale : ℂ)

def z (f b : ℝ) : ℂ := R.data.z (R.U f b)

def W (f b : ℝ) : ℝ :=
  powerDensity R.pore.s R.data R.G.pr R.G.c (frequency R.G) (R.U f b)

def Q (f b : ℝ) : ℝ :=
  driveDensity R.pore.s R.data R.G.pr (frequency R.G) (R.U f b)

def D : ℝ := R.pore.ke * R.G.T * R.G.g ^ 2

def eta (f b : ℝ) : ℝ := R.W f b / (R.Q f b + R.D)

def phase (f b : ℝ) : ℝ :=
  Real.arctan ((R.U f b).im / (R.U f b).re)

theorem z_eq (f b : ℝ) :
    R.z f b = flow R.pore.s R.G.pr (frequency R.G) f b :=
  mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr R.data.scale_pos.ne')

/-- Optimization over common forcing covers every dimensional volume flow. -/
theorem all_flows (V : ℂ) : ∃ f b : ℝ, R.U f b = V := by
  obtain ⟨f,b,h⟩ := forcing_exists R.pore.s R.G.pr_pos
    (frequency_pos R.G) (R.data.z V)
  refine ⟨f,b,?_⟩
  unfold U
  rw [← h, ChannelUnits.Data.z,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr R.data.scale_pos.ne')]

theorem D_pos : 0 < R.D :=
  mul_pos (mul_pos R.pore.ke_pos R.G.hT) (pow_pos R.G.hg 2)

theorem theta_eq :
    R.G.c ^ 2 * R.D / R.data.K = R.G.theta R.P R.pore.ke := by
  rw [R.K_eq]
  exact R.G.theta_scale R.P R.pore.ke R.hp

theorem conduction :
    R.D = R.G.theta R.P R.pore.ke * R.data.K / R.G.c ^ 2 := by
  have h := (div_eq_iff R.data.K_pos.ne').mp R.theta_eq
  rw [← h, mul_div_cancel_left₀ _ (pow_pos R.G.c_pos 2).ne']

theorem eta_eq (f b : ℝ) :
    R.eta f b =
      R.G.c ^ 2 * (R.W f b / R.data.K) /
        (R.G.c ^ 2 * (R.Q f b / R.data.K) +
          R.G.theta R.P R.pore.ke) := by
  rw [eta, ← R.theta_eq, ← mul_div_assoc, ← mul_div_assoc,
    ← add_div, ← mul_add, div_div_div_cancel_right₀ R.data.K_pos.ne',
    mul_div_mul_left _ _ (pow_pos R.G.c_pos 2).ne']

theorem real_pos (f b : ℝ) (h : 0 < (R.z f b).re) :
    0 < (R.U f b).re := by
  have he : 0 < R.data.scale * (R.U f b).re := by
    simpa only [z, ChannelUnits.Data.z, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h
  exact (mul_pos_iff_of_pos_left R.data.scale_pos).mp he

theorem phase_eq (f b : ℝ) :
    Real.arctan ((R.z f b).im / (R.z f b).re) = R.phase f b := by
  simp only [z, phase, ChannelUnits.Data.z, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    mul_div_mul_left _ _ R.data.scale_pos.ne']

/-- The same dimensional pressure slope drives every mode. The scalar
w is the actual constant projection, including the case w = 0. -/
theorem momentum (n : ℕ) (w f b : ℝ) :
    let e := R.pore.s.eigen n
    let x := R.G.x e
    let a := responseRe R.G.pr f b x
    let d := responseIm R.G.pr f b x
    let v := R.G.ω * R.P / (R.G.B * R.G.g)
    let p' := pressureSlope R.data R.G.pr R.G.c f b
    R.G.μ * e * (v * w * a) - R.G.ρ * R.G.ω * (v * w * d) =
      -p'.re * w ∧
    R.G.μ * e * (v * w * d) + R.G.ρ * R.G.ω * (v * w * a) =
      -p'.im * w := by
  intro e x a d v p'
  have he : 0 < e := R.pore.s.eigen_pos n
  have hx : 0 < x := R.G.x_pos he
  have hμ : R.G.μ * e * x = R.G.ρ * R.G.ω * R.G.pr := by
    change R.G.μ * e *
      (R.G.ω / ((R.G.κ / (R.G.ρ * R.G.cp)) * e)) =
        R.G.ρ * R.G.ω * (R.G.μ * R.G.cp / R.G.κ)
    field_simp [R.G.hρ.ne', R.G.hcp.ne', R.G.hκ.ne', he.ne']
  have hs : Rott.Lambda R.G.pr R.G.c * R.data.g * R.data.p =
      R.G.ρ * R.G.ω * v := by
    rw [Rott.Lambda, gas_c_sq, mul_div_cancel_left₀ _ R.G.pr_pos.ne']
    change R.G.ρ * R.G.ω ^ 2 / (R.G.B * R.G.g ^ 2) * R.G.g * R.P =
      R.G.ρ * R.G.ω * (R.G.ω * R.P / (R.G.B * R.G.g))
    field_simp [R.G.B_pos.ne', R.G.hg.ne']
  have hr : p'.re = -(R.G.ρ * R.G.ω * v * f) := by
    change -(Rott.Lambda R.G.pr R.G.c * R.data.g * R.data.p * f) = _
    rw [hs]
  have hi : p'.im = -(R.G.ρ * R.G.ω * v * b) := by
    change -(Rott.Lambda R.G.pr R.G.c * R.data.g * R.data.p * b) = _
    rw [hs]
  have hm : MomentumEquation R.G.pr x f b a d :=
    response_solves R.G.pr_pos f b x
  rw [hr, hi]
  constructor
  · apply mul_left_cancel₀ hx.ne'
    linear_combination
      (v * w * a) * hμ + (R.G.ρ * R.G.ω * v * w) * hm.1
  · apply mul_left_cancel₀ hx.ne'
    linear_combination
      (v * w * d) * hμ + (R.G.ρ * R.G.ω * v * w) * hm.2

end Run

def tune (A : Pore) (G : Gas) {P q : ℝ}
    (hp : 0 < P) (hq : 0 < q) : Run :=
  ⟨resize A G hq, G, P, hp⟩

def spectra (A : ℕ → Pore) (i : ℕ) : Pin.Spectrum := (A i).s

/-- Compare the four convergent series directly at physical frequency.
The transfer functions on the left of the construction use the dilated
eigenvalues, the physical area and the actual common volume flow. -/
theorem averages (A : ℕ → Pore) (i : ℕ) (G : Gas) {P q : ℝ}
    (hp : 0 < P) (hq : 0 < q) (f b : ℝ) :
    let R := tune (A i) G hp hq
    let F := TunedDuct.family (spectra A) hq
    F.average (responseRe G.pr f b) i = (R.z f b).re ∧
    F.average (responseIm G.pr f b) i = (R.z f b).im ∧
    F.average (poleWork G.pr f b G.c) i = R.W f b / R.data.K ∧
    F.average (poleDrive G.pr f b) i = R.Q f b / R.data.K := by
  intro R F
  have hs := modal_identification (resize (A i) G hq).s R.data
    G.pr_pos (frequency_pos G) G.c f b (R.U f b) (R.z_eq f b)
  simp only [mode_parameter] at hs
  exact ⟨TunedDuct.average (spectra A) hq i
      (F := responseRe G.pr f b) hs.1,
    TunedDuct.average (spectra A) hq i
      (F := responseIm G.pr f b) hs.2.1,
    TunedDuct.average (spectra A) hq i
      (F := poleWork G.pr f b G.c) hs.2.2.1,
    TunedDuct.average (spectra A) hq i
      (F := poleDrive G.pr f b) hs.2.2.2⟩

/-- Exact equality of both dimensional rates for every common forcing.
The reference data may have a different gas area. Equality of K suffices.
Together with Run.all_flows this also transfers optimization over flow. -/
theorem same_rates (A : ℕ → Pore) (i : ℕ) (G : Gas) {P q : ℝ}
    (hp : 0 < P) (hq : 0 < q) (d : ChannelUnits.Data)
    (hk : d.K = G.scale P) (f b : ℝ) :
    let R := tune (A i) G hp hq
    R.W f b = TunedDuct.powerAt (A i).s d q G.pr G.c f b ∧
    R.Q f b = TunedDuct.driveAt (A i).s d q G.pr f b := by
  intro R
  obtain ⟨_,_,hw,hd⟩ := averages A i G hp hq f b
  obtain ⟨hw',hd'⟩ := TunedDuct.dimensional (spectra A) hq i d
    G.pr_pos G.c f b
  have he : d.K = R.data.K := hk.trans R.K_eq.symm
  have cancel (x y : ℝ) (h : x / R.data.K = y / d.K) : x = y := by
    rw [he] at h
    calc
      x = x / R.data.K * R.data.K :=
        (div_mul_cancel₀ _ R.data.K_pos.ne').symm
      _ = y / R.data.K * R.data.K := by rw [h]
      _ = y := div_mul_cancel₀ _ R.data.K_pos.ne'
  exact ⟨cancel _ _ (hw.symm.trans hw'), cancel _ _ (hd.symm.trans hd')⟩

/-! ## Theorem 4.1 at fixed dimensional pressure and frequency -/

def peakValue (c : ℝ) : ℝ := (1 - 4 * c ^ 2) / (8 * c ^ 2)

theorem power_limit (A : ℕ → Pore)
    (hw : Tendsto (fun i => (A i).s.weight 0) atTop (𝓝 1))
    (G : Gas) {P c : ℝ} (hp : 0 < P) (hc : 0 < c) (hu : c < 1 / 2) :
    let R := fun i => tune (A i) (setGradient G hc) hp one_pos
    ∃ f b : ℝ,
      (∀ᶠ i in atTop, 0 < (R i).W f b) ∧
      Tendsto (fun i => (R i).W f b / G.scale P) atTop
        (𝓝 (peakValue c)) ∧
      Tendsto (fun i => (R i).W f b) atTop
        (𝓝 ((G.γ - 1) / (16 * G.γ) * (G.ω * P ^ 2 / G.p₀) *
          ((1 - 4 * c ^ 2) / c ^ 2))) := by
  intro R
  let H := setGradient G hc
  have he : H.c = c := setGradient_c G hc
  have hh : H.c < 1 / 2 := by rw [he]; exact hu
  have hk : (R 0).data.K = H.scale P := (R 0).K_eq
  obtain ⟨f,b,ht⟩ := TunedDuct.relaxed_sharp (spectra A)
    (R 0).data H.pr_pos H.c_pos hh hw
  have hl : Tendsto (fun i => (R i).W f b) atTop
      (𝓝 (G.scale P * peakValue c)) := by
    rw [hk, he] at ht
    refine ht.congr' (Eventually.of_forall fun i => ?_)
    have hm := (same_rates A i H hp one_pos (R 0).data hk f b).1
    rw [he] at hm
    exact hm.symm
  have hpeak : 0 < peakValue c := by
    have hnum : 0 < 1 - 4 * c ^ 2 := by nlinarith
    exact div_pos hnum (by positivity)
  refine ⟨f,b,hl.eventually
    (Ioi_mem_nhds (mul_pos (G.scale_pos hp) hpeak)), ?_, ?_⟩
  · have hn := hl.div_const (G.scale P)
    rw [mul_div_cancel_left₀ _ (G.scale_pos hp).ne'] at hn
    exact hn
  · have hid : G.scale P * peakValue c =
        (G.γ - 1) / (16 * G.γ) * (G.ω * P ^ 2 / G.p₀) *
          ((1 - 4 * c ^ 2) / c ^ 2) := by
      unfold Gas.scale peakValue
      field_simp [G.gamma_pos.ne', G.p₀_pos.ne', hc.ne']
      ring
    rw [← hid]
    exact hl

/-! ## Theorem 5.1 at prescribed dimensional Θ -/

def bestC (t : ℝ) : ℝ := coupling hybrid (radius hybrid t)

theorem bestC_pos {t : ℝ} (ht : 0 < t) : 0 < bestC t :=
  (radius_spec hybrid ht).1.coupling_pos

theorem bestC_eq {t : ℝ} (ht : 0 < t) :
    bestC t = cOpt hybrid (lambdaMax hybrid t) := by
  unfold bestC cOpt
  rw [xOpt_lambdaMax hybrid ht]

def operatingGas (A : Pore) (G : Gas) {P t : ℝ}
    (hp : 0 < P) (ht : 0 < t) : Gas :=
  setGradient (retime A G hp ht) (bestC_pos ht)

theorem operatingGas_c (A : Pore) (G : Gas) {P t : ℝ}
    (hp : 0 < P) (ht : 0 < t) :
    (operatingGas A G hp ht).c = bestC t :=
  setGradient_c _ (bestC_pos ht)

def design (A : Pore) (G : Gas) {P t : ℝ}
    (hp : 0 < P) (ht : 0 < t) : Run :=
  tune A (operatingGas A G hp ht) hp (radius_spec hybrid ht).1.1

/-- All three dimensional constraints hold in the same run.
The gradient, conduction, eigenvalues and frequency are calculated
before evaluating either transfer rate. -/
theorem design_spec (A : Pore) (G : Gas) {P t : ℝ}
    (hp : 0 < P) (ht : 0 < t) :
    let R := design A G hp ht
    R.G.c = bestC t ∧
    R.G.theta R.P R.pore.ke = t ∧
    R.G.x (R.pore.s.eigen 0) = radius hybrid t ∧
    R.D = t * R.data.K / bestC t ^ 2 ∧
    R.P = P ∧ R.G.pr = G.pr ∧ R.G.α = G.α ∧
    R.pore.s.weight = A.s.weight := by
  intro R
  have hc : R.G.c = bestC t := operatingGas_c A G hp ht
  have he : R.G.theta R.P R.pore.ke = t := retime_theta A G hp ht
  refine ⟨hc, he, physical_first A (operatingGas A G hp ht)
    (radius_spec hybrid ht).1.1, ?_, rfl, rfl, rfl, rfl⟩
  rw [R.conduction, hc, he]

/-- Fixed-Θ approach with the explicit optimal coupling and forcing.
The phase conclusion concerns the integrated dimensional volume flow. -/
theorem envelope_limit (A : ℕ → Pore)
    (hw : Tendsto (fun i => (A i).s.weight 0) atTop (𝓝 1))
    (G : Gas) {P t : ℝ} (hp : 0 < P) (ht : 0 < t) :
    let R := fun i => design (A i) G hp ht
    ∃ f b : ℝ,
      (∀ᶠ i in atTop, 0 < (R i).W f b ∧ 0 < ((R i).U f b).re) ∧
      Tendsto (fun i => (R i).eta f b) atTop (𝓝 (lambdaMax hybrid t)) ∧
      Tendsto (fun i => (R i).phase f b) atTop
        (𝓝 (phaseAngle (lambdaMax hybrid t))) := by
  intro R
  let q := radius hybrid t
  let l := lambdaMax hybrid t
  let c := bestC t
  let a := optimalRe l c q
  let d := optimalIm l c q
  have hv : Valid hybrid q := (radius_spec hybrid ht).1
  have hq : 0 < q := hv.1
  have hl : l ∈ Set.Ioo (0 : ℝ) 1 := lambdaMax_mem hybrid ht
  have hc : 0 < c := bestC_pos ht
  have ha : 0 < a := optimalRe_pos hl.1 hl.2 hc hq
  have he : 0 < work c q a d ∧ efficiency t c q a d = l := by
    have hh := hv.efficiency_exact
    change 0 < work c q a d ∧ efficiency (load hybrid q) c q a d = l at hh
    have ht' : load hybrid q = t := (radius_spec hybrid ht).2
    rw [ht'] at hh
    exact hh
  have hphase : Real.arctan (d / a) = phaseAngle l := by
    have hr : d / a = (1 + l) * q / (1 - l) :=
      optimal_phase_ratio hl.1 hl.2 hc hq
    have hx : xOpt hybrid l = q := xOpt_lambdaMax hybrid ht
    unfold phaseAngle phaseRatio
    rw [hx, hr]
  obtain ⟨f,b,hf,hb,_⟩ := forcing_for_velocity G.pr_pos hq a d
  let F := TunedDuct.family (spectra A) hq
  have hwork : 0 < work c q (responseRe G.pr f b q)
      (responseIm G.pr f b q) := by
    rw [hf, hb]
    exact he.1
  have av (i : ℕ) :
      F.average (responseRe G.pr f b) i = ((R i).z f b).re ∧
      F.average (responseIm G.pr f b) i = ((R i).z f b).im ∧
      F.average (poleWork G.pr f b c) i = (R i).W f b / (R i).data.K ∧
      F.average (poleDrive G.pr f b) i = (R i).Q f b / (R i).data.K := by
    have h := averages A i (operatingGas (A i) G hp ht) hp hq f b
    rw [operatingGas_c] at h
    exact h
  have hr : Tendsto (fun i => ((R i).z f b).re) atTop (𝓝 a) := by
    rw [← hf]
    exact (F.tendsto_average (continuous_responseRe G.pr_pos f b) hw).congr'
      (Eventually.of_forall fun i => (av i).1)
  have hi : Tendsto (fun i => ((R i).z f b).im) atTop (𝓝 d) := by
    rw [← hb]
    exact (F.tendsto_average (continuous_responseIm G.pr_pos f b) hw).congr'
      (Eventually.of_forall fun i => (av i).2.1)
  have hη := F.tendsto_modalEfficiency G.pr_pos hq ht hwork hw
  change Tendsto (F.modalEfficiency G.pr f b c t) atTop
    (𝓝 (efficiency t c q (responseRe G.pr f b q)
      (responseIm G.pr f b q))) at hη
  rw [hf, hb, he.2] at hη
  refine ⟨f,b,?_,?_,?_⟩
  · filter_upwards [F.tendsto_positive_work G.pr_pos hq hwork hw,
      hr.eventually (Ioi_mem_nhds ha)] with i hw' hr'
    rw [(av i).2.2.1] at hw'
    exact ⟨(div_pos_iff_of_pos_right (R i).data.K_pos).mp hw',
      (R i).real_pos f b hr'⟩
  · refine hη.congr' (Eventually.of_forall fun i => ?_)
    have hc' : (R i).G.c = c := (design_spec (A i) G hp ht).1
    have ht' : (R i).G.theta (R i).P (R i).pore.ke = t :=
      (design_spec (A i) G hp ht).2.1
    unfold SpectralFamily.modalEfficiency
    change _ = (R i).eta f b
    rw [(av i).2.2.1, (av i).2.2.2, Run.eta_eq, hc', ht']
  · have hh := (Real.continuous_arctan.tendsto (d / a)).comp
      (hi.div hr ha.ne')
    rw [hphase] at hh
    exact hh.congr' (Eventually.of_forall fun i => (R i).phase_eq f b)

/-! ## A simultaneous concentrating and small-Θ sequence -/

private theorem perturb_limit {u v e : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (he : Tendsto e atTop (𝓝 0))
    (hd : ∀ n, |v n - u n| ≤ e n) :
    Tendsto v atTop (𝓝 a) := by
  have hlo := hu.sub he
  have hhi := hu.add he
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun n => ?_) (fun n => ?_)
  · change u n - e n ≤ v n
    linarith only [(abs_le.mp (hd n)).1]
  · change v n ≤ u n + e n
    linarith only [(abs_le.mp (hd n)).2]

/-- The diagonal can follow any prescribed positive sequence tending
to zero. The selected indices go to infinity, so every additional
geometric limit of the original sequence is retained.

The absolute efficiency error is at most Θ. After division by Θ^(1/3)
this costs at most Θ^(2/3), which tends to zero. -/
theorem joint_limit (A : ℕ → Pore)
    (hw : Tendsto (fun i => (A i).s.weight 0) atTop (𝓝 1))
    (G : Gas) {P : ℝ} (hp : 0 < P)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto t atTop (𝓝[>] (0 : ℝ))) :
    let R := fun n i => design (A i) G hp (ht n)
    ∃ j f b : ℕ → ℝ,
      (∀ n, 0 ≤ j n) ∧
      ∃ k : ℕ → ℕ,
        (∀ n, j n = (k n : ℝ)) ∧
        Tendsto k atTop atTop ∧
        (∀ n, 0 < (R n (k n)).W (f n) (b n) ∧
          0 < ((R n (k n)).U (f n) (b n)).re ∧
          |(R n (k n)).eta (f n) (b n) - lambdaMax hybrid (t n)| ≤ t n) ∧
        Tendsto (fun n => (R n (k n)).pore.s.weight 0) atTop (𝓝 1) ∧
        Tendsto (fun n => (R n (k n)).G.x
          ((R n (k n)).pore.s.eigen 0)) atTop (𝓝 0) ∧
        Tendsto (fun n => (R n (k n)).G.c) atTop (𝓝[>] (0 : ℝ)) ∧
        Tendsto (fun n => (R n (k n)).phase (f n) (b n))
          atTop (𝓝 (Real.pi / 6)) ∧
        Tendsto (fun n => (R n (k n)).eta (f n) (b n))
          atTop (𝓝 1) ∧
        Tendsto (fun n => (1 - (R n (k n)).eta (f n) (b n)) /
          cubeRoot (t n)) atTop (𝓝 (2 * Real.sqrt 3)) := by
  intro R
  have pick (n : ℕ) :
      ∃ (i : ℕ) (f b : ℝ), n ≤ i ∧
        (0 < (R n i).W f b ∧ 0 < ((R n i).U f b).re) ∧
        |(R n i).eta f b - lambdaMax hybrid (t n)| ≤ t n ∧
        |(R n i).phase f b - phaseAngle (lambdaMax hybrid (t n))| ≤ t n := by
    obtain ⟨f,b,hpos,he,ha⟩ := envelope_limit A hw G hp (ht n)
    have h₁ := Metric.tendsto_nhds.mp he (t n) (ht n)
    have h₂ := Metric.tendsto_nhds.mp ha (t n) (ht n)
    obtain ⟨i,hi,hp',he',ha'⟩ :=
      ((eventually_ge_atTop n).and (hpos.and (h₁.and h₂))).exists
    refine ⟨i,f,b,hi,hp',?_,?_⟩
    · simpa only [Real.dist_eq] using he'.le
    · simpa only [Real.dist_eq] using ha'.le
  choose k f b hk using pick
  have hsub : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hn.trans (hk n).1
  have hz : Tendsto t atTop (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp ht0).1
  have herr (n : ℕ) :
      |(R n (k n)).eta (f n) (b n) - lambdaMax hybrid (t n)| ≤ t n :=
    (hk n).2.2.1
  refine ⟨fun n => (k n : ℝ), f,b,fun n => Nat.cast_nonneg _,
    k,fun _ => rfl,hsub,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun n => ⟨(hk n).2.1.1, (hk n).2.1.2, herr n⟩
  · exact hw.comp hsub
  · refine ((radius_tendsto_small hybrid).comp ht0).congr'
      (Eventually.of_forall fun n => ?_)
    exact (design_spec (A (k n)) G hp (ht n)).2.2.1.symm
  · refine ((inverse_cOpt_small hybrid).comp ht0).congr'
      (Eventually.of_forall fun n => ?_)
    change cOpt hybrid (lambdaMax hybrid (t n)) = (R n (k n)).G.c
    rw [← bestC_eq (ht n)]
    exact (design_spec (A (k n)) G hp (ht n)).1.symm
  · exact perturb_limit (inverse_phase_small.comp ht0) hz
      (fun n => (hk n).2.2.2)
  · exact perturb_limit ((lambdaMax_tendsto_small hybrid).comp ht0) hz herr
  · have hr : Tendsto
        (fun n => (1 - lambdaMax hybrid (t n)) / cubeRoot (t n))
        atTop (𝓝 (2 * Real.sqrt 3)) :=
      (inverse_small_ratio hybrid).comp ht0
    have he : Tendsto (fun n => cubeRoot (t n) ^ 2) atTop (𝓝 0) := by
      simpa using (cubeRoot_tendsto_zero.comp ht0).pow 2
    refine perturb_limit hr he (fun n => ?_)
    rw [← sub_div, abs_div, abs_of_pos (cubeRoot_pos (ht n)),
      div_le_iff₀ (cubeRoot_pos (ht n))]
    have hc : cubeRoot (t n) ^ 2 * cubeRoot (t n) = t n := by
      rw [← pow_succ]
      exact cubeRoot_cube (ht n).le
    rw [hc]
    have hh := abs_le.mp (herr n)
    apply abs_le.mpr
    constructor <;> linarith only [hh.1, hh.2]

/-! ## Circular pins and the dimensional power scale -/

/-- Parallel solid and fluid conduction normalized by gas area. -/
def pin (S : Pin.Spectrum) (G : Gas) {ks r L : ℝ}
    (hs : 0 < ks) (ha : 0 < L ^ 2 - Real.pi * r ^ 2) : Pore where
  s := S
  area := L ^ 2 - Real.pi * r ^ 2
  ke := G.κ + Real.pi * r ^ 2 / (L ^ 2 - Real.pi * r ^ 2) * ks
  area_pos := ha
  ke_pos := add_pos_of_pos_of_nonneg G.hκ
    (mul_nonneg (div_nonneg
      (mul_nonneg Real.pi_pos.le (sq_nonneg r)) ha.le) hs.le)

theorem pin_scale (S : Pin.Spectrum) (G : Gas) {ks r L : ℝ}
    (hs : 0 < ks) (ha : 0 < L ^ 2 - Real.pi * r ^ 2)
    {u : ℝ} (hu : 0 < u) :
    let A := pin S G hs ha
    (u * r) / (u * L) = r / L ∧
    u ^ 2 * A.area = (u * L) ^ 2 - Real.pi * (u * r) ^ 2 ∧
    A.ke = G.κ + Real.pi * (u * r) ^ 2 / (u ^ 2 * A.area) * ks := by
  intro A
  refine ⟨mul_div_mul_left _ _ hu.ne', ?_, ?_⟩
  · change u ^ 2 * (L ^ 2 - Real.pi * r ^ 2) = _
    ring
  · rw [show Real.pi * (u * r) ^ 2 =
        u ^ 2 * (Real.pi * r ^ 2) by ring,
      mul_div_mul_left _ _ (pow_pos hu 2).ne']
    rfl

theorem pin_conductivity (S : Pin.Spectrum) (G : Gas) {ks r L : ℝ}
    (hs : 0 < ks) (ha : 0 < L ^ 2 - Real.pi * r ^ 2) :
    G.κ ≤ (pin S G hs ha).ke :=
  le_add_of_nonneg_right (mul_nonneg
    (div_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg r)) ha.le) hs.le)

/-- At fixed pressure the small-Θ construction has vanishing frequency
and vanishing K whenever the axial conductivity is at least that of
the gas. This distinguishes the efficiency limit from the fixed-K
dimensional power limit in power_limit. -/
theorem vanishing_scale (A : ℕ → Pore) (G : Gas) {P : ℝ}
    (hp : 0 < P) (hk : ∀ i, G.κ ≤ (A i).ke)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto t atTop (𝓝[>] (0 : ℝ))) (k : ℕ → ℕ) :
    let R := fun n => design (A (k n)) G hp (ht n)
    Tendsto (fun n => (R n).G.ω) atTop (𝓝 0) ∧
    Tendsto (fun n => (R n).data.K) atTop (𝓝 0) := by
  intro R
  have hz : Tendsto t atTop (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp ht0).1
  have hhi := hz.div_const (thetaSlope G P G.κ)
  rw [zero_div] at hhi
  have hω : Tendsto (fun n => (R n).G.ω) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hhi (fun n => (R n).G.hω.le) ?_
    intro n
    change t n / thetaSlope G P (A (k n)).ke ≤ t n / thetaSlope G P G.κ
    apply div_le_div_of_nonneg_left (ht n).le (thetaSlope_pos G hp G.hκ)
    unfold thetaSlope
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hk (k n)) G.hκ.le)
        (div_nonneg (by norm_num)
          (mul_nonneg G.gamma_sub_pos.le (sq_nonneg _))))
      (div_nonneg G.ν_pos.le (sq_nonneg _))
  refine ⟨hω, ?_⟩
  have hK := (hω.mul (tendsto_const_nhds (x := P ^ 2))).div_const (2 * G.B)
  rw [zero_mul, zero_div] at hK
  exact hK

/-- The actual small-hole hypothesis supplies the concentration needed
by both constructions. No transfer limit or optimized rate is assumed.

The indices selected for the second construction still give sparse pins.
The preceding homothety and pin_scale identities identify their scaled
periods, radii, fluid areas and effective conductivities. -/
theorem sparse_pins {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : ℕ → Pin.Spectrum} {r L : ℕ → ℝ} {c₀ : ℝ}
    {u : E} {φ : ℕ → E}
    (holes : PinRates.SmallHole S r L c₀ atTop u φ)
    (ha : ∀ i, 0 < L i ^ 2 - Real.pi * r i ^ 2)
    (G : Gas) {ks P c : ℝ}
    (hs : 0 < ks) (hp : 0 < P) (hc : 0 < c) (hu : c < 1 / 2)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto t atTop (𝓝[>] (0 : ℝ))) :
    let A := fun i => pin (S i) G hs (ha i)
    let V := fun i => tune (A i) (setGradient G hc) hp one_pos
    let R := fun n i => design (A i) G hp (ht n)
    (∃ f b : ℝ, Tendsto (fun i => (V i).W f b) atTop
      (𝓝 ((G.γ - 1) / (16 * G.γ) * (G.ω * P ^ 2 / G.p₀) *
        ((1 - 4 * c ^ 2) / c ^ 2)))) ∧
    ∃ (k : ℕ → ℕ) (f b : ℕ → ℝ),
      Tendsto k atTop atTop ∧
      Tendsto (fun n => r (k n) / L (k n)) atTop (𝓝[>] (0 : ℝ)) ∧
      (∀ n, 0 < (R n (k n)).W (f n) (b n) ∧
        (R n (k n)).G.theta P (R n (k n)).pore.ke = t n) ∧
      Tendsto (fun n => (R n (k n)).pore.s.weight 0) atTop (𝓝 1) ∧
      Tendsto (fun n => (R n (k n)).G.ω) atTop (𝓝 0) ∧
      Tendsto (fun n => (R n (k n)).data.K) atTop (𝓝 0) ∧
      Tendsto (fun n => (R n (k n)).phase (f n) (b n))
        atTop (𝓝 (Real.pi / 6)) ∧
      Tendsto (fun n => (1 - (R n (k n)).eta (f n) (b n)) /
        cubeRoot (t n)) atTop (𝓝 (2 * Real.sqrt 3)) := by
  intro A V R
  have hw : Tendsto (fun i => (A i).s.weight 0) atTop (𝓝 1) :=
    holes.weight_limit
  obtain ⟨f,b,_,_,hpow⟩ := power_limit A hw G hp hc hu
  refine ⟨⟨f,b,hpow⟩, ?_⟩
  obtain ⟨_,a,d,_,k,_,hk,hpos,hw',_,_,hphase,_,hr⟩ :=
    joint_limit A hw G hp t ht ht0
  have hke (i : ℕ) : G.κ ≤ (A i).ke :=
    pin_conductivity (S i) G hs (ha i)
  obtain ⟨hω,hK⟩ := vanishing_scale A G hp hke t ht ht0 k
  refine ⟨k,a,d,hk,holes.sparse.comp hk,?_,hw',hω,hK,hphase,hr⟩
  intro n
  exact ⟨(hpos n).1, (design_spec (A (k n)) G hp (ht n)).2.1⟩

end Thermoviscous.TuningUnits
