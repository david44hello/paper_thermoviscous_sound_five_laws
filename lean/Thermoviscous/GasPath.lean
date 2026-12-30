-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Attenuation
public import Thermoviscous.Sharpness
public import Thermoviscous.Dispersion
public import Thermoviscous.Expansions

@[expose] public section
noncomputable section
namespace Thermoviscous.GasPath

open Real Filter Topology
open Complex (I)
open Expansions

set_option maxHeartbeats 1200000

/-!
Theorem 6.1(1), including the dimensional specialization and the path
of the sharpness assertion.

The outside inputs are the dimensional constants, the two positive
spectral resolutions with their stated mass identities, and the model
equation for the square of the wavenumber. The derivation of the
resolutions from periodic differential operators is outside this module.

The dynamic quantities are the definitions in Expansions. Convergence
at positive frequency is proved from the mass identities alone.
The general bound uses Dispersion.wavelength.

The sharpness family consists of actual independent one-atom spectra.
Its static moments and permeability ordering are checked below.
No simultaneous geometric realization of the two atoms is asserted.
-/

structure Gas where
  γ : ℝ
  φ : ℝ
  α : ℝ
  ν : ℝ
  d : ℝ
  ω : ℝ
  c : ℝ
  hγ : 1 < γ
  hφ : 0 < φ
  hφ₁ : φ < 1
  hα : 1 ≤ α
  hν : 0 < ν
  hd : 0 < d
  hω : 0 < ω
  hc : 0 < c

/-- Dimensional residues and eigenvalues. -/
structure Spectrum where
  a : ℕ → ℝ
  L : ℕ → ℝ

structure Spectrum.Law (v : Spectrum) (m : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ v.a i
  positive : ∀ i, 0 < v.L i
  total : HasSum v.a m

/-- The viscous term after multiplication of permeability by iω/ν. -/
def viscTerm (a z : ℝ) : ℂ :=
  (a : ℂ) / (1 - I * (z : ℂ))

/-- The thermal term after distributing the baseline over the masses. -/
def heatTerm (b γ t : ℝ) : ℂ :=
  (b : ℂ) * ((γ : ℂ) + I * (t : ℂ)) / (1 + I * (t : ℂ))

private theorem visc_change {y : ℝ} (hy : 0 < y) (a l : ℝ) :
    viscTerm a (l / y) = I * (y : ℂ) * pole a l y := by
  have hn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have he : 1 - I * ((l / y : ℝ) : ℂ) =
      ((l : ℂ) + I * (y : ℂ)) / (I * (y : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero Complex.I_ne_zero hn), Complex.ofReal_div]
    calc
      _ = I * (y : ℂ) - I ^ 2 * (l : ℂ) := by field_simp
      _ = _ := by rw [Complex.I_sq]; ring
  rw [viscTerm, he, div_div_eq_mul_div, pole]
  ring

private theorem heat_change {φ l : ℝ} (hφ : 0 < φ) (hl : 0 < l)
    (b γ x : ℝ) :
    heatTerm (b / φ) γ (x / l) =
      ((b / φ : ℝ) : ℂ) + ((γ : ℂ) - 1) / (φ : ℂ) *
        pole (b * l) l x := by
  have hp : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ.ne'
  have hn : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hd := denominator_ne_zero hl x
  have he : 1 + I * ((x / l : ℝ) : ℂ) =
      ((l : ℂ) + I * (x : ℂ)) / (l : ℂ) := by
    rw [Complex.ofReal_div]
    field_simp
  rw [heatTerm, he, div_div_eq_mul_div]
  simp only [pole, Complex.ofReal_mul, Complex.ofReal_div]
  field_simp [hd]
  ring

private theorem visc_parts (a z : ℝ) :
    (viscTerm a z).re = a / (1 + z ^ 2) ∧
    (viscTerm a z).im = a * z / (1 + z ^ 2) := by
  constructor <;>
    simp only [viscTerm, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
      mul_one, zero_add, sub_zero, zero_sub] <;> ring

private theorem heat_parts (b γ t : ℝ) :
    (heatTerm b γ t).re = b * ((γ + t ^ 2) / (1 + t ^ 2)) ∧
    -(heatTerm b γ t).im = b * ((γ - 1) * t / (1 + t ^ 2)) := by
  constructor <;>
    simp only [heatTerm, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
      mul_one, add_zero, zero_add, sub_zero] <;> ring

private theorem components {f : ℕ → ℂ} {z : ℂ} (h : HasSum f z) :
    HasSum (fun i => (f i).re) z.re ∧
    HasSum (fun i => (f i).im) z.im := by
  exact ⟨h.map Complex.reCLM.toLinearMap.toAddMonoidHom
      Complex.reCLM.continuous,
    h.map Complex.imCLM.toLinearMap.toAddMonoidHom
      Complex.imCLM.continuous⟩

namespace Gas

variable (g : Gas) (v t : Spectrum)

/-- Reduced viscous and thermal frequencies. -/
def y : ℝ := g.ω / g.ν

def x : ℝ := g.ω / g.d

def q : ℝ := (g.ω / g.c) ^ 2

theorem gamma_pos : 0 < g.γ := zero_lt_one.trans g.hγ

theorem alpha_pos : 0 < g.α := zero_lt_one.trans_le g.hα

theorem root_pos : 0 < √(g.γ) := Real.sqrt_pos.mpr g.gamma_pos

theorem y_pos : 0 < g.y := div_pos g.hω g.hν

theorem x_pos : 0 < g.x := div_pos g.hω g.hd

theorem q_pos : 0 < g.q := pow_pos (div_pos g.hω g.hc) 2

theorem visc_mass_pos : 0 < g.φ / g.α := div_pos g.hφ g.alpha_pos

/-- The denominator Y + iX in Dispersion.wavelength. -/
def den : ℂ :=
  I * (g.y : ℂ) * permeability v.a v.L g.ν g.ω

def heat : ℂ :=
  thermalFactor t.a t.L g.γ g.φ g.d g.ω

/-- The dimensional right hand side of the dispersion equation. -/
def square : ℂ :=
  (g.q : ℂ) * tortuosity v.a v.L g.φ g.ν g.ω * g.heat t

theorem den_sum (hv : v.Law (g.φ / g.α)) :
    HasSum (fun i => viscTerm (v.a i) (v.L i / g.y)) (g.den v) := by
  have hp : Summable (fun i => pole (v.a i) (v.L i) g.y) := by
    refine Summable.of_norm_bounded (hv.total.summable.div_const g.y) ?_
    intro i
    have h : g.y ≤ ‖(v.L i : ℂ) + I * (g.y : ℂ)‖ := by
      simpa [Complex.mul_im, abs_of_pos g.y_pos] using
        Complex.abs_im_le_norm ((v.L i : ℂ) + I * (g.y : ℂ))
    rw [pole, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hv.nonneg i)]
    exact div_le_div_of_nonneg_left (hv.nonneg i) g.y_pos h
  simp_rw [visc_change g.y_pos]
  exact hp.hasSum.mul_left (I * (g.y : ℂ))

theorem weight_total (ht : t.Law g.φ) :
    HasSum (fun i => t.a i / g.φ) 1 := by
  simpa only [div_self g.hφ.ne'] using ht.total.div_const g.φ

theorem heat_sum (ht : t.Law g.φ) :
    HasSum (fun i => heatTerm (t.a i / g.φ) g.γ (g.x / t.L i))
      (g.heat t) := by
  have hp : Summable (fun i => pole (t.a i * t.L i) (t.L i) g.x) := by
    refine Summable.of_norm_bounded ht.total.summable ?_
    intro i
    have h := norm_pole_le
      (mul_nonneg (ht.nonneg i) (ht.positive i).le) (ht.positive i) g.x
    rwa [mul_div_cancel_right₀ _ (ht.positive i).ne'] at h
  have he :
      (fun i => heatTerm (t.a i / g.φ) g.γ (g.x / t.L i)) =
      (fun i => ((t.a i / g.φ : ℝ) : ℂ) +
        ((g.γ : ℂ) - 1) / (g.φ : ℂ) *
          pole (t.a i * t.L i) (t.L i) g.x) := by
    funext i
    exact heat_change g.hφ (ht.positive i) (t.a i) g.γ g.x
  rw [he]
  have h := hasSum_complex_of_real (g.weight_total t ht)
  rw [Complex.ofReal_one] at h
  exact h.add (hp.hasSum.mul_left (((g.γ : ℂ) - 1) / (g.φ : ℂ)))

/-- The original viscous residues are retained without rescaling. -/
def viscous (hv : v.Law (g.φ / g.α)) :
    Attenuation.Viscous (g.den v).im (g.den v).re where
  mass := v.a
  rate := fun i => v.L i / g.y
  mass_nonneg := hv.nonneg
  nontrivial := by
    by_contra! hn
    have hz : HasSum (fun _ : ℕ => (0 : ℝ)) 0 := hasSum_zero
    exact g.visc_mass_pos.not_ge (hasSum_le hn hv.total hz)
  rate_pos := fun i => div_pos (hv.positive i) g.y_pos
  realSum := by
    convert (components (g.den_sum v hv)).2 using 1
    funext i
    exact (visc_parts (v.a i) (v.L i / g.y)).2.symm
  lossSum := by
    convert (components (g.den_sum v hv)).1 using 1
    funext i
    exact (visc_parts (v.a i) (v.L i / g.y)).1.symm

def thermal (ht : t.Law g.φ) :
    Attenuation.Thermal g.γ (g.heat t).re (-(g.heat t).im) where
  weight := fun i => t.a i / g.φ
  t := fun i => g.x / t.L i
  weight_nonneg := fun i => div_nonneg (ht.nonneg i) g.hφ.le
  total := g.weight_total t ht
  time_pos := fun i => div_pos g.x_pos (ht.positive i)
  realSum := by
    convert (components (g.heat_sum t ht)).1 using 1
    funext i
    exact (heat_parts (t.a i / g.φ) g.γ (g.x / t.L i)).1.symm
  lossSum := by
    convert (components (g.heat_sum t ht)).2.neg using 1
    funext i
    exact (heat_parts (t.a i / g.φ) g.γ (g.x / t.L i)).2.symm

theorem den_ne (hv : v.Law (g.φ / g.α)) : g.den v ≠ 0 := by
  have h := (Attenuation.viscous_positive (g.viscous v hv)).2
  intro he
  rw [he, Complex.zero_re] at h
  exact lt_irrefl _ h

theorem tortuosity_eq :
    tortuosity v.a v.L g.φ g.ν g.ω = (g.φ : ℂ) / g.den v := by
  unfold tortuosity den y
  rw [Complex.ofReal_div, ← mul_div_assoc, div_mul_eq_mul_div,
    div_div_eq_mul_div, Complex.ofReal_mul]

theorem cleared (hv : v.Law (g.φ / g.α)) :
    g.square v t * g.den v =
      ((g.q * g.φ : ℝ) : ℂ) * g.heat t := by
  rw [square, g.tortuosity_eq v, Complex.ofReal_mul]
  calc
    _ = (g.q : ℂ) * ((g.φ : ℂ) / g.den v * g.den v) * g.heat t := by ring
    _ = _ := by rw [div_mul_cancel₀ _ (g.den_ne v hv)]

/-- The dimensional dispersion equation supplies all the premises of
Dispersion.wavelength, including the common positive scale. -/
theorem wavelength (hv : v.Law (g.φ / g.α)) (ht : t.Law g.φ)
    (k : ℂ) (hr : 0 < k.re) (hk : k ^ 2 = g.square v t) :
    k.im < 0 ∧ |k.im| / k.re < √(g.γ) := by
  refine Dispersion.wavelength k g.hγ (mul_pos g.q_pos g.hφ) hr
    (g.viscous v hv) (g.thermal t ht) ?_
  rw [hk, neg_neg]
  exact g.cleared v t hv

end Gas

/-! ## Construction of the positive-real branch -/

private theorem lower_half {z p b : ℂ} {s : ℝ}
    (hs : 0 < s) (hX : 0 < p.im) (hY : 0 < p.re)
    (hB : 0 < b.re) (hC : 0 ≤ -b.im)
    (h : z * p = (s : ℂ) * b) : z.im < 0 := by
  have a := congrArg Complex.re h
  have c := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at a c
  have he : -z.im * (p.re ^ 2 + p.im ^ 2) =
      s * (p.im * b.re + p.re * (-b.im)) := by
    linear_combination p.im * a - p.re * c
  have hp : 0 < -z.im * (p.re ^ 2 + p.im ^ 2) := by
    rw [he]
    exact mul_pos hs (add_pos_of_pos_of_nonneg
      (mul_pos hX hB) (mul_nonneg hY.le hC))
  exact neg_pos.mp (pos_of_mul_pos_left hp (by positivity))

def forward (z : ℂ) : ℂ :=
  let x := √((‖z‖ + z.re) / 2)
  ⟨x, z.im / (2 * x)⟩

theorem forward_spec {z : ℂ} (hz : z.im < 0) :
    0 < (forward z).re ∧ (forward z) ^ 2 = z := by
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hp : 0 < (‖z‖ + z.re) * (‖z‖ - z.re) := by
    nlinarith only [hn, pow_pos (neg_pos.mpr hz) 2]
  have ha : 0 < (‖z‖ + z.re) / 2 :=
    half_pos (pos_of_mul_pos_left hp (sub_nonneg.mpr (Complex.re_le_norm z)))
  let x := √((‖z‖ + z.re) / 2)
  have hx : 0 < x := Real.sqrt_pos.mpr ha
  have hx2 : x ^ 2 = (‖z‖ + z.re) / 2 := Real.sq_sqrt ha.le
  have hd : z.im ^ 2 = 4 * x ^ 2 * (x ^ 2 - z.re) := by
    rw [hx2]
    linarith only [hn]
  have hy : (z.im / (2 * x)) ^ 2 = x ^ 2 - z.re := by
    rw [div_pow, hd]
    field_simp
    ring
  change 0 < x ∧ (⟨x, z.im / (2 * x)⟩ : ℂ) ^ 2 = z
  refine ⟨hx, ?_⟩
  apply Complex.ext <;> simp only [sq, Complex.mul_re, Complex.mul_im]
  · nlinarith only [hy]
  · field_simp
    ring

namespace Gas

variable (g : Gas) (v t : Spectrum)

theorem square_im (hv : v.Law (g.φ / g.α)) (ht : t.Law g.φ) :
    (g.square v t).im < 0 := by
  obtain ⟨hX, hY⟩ := Attenuation.viscous_positive (g.viscous v hv)
  obtain ⟨hB, hC, _⟩ := Attenuation.thermal_sector g.hγ (g.thermal t ht)
  exact lower_half (mul_pos g.q_pos g.hφ) hX hY
    (zero_lt_one.trans_le hB) hC (g.cleared v t hv)

def wave : ℂ := forward (g.square v t)

theorem wave_spec (hv : v.Law (g.φ / g.α)) (ht : t.Law g.φ) :
    0 < (g.wave v t).re ∧
    (g.wave v t) ^ 2 = g.square v t ∧
    (g.wave v t).im < 0 ∧
    |(g.wave v t).im| / (g.wave v t).re < √(g.γ) := by
  obtain ⟨hr, he⟩ := forward_spec (g.square_im v t hv ht)
  exact ⟨hr, he, g.wavelength v t hv ht _ hr he⟩

theorem wave_unique (hv : v.Law (g.φ / g.α)) (ht : t.Law g.φ)
    (k : ℂ) (hr : 0 < k.re) (hk : k ^ 2 = g.square v t) :
    k = g.wave v t := by
  obtain ⟨hw, he, _⟩ := g.wave_spec v t hv ht
  have h : (k - g.wave v t) * (k + g.wave v t) = 0 := by
    linear_combination hk - he
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · have ha := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at ha
    linarith

end Gas

/-! ## Dimensional single-pole spectra and their static data -/

def atom (m l : ℝ) : Spectrum where
  a := Attenuation.pole m
  L := fun _ => l

theorem atom_total (m : ℝ) : HasSum (Attenuation.pole m) m := by
  convert hasSum_single (0 : ℕ) (f := Attenuation.pole m)
    (fun i hi => by simp [Attenuation.pole, hi]) using 1
  simp [Attenuation.pole]

theorem atom_law {m l : ℝ} (hm : 0 < m) (hl : 0 < l) :
    (atom m l).Law m where
  nonneg := by
    intro i
    by_cases hi : i = 0 <;> simp [atom, Attenuation.pole, hi, hm.le]
  positive := fun _ => hl
  total := atom_total m

def Spectrum.k₀ (v : Spectrum) : ℝ := ∑' i, v.a i / v.L i

def Spectrum.alpha₀ (v : Spectrum) (φ : ℝ) : ℝ :=
  φ * (∑' i, v.a i / v.L i ^ 2) / v.k₀ ^ 2

theorem atom_first (m l : ℝ) : (atom m l).k₀ = m / l :=
  ((atom_total m).div_const l).tsum_eq

theorem atom_second (m l : ℝ) :
    (∑' i, (atom m l).a i / (atom m l).L i ^ 2) = m / l ^ 2 :=
  ((atom_total m).div_const (l ^ 2)).tsum_eq

private theorem sum_at_zero {f : ℕ → ℂ} {z : ℂ}
    (h : HasSum f z) (hz : ∀ i, i ≠ 0 → f i = 0) : z = f 0 :=
  h.unique (hasSum_single (0 : ℕ) (f := f) hz)

namespace Gas

variable (g : Gas)

/-- The thermal eigenvalue is independent of the path parameter. -/
def lambdaT : ℝ := g.x / √(g.γ)

def lambdaV (r : ℝ) : ℝ := r * g.lambdaT

def vAtom (r : ℝ) : Spectrum := atom (g.φ / g.α) (g.lambdaV r)

def tAtom : Spectrum := atom g.φ g.lambdaT

theorem lambdaT_pos : 0 < g.lambdaT := div_pos g.x_pos g.root_pos

theorem lambdaV_pos {r : ℝ} (hr : 0 < r) : 0 < g.lambdaV r :=
  mul_pos hr g.lambdaT_pos

theorem vAtom_law {r : ℝ} (hr : 0 < r) :
    (g.vAtom r).Law (g.φ / g.α) :=
  atom_law g.visc_mass_pos (g.lambdaV_pos hr)

theorem tAtom_law : g.tAtom.Law g.φ :=
  atom_law g.hφ g.lambdaT_pos

theorem thermal_time : g.x / g.lambdaT = √(g.γ) := by
  rw [lambdaT, div_div_eq_mul_div, mul_div_cancel_left₀ _ g.x_pos.ne']

theorem tuning :
    (g.ω / g.ν) * (g.ν / g.d) / g.lambdaT = √(g.γ) := by
  have he : g.ω / g.ν * (g.ν / g.d) = g.x := by
    have hn := g.hν
    have hd := g.hd
    unfold x
    field_simp
  rw [he, g.thermal_time]

theorem pole_ratio (r : ℝ) : g.lambdaV r / g.lambdaT = r :=
  mul_div_cancel_right₀ r g.lambdaT_pos.ne'

theorem pole_ratio_top :
    Tendsto (fun r => g.lambdaV r / g.lambdaT) atTop atTop := by
  simp only [g.pole_ratio]
  exact tendsto_id

theorem pole_statics (r : ℝ) (hr : 1 ≤ r) :
    0 < (g.vAtom r).k₀ ∧
    (g.vAtom r).k₀ ≤ g.tAtom.k₀ ∧
    (g.vAtom r).alpha₀ g.φ = g.α := by
  have hl := g.lambdaV_pos (zero_lt_one.trans_le hr)
  have hp := g.hφ
  have ha := g.alpha_pos
  simp only [Spectrum.alpha₀, vAtom, tAtom, atom_first, atom_second]
  refine ⟨div_pos g.visc_mass_pos hl, ?_, ?_⟩
  · calc
      _ ≤ g.φ / g.lambdaV r :=
        div_le_div_of_nonneg_right (div_le_self hp.le g.hα) hl.le
      _ ≤ _ := div_le_div_of_nonneg_left hp.le g.lambdaT_pos
        (le_mul_of_one_le_left g.lambdaT_pos.le hr)
  · field_simp

theorem atom_den (r : ℝ) (hr : 0 < r) :
    g.den (g.vAtom r) =
      viscTerm (g.φ / g.α) (g.lambdaV r / g.y) := by
  have h := sum_at_zero (g.den_sum (g.vAtom r) (g.vAtom_law hr))
    (by
      intro i hi
      simp [vAtom, atom, Attenuation.pole, hi, viscTerm])
  simpa [vAtom, atom, Attenuation.pole] using h

theorem atom_tortuosity (r : ℝ) (hr : 0 < r) :
    tortuosity (g.vAtom r).a (g.vAtom r).L g.φ g.ν g.ω =
      (g.α : ℂ) * (1 - I * ((g.lambdaV r / g.y : ℝ) : ℂ)) := by
  rw [g.tortuosity_eq, g.atom_den r hr, viscTerm, div_div_eq_mul_div,
    ← div_mul_eq_mul_div, ← Complex.ofReal_div, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ g.hφ.ne']

theorem atom_heat_term :
    g.heat g.tAtom = heatTerm 1 g.γ (√(g.γ)) := by
  have h := sum_at_zero (g.heat_sum g.tAtom g.tAtom_law)
    (by
      intro i hi
      simp [tAtom, atom, Attenuation.pole, hi, heatTerm])
  simpa [tAtom, atom, Attenuation.pole, div_self g.hφ.ne',
    g.thermal_time] using h

end Gas

/-! ## A scale-independent formula for the attenuation ratio -/

def squareRatio (z : ℂ) : ℝ := -z.im / (‖z‖ + z.re)

private theorem norm_add_re_sq (k : ℂ) :
    ‖k ^ 2‖ + (k ^ 2).re = 2 * k.re ^ 2 := by
  rw [norm_pow, Complex.sq_norm, Complex.normSq_apply, sq k, Complex.mul_re]
  ring

theorem squareRatio_sq {k : ℂ} (hr : 0 < k.re) (hi : k.im < 0) :
    squareRatio (k ^ 2) = |k.im| / k.re := by
  rw [squareRatio, norm_add_re_sq, abs_of_neg hi, sq k, Complex.mul_im]
  field_simp
  ring

theorem squareRatio_scale {a : ℝ} (ha : 0 < a) (z : ℂ) :
    squareRatio ((a : ℂ) * z) = squareRatio z := by
  simp only [squareRatio, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  rw [← mul_neg, ← mul_add, mul_div_mul_left _ _ ha.ne']

def limitRoot (s : ℝ) : ℂ := ⟨1, -s⟩

def tilted (s u : ℝ) : ℂ :=
  (1 + I * (u : ℂ)) * limitRoot s ^ 2

private theorem tuned_term (s : ℝ) :
    heatTerm 1 (s ^ 2) s =
      I * ((s / (1 + s ^ 2) : ℝ) : ℂ) * limitRoot s ^ 2 := by
  apply Complex.ext <;>
    simp only [heatTerm, limitRoot, sq, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
      mul_one, zero_add, add_zero, sub_zero, zero_sub] <;> ring

private theorem rotate {z : ℝ} (hz : 0 < z) :
    (1 - I * (z : ℂ)) * I =
      (z : ℂ) * (1 + I * ((z⁻¹ : ℝ) : ℂ)) := by
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, zero_mul,
      mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero,
      zero_sub, neg_neg, mul_inv_cancel₀ hz.ne']

private theorem tilted_limit {s : ℝ} (hs : 0 < s)
    {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun r => squareRatio (tilted s (u r))) atTop (𝓝 s) := by
  have hc : Continuous (tilted s) := by
    unfold tilted
    fun_prop
  have he : tilted s 0 = limitRoot s ^ 2 := by simp [tilted]
  have h : Tendsto (fun r => tilted s (u r)) atTop
      (𝓝 (limitRoot s ^ 2)) := by
    rw [← he]
    exact (hc.tendsto 0).comp hu
  have hn : ‖limitRoot s ^ 2‖ + (limitRoot s ^ 2).re ≠ 0 := by
    rw [norm_add_re_sq]
    norm_num [limitRoot]
  have ha : squareRatio (limitRoot s ^ 2) = s := by
    have hr : 0 < (limitRoot s).re := zero_lt_one
    have hi : (limitRoot s).im < 0 := neg_neg_of_pos hs
    rw [squareRatio_sq hr hi]
    change |-s| / 1 = s
    rw [abs_neg, abs_of_pos hs, div_one]
  have H : Tendsto (fun r => squareRatio (tilted s (u r))) atTop
      (𝓝 (squareRatio (limitRoot s ^ 2))) :=
    ((Complex.continuous_im.tendsto _).comp h).neg.div
      (h.norm.add ((Complex.continuous_re.tendsto _).comp h)) hn
  rwa [ha] at H

namespace Gas

variable (g : Gas)

theorem atom_heat :
    g.heat g.tAtom =
      I * ((√(g.γ) / (1 + g.γ) : ℝ) : ℂ) * limitRoot (√(g.γ)) ^ 2 := by
  rw [g.atom_heat_term]
  simpa only [Real.sq_sqrt g.gamma_pos.le] using tuned_term (√(g.γ))

def pathScale (r : ℝ) : ℝ :=
  g.q * g.α * (g.lambdaV r / g.y) * (√(g.γ) / (1 + g.γ))

theorem pathScale_pos {r : ℝ} (hr : 0 < r) : 0 < g.pathScale r :=
  mul_pos (mul_pos (mul_pos g.q_pos g.alpha_pos)
    (div_pos (g.lambdaV_pos hr) g.y_pos))
    (div_pos g.root_pos (add_pos zero_lt_one g.gamma_pos))

/-- Exact factorization of the dimensional dispersion square.
Only its positive real scale diverges. -/
theorem atom_square (r : ℝ) (hr : 0 < r) :
    g.square (g.vAtom r) g.tAtom =
      (g.pathScale r : ℂ) *
        tilted (√(g.γ)) ((g.lambdaV r / g.y)⁻¹) := by
  have hz := div_pos (g.lambdaV_pos hr) g.y_pos
  rw [square, g.atom_tortuosity r hr, g.atom_heat, pathScale, tilted]
  simp only [Complex.ofReal_mul]
  calc
    _ = (g.q : ℂ) * (g.α : ℂ) *
        ((1 - I * ((g.lambdaV r / g.y : ℝ) : ℂ)) * I) *
        ((√(g.γ) / (1 + g.γ) : ℝ) : ℂ) *
        limitRoot (√(g.γ)) ^ 2 := by ring
    _ = _ := by rw [rotate hz]; ring

theorem inverse_rate_limit :
    Tendsto (fun r => (g.lambdaV r / g.y)⁻¹) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have h := ht.const_mul (g.y / g.lambdaT)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hy := g.y_pos
  have hl := g.lambdaT_pos
  change (g.y / g.lambdaT) * r⁻¹ = (r * g.lambdaT / g.y)⁻¹
  field_simp

/-- The positive-real wavenumber of the dimensional one-pole pair. -/
def pathK (r : ℝ) : ℂ := g.wave (g.vAtom r) g.tAtom

theorem path_spec (r : ℝ) (hr : 0 < r) :
    0 < (g.pathK r).re ∧
    (g.pathK r) ^ 2 = g.square (g.vAtom r) g.tAtom ∧
    (g.pathK r).im < 0 ∧
    |(g.pathK r).im| / (g.pathK r).re < √(g.γ) :=
  g.wave_spec (g.vAtom r) g.tAtom (g.vAtom_law hr) g.tAtom_law

theorem path_limit :
    Tendsto (fun r => |(g.pathK r).im| / (g.pathK r).re)
      atTop (𝓝 (√(g.γ))) := by
  have h := tilted_limit g.root_pos g.inverse_rate_limit
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  obtain ⟨hk, he, hi, _⟩ := g.path_spec r hr
  calc
    _ = squareRatio (g.square (g.vAtom r) g.tAtom) := by
      rw [g.atom_square r hr, squareRatio_scale (g.pathScale_pos hr)]
    _ = _ := by
      rw [← he]
      exact squareRatio_sq hk hi

/-- Line 571 with fixed dimensional constants and fixed thermal tuning.
The parameter is exactly λν/λκ. The static side conditions hold
throughout the tail r ≥ 1. -/
theorem single_pole_path :
    (g.ω / g.ν) * (g.ν / g.d) / g.lambdaT = √(g.γ) ∧
    Tendsto (fun r => g.lambdaV r / g.lambdaT) atTop atTop ∧
    (∀ r : ℝ, 0 < r →
      (g.vAtom r).Law (g.φ / g.α) ∧ g.tAtom.Law g.φ ∧
      0 < (g.pathK r).re ∧
      (g.pathK r) ^ 2 =
        (((g.ω / g.c) ^ 2 : ℝ) : ℂ) *
          tortuosity (g.vAtom r).a (g.vAtom r).L g.φ g.ν g.ω *
          thermalFactor g.tAtom.a g.tAtom.L g.γ g.φ g.d g.ω ∧
      (g.pathK r).im < 0 ∧
      |(g.pathK r).im| / (g.pathK r).re < √(g.γ)) ∧
    (∀ r : ℝ, 1 ≤ r →
      0 < (g.vAtom r).k₀ ∧ (g.vAtom r).k₀ ≤ g.tAtom.k₀ ∧
      (g.vAtom r).alpha₀ g.φ = g.α) ∧
    Tendsto (fun r => |(g.pathK r).im| / (g.pathK r).re)
      atTop (𝓝 (√(g.γ))) := by
  refine ⟨g.tuning, g.pole_ratio_top, ?_, g.pole_statics, g.path_limit⟩
  intro r hr
  exact ⟨g.vAtom_law hr, g.tAtom_law, g.path_spec r hr⟩

/-- Every smaller proposed ceiling fails arbitrarily far along the
same admissible path. -/
theorem sharp (b R : ℝ) (hb : b < √(g.γ)) :
    ∃ r : ℝ, 1 ≤ r ∧ R < g.lambdaV r / g.lambdaT ∧
      b < |(g.pathK r).im| / (g.pathK r).re ∧
      |(g.pathK r).im| / (g.pathK r).re < √(g.γ) := by
  have h₁ := (tendsto_order.1 g.path_limit).1 b hb
  have h₂ := g.pole_ratio_top.eventually (eventually_gt_atTop R)
  obtain ⟨r, hr, hR, hratio⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (h₂.and h₁)).exists
  have hp := zero_lt_one.trans_le hr
  exact ⟨r, hr, hR, hratio, (g.path_spec r hp).2.2.2⟩

end Gas

end Thermoviscous.GasPath
