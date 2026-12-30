-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.GasPath
public import Thermoviscous.Transition
@[expose] public section
noncomputable section
namespace Thermoviscous.Excursion

open Filter Topology

set_option maxHeartbeats 2000000

/-!
Remark 6.3.

The boundary is the stated Stieltjes effective-fluid model in GasPath
and Expansions. Both spectra, every dimensional constant, the static
moments and the positive-real wave branch are supplied explicitly.
There are no additional analytical or numerical hypotheses.

We choose units with ν = c₀ = 1. The two active indices are 0 and 1,
in the printed order. The remaining indices carry zero mass.

The certificate establishes an excursion at a specified finite
frequency. Global maximality and simultaneous realization of the
spectra by a pore geometry are outside the assertion.

-/

/-! ## The gas and the two spectral resolutions -/

def air : GasPath.Gas where
  γ := 7 / 5
  φ := 1 / 2
  α := 3 / 2
  ν := 1
  d := 100 / 71
  ω := 2227 / 1000
  c := 1
  hγ := by norm_num
  hφ := by norm_num
  hφ₁ := by norm_num
  hα := by norm_num
  hν := by norm_num
  hd := by norm_num
  hω := by norm_num
  hc := by norm_num

theorem air_data :
    air.γ = 7 / 5 ∧
    air.φ = 1 / 2 ∧ 0 < air.φ ∧ air.φ < 1 ∧
    air.α = 3 / 2 ∧ 1 < air.α ∧
    air.φ / air.α = 1 / 3 ∧
    air.ν / air.d = 71 / 100 ∧
    air.y = 2227 / 1000 ∧
    air.x = 158117 / 100000 ∧
    air.x = (air.ν / air.d) * air.y ∧
    air.q = (2227 / 1000) ^ 2 := by
  norm_num [GasPath.Gas.y, GasPath.Gas.x, GasPath.Gas.q, air]

def weight (i : ℕ) : ℝ :=
  if i = 0 then 1 - 1 / 100000
  else if i = 1 then 1 / 100000
  else 0

def twoPole (m high : ℝ) : GasPath.Spectrum where
  a := fun i => m * weight i
  L := fun i => if i = 1 then 1 / 10000 else high

def visc : GasPath.Spectrum := twoPole (air.φ / air.α) 10000

def therm : GasPath.Spectrum := twoPole air.φ 1

private theorem weight_tail (i : ℕ) : weight (i + 2) = 0 := by
  have h₁ : i + 2 ≠ 1 := by omega
  simp [weight, h₁]

private theorem weight_nonneg (i : ℕ) : 0 ≤ weight i := by
  unfold weight
  split
  · norm_num
  · split <;> norm_num

/-- A finite-support certificate for all the real series below. -/
private theorem sum_two {f : ℕ → ℝ} {s : ℝ}
    (htail : ∀ i, f (i + 2) = 0)
    (hs : f 0 + f 1 = s) : HasSum f s := by
  apply (hasSum_nat_add_iff' 2).mp
  have hsum : (∑ i ∈ Finset.range 2, f i) = s := by
    change (∑ i ∈ Finset.range (1 + 1), f i) = s
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    exact hs
  have hz : (fun i : ℕ => f (i + 2)) = (fun _ : ℕ => (0 : ℝ)) :=
    funext htail
  rw [hz, hsum, sub_self]
  exact hasSum_zero

theorem weight_total : HasSum weight 1 := by
  apply sum_two weight_tail
  norm_num [weight]

private theorem two_law {m high : ℝ} (hm : 0 < m) (hh : 0 < high) :
    (twoPole m high).Law m where
  nonneg := by
    intro i
    exact mul_nonneg hm.le (weight_nonneg i)
  positive := by
    intro i
    change 0 < (if i = 1 then (1 : ℝ) / 10000 else high)
    split
    · norm_num
    · exact hh
  total := by
    have h := weight_total.mul_left m
    rw [mul_one] at h
    exact h

theorem visc_law : visc.Law (air.φ / air.α) :=
  two_law (high := 10000) air.visc_mass_pos (by norm_num)

theorem therm_law : therm.Law air.φ :=
  two_law (high := 1) air.hφ (by norm_num)

theorem normalized :
    HasSum (fun i => visc.a i / (air.φ / air.α)) 1 ∧
    HasSum (fun i => therm.a i / air.φ) 1 := by
  refine ⟨?_, air.weight_total therm therm_law⟩
  simpa only [div_self air.visc_mass_pos.ne'] using
    visc_law.total.div_const (air.φ / air.α)

theorem pole_data :
    visc.a 0 = (1 / 3) * (1 - 1 / 100000) ∧
    visc.a 1 = (1 / 3) * (1 / 100000) ∧
    therm.a 0 = (1 / 2) * (1 - 1 / 100000) ∧
    therm.a 1 = (1 / 2) * (1 / 100000) ∧
    visc.L 0 = 10000 ∧ therm.L 0 = 1 ∧
    visc.L 1 = 1 / 10000 ∧ therm.L 1 = 1 / 10000 := by
  norm_num [visc, therm, twoPole, weight, air]

/-- Both minima are attained by the active atom at index 1.
The displayed ordering even holds index by index. -/
theorem pole_support (i : ℕ) :
    (0 < visc.a i ↔ i = 0 ∨ i = 1) ∧
    (0 < therm.a i ↔ i = 0 ∨ i = 1) ∧
    1 / 10000 ≤ therm.L i ∧ therm.L i ≤ visc.L i := by
  by_cases h₀ : i = 0
  · subst i
    norm_num [visc, therm, twoPole, weight, air]
  by_cases h₁ : i = 1
  · subst i
    norm_num [visc, therm, twoPole, weight, air]
  norm_num [visc, therm, twoPole, weight, air, h₀, h₁]

/-! ## Static inverse moments and the transition threshold -/

theorem visc_moments :
    HasSum (fun i => visc.a i / visc.L i)
      (100099999 / 3000000000) ∧
    HasSum (fun i => visc.a i / visc.L i ^ 2)
      (10000000000099999 / 30000000000000) := by
  constructor
  all_goals
    apply sum_two
    · intro i
      simp [visc, twoPole, weight_tail]
    · norm_num [visc, twoPole, weight, air]

theorem therm_moment :
    HasSum (fun i => therm.a i / therm.L i)
      (109999 / 200000) := by
  apply sum_two
  · intro i
    simp [therm, twoPole, weight_tail]
  · norm_num [therm, twoPole, weight, air]

theorem static_values :
    visc.k₀ = 100099999 / 3000000000 ∧
    therm.k₀ = 109999 / 200000 ∧
    visc.alpha₀ air.φ =
      1500000000014999850000 / 10020009799800001 := by
  obtain ⟨h₁, h₂⟩ := visc_moments
  refine ⟨h₁.tsum_eq, therm_moment.tsum_eq, ?_⟩
  rw [GasPath.Spectrum.alpha₀, h₂.tsum_eq,
    GasPath.Spectrum.k₀, h₁.tsum_eq]
  norm_num [air]

theorem static_order :
    0 < visc.k₀ ∧ visc.k₀ < therm.k₀ ∧
    air.α < visc.alpha₀ air.φ := by
  obtain ⟨hv, ht, ha⟩ := static_values
  rw [hv, ht, ha]
  norm_num [air]

def G : ℝ := therm.k₀ / (visc.alpha₀ air.φ * visc.k₀)

theorem G_value :
    G = 11010899790001 / 100000000000999990 := by
  obtain ⟨hv, ht, ha⟩ := static_values
  rw [G, hv, ht, ha]
  norm_num

theorem G_bounds :
    110108997 / 1000000000000 < G ∧
    G < 110108998 / 1000000000000 := by
  rw [G_value]
  norm_num

theorem critical_value :
    Transition.critical air.γ (air.ν / air.d) = 350 / 71 := by
  norm_num [Transition.critical, air]

theorem G_lt_critical :
    G < Transition.critical air.γ (air.ν / air.d) := by
  rw [G_value, critical_value]
  norm_num

/-! ## Exact dynamic coordinates at the sample frequency

The denominator is Y + iX and the thermal factor is B - iC.
Gas.viscous and Gas.thermal already identify the four real series
with the coordinates of the actual dimensional response.
-/

theorem visc_response :
    (air.den visc).re =
      49841259279514357940471 / 14878587767907838543088700000 ∧
    (air.den visc).im =
      110447829265600517871083 / 1487858776790783854308870000 := by
  refine ⟨(air.viscous visc visc_law).lossSum.unique ?_,
    (air.viscous visc visc_law).realSum.unique ?_⟩
  all_goals
    apply sum_two
    · intro i
      simp [GasPath.Gas.viscous, visc, twoPole, weight_tail]
    · norm_num [GasPath.Gas.viscous, GasPath.Gas.y,
        visc, twoPole, weight, air]

theorem therm_response :
    (air.heat therm).re =
      2437655222320659535038189 / 2187647864529203434052500 ∧
    -(air.heat therm).im =
      3953041344724863861057613 / 21876478645292034340525000 := by
  refine ⟨(air.thermal therm therm_law).realSum.unique ?_,
    (air.thermal therm therm_law).lossSum.unique ?_⟩
  all_goals
    apply sum_two
    · intro i
      simp [GasPath.Gas.thermal, therm, twoPole, weight_tail]
    · norm_num [GasPath.Gas.thermal, GasPath.Gas.x,
        therm, twoPole, weight, air]

/-! ## A rational comparison on the physical wave branch

For x = Re k and y = -Im k the sign certificate factors as
2 (r x - y) (x + r y) |D|².
This avoids taking any numerical square root.
-/

private def score (D H : ℂ) (r : ℝ) : ℝ :=
  2 * r * (D.re * H.re - D.im * (-H.im)) +
    (r ^ 2 - 1) * (D.re * (-H.im) + D.im * H.re)

private theorem score_test {k D H : ℂ} {s r : ℝ}
    (hx : 0 < k.re) (hi : k.im < 0) (hd : 0 < D.re)
    (hs : 0 < s) (hr : 0 < r)
    (he : k ^ 2 * D = (s : ℂ) * H) :
    (score D H r < 0 → r < |k.im| / k.re) ∧
    (0 < score D H r → |k.im| / k.re < r) := by
  have a := congrArg Complex.re he
  have b := congrArg Complex.im he
  simp only [sq, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero] at a b
  have hp :
      0 < 2 * (k.re + r * (-k.im)) * (D.re ^ 2 + D.im ^ 2) :=
    mul_pos
      (mul_pos (by norm_num) (add_pos hx (mul_pos hr (neg_pos.mpr hi))))
      (add_pos_of_pos_of_nonneg (pow_pos hd 2) (sq_nonneg _))
  have hfac :
      (r * k.re - (-k.im)) *
        (2 * (k.re + r * (-k.im)) * (D.re ^ 2 + D.im ^ 2)) =
      s * score D H r := by
    unfold score
    linear_combination
      (2 * r * D.re + (r ^ 2 - 1) * D.im) * a +
      (2 * r * D.im - (r ^ 2 - 1) * D.re) * b
  rw [abs_of_neg hi, lt_div_iff₀ hx, div_lt_iff₀ hx]
  constructor
  · intro h
    have hn := mul_neg_of_pos_of_neg hs h
    rw [← hfac] at hn
    exact lt_of_not_ge fun hle =>
      hn.not_ge (mul_nonneg (sub_nonneg.mpr hle) hp.le)
  · intro h
    have hn := mul_pos hs h
    rw [← hfac] at hn
    exact sub_pos.mp (pos_of_mul_pos_left hn hp.le)

private theorem sample_signs :
    score (air.den visc) (air.heat therm) (11229162 / 10000000) < 0 ∧
    0 < score (air.den visc) (air.heat therm) (11229163 / 10000000) := by
  obtain ⟨hY, hX⟩ := visc_response
  obtain ⟨hB, hC⟩ := therm_response
  unfold score
  rw [hY, hX, hB, hC]
  norm_num

def attenuationRatio (g : GasPath.Gas) : ℝ :=
  |(g.wave visc therm).im| / (g.wave visc therm).re

theorem ratio_bounds :
    11229162 / 10000000 < attenuationRatio air ∧
    attenuationRatio air < 11229163 / 10000000 := by
  obtain ⟨hx, hk, hi, _⟩ :=
    air.wave_spec visc therm visc_law therm_law
  have hd :=
    (Attenuation.viscous_positive (air.viscous visc visc_law)).2
  have he := air.cleared visc therm visc_law
  rw [← hk] at he
  have test (r : ℝ) (hr : 0 < r) :=
    score_test hx hi hd (mul_pos air.q_pos air.hφ) hr he
  exact ⟨(test (11229162 / 10000000) (by norm_num)).1 sample_signs.1,
    (test (11229163 / 10000000) (by norm_num)).2 sample_signs.2⟩

/-! ## The same model at small positive frequencies -/

def airAt (w : ℝ) (hw : 0 < w) : GasPath.Gas :=
  { air with ω := w, hω := hw }

theorem airAt_sample :
    airAt (2227 / 1000) (by norm_num) = air := rfl

/-- The explicit spectra supply every moment hypothesis of the
low-frequency theorem. The sign conclusion concerns Gas.wave itself. -/
theorem sub_darcy_near_zero :
    ∀ᶠ w in 𝓝[>] (0 : ℝ),
      ∃ hw : 0 < w, attenuationRatio (airAt w hw) < 1 := by
  obtain ⟨h₁, h₂⟩ := visc_moments
  have hk := static_order.1
  have hα := air.alpha_pos.trans static_order.2.2
  obtain ⟨ha, hb, hr, hs⟩ :=
    Expansions.low_frequency_inputs
      visc.a visc.L therm.a therm.L
      air.γ (air.ν / air.d) (visc.alpha₀ air.φ)
      visc.k₀ therm.k₀ air.φ air.ν air.d
      (∑' i, visc.a i / visc.L i ^ 2)
      visc_law.nonneg visc_law.positive
      therm_law.nonneg therm_law.positive
      air.hφ air.hν air.hd hk rfl
      h₁.summable.hasSum h₂.summable.hasSum rfl
      therm_law.total therm_moment.summable.hasSum
  let A := Expansions.tortuosity visc.a visc.L air.φ air.ν
  let B := Expansions.thermalFactor therm.a therm.L air.γ air.φ air.d
  have hlim := Transition.low_frequency
    (fun w => (A w).re) (fun w => -(A w).im)
    (fun w => (B w).re) (fun w => -(B w).im)
    air.γ (air.ν / air.d) (visc.alpha₀ air.φ)
    visc.k₀ therm.k₀ air.φ air.ν
    air.hγ (div_pos air.hν air.hd) hα hk air.hφ air.hν
    ha hb hr hs
  have hsmall := hlim.2.2.2 G_lt_critical
  filter_upwards [hsmall, self_mem_nhdsWithin] with w hp hw
  have hw' : 0 < w := hw
  refine ⟨hw', ?_⟩
  let g := airAt w hw'
  have hprod : 0 < (A w * B w).re := by
    simpa only [Complex.mul_re, neg_mul_neg] using hp
  obtain ⟨hx, he, _⟩ := g.wave_spec visc therm visc_law therm_law
  rw [GasPath.Gas.square, mul_assoc] at he
  change (g.wave visc therm) ^ 2 = (g.q : ℂ) * (A w * B w) at he
  have hsq :
      (g.wave visc therm).re ^ 2 - (g.wave visc therm).im ^ 2 =
        g.q * (A w * B w).re := by
    simpa only [sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using congrArg Complex.re he
  exact (Transition.attenuation_sign _ _ _ _ hx g.q_pos hsq).2.mpr hprod

/-! ## Remark 6.3 -/

/-- An unconditional model-level witness. The static invariant is
strictly subcritical, the wave is below the unit ratio near zero, and its
attenuation ratio exceeds one at the specified rational frequency. -/
theorem finite_frequency_excursion :
    visc.Law (air.φ / air.α) ∧
    therm.Law air.φ ∧
    air.y = 2227 / 1000 ∧
    air.x = (71 / 100) * air.y ∧
    therm.k₀ / (visc.alpha₀ air.φ * visc.k₀) <
      Transition.critical air.γ (air.ν / air.d) ∧
    (∀ᶠ w in 𝓝[>] (0 : ℝ),
      ∃ hw : 0 < w, attenuationRatio (airAt w hw) < 1) ∧
    0 < (air.wave visc therm).re ∧
    (air.wave visc therm) ^ 2 = air.square visc therm ∧
    (air.wave visc therm).im < 0 ∧
    1 < |(air.wave visc therm).im| / (air.wave visc therm).re ∧
    11228 / 10000 < attenuationRatio air ∧
    attenuationRatio air < 11231 / 10000 ∧
    attenuationRatio air < Real.sqrt air.γ := by
  obtain ⟨hx, he, hi, hc⟩ :=
    air.wave_spec visc therm visc_law therm_law
  obtain ⟨hl, hu⟩ := ratio_bounds
  have hlo : 11228 / 10000 < attenuationRatio air :=
    lt_trans (by norm_num) hl
  have hhi : attenuationRatio air < 11231 / 10000 :=
    lt_trans hu (by norm_num)
  have hone : 1 < attenuationRatio air :=
    lt_trans (by norm_num) hlo
  exact ⟨visc_law, therm_law,
    by norm_num [GasPath.Gas.y, air],
    by norm_num [GasPath.Gas.x, GasPath.Gas.y, air],
    G_lt_critical, sub_darcy_near_zero,
    hx, he, hi, hone, hlo, hhi, hc⟩

end Thermoviscous.Excursion
