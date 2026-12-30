-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Pin
public import Thermoviscous.Rott
public import Thermoviscous.TransferMatch
public import Thermoviscous.CanonicalMoments
@[expose] public section
noncomputable section
namespace Thermoviscous.WindowEMP

open Filter
open scoped Topology
open TransferMatch (element)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-!
Remark 4.3, first sentence. Standing-wave efficiency at maximum power
in the narrow-pore limit.

The analytical input is the Dirichlet spectral resolution encoded by
`Pin.Spectrum`. For the plate specialization the additional classical
input is `CanonicalMoments.Resolution`. The model equations are the
fixed-pressure Rott power and entropy-drive laws in `Rott.Element`,
with c² = Λ Pr and the common spectral response in `TransferMatch.element`.
The latter uses the continued coefficients at Pr = 1.

Here x = ω / α_th, p = Pr, and the geometry is fixed in spectral units.
The velocity optimization is performed at each fixed (x,p,c).
The second optimization varies c over the positive-work window.

At fixed c > 0 the positive-work
domain eventually disappears. The ceiling is the limit of the optimized
EMP, or equivalently the maximum of the limiting EMP profiles obtained
by suitable joint scaling of c and x. For t > 1 the scaling is

  c / x → m₂ / (2 m₁ √t).

The exact finite-frequency test is proved in `Band.work_iff`.
At the limiting threshold the leading coefficient alone does not
determine whether work is positive.

The argument includes all couplings in the moving feasible set.
It makes no claim of an all-frequency ceiling for general geometries.
-/

/-! ## The scalar optimization -/

/-- The reciprocal parameter z = 1/t keeps the feasible interval bounded. -/
def curve (k z : ℝ) : ℝ :=
  z * (1 - z) / (2 * (2 * k - z))

def profile (k t : ℝ) : ℝ :=
  (t - 1) / (2 * t * (2 * k * t - 1))

def tOpt (k : ℝ) : ℝ :=
  1 + Real.sqrt (1 - 1 / (2 * k))

def zOpt (k : ℝ) : ℝ :=
  2 * k - Real.sqrt (2 * k * (2 * k - 1))

def capValue (k : ℝ) : ℝ :=
  zOpt k - 1 / 2

theorem tOpt_gt {k : ℝ} (hk : 1 < 2 * k) : 1 < tOpt k := by
  have hp : 0 < 2 * k := zero_lt_one.trans hk
  have hr : 0 < 1 - 1 / (2 * k) :=
    sub_pos.mpr ((div_lt_one hp).2 hk)
  unfold tOpt
  linarith only [Real.sqrt_pos.mpr hr]

theorem zOpt_eq {k : ℝ} (hk : 1 < 2 * k) :
    zOpt k = 1 / tOpt k := by
  have hp : 0 < 2 * k := zero_lt_one.trans hk
  have hk0 : 0 < k := by linarith
  have hr : 0 < 1 - 1 / (2 * k) :=
    sub_pos.mpr ((div_lt_one hp).2 hk)
  have he :
      (2 * k * Real.sqrt (1 - 1 / (2 * k))) ^ 2 =
        2 * k * (2 * k - 1) := by
    rw [mul_pow, Real.sq_sqrt hr.le]
    field_simp
  have hs :
      2 * k * Real.sqrt (1 - 1 / (2 * k)) =
        Real.sqrt (2 * k * (2 * k - 1)) := by
    exact (Real.sqrt_sq (mul_nonneg hp.le (Real.sqrt_nonneg _))).symm.trans
      (congrArg Real.sqrt he)
  apply (eq_div_iff (zero_lt_one.trans (tOpt_gt hk)).ne').2
  unfold zOpt tOpt
  rw [← hs]
  calc
    _ = 2 * k * (1 - Real.sqrt (1 - 1 / (2 * k)) ^ 2) := by ring
    _ = 1 := by
      rw [Real.sq_sqrt hr.le]
      field_simp
      ring

theorem zOpt_mem {k : ℝ} (hk : 1 < 2 * k) :
    0 < zOpt k ∧ zOpt k < 1 := by
  have ht := tOpt_gt hk
  have hp := zero_lt_one.trans ht
  rw [zOpt_eq hk]
  exact ⟨div_pos zero_lt_one hp, (div_lt_one hp).2 ht⟩

theorem zOpt_quadratic {k : ℝ} (hk : 1 < 2 * k) :
    zOpt k ^ 2 - 4 * k * zOpt k + 2 * k = 0 := by
  have hr : 0 ≤ 2 * k * (2 * k - 1) :=
    mul_nonneg (zero_lt_one.trans hk).le (sub_pos.mpr hk).le
  have he := Real.sq_sqrt hr
  unfold zOpt
  linear_combination he

/-- Exact deficit from the maximum, including both limiting endpoints. -/
theorem curve_gap {k z : ℝ} (hk : 1 < 2 * k) (hz : z ≤ 1) :
    capValue k - curve k z =
      (z - zOpt k) ^ 2 / (2 * (2 * k - z)) := by
  have hd : 0 < 2 * (2 * k - z) :=
    mul_pos (by norm_num) (sub_pos.mpr (lt_of_le_of_lt hz hk))
  apply (eq_div_iff hd.ne').2
  unfold curve capValue
  rw [sub_mul, div_mul_cancel₀ _ hd.ne']
  linear_combination -(zOpt_quadratic hk)

theorem curve_max {k z : ℝ} (hk : 1 < 2 * k) (hz : z ≤ 1) :
    curve k z ≤ capValue k ∧
    (curve k z = capValue k ↔ z = zOpt k) := by
  have hd : 0 < 2 * (2 * k - z) :=
    mul_pos (by norm_num) (sub_pos.mpr (lt_of_le_of_lt hz hk))
  constructor
  · apply sub_nonneg.mp
    rw [curve_gap hk hz]
    exact div_nonneg (sq_nonneg _) hd.le
  · rw [eq_comm, ← sub_eq_zero, curve_gap hk hz, div_eq_zero_iff,
      or_iff_left hd.ne', sq_eq_zero_iff, sub_eq_zero]

theorem profile_eq {k t : ℝ} (hk : 1 < 2 * k) (ht : 1 < t) :
    profile k t = curve k (1 / t) := by
  have hp := zero_lt_one.trans ht
  have hr : 1 < 2 * k * t :=
    hk.trans_le (le_mul_of_one_le_right (zero_lt_one.trans hk).le ht.le)
  have hs : 1 / t < 1 := (div_lt_one hp).2 ht
  have hd : 0 < 2 * t * (2 * k * t - 1) :=
    mul_pos (by positivity) (sub_pos.mpr hr)
  have he : 0 < 2 * (2 * k - 1 / t) :=
    mul_pos (by norm_num) (sub_pos.mpr (hs.trans hk))
  unfold profile curve
  rw [div_eq_div_iff hd.ne' he.ne']
  field_simp

/-- The optimizing t is unique on the entire limiting engine interval. -/
theorem profile_max {k t : ℝ} (hk : 1 < 2 * k) (ht : 1 < t) :
    profile k t ≤ capValue k ∧
    (profile k t = capValue k ↔ t = tOpt k) := by
  have hz : 1 / t < 1 := (div_lt_one (zero_lt_one.trans ht)).2 ht
  have hm := curve_max hk hz.le
  rw [profile_eq hk ht]
  refine ⟨hm.1, hm.2.trans ?_⟩
  rw [zOpt_eq hk]
  simp only [one_div]
  exact ⟨fun he => inv_injective he,
    fun he => congrArg (fun r : ℝ => r⁻¹) he⟩

theorem profile_opt {k : ℝ} (hk : 1 < 2 * k) :
    profile k (tOpt k) = capValue k :=
  (profile_max hk (tOpt_gt hk)).2.mpr rfl

theorem capValue_one :
    capValue 1 = 3 / 2 - Real.sqrt 2 := by
  unfold capValue zOpt
  rw [show 2 * (1 : ℝ) * (2 * 1 - 1) = 2 by norm_num]
  ring

theorem capValue_plate :
    capValue (85 / 84) = 32 / 21 - Real.sqrt 3655 / 42 := by
  have he : (Real.sqrt 3655 / 42) ^ 2 =
      2 * ((85 : ℝ) / 84) * (2 * (85 / 84) - 1) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3655)]
    norm_num
  unfold capValue zOpt
  rw [← he, Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 3655 / 42)]
  ring

/-! ## Exact optimization of the Rott amplitude -/

def zParam (E : Rott.Element) : ℝ :=
  4 * E.A * E.drag / E.B ^ 2

def shape (E : Rott.Element) : ℝ :=
  E.A * E.D / (E.B * |E.C|)

def gain (E : Rott.Element) : ℝ :=
  E.B / |E.C|

def rateScale (E : Rott.Element) : ℝ :=
  E.B ^ 3 * |E.C| / (16 * E.A * E.drag ^ 2)

/-- Existence of positive work on either standing-wave branch. -/
def CanWork (E : Rott.Element) : Prop :=
  ∃ s v : ℝ, (s = 1 ∨ s = -1) ∧ 0 < v ∧ 0 < E.power s v

/-- An actual positive-work, positive-drive operating point attaining
maximum power over both phase signs and all nonnegative amplitudes. -/
def AtMax (E : Rott.Element) (η : ℝ) : Prop :=
  ∃ s v : ℝ, (s = 1 ∨ s = -1) ∧ 0 < v ∧
    0 < E.power s v ∧ 0 < E.drive s v ∧
    (∀ a u : ℝ, (a = 1 ∨ a = -1) → 0 ≤ u →
      E.power a u ≤ E.power s v) ∧
    η = E.efficiency s v

/-- These inequalities will all follow from the actual spectral limits. -/
structure Regular (E : Rott.Element) : Prop where
  apos : 0 < E.A
  bpos : 0 < E.B
  cneg : E.C < 0
  dragpos : 0 < E.drag
  kbound : 1 < 2 * shape E

section Element

variable {E : Rott.Element}

theorem Regular.opt_pos (h : Regular E) : 0 < E.optimum 1 := by
  apply E.optimum_pos 1 h.dragpos
  simpa only [one_mul] using h.bpos

theorem Regular.wrong (h : Regular E) {v : ℝ} (hv : 0 ≤ v) :
    E.power (-1) v < 0 := by
  apply E.power_neg_of_wrong_phase (-1) h.apos h.dragpos.le _ hv
  simpa only [neg_one_mul] using (neg_neg_of_pos h.bpos).le

theorem Regular.z_pos (h : Regular E) : 0 < zParam E :=
  div_pos (mul_pos (mul_pos (by norm_num) h.apos) h.dragpos)
    (pow_pos h.bpos 2)

theorem Regular.scale_pos (h : Regular E) : 0 < rateScale E := by
  have ha := h.apos
  have hb := h.bpos
  have hc := abs_pos.mpr h.cneg.ne
  have hd := h.dragpos
  unfold rateScale
  positivity

theorem Regular.power_iff (h : Regular E) :
    0 < E.power 1 (E.optimum 1) ↔ zParam E < 1 := by
  have hd : 0 < 4 * E.drag := mul_pos (by norm_num) h.dragpos
  rw [E.power_at_optimum_closed 1 h.dragpos, one_mul, sub_pos,
    lt_div_iff₀ hd, zParam, div_lt_one (pow_pos h.bpos 2),
    show E.A * (4 * E.drag) = 4 * E.A * E.drag by ring]

theorem Regular.work_iff (h : Regular E) :
    CanWork E ↔ zParam E < 1 := by
  constructor
  · rintro ⟨s, v, hs, hv, hw⟩
    rcases hs with rfl | rfl
    · exact h.power_iff.mp (hw.trans_le (E.power_le_optimum 1 v h.dragpos))
    · exact (not_le_of_gt (h.wrong hv.le) hw.le).elim
  · intro hz
    exact ⟨1, E.optimum 1, Or.inl rfl, h.opt_pos, h.power_iff.mpr hz⟩

/-- A common strictly positive factor exhibits the two rates exactly. -/
theorem Regular.rates (h : Regular E) :
    E.power 1 (E.optimum 1) =
      rateScale E * (gain E * (zParam E * (1 - zParam E))) ∧
    E.drive 1 (E.optimum 1) =
      rateScale E * (2 * (2 * shape E - zParam E)) := by
  have ha := h.apos
  have hb := h.bpos
  have hc := h.cneg
  have hd := h.dragpos
  constructor
  · rw [E.power_at_optimum_closed 1 hd, one_mul]
    simp only [rateScale, gain, zParam, abs_of_neg hc]
    field_simp [ha.ne', hb.ne', hc.ne, hd.ne']
    ring
  · simp only [Rott.Element.drive, Rott.Element.optimum, one_mul,
      rateScale, shape, zParam, abs_of_neg hc]
    field_simp [ha.ne', hb.ne', hc.ne, hd.ne']
    ring

theorem Regular.drive_pos (h : Regular E) (hz : zParam E < 1) :
    0 < E.drive 1 (E.optimum 1) := by
  rw [h.rates.2]
  exact mul_pos h.scale_pos
    (mul_pos (by norm_num) (sub_pos.mpr (hz.trans h.kbound)))

theorem Regular.emp_eq (h : Regular E) :
    E.emp 1 = gain E * curve (shape E) (zParam E) := by
  rw [Rott.Element.emp, Rott.Element.efficiency, h.rates.1, h.rates.2,
    mul_div_mul_left _ _ h.scale_pos.ne', curve, mul_div_assoc]

/-- The vertex formula describes exactly the physically admissible EMP.
The reverse implication verifies feasibility and global maximality. -/
theorem Regular.atMax_iff (h : Regular E) (η : ℝ) :
    AtMax E η ↔ zParam E < 1 ∧ η = E.emp 1 := by
  constructor
  · rintro ⟨s, v, hs, hv, hw, _, hm, rfl⟩
    have hs1 : s = 1 := by
      rcases hs with hs | hs
      · exact hs
      · rw [hs] at hw
        exact (not_le_of_gt (h.wrong hv.le) hw.le).elim
    subst s
    have he := le_antisymm (E.power_le_optimum 1 v h.dragpos)
      (hm 1 (E.optimum 1) (Or.inl rfl) h.opt_pos.le)
    have hv1 := (E.power_eq_optimum_iff 1 v h.dragpos).mp he
    subst v
    exact ⟨h.power_iff.mp hw, rfl⟩
  · rintro ⟨hz, rfl⟩
    have hw := h.power_iff.mpr hz
    refine ⟨1, E.optimum 1, Or.inl rfl, h.opt_pos, hw,
      h.drive_pos hz, ?_, rfl⟩
    intro s v hs hv
    rcases hs with rfl | rfl
    · exact E.power_le_optimum 1 v h.dragpos
    · exact (h.wrong hv).le.trans hw.le

end Element

/-! ## The common Dirichlet spectrum and the viscous scale -/

abbrev side : Filter ℝ := 𝓝[>] (0 : ℝ)

private theorem x_pos : ∀ᶠ x in side, 0 < x :=
  self_mem_nhdsWithin

private theorem x_lim : Tendsto (fun x : ℝ => x) side (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

def criticalSlope (S : Pin.Spectrum) : ℝ :=
  S.moment 2 / (2 * S.moment 1)

def kAt (S : Pin.Spectrum) (p x : ℝ) : ℝ :=
  S.A x * S.D p x / (S.B p x * |S.C p x|)

def gainAt (S : Pin.Spectrum) (p x : ℝ) : ℝ :=
  S.B p x / |S.C p x|

/-- The exact upper endpoint for (c/x)² in the positive-work window. -/
def widthSq (S : Pin.Spectrum) (p x : ℝ) : ℝ :=
  (S.B p x / x) ^ 2 /
    (4 * (S.A x / x) * (x * Rott.r (S.response (x / p)) / p))

section Spectral

variable (S : Pin.Spectrum) {p : ℝ}

theorem criticalSlope_pos : 0 < criticalSlope S :=
  div_pos (S.moment_pos 2) (mul_pos (by norm_num) (S.moment_pos 1))

/-- The non-strict moment inequality also covers a single spectral atom.
The strict Dirichlet version is `Standing.strict_kurtosis`. -/
theorem kurtosis_ge_one : 1 ≤ S.kurtosis := by
  let a := S.moment 1
  let b := S.moment 2
  have hv : 0 ≤ a ^ 2 * S.moment 3 + b ^ 2 * S.moment 1 -
      (2 * a * b) * S.moment 2 := by
    refine hasSum_le ?_ hasSum_zero
      ((((S.hasSum_moment 3).mul_left (a ^ 2)).add
        ((S.hasSum_moment 1).mul_left (b ^ 2))).sub
        ((S.hasSum_moment 2).mul_left (2 * a * b)))
    intro i
    change 0 ≤ a ^ 2 * S.momentTerm 3 i + b ^ 2 * S.momentTerm 1 i -
      (2 * a * b) * S.momentTerm 2 i
    unfold Pin.Spectrum.momentTerm
    convert mul_nonneg (mul_nonneg (S.weight_nonneg i) (S.tau_pos i).le)
      (sq_nonneg (a * S.tau i - b)) using 1
    ring
  unfold Pin.Spectrum.kurtosis
  apply (le_div_iff₀ (pow_pos (S.moment_pos 2) 2)).2
  rw [one_mul]
  apply le_of_mul_le_mul_left _ (S.moment_pos 1)
  rw [← sub_nonneg]
  dsimp only [a, b] at hv
  convert hv using 1
  ring

theorem twice_kurtosis : 1 < 2 * S.kurtosis := by
  linarith only [kurtosis_ge_one S]

theorem k_limit (hp : 0 < p) :
    Tendsto (kAt S p) side (𝓝 S.kurtosis) :=
  S.low_frequency_kurtosis p hp

theorem gain_limit (hp : 0 < p) :
    Tendsto (gainAt S p) side (𝓝 1) := by
  obtain ⟨_, hb, hc, _⟩ := S.leading_coefficients p hp
  have hm : 0 < S.moment 2 / (2 * S.moment 1) := criticalSlope_pos S
  have hn := hc.neg
  rw [neg_neg] at hn
  have ht := hb.div hn hm.ne'
  rw [div_self hm.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [x_pos, S.eventually_standard_branch p hp] with x hx hbc
  change (S.B p x / x) / (-(S.C p x / x)) = S.B p x / |S.C p x|
  rw [abs_of_neg hbc.2, ← neg_div, div_div_div_cancel_right₀ hx.ne']

/-- The singular resistance has leading term p/(2 m₁ x).
The proof uses the exact reduced denominator of the same spectrum. -/
theorem resistance_limit (hp : 0 < p) :
    Tendsto (fun x => x * Rott.r (S.response (x / p)) / p)
      side (𝓝 (1 / (2 * S.moment 1))) := by
  have hy : Tendsto (fun x : ℝ => x / p) side (𝓝 0) := by
    simpa only [zero_div] using x_lim.div_const p
  have hm := S.modulusSq_tendsto hy
  rw [S.modulusSq_zero] at hm
  have h₁ := S.moment_pos 1
  have ht := (S.damped_tendsto_moment 1 hy).div
    (hm.const_mul 2) (by positivity)
  rw [show S.moment 1 / (2 * S.moment 1 ^ 2) =
    1 / (2 * S.moment 1) by field_simp] at ht
  refine ht.congr' ?_
  filter_upwards [x_pos] with x hx
  change S.damped 1 (x / p) / (2 * S.modulusSq (x / p)) =
    x * Rott.r (S.response (x / p)) / p
  rw [← TransferMatch.resistance_eq S hp.ne',
    TransferMatch.resistance_pin S hp hx]
  have hd := S.modulusSq_pos (x / p)
  field_simp [hp.ne', hx.ne', hd.ne']

theorem width_limit (hp : 0 < p) :
    Tendsto (widthSq S p) side (𝓝 (criticalSlope S ^ 2)) := by
  obtain ⟨ha, hb, _, _⟩ := S.leading_coefficients p hp
  have h₁ := S.moment_pos 1
  have hd := (ha.const_mul 4).mul (resistance_limit S hp)
  have he : 4 * (S.moment 1 / 2) * (1 / (2 * S.moment 1)) = 1 := by
    field_simp
    norm_num
  rw [he] at hd
  have ht := (hb.pow 2).div hd one_ne_zero
  rw [div_one] at ht
  exact ht

end Spectral

/-! ## The exact positive-work window at sufficiently small x -/

structure Band (S : Pin.Spectrum) (p x : ℝ) : Prop where
  pr : 0 < p
  freq : 0 < x
  bpos : 0 < S.B p x
  cneg : S.C p x < 0
  kbound : 1 < 2 * kAt S p x
  width : 0 < widthSq S p x

theorem eventually_band (S : Pin.Spectrum) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ x in side, Band S p x := by
  have hk : (1 : ℝ) / 2 < S.kurtosis := by
    linarith only [kurtosis_ge_one S]
  have hw := pow_pos (criticalSlope_pos S) 2
  have hek : ∀ᶠ x in side, 1 / 2 < kAt S p x :=
    (k_limit S hp).eventually (Ioi_mem_nhds hk)
  have hew : ∀ᶠ x in side, 0 < widthSq S p x :=
    (width_limit S hp).eventually (Ioi_mem_nhds hw)
  filter_upwards [x_pos, S.eventually_standard_branch p hp, hek, hew]
    with x hx hbc hkx hwx
  exact ⟨hp, hx, hbc.1, hbc.2, by linarith only [hkx], hwx⟩

section Window

variable {S : Pin.Spectrum} {p x c : ℝ}

theorem Band.regular (h : Band S p x) (hc : 0 < c) :
    Regular (element S p c x) := by
  have hd : 0 < (element S p c x).drag :=
    mul_pos (div_pos (pow_pos hc 2) h.pr)
      (TransferMatch.resistance_positive S h.pr h.freq)
  exact ⟨S.A_pos x h.freq, h.bpos, h.cneg, hd, h.kbound⟩

theorem Band.param (h : Band S p x) (c : ℝ) :
    zParam (element S p c x) = (c / x) ^ 2 / widthSq S p x := by
  have hp := h.pr
  have hx := h.freq
  have hb := h.bpos
  have ha := S.A_pos x hx
  have hr := TransferMatch.resistance_positive S hp hx
  simp only [zParam, element, Rott.Element.drag, Rott.Lambda, widthSq]
  field_simp [hp.ne', hx.ne', hb.ne', ha.ne', hr.ne']

theorem Band.work_iff (h : Band S p x) (hc : 0 < c) :
    CanWork (element S p c x) ↔ (c / x) ^ 2 < widthSq S p x := by
  rw [(h.regular hc).work_iff, h.param c, div_lt_iff₀ h.width, one_mul]

theorem Band.emp (h : Band S p x) (hc : 0 < c) :
    (element S p c x).emp 1 =
      gainAt S p x * curve (kAt S p x) (zParam (element S p c x)) :=
  (h.regular hc).emp_eq

end Window

/-- Fixed positive c eventually excludes positive work at every
nonnegative standing-wave amplitude on either phase branch. -/
theorem fixed_c_no_work (S : Pin.Spectrum) {p c : ℝ}
    (hp : 0 < p) (hc : 0 < c) :
    ∀ᶠ x in side, ¬ CanWork (element S p c x) := by
  have ht : Tendsto (fun x => widthSq S p x * x ^ 2) side (𝓝 0) := by
    simpa using (width_limit S hp).mul (x_lim.pow 2)
  have he : ∀ᶠ x in side, widthSq S p x * x ^ 2 < c ^ 2 :=
    ht.eventually (Iio_mem_nhds (pow_pos hc 2))
  filter_upwards [eventually_band S hp, he] with x hx hsmall
  intro hw
  have hl := (hx.work_iff hc).mp hw
  rw [div_pow, div_lt_iff₀ (pow_pos hx.freq 2)] at hl
  exact (not_lt_of_ge hsmall.le) hl

/-! ## Joint scaling and the limiting EMP profile -/

section Paths

variable (S : Pin.Spectrum) {p a : ℝ} {c : ℝ → ℝ}

theorem param_limit (hp : 0 < p)
    (hr : Tendsto (fun x => c x / x) side (𝓝 a)) :
    Tendsto (fun x => zParam (element S p (c x) x)) side
      (𝓝 (a ^ 2 / criticalSlope S ^ 2)) := by
  refine ((hr.pow 2).div (width_limit S hp)
    (pow_pos (criticalSlope_pos S) 2).ne').congr' ?_
  filter_upwards [eventually_band S hp] with x hx
  exact (hx.param (c x)).symm

theorem supercritical_no_work (hp : 0 < p)
    (hc : ∀ᶠ x in side, 0 < c x)
    (hr : Tendsto (fun x => c x / x) side (𝓝 a))
    (ha : criticalSlope S ^ 2 < a ^ 2) :
    ∀ᶠ x in side, ¬ CanWork (element S p (c x) x) := by
  have hu : 1 < a ^ 2 / criticalSlope S ^ 2 :=
    (one_lt_div (pow_pos (criticalSlope_pos S) 2)).2 ha
  have he : ∀ᶠ x in side, 1 < zParam (element S p (c x) x) :=
    (param_limit S hp hr).eventually (Ioi_mem_nhds hu)
  filter_upwards [eventually_band S hp, hc, he] with x hx hcx hz
  intro hw
  exact (not_lt_of_ge hz.le) (((hx.regular hcx).work_iff).mp hw)

/-- The algebraic vertex ratio has a continuous limiting profile up
to both endpoints. Admissibility at the upper endpoint is a separate
question governed by `Band.work_iff`. -/
theorem scaled_limit (hp : 0 < p)
    (hc : ∀ᶠ x in side, 0 < c x)
    (hr : Tendsto (fun x => c x / x) side (𝓝 a))
    (ha : a ^ 2 ≤ criticalSlope S ^ 2) :
    Tendsto (fun x => (element S p (c x) x).emp 1) side
      (𝓝 (curve S.kurtosis (a ^ 2 / criticalSlope S ^ 2))) := by
  have hz := param_limit S hp hr
  have hz1 : a ^ 2 / criticalSlope S ^ 2 ≤ 1 :=
    (div_le_one (pow_pos (criticalSlope_pos S) 2)).2 ha
  have hd : 0 < 2 * (2 * S.kurtosis - a ^ 2 / criticalSlope S ^ 2) :=
    mul_pos (by norm_num)
      (sub_pos.mpr (lt_of_le_of_lt hz1 (twice_kurtosis S)))
  have hnum := hz.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hz)
  have hden := (((k_limit S hp).const_mul 2).sub hz).const_mul 2
  have ht := (gain_limit S hp).mul (hnum.div hden hd.ne')
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_band S hp, hc] with x hx hcx
  exact (hx.emp hcx).symm

/-- Every t > 1 is realized by an entire class of joint paths.
Positive work, positive drive and maximum power are all conclusions. -/
theorem joint_limit {t : ℝ} (hp : 0 < p) (ht : 1 < t)
    (hr : Tendsto (fun x => c x / x) side
      (𝓝 (criticalSlope S / Real.sqrt t))) :
    (∀ᶠ x in side, 0 < c x ∧
      AtMax (element S p (c x) x) ((element S p (c x) x).emp 1)) ∧
    Tendsto (fun x => (element S p (c x) x).emp 1) side
      (𝓝 (profile S.kurtosis t)) := by
  have hb := criticalSlope_pos S
  have ht0 := zero_lt_one.trans ht
  have hi : 1 / t < 1 := (div_lt_one ht0).2 ht
  have he : (criticalSlope S / Real.sqrt t) ^ 2 /
      criticalSlope S ^ 2 = 1 / t := by
    rw [div_pow, Real.sq_sqrt ht0.le]
    field_simp [hb.ne', ht0.ne']
  have hc : ∀ᶠ x in side, 0 < c x := by
    have hpos : ∀ᶠ x in side, 0 < c x / x :=
      hr.eventually (Ioi_mem_nhds (div_pos hb (Real.sqrt_pos.mpr ht0)))
    filter_upwards [x_pos, hpos] with x hx hcx
    simpa only [zero_mul] using (lt_div_iff₀ hx).mp hcx
  have ha : (criticalSlope S / Real.sqrt t) ^ 2 ≤ criticalSlope S ^ 2 := by
    apply (div_le_one (pow_pos hb 2)).mp
    rw [he]
    exact hi.le
  have hz := param_limit S hp hr
  have hη := scaled_limit S hp hc hr ha
  rw [he] at hz hη
  rw [← profile_eq (twice_kurtosis S) ht] at hη
  refine ⟨?_, hη⟩
  have hw : ∀ᶠ x in side, zParam (element S p (c x) x) < 1 :=
    hz.eventually (Iio_mem_nhds hi)
  filter_upwards [eventually_band S hp, hc, hw] with x hx hcx hwx
  exact ⟨hcx, ((hx.regular hcx).atMax_iff _).mpr ⟨hwx, rfl⟩⟩

end Paths

/-! ## Optimization over the entire moving feasible set -/

/-- The set is defined directly through the two signed amplitude laws.
No vertex formula or feasible-window characterization enters its definition. -/
def empValues (S : Pin.Spectrum) (p x : ℝ) : Set ℝ :=
  {η | ∃ c : ℝ, 0 < c ∧ AtMax (element S p c x) η}

def peakCoupling (S : Pin.Spectrum) (p x : ℝ) : ℝ :=
  x * Real.sqrt (widthSq S p x * zOpt (kAt S p x))

def peakValue (S : Pin.Spectrum) (p x : ℝ) : ℝ :=
  gainAt S p x * capValue (kAt S p x)

/-- An attained finite-frequency maximum. This gives a uniform upper
bound without any convergence assumption on a competing choice of c. -/
theorem Band.best {S : Pin.Spectrum} {p x : ℝ} (h : Band S p x) :
    0 < peakCoupling S p x ∧
    AtMax (element S p (peakCoupling S p x) x) (peakValue S p x) ∧
    IsGreatest (empValues S p x) (peakValue S p x) := by
  let c := peakCoupling S p x
  have ho := zOpt_mem h.kbound
  have hr := mul_pos h.width ho.1
  have hc : 0 < c := mul_pos h.freq (Real.sqrt_pos.mpr hr)
  have hz : zParam (element S p c x) = zOpt (kAt S p x) := by
    have he : c / x = Real.sqrt (widthSq S p x * zOpt (kAt S p x)) :=
      mul_div_cancel_left₀ _ h.freq.ne'
    rw [h.param c, he, Real.sq_sqrt hr.le, mul_div_cancel_left₀ _ h.width.ne']
  have hv : AtMax (element S p c x) (peakValue S p x) := by
    apply ((h.regular hc).atMax_iff _).mpr
    refine ⟨by rw [hz]; exact ho.2, ?_⟩
    rw [peakValue, h.emp hc, hz, (curve_max h.kbound ho.2.le).2.mpr rfl]
  refine ⟨hc, hv, ⟨⟨c, hc, hv⟩, ?_⟩⟩
  rintro η ⟨d, hd, hη⟩
  obtain ⟨hdz, rfl⟩ := ((h.regular hd).atMax_iff η).mp hη
  have hg : 0 < gainAt S p x := div_pos h.bpos (abs_pos.mpr h.cneg.ne)
  rw [h.emp hd, peakValue]
  exact mul_le_mul_of_nonneg_left (curve_max h.kbound hdz.le).1 hg.le

theorem peakCoupling_limit (S : Pin.Spectrum) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x => peakCoupling S p x / x) side
      (𝓝 (criticalSlope S / Real.sqrt (tOpt S.kurtosis))) := by
  have hcont : Continuous zOpt := by
    unfold zOpt
    fun_prop
  have ht := ((width_limit S hp).mul
    ((hcont.tendsto S.kurtosis).comp (k_limit S hp))).sqrt
  rw [zOpt_eq (twice_kurtosis S), ← mul_div_assoc, mul_one,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (criticalSlope_pos S).le] at ht
  refine ht.congr' ?_
  filter_upwards [x_pos] with x hx
  exact (mul_div_cancel_left₀
    (Real.sqrt (widthSq S p x * zOpt (kAt S p x))) hx.ne').symm

/-- Remark 4.3. The supremum is taken after the fixed-pressure
amplitude optimization and before passing to the narrow-pore limit. -/
theorem narrow_emp (S : Pin.Spectrum) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x => sSup (empValues S p x)) side
      (𝓝 (profile S.kurtosis (tOpt S.kurtosis))) := by
  have hcont : Continuous capValue := by
    unfold capValue zOpt
    fun_prop
  have ht := (gain_limit S hp).mul
    ((hcont.tendsto S.kurtosis).comp (k_limit S hp))
  rw [one_mul] at ht
  rw [profile_opt (twice_kurtosis S)]
  refine ht.congr' ?_
  filter_upwards [eventually_band S hp] with x hx
  have hm := hx.best.2.2
  change peakValue S p x = sSup (empValues S p x)
  exact le_antisymm (le_csSup ⟨_, hm.2⟩ hm.1)
    (csSup_le ⟨_, hm.1⟩ (fun _ hy => hm.2 hy))

/-- A particularly simple asymptotically optimal choice is the exact
linear ray with slope m₂/(2 m₁ √tOpt). -/
theorem optimal_ray (S : Pin.Spectrum) {p : ℝ} (hp : 0 < p) :
    let c := fun x : ℝ =>
      x * (criticalSlope S / Real.sqrt (tOpt S.kurtosis))
    (∀ᶠ x in side, 0 < c x ∧
      AtMax (element S p (c x) x) ((element S p (c x) x).emp 1)) ∧
    Tendsto (fun x => (element S p (c x) x).emp 1) side
      (𝓝 (profile S.kurtosis (tOpt S.kurtosis))) := by
  intro c
  apply joint_limit S hp (tOpt_gt (twice_kurtosis S))
  refine (tendsto_const_nhds
    (x := criticalSlope S / Real.sqrt (tOpt S.kurtosis))).congr' ?_
  filter_upwards [x_pos] with x hx
  exact (mul_div_cancel_left₀ _ hx.ne').symm

/-- The degenerate kurtosis value recovers the printed single-mode number. -/
theorem unit_kurtosis :
    profile 1 (tOpt 1) = 3 / 2 - Real.sqrt 2 := by
  rw [profile_opt (by norm_num : (1 : ℝ) < 2 * 1), capValue_one]

/-! ## Parallel plates -/

/-- Unit half-gap. The spectral moments come from the proved Poisson
profiles and their normalized integrals in `CanonicalMoments`.
No numerical moment or kurtosis value is an input. -/
theorem plates (S : Pin.Spectrum)
    (R : CanonicalMoments.Resolution Kurtosis.Canonical.mean
      CanonicalMoments.plateWall CanonicalMoments.plateOp
      (Standing.channelSpectrum S))
    {p : ℝ} (hp : 0 < p) :
    criticalSlope S = 1 / 5 ∧
    S.kurtosis = 85 / 84 ∧
    Tendsto (fun x => peakCoupling S p x / x) side
      (𝓝 ((1 / 5) / Real.sqrt (tOpt (85 / 84)))) ∧
    Tendsto (fun x => sSup (empValues S p x)) side
      (𝓝 (32 / 21 - Real.sqrt 3655 / 42)) := by
  obtain ⟨h₁, h₂, _, hk⟩ := CanonicalMoments.plate_spectral R
  change S.moment 1 = 1 / 3 at h₁
  change S.moment 2 = 2 / 15 at h₂
  change S.kurtosis = 85 / 84 at hk
  have hb : criticalSlope S = 1 / 5 := by
    unfold criticalSlope
    rw [h₁, h₂]
    norm_num
  have hc := peakCoupling_limit S hp
  have he := narrow_emp S hp
  rw [hb, hk] at hc
  rw [profile_opt (twice_kurtosis S), hk, capValue_plate] at he
  exact ⟨hb, hk, hc, he⟩

/-!
Boundary of the result. The spectrum and fixed-pressure Rott equations
are the classical analytical and model inputs. All coefficient limits,
the viscous scaling, the work window, the two optimizations and the
plate specialization are derived above or imported as proved theorems.
The small-amplitude and long-wavelength validity of a physical family
realizing the joint scaling remains a modeling condition.

-/

end Thermoviscous.WindowEMP
