-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis
@[expose] public section
noncomputable section
namespace Thermoviscous.Kurtosis

open Filter Set
open scoped Topology

/-!
The frequency variable `x` is ω / α_th and `p` is Pr.
The signed impedance `z` is s times the positive rescaled impedance.

The external inputs are the Rott channel reduction, its Dirichlet spectral
resolution, the separate strict moment inequality, and the flat-wall
asymptotics of the two scalar transfer functions. The mixed spectral sums
below implement the removable continuation at p = 1.

The canonical profile calculations use the unit half-gap and unit radius.
Identification of these torsion profiles with their Dirichlet solutions is
outside this module.
-/

/-! ## The fixed-frequency optimization -/

@[ext]
structure Coeff where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ

namespace Coeff

variable (q : Coeff)

def work (drag z : ℝ) : ℝ :=
  q.B * z - q.A * z ^ 2 - drag

def drive (z : ℝ) : ℝ :=
  q.C * z + q.D

def efficiency (drag z : ℝ) : ℝ :=
  q.work drag z / q.drive z

def thermal (z : ℝ) : ℝ :=
  q.A * z ^ 2 + (q.C - q.B) * z + q.D

def engine (drag z : ℝ) : Prop :=
  z ≠ 0 ∧ 0 < q.work drag z ∧ 0 < q.drive z

def values (drag : ℝ) : Set ℝ :=
  {e | ∃ z : ℝ, q.engine drag z ∧ e = q.efficiency drag z}

/-- Adjoining zero gives the specified empty-domain convention. -/
def best (drag : ℝ) : ℝ :=
  sSup (insert 0 (q.values drag))

def highGradient (r : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun L => q.best (L * r))

def scale (t : ℝ) : Coeff :=
  ⟨t * q.A, t * q.B, t * q.C, t * q.D⟩

structure Valid : Prop where
  A_pos : 0 < q.A
  D_pos : 0 < q.D
  disc : (q.B - q.C) ^ 2 < 4 * q.A * q.D

def root : ℝ :=
  Real.sqrt (1 + q.B * q.C / (q.A * q.D))

def peak : ℝ :=
  (q.B ^ 2 / (q.A * q.D)) / (1 + q.root) ^ 2

def zStar : ℝ :=
  q.B / (q.A * (1 + q.root))

def impedance : ℝ :=
  |q.B| / (q.A * (1 + q.root))

theorem values_iff_phase (drag e : ℝ) :
    e ∈ q.values drag ↔
      ∃ s Z : ℝ, (s = 1 ∨ s = -1) ∧ 0 < Z ∧
        0 < q.work drag (s * Z) ∧
        0 < q.drive (s * Z) ∧
        e = q.efficiency drag (s * Z) := by
  constructor
  · rintro ⟨z, ⟨hz, hw, hd⟩, he⟩
    rcases lt_or_gt_of_ne hz with hn | hp
    · refine ⟨-1, -z, Or.inr rfl, neg_pos.mpr hn, ?_⟩
      simpa using And.intro hw (And.intro hd he)
    · refine ⟨1, z, Or.inl rfl, hp, ?_⟩
      simpa using And.intro hw (And.intro hd he)
  · rintro ⟨s, Z, hs, hZ, hw, hd, he⟩
    have hs0 : s ≠ 0 := by
      rcases hs with rfl | rfl <;> norm_num
    exact ⟨s * Z, ⟨mul_ne_zero hs0 hZ.ne', hw, hd⟩, he⟩

theorem drive_sub_work (drag z : ℝ) :
    q.drive z - q.work drag z = q.thermal z + drag := by
  unfold drive work thermal
  ring

theorem valid_of_thermal (ha : 0 < q.A)
    (ht : ∀ z : ℝ, 0 < q.thermal z) : q.Valid := by
  have hd := ht 0
  have hd' : 0 < q.D := by simpa [thermal] using hd
  have h := mul_pos (show 0 < 4 * q.A by positivity)
    (ht ((q.B - q.C) / (2 * q.A)))
  have hid :
      4 * q.A * q.thermal ((q.B - q.C) / (2 * q.A)) =
        4 * q.A * q.D - (q.B - q.C) ^ 2 := by
    unfold thermal
    field_simp [ha.ne']
    ring
  rw [hid] at h
  exact ⟨ha, hd', sub_pos.mp h⟩

theorem root_nonneg : 0 ≤ q.root :=
  Real.sqrt_nonneg _

theorem one_add_root_pos : 0 < 1 + q.root := by
  linarith [q.root_nonneg]

theorem peak_scale {t : ℝ} (ht : t ≠ 0) :
    (q.scale t).peak = q.peak := by
  have h (u v : ℝ) :
      (t * u) * (t * v) / ((t * q.A) * (t * q.D)) =
        u * v / (q.A * q.D) := by
    rw [mul_mul_mul_comm t u t v, mul_mul_mul_comm t q.A t q.D,
      mul_div_mul_left _ _ (mul_ne_zero ht ht)]
  simp only [peak, root, scale, pow_two, h]

theorem peak_lt_one_of_ratio
    (h : q.B ^ 2 / (q.A * q.D) < 1) : q.peak < 1 := by
  unfold peak
  apply (div_lt_one (pow_pos q.one_add_root_pos 2)).2
  nlinarith [q.root_nonneg, sq_nonneg q.root]

/-- Rationalization with independently specified numerator and radicand. -/
theorem peak_radical {u v t : ℝ}
    (hu : 0 < u) (hv : 0 ≤ v)
    (hn : q.B ^ 2 / (q.A * q.D) = t * (u - v) ^ 2 / u)
    (hr : 1 + q.B * q.C / (q.A * q.D) = v / u) :
    q.peak = t * (Real.sqrt u - Real.sqrt v) ^ 2 := by
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hsv := Real.sqrt_nonneg v
  have hs : 0 < Real.sqrt u + Real.sqrt v := by linarith
  have hd :
      1 + Real.sqrt v / Real.sqrt u =
        (Real.sqrt u + Real.sqrt v) / Real.sqrt u := by
    field_simp [hsu.ne']
  have hdiff :
      u - v =
        (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) := by
    nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt hv]
  unfold peak root
  rw [hn, hr, Real.sqrt_div hv, hd, div_pow,
    Real.sq_sqrt hu.le, hdiff]
  field_simp [hu.ne', hs.ne']

variable {q : Coeff}

namespace Valid

variable (h : q.Valid)

include h

theorem scale {t : ℝ} (ht : 0 < t) : (q.scale t).Valid := by
  refine ⟨mul_pos ht h.A_pos, mul_pos ht h.D_pos, ?_⟩
  change (t * q.B - t * q.C) ^ 2 < 4 * (t * q.A) * (t * q.D)
  calc
    _ = t ^ 2 * (q.B - q.C) ^ 2 := by ring
    _ < t ^ 2 * (4 * q.A * q.D) :=
      mul_lt_mul_of_pos_left h.disc (pow_pos ht 2)
    _ = _ := by ring

theorem thermal_pos (z : ℝ) : 0 < q.thermal z := by
  have hi :
      4 * q.A * q.thermal z =
        (2 * q.A * z + (q.C - q.B)) ^ 2 +
          (4 * q.A * q.D - (q.B - q.C) ^ 2) := by
    unfold thermal
    ring
  have hp : 0 < 4 * q.A * q.thermal z := by
    rw [hi]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr h.disc)
  by_contra! hn
  exact (not_lt_of_ge
    (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h.A_pos.le) hn)) hp

theorem ad_pos : 0 < q.A * q.D :=
  mul_pos h.A_pos h.D_pos

theorem ad_bc_pos : 0 < q.A * q.D + q.B * q.C := by
  nlinarith [h.disc, sq_nonneg (q.B + q.C)]

theorem radicand_pos :
    0 < 1 + q.B * q.C / (q.A * q.D) := by
  have he :
      1 + q.B * q.C / (q.A * q.D) =
        (q.A * q.D + q.B * q.C) / (q.A * q.D) := by
    field_simp [h.A_pos.ne',h.D_pos.ne']
  rw [he]
  exact div_pos h.ad_bc_pos h.ad_pos

theorem root_pos : 0 < q.root :=
  Real.sqrt_pos.2 h.radicand_pos

theorem root_sq :
    q.root ^ 2 = 1 + q.B * q.C / (q.A * q.D) :=
  Real.sq_sqrt h.radicand_pos.le

theorem peak_nonneg : 0 ≤ q.peak :=
  div_nonneg (div_nonneg (sq_nonneg _) h.ad_pos.le) (sq_nonneg _)

theorem peak_pos (hb : q.B ≠ 0) : 0 < q.peak :=
  div_pos (div_pos (sq_pos_of_ne_zero hb) h.ad_pos)
    (pow_pos q.one_add_root_pos 2)

theorem work_lt_drive {drag : ℝ} (hd : 0 ≤ drag) (z : ℝ) :
    q.work drag z < q.drive z := by
  apply sub_pos.mp
  rw [q.drive_sub_work]
  exact add_pos_of_pos_of_nonneg (h.thermal_pos z) hd

theorem engine_of_work {drag z : ℝ} (hd : 0 ≤ drag)
    (hw : 0 < q.work drag z) : q.engine drag z := by
  have hz : z ≠ 0 := by
    intro he
    subst z
    simp only [work, mul_zero, zero_pow (by decide : 2 ≠ 0),
      sub_zero, zero_sub] at hw
    linarith
  exact ⟨hz, hw, hw.trans (h.work_lt_drive hd z)⟩

theorem efficiency_lt_one {drag z : ℝ} (hd : 0 ≤ drag)
    (he : q.engine drag z) : q.efficiency drag z < 1 := by
  exact (div_lt_one he.2.2).2 (h.work_lt_drive hd z)

theorem engine_phase_iff {s Z : ℝ} (hs : s = 1 ∨ s = -1)
    (hZ : 0 < Z) :
    q.engine 0 (s * Z) ↔ Z < s * q.B / q.A := by
  have hw :
      q.work 0 (s * Z) = Z * (s * q.B - Z * q.A) := by
    rcases hs with rfl | rfl <;> unfold work <;> ring
  constructor
  · intro he
    have hp := he.2.1
    rw [hw] at hp
    have ht : 0 < s * q.B - Z * q.A := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hZ.le hn)) hp
    exact (lt_div_iff₀ h.A_pos).2 (sub_pos.mp ht)
  · intro hz
    apply h.engine_of_work (le_refl 0)
    rw [hw]
    exact mul_pos hZ (sub_pos.mpr ((lt_div_iff₀ h.A_pos).1 hz))

theorem positive_work_phase {s Z drag : ℝ}
    (hs : s = 1 ∨ s = -1) (hZ : 0 < Z) (hd : 0 ≤ drag)
    (hw : 0 < q.work drag (s * Z)) :
    0 < s * q.B ∧ Z < s * q.B / q.A := by
  have hw0 : 0 < q.work 0 (s * Z) := by
    unfold work at *
    linarith
  have hz := (h.engine_phase_iff hs hZ).1
    (h.engine_of_work (le_refl 0) hw0)
  exact ⟨(mul_pos hZ h.A_pos).trans ((lt_div_iff₀ h.A_pos).1 hz), hz⟩

theorem no_engine_of_B_zero (hb : q.B = 0) {drag : ℝ}
    (hd : 0 ≤ drag) : q.values drag = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  rintro e ⟨z, he, _⟩
  have hw := he.2.1
  unfold work at hw
  rw [hb, zero_mul] at hw
  linarith [mul_nonneg h.A_pos.le (sq_nonneg z)]

theorem best_of_B_zero (hb : q.B = 0) {drag : ℝ}
    (hd : 0 ≤ drag) : q.best drag = 0 := by
  unfold best
  rw [h.no_engine_of_B_zero hb hd]
  simp

theorem zStar_ne_zero (hb : q.B ≠ 0) : q.zStar ≠ 0 :=
  div_ne_zero hb (mul_pos h.A_pos q.one_add_root_pos).ne'

theorem zStar_equation :
    q.B = q.A * q.zStar * (1 + q.root) := by
  unfold zStar
  field_simp [h.A_pos.ne', q.one_add_root_pos.ne']

theorem C_zStar :
    q.C * q.zStar = q.D * (q.root - 1) := by
  have hbc :
      (1 + q.root) * (q.root - 1) * (q.A * q.D) = q.B * q.C := by
    rw [show (1 + q.root) * (q.root - 1) = q.root ^ 2 - 1 by ring,
      h.root_sq]
    field_simp [h.A_pos.ne',h.D_pos.ne']
    ring
  unfold zStar
  rw [← mul_div_assoc]
  apply (div_eq_iff (mul_pos h.A_pos q.one_add_root_pos).ne').2
  linear_combination -hbc

theorem drive_zStar :
    q.drive q.zStar = q.D * q.root := by
  unfold drive
  rw [h.C_zStar]
  ring

theorem drive_zStar_pos : 0 < q.drive q.zStar := by
  rw [h.drive_zStar]
  exact mul_pos h.D_pos h.root_pos

theorem peak_times_D :
    q.peak * q.D = q.A * q.zStar ^ 2 := by
  unfold peak zStar
  field_simp [h.A_pos.ne', h.D_pos.ne', q.one_add_root_pos.ne']

theorem peak_times_C :
    q.peak * q.C = q.B - 2 * q.A * q.zStar := by
  apply mul_right_cancel₀ h.D_pos.ne'
  linear_combination
    q.C * h.peak_times_D +
    q.A * q.zStar * h.C_zStar -
    q.D * h.zStar_equation

/-- The same square controls the positive-drag and zero-drag problems. -/
theorem gap (drag z : ℝ) :
    q.peak * q.drive z - q.work drag z =
      q.A * (z - q.zStar) ^ 2 + drag := by
  unfold drive work
  linear_combination z * h.peak_times_C + h.peak_times_D

theorem work_zStar :
    q.work 0 q.zStar = q.peak * q.drive q.zStar := by
  have he := h.gap 0 q.zStar
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero] at he
  exact (sub_eq_zero.mp he).symm

theorem efficiency_zStar : q.efficiency 0 q.zStar = q.peak := by
  unfold efficiency
  exact (div_eq_iff h.drive_zStar_pos.ne').2 h.work_zStar

theorem peak_lt_one : q.peak < 1 := by
  have hw := h.work_lt_drive (le_refl (0 : ℝ)) q.zStar
  rw [h.work_zStar] at hw
  by_contra! hn
  have hle := mul_le_mul_of_nonneg_right hn h.drive_zStar_pos.le
  linarith

theorem efficiency_le_peak {drag z : ℝ} (hd : 0 ≤ drag)
    (hz : 0 < q.drive z) : q.efficiency drag z ≤ q.peak := by
  apply (div_le_iff₀ hz).2
  apply sub_nonneg.mp
  rw [h.gap]
  exact add_nonneg (mul_nonneg h.A_pos.le (sq_nonneg _)) hd

theorem efficiency_eq_peak_iff {z : ℝ} (hz : 0 < q.drive z) :
    q.efficiency 0 z = q.peak ↔ z = q.zStar := by
  constructor
  · intro he
    have hw := (div_eq_iff hz.ne').1 he
    have hg := h.gap 0 z
    rw [hw, sub_self, add_zero] at hg
    have hs := (mul_eq_zero.mp hg.symm).resolve_left h.A_pos.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · rintro rfl
    exact h.efficiency_zStar

theorem peak_isGreatest (hb : q.B ≠ 0) :
    IsGreatest (q.values 0) q.peak := by
  constructor
  · have hw : 0 < q.work 0 q.zStar := by
      rw [h.work_zStar]
      exact mul_pos (h.peak_pos hb) h.drive_zStar_pos
    exact ⟨q.zStar, h.engine_of_work (le_refl 0) hw,
      h.efficiency_zStar.symm⟩
  · rintro e ⟨z, he, rfl⟩
    exact h.efficiency_le_peak (le_refl 0) he.2.2

theorem optimal_positive_impedance {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hb : 0 < s * q.B) :
    0 < q.impedance ∧
    q.impedance < s * q.B / q.A ∧
    s * q.impedance = q.zStar ∧
    q.efficiency 0 (s * q.impedance) = q.peak ∧
    IsGreatest
      {e : ℝ | ∃ Z ∈ Ioo (0 : ℝ) (s * q.B / q.A),
        e = q.efficiency 0 (s * Z)} q.peak := by
  have hb0 : q.B ≠ 0 := by
    intro he
    rw [he, mul_zero] at hb
    exact lt_irrefl _ hb
  have hZ : 0 < q.impedance :=
    div_pos (abs_pos.mpr hb0) (mul_pos h.A_pos q.one_add_root_pos)
  have hsB : s * |q.B| = q.B := by
    rcases hs with rfl | rfl
    · simp only [one_mul] at hb
      rw [abs_of_pos hb, one_mul]
    · have hn : q.B < 0 := by linarith
      rw [abs_of_neg hn]
      ring
  have hsZ : s * q.impedance = q.zStar := by
    unfold impedance zStar
    rw [← mul_div_assoc, hsB]
  have hw : 0 < q.work 0 (s * q.impedance) := by
    rw [hsZ, h.work_zStar]
    exact mul_pos (h.peak_pos hb0) h.drive_zStar_pos
  have hi := (h.engine_phase_iff hs hZ).1
    (h.engine_of_work (le_refl 0) hw)
  have he : q.efficiency 0 (s * q.impedance) = q.peak := by
    rw [hsZ, h.efficiency_zStar]
  refine ⟨hZ, hi, hsZ, he, ⟨?_, ?_⟩⟩
  · exact ⟨q.impedance, ⟨hZ, hi⟩, he.symm⟩
  · rintro e ⟨Z, ⟨hZ', hi'⟩, rfl⟩
    exact h.efficiency_le_peak (le_refl 0)
      ((h.engine_phase_iff hs hZ').2 hi').2.2

theorem upper_bound {drag : ℝ} (hd : 0 ≤ drag) :
    ∀ e ∈ insert 0 (q.values drag), e ≤ q.peak := by
  intro e he
  rcases Set.mem_insert_iff.mp he with rfl | ⟨z, hz, rfl⟩
  · exact h.peak_nonneg
  · exact h.efficiency_le_peak hd hz.2.2

theorem best_eq_sSup {drag : ℝ} (hd : 0 ≤ drag)
    (hne : (q.values drag).Nonempty) :
    q.best drag = sSup (q.values drag) := by
  have hb : BddAbove (q.values drag) := by
    refine ⟨q.peak, ?_⟩
    intro e he
    exact h.upper_bound hd e (Set.mem_insert_of_mem _ he)
  have hb' : BddAbove (insert 0 (q.values drag)) :=
    ⟨q.peak, h.upper_bound hd⟩
  unfold best
  apply le_antisymm
  · apply csSup_le ⟨0, Set.mem_insert _ _⟩
    intro e he
    rcases Set.mem_insert_iff.mp he with rfl | he
    · obtain ⟨v, hv⟩ := hne
      have hv0 : 0 ≤ v := by
        obtain ⟨z, hz, rfl⟩ := hv
        exact (div_pos hz.2.1 hz.2.2).le
      exact hv0.trans (le_csSup hb hv)
    · exact le_csSup hb he
  · apply csSup_le hne
    intro e he
    exact le_csSup hb' (Set.mem_insert_of_mem _ he)

theorem best_bounds {drag : ℝ} (hd : 0 ≤ drag) :
    q.efficiency drag q.zStar ≤ q.best drag ∧ q.best drag ≤ q.peak := by
  have hb : BddAbove (insert 0 (q.values drag)) :=
    ⟨q.peak, h.upper_bound hd⟩
  constructor
  · by_cases hw : 0 < q.work drag q.zStar
    · have hm : q.efficiency drag q.zStar ∈ q.values drag :=
        ⟨q.zStar, h.engine_of_work hd hw, rfl⟩
      exact le_csSup hb (Set.mem_insert_of_mem _ hm)
    · have hn : q.efficiency drag q.zStar ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hw) h.drive_zStar_pos.le
      exact hn.trans (le_csSup hb (Set.mem_insert _ _))
  · exact csSup_le ⟨0, Set.mem_insert _ _⟩ (h.upper_bound hd)

theorem best_zero : q.best 0 = q.peak := by
  have hb := h.best_bounds (le_refl (0 : ℝ))
  rw [h.efficiency_zStar] at hb
  exact le_antisymm hb.2 hb.1

/-- Optimization precedes the right-hand limit in Λ. -/
theorem tendsto_best {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun L : ℝ => q.best (L * r))
      (𝓝[>] 0) (𝓝 q.peak) := by
  have hL : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc :
      Tendsto (fun _ : ℝ => q.B * q.zStar - q.A * q.zStar ^ 2)
        (𝓝[>] 0) (𝓝 (q.B * q.zStar - q.A * q.zStar ^ 2)) :=
    tendsto_const_nhds
  have hd :
      Tendsto (fun _ : ℝ => q.drive q.zStar)
        (𝓝[>] 0) (𝓝 (q.drive q.zStar)) :=
    tendsto_const_nhds
  have hl :
      Tendsto (fun L : ℝ => q.efficiency (L * r) q.zStar)
        (𝓝[>] 0) (𝓝 q.peak) := by
    rw [← h.efficiency_zStar]
    unfold efficiency work
    simpa only [zero_mul,Pi.div_def] using
      (hc.sub (hL.mul_const r)).div hd h.drive_zStar_pos.ne'
  have hpos : ∀ᶠ L : ℝ in 𝓝[>] 0, 0 < L :=
    self_mem_nhdsWithin
  have he :
      ∀ᶠ L : ℝ in 𝓝[>] 0,
        q.efficiency (L * r) q.zStar ≤ q.best (L * r) ∧
        q.best (L * r) ≤ q.peak :=
    hpos.mono fun _ hL' => h.best_bounds (mul_nonneg hL'.le hr)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hl tendsto_const_nhds
    (he.mono fun _ hh => hh.1) (he.mono fun _ hh => hh.2)

theorem highGradient_eq {r : ℝ} (hr : 0 ≤ r) :
    q.highGradient r = q.peak :=
  (h.tendsto_best hr).limUnder_eq

theorem highGradient_lt_one {r : ℝ} (hr : 0 ≤ r) :
    q.highGradient r < 1 := by
  rw [h.highGradient_eq hr]
  exact h.peak_lt_one

end Valid

/-! ## Passage to a limit through normalized coefficients -/

structure Approaches {ι : Type*} (f : ι → Coeff) (l : Filter ι)
    (q₀ : Coeff) : Prop where
  A : Tendsto (fun i => (f i).A) l (𝓝 q₀.A)
  B : Tendsto (fun i => (f i).B) l (𝓝 q₀.B)
  C : Tendsto (fun i => (f i).C) l (𝓝 q₀.C)
  D : Tendsto (fun i => (f i).D) l (𝓝 q₀.D)

namespace Approaches

variable {ι : Type*} {f : ι → Coeff} {l : Filter ι} {q₀ : Coeff}

theorem mono_left {l' : Filter ι} (h : Approaches f l q₀)
    (hle : l' ≤ l) : Approaches f l' q₀ :=
  ⟨h.A.mono_left hle, h.B.mono_left hle,
    h.C.mono_left hle, h.D.mono_left hle⟩

theorem tendsto_peak (h : Approaches f l q₀)
    (ha : 0 < q₀.A) (hd : 0 < q₀.D) :
    Tendsto (fun i => (f i).peak) l (𝓝 q₀.peak) := by
  have had := h.A.mul h.D
  have hne := (mul_pos ha hd).ne'
  have hn := (h.B.pow 2).div had hne
  have hr := (h.B.mul h.C).div had hne
  have hu :
      Tendsto (fun i => 1 + (f i).B * (f i).C / ((f i).A * (f i).D))
        l (𝓝 (1 + q₀.B * q₀.C / (q₀.A * q₀.D))) :=
    tendsto_const_nhds.add hr
  have hs :
      Tendsto (fun i => (f i).root) l (𝓝 q₀.root) :=
    (Real.continuous_sqrt.tendsto _).comp hu
  have hv :
      Tendsto (fun i => 1 + (f i).root) l (𝓝 (1 + q₀.root)) :=
    tendsto_const_nhds.add hs
  exact hn.div (hv.pow 2) (pow_pos q₀.one_add_root_pos 2).ne'

theorem tendsto_highGradient (h : Approaches f l q₀)
    (ha : 0 < q₀.A) (hd : 0 < q₀.D)
    {Q : ι → Coeff} {r t : ι → ℝ}
    (he : ∀ᶠ i in l,
      (Q i).Valid ∧ 0 ≤ r i ∧ t i ≠ 0 ∧ Q i = (f i).scale (t i)) :
    Tendsto (fun i => (Q i).highGradient (r i)) l (𝓝 q₀.peak) := by
  refine (h.tendsto_peak ha hd).congr' ?_
  filter_upwards [he] with i hi
  rcases hi with ⟨hv, hr, ht, hq⟩
  rw [hv.highGradient_eq hr, hq, peak_scale _ ht]

end Approaches

end Coeff

/-! ## Spectral data and mixed resolvents -/

/-- `t n` is the reciprocal Dirichlet eigenvalue. -/
structure Spectrum where
  w : ℕ → ℝ
  t : ℕ → ℝ
  w_nonneg : ∀ n, 0 ≤ w n
  t_pos : ∀ n, 0 < t n
  total : HasSum w 1
  bounded : ∃ R : ℝ, ∀ n, t n ≤ R

def kurtosis (m₁ m₂ m₃ : ℝ) : ℝ :=
  m₁ * m₃ / m₂ ^ 2

def narrowValue (k : ℝ) : ℝ :=
  (Real.sqrt k - Real.sqrt (k - 1)) ^ 2

def narrowCoeff (m₁ m₂ m₃ : ℝ) : Coeff :=
  ⟨m₁ / 2, m₂ / (2 * m₁), -(m₂ / (2 * m₁)),
    m₃ / (2 * m₁ ^ 2)⟩

def wallValue (s : ℝ) : ℝ :=
  (1 + s ^ 2) / (1 + s) ^ 3 *
    (Real.sqrt (1 + s + s ^ 2) - s) ^ 2

def boundaryValue (p : ℝ) : ℝ :=
  (1 + p) / (1 + Real.sqrt p) ^ 3 *
    (Real.sqrt (1 + Real.sqrt p + p) - Real.sqrt p) ^ 2

def wallCoeff (s : ℝ) : Coeff :=
  ⟨1 / 4, 1 / (4 * (1 + s)),
    -((1 + s) / (4 * (1 + s ^ 2))),
    (1 + s + s ^ 2) / (4 * (1 + s) * (1 + s ^ 2))⟩

theorem one_lt_kurtosis {m₁ m₂ m₃ : ℝ}
    (h₂ : 0 < m₂) (h : m₂ ^ 2 < m₁ * m₃) :
    1 < kurtosis m₁ m₂ m₃ := by
  unfold kurtosis
  exact (one_lt_div (pow_pos h₂ 2)).2 h

theorem narrow_peak {m₁ m₂ m₃ : ℝ}
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (h : m₂ ^ 2 < m₁ * m₃) :
    (narrowCoeff m₁ m₂ m₃).peak =
      narrowValue (kurtosis m₁ m₂ m₃) := by
  let k := kurtosis m₁ m₂ m₃
  have hk : 1 < k := one_lt_kurtosis h₂ h
  have hk0 : 0 < k := by linarith
  have hn :
      (narrowCoeff m₁ m₂ m₃).B ^ 2 /
        ((narrowCoeff m₁ m₂ m₃).A * (narrowCoeff m₁ m₂ m₃).D) =
        1 * (k - (k - 1)) ^ 2 / k := by
    rw [show k - (k - 1) = 1 by ring]
    dsimp [narrowCoeff, k, kurtosis]
    field_simp [h₁.ne', h₂.ne', h₃.ne']
  have hr :
      1 + (narrowCoeff m₁ m₂ m₃).B * (narrowCoeff m₁ m₂ m₃).C /
        ((narrowCoeff m₁ m₂ m₃).A * (narrowCoeff m₁ m₂ m₃).D) =
        (k - 1) / k := by
    dsimp [narrowCoeff, k, kurtosis]
    field_simp [h₁.ne', h₂.ne', h₃.ne']
    ring
  simpa only [one_mul, narrowValue, k] using
    (narrowCoeff m₁ m₂ m₃).peak_radical hk0
      (sub_nonneg.mpr hk.le) hn hr

theorem narrowValue_lt_one {k : ℝ} (hk : 1 < k) :
    narrowValue k < 1 := by
  have hk0 : 0 ≤ k := by linarith
  have hm : 0 < k - 1 := by linarith
  have hs : 0 < Real.sqrt (k - 1) := Real.sqrt_pos.2 hm
  have hd : 0 ≤ Real.sqrt k - Real.sqrt (k - 1) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hl : Real.sqrt k - Real.sqrt (k - 1) < 1 := by
    by_contra! hn
    have hle : 1 + Real.sqrt (k - 1) ≤ Real.sqrt k := by linarith
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + Real.sqrt (k - 1))
      hle 2
    nlinarith [Real.sq_sqrt hk0, Real.sq_sqrt hm.le]
  unfold narrowValue
  nlinarith [mul_pos (sub_pos.mpr hl)
    (show 0 < 1 + (Real.sqrt k - Real.sqrt (k - 1)) by linarith)]

theorem wall_peak {s : ℝ} (hs : 0 < s) :
    (wallCoeff s).peak = wallValue s := by
  have hu : 0 < 1 + s + s ^ 2 := by positivity
  have hn :
      (wallCoeff s).B ^ 2 / ((wallCoeff s).A * (wallCoeff s).D) =
        ((1 + s ^ 2) / (1 + s) ^ 3) *
          ((1 + s + s ^ 2) - s ^ 2) ^ 2 / (1 + s + s ^ 2) := by
    dsimp [wallCoeff]
    field_simp
    ring
  have hr :
      1 + (wallCoeff s).B * (wallCoeff s).C /
        ((wallCoeff s).A * (wallCoeff s).D) =
        s ^ 2 / (1 + s + s ^ 2) := by
    dsimp [wallCoeff]
    field_simp
    ring
  simpa only [wallValue, Real.sqrt_sq hs.le] using
    (wallCoeff s).peak_radical hu (sq_nonneg s) hn hr

theorem wallValue_lt_one {s : ℝ} (hs : 0 < s) :
    wallValue s < 1 := by
  rw [← wall_peak hs]
  apply Coeff.peak_lt_one_of_ratio
  have he :
      (wallCoeff s).B ^ 2 / ((wallCoeff s).A * (wallCoeff s).D) =
        (1 + s ^ 2) / ((1 + s) * (1 + s + s ^ 2)) := by
    dsimp [wallCoeff]
    field_simp
  rw [he]
  apply (div_lt_one (by positivity :
    0 < (1 + s) * (1 + s + s ^ 2))).2
  have h₃ : 0 < s ^ 3 := pow_pos hs 3
  nlinarith [sq_nonneg s]

theorem wallValue_sqrt {p : ℝ} (hp : 0 < p) :
    wallValue (Real.sqrt p) = boundaryValue p := by
  unfold wallValue boundaryValue
  rw [Real.sq_sqrt hp.le]

theorem boundaryValue_lt_one {p : ℝ} (hp : 0 < p) :
    boundaryValue p < 1 := by
  rw [← wallValue_sqrt hp]
  exact wallValue_lt_one (Real.sqrt_pos.2 hp)

/-- Four moments of the product of the thermal and viscous resolvents. -/
structure Joint where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Spectrum

variable (S : Spectrum)

def moment (k : ℕ) : ℝ :=
  ∑' n, S.w n * S.t n ^ k

def K : ℝ :=
  kurtosis (S.moment 1) (S.moment 2) (S.moment 3)

/-- Supplied by the strict Dirichlet moment theorem. -/
def StrictMoments : Prop :=
  S.moment 2 ^ 2 < S.moment 1 * S.moment 3

theorem exists_weight_pos : ∃ n, 0 < S.w n := by
  by_contra! h
  have hz : S.w = fun _ => 0 :=
    funext fun n => le_antisymm (h n) (S.w_nonneg n)
  have ht := S.total.tsum_eq
  rw [hz, tsum_zero] at ht
  exact zero_ne_one ht

theorem moment_summable (k : ℕ) :
    Summable (fun n => S.w n * S.t n ^ k) := by
  obtain ⟨R, hR⟩ := S.bounded
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (S.w_nonneg n) (pow_nonneg (S.t_pos n).le k))
    ?_ (S.total.summable.mul_right (R ^ k))
  intro n
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (S.t_pos n).le (hR n) k) (S.w_nonneg n)

theorem moment_pos (k : ℕ) : 0 < S.moment k := by
  obtain ⟨i, hi⟩ := S.exists_weight_pos
  exact (S.moment_summable k).tsum_pos
    (fun n => mul_nonneg (S.w_nonneg n) (pow_nonneg (S.t_pos n).le k))
    i (mul_pos hi (pow_pos (S.t_pos i) k))

theorem one_lt_K (h : S.StrictMoments) : 1 < S.K :=
  one_lt_kurtosis (S.moment_pos 2) h

theorem exists_weight_off (h : S.StrictMoments) (r : ℝ) :
    ∃ n, 0 < S.w n ∧ S.t n ≠ r := by
  by_contra! hn
  have hm (k : ℕ) : S.moment (k + 1) = r * S.moment k := by
    unfold moment
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    by_cases hw : 0 < S.w n
    · rw [hn n hw, pow_succ]
      ring
    · have hz := le_antisymm (le_of_not_gt hw) (S.w_nonneg n)
      simp [hz]
  have h₂ : S.moment 2 = r * S.moment 1 := hm 1
  have h₃ : S.moment 3 = r * S.moment 2 := hm 2
  have he : S.moment 1 * S.moment 3 = S.moment 2 ^ 2 := by
    rw [h₃, h₂]
    ring
  exact (ne_of_lt h) he.symm

def term (k : ℕ) (p x : ℝ) (n : ℕ) : ℝ :=
  S.w n * S.t n ^ k /
    ((1 + (x * S.t n) ^ 2) * (p ^ 2 + (x * S.t n) ^ 2))

def mix (k : ℕ) (p x : ℝ) : ℝ :=
  ∑' n, S.term k p x n

def joint (p x : ℝ) : Joint :=
  ⟨S.mix 1 p x, S.mix 2 p x, S.mix 3 p x, S.mix 4 p x⟩

theorem term_nonneg (k : ℕ) (p x : ℝ) (n : ℕ) :
    0 ≤ S.term k p x n := by
  have hw := S.w_nonneg n
  have ht := S.t_pos n
  unfold term
  positivity

theorem term_pos {n : ℕ} (hw : 0 < S.w n)
    {p : ℝ} (hp : 0 < p) (k : ℕ) (x : ℝ) :
    0 < S.term k p x n := by
  have ht := S.t_pos n
  unfold term
  positivity

theorem term_le (k : ℕ) {p : ℝ} (hp : 0 < p) (x : ℝ) (n : ℕ) :
    S.term k p x n ≤ S.w n * S.t n ^ k / p ^ 2 := by
  have ht := S.t_pos n
  have hw := S.w_nonneg n
  have hy := sq_nonneg (x * S.t n)
  have hd :
      p ^ 2 ≤ (1 + (x * S.t n) ^ 2) * (p ^ 2 + (x * S.t n) ^ 2) := by
    calc
      p ^ 2 = 1 * p ^ 2 := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith)
        (sq_nonneg p) (by positivity)
  exact div_le_div_of_nonneg_left
    (mul_nonneg hw (pow_nonneg ht.le k)) (pow_pos hp 2) hd

theorem term_summable (k : ℕ) {p : ℝ} (hp : 0 < p) (x : ℝ) :
    Summable (S.term k p x) := by
  have hb :
      Summable (fun n => S.w n * S.t n ^ k / p ^ 2) := by
    simpa only [div_eq_mul_inv] using
      (S.moment_summable k).mul_right ((p ^ 2)⁻¹)
  exact Summable.of_nonneg_of_le
    (S.term_nonneg k p x) (S.term_le k hp x) hb

theorem mix_pos (k : ℕ) {p : ℝ} (hp : 0 < p) (x : ℝ) :
    0 < S.mix k p x := by
  obtain ⟨i, hi⟩ := S.exists_weight_pos
  exact (S.term_summable k hp x).tsum_pos
    (S.term_nonneg k p x) i (S.term_pos hi hp k x)

theorem mix_antitone (k : ℕ) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (x : ℝ) :
    S.mix k q x ≤ S.mix k p x := by
  have hq := hp.trans_le hpq
  apply (S.term_summable k hq x).tsum_le_tsum
    _ (S.term_summable k hp x)
  intro n
  have ht := S.t_pos n
  have hw := S.w_nonneg n
  unfold term
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (pow_le_pow_left₀ hp.le hpq 2) _)
    (by positivity)

/-- Dominated convergence of the mixed moments at zero frequency. -/
theorem tendsto_mix_zero (k : ℕ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ => S.mix k p x) (𝓝 0)
      (𝓝 (S.moment k / p ^ 2)) := by
  have hb :
      Summable (fun n => S.w n * S.t n ^ k / p ^ 2) := by
    simpa only [div_eq_mul_inv] using
      (S.moment_summable k).mul_right ((p ^ 2)⁻¹)
  have he :
      S.moment k / p ^ 2 = ∑' n, S.w n * S.t n ^ k / p ^ 2 := by
    unfold moment
    simp only [div_eq_mul_inv, tsum_mul_right]
  rw [he]
  unfold mix
  refine tendsto_tsum_of_dominated_convergence
    (f := S.term k p) hb ?_ ?_
  · intro n
    have hc : Continuous (fun x : ℝ => S.term k p x n) := by
      unfold term
      fun_prop (disch := intros; positivity)
    simpa [term] using hc.tendsto 0
  · filter_upwards with x
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (S.term_nonneg k p x n)]
    exact S.term_le k hp x n

/-- Strictness survives multiplication by the two positive resolvent weights. -/
theorem mixed_variance_pos (h : S.StrictMoments) {p : ℝ}
    (hp : 0 < p) (x r : ℝ) :
    0 < S.mix 3 p x - (2 * r) * S.mix 2 p x +
      r ^ 2 * S.mix 1 p x := by
  let f : ℕ → ℝ := fun n =>
    S.term 3 p x n - (2 * r) * S.term 2 p x n +
      r ^ 2 * S.term 1 p x n
  have hf :
      HasSum f (S.mix 3 p x - (2 * r) * S.mix 2 p x +
        r ^ 2 * S.mix 1 p x) :=
    ((S.term_summable 3 hp x).hasSum.sub
      ((S.term_summable 2 hp x).hasSum.mul_left (2 * r))).add
      ((S.term_summable 1 hp x).hasSum.mul_left (r ^ 2))
  have he (n : ℕ) :
      f n = S.term 1 p x n * (S.t n - r) ^ 2 := by
    dsimp [f, term]
    ring
  obtain ⟨i, hi, hir⟩ := S.exists_weight_off h r
  have hn (n : ℕ) : 0 ≤ f n := by
    rw [he]
    exact mul_nonneg (S.term_nonneg 1 p x n) (sq_nonneg _)
  have hi' : 0 < f i := by
    rw [he]
    exact mul_pos (S.term_pos hi hp 1 x)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hir))
  rw [← hf.tsum_eq]
  exact hf.summable.tsum_pos hn i hi'

theorem mixed_strict (h : S.StrictMoments) {p : ℝ}
    (hp : 0 < p) (x : ℝ) :
    (S.joint p x).b ^ 2 < (S.joint p x).a * (S.joint p x).c := by
  let a := S.mix 1 p x
  let b := S.mix 2 p x
  let c := S.mix 3 p x
  have ha : 0 < a := S.mix_pos 1 hp x
  have hv : 0 < c - 2 * (b / a) * b + (b / a) ^ 2 * a :=
    S.mixed_variance_pos h hp x (b / a)
  have he :
      a * (c - 2 * (b / a) * b + (b / a) ^ 2 * a) =
        a * c - b ^ 2 := by
    field_simp [ha.ne']
    ring
  have ht := mul_pos ha hv
  rw [he] at ht
  exact sub_pos.mp ht

end Spectrum

/-! ## Rott coefficients in nonsingular modal coordinates -/

namespace Joint

variable (j : Joint)

def u (x : ℝ) : ℝ :=
  j.a + x ^ 2 * j.c

def v (x : ℝ) : ℝ :=
  j.b + x ^ 2 * j.d

def den (p x : ℝ) : ℝ :=
  p ^ 2 * j.u x ^ 2 + x ^ 2 * j.v x ^ 2

/--
These are A/x, B/x, C/x, D/x. The two signs in B and C arise
from the ordinary and conjugated viscous transfer functions.
-/
def reduced (p x : ℝ) : Coeff :=
  ⟨(p ^ 2 * j.a + x ^ 2 * j.c) / 2,
    ((1 + p) * p * j.b * j.u x +
      ((1 + p) * x ^ 2 * j.c - p * j.u x) * j.v x) /
        (2 * j.den p x),
    ((1 - p) * p * j.b * j.u x +
      ((p - 1) * x ^ 2 * j.c - p * j.u x) * j.v x) /
        (2 * j.den p x),
    j.c / (2 * j.den p x)⟩

theorem u_pos (ha : 0 < j.a) (hc : 0 < j.c) (x : ℝ) :
    0 < j.u x :=
  add_pos_of_pos_of_nonneg ha (mul_nonneg (sq_nonneg _) hc.le)

theorem den_pos (ha : 0 < j.a) (hc : 0 < j.c)
    {p : ℝ} (hp : 0 < p) (x : ℝ) : 0 < j.den p x := by
  exact add_pos_of_pos_of_nonneg
    (mul_pos (pow_pos hp 2) (pow_pos (j.u_pos ha hc x) 2))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem reduced_difference {p x : ℝ} (hn : 0 < j.den p x) :
    (j.reduced p x).B - (j.reduced p x).C =
      (p ^ 2 * j.b * j.u x + x ^ 2 * j.c * j.v x) /
        j.den p x := by
  dsimp only [reduced]
  field_simp [hn.ne']
  ring

/-- A weighted variance and a square give the strict thermal discriminant. -/
theorem reduced_discriminant {p x : ℝ} (hn : 0 < j.den p x) :
    (4 * (j.reduced p x).A * (j.reduced p x).D -
      ((j.reduced p x).B - (j.reduced p x).C) ^ 2) *
        j.den p x ^ 2 =
      p ^ 2 * ((j.a * j.c - j.b ^ 2) * j.den p x +
        x ^ 2 * (j.b * j.v x - j.c * j.u x) ^ 2) := by
  rw [j.reduced_difference hn]
  dsimp only [reduced]
  field_simp [hn.ne']
  unfold den
  ring

theorem reduced_valid (ha : 0 < j.a) (hc : 0 < j.c)
    (hgap : j.b ^ 2 < j.a * j.c) {p : ℝ} (hp : 0 < p) (x : ℝ) :
    (j.reduced p x).Valid := by
  have hn := j.den_pos ha hc hp x
  refine ⟨?_, ?_, ?_⟩
  · change 0 < (p ^ 2 * j.a + x ^ 2 * j.c) / 2
    exact div_pos
      (add_pos_of_pos_of_nonneg (mul_pos (pow_pos hp 2) ha)
        (mul_nonneg (sq_nonneg _) hc.le)) (by norm_num)
  · exact div_pos hc (mul_pos (by norm_num) hn)
  · have ht :
        0 < (4 * (j.reduced p x).A * (j.reduced p x).D -
          ((j.reduced p x).B - (j.reduced p x).C) ^ 2) *
            j.den p x ^ 2 := by
      rw [j.reduced_discriminant hn]
      exact mul_pos (pow_pos hp 2)
        (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hgap) hn)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    by_contra! he
    exact (not_lt_of_ge
      (mul_nonpos_of_nonneg_of_nonpos
        (sq_nonneg (j.den p x)) (sub_nonpos.mpr he))) (by
          rw [mul_comm]
          exact ht)

theorem reduced_at_zero {p m₁ m₂ m₃ m₄ : ℝ}
    (hp : 0 < p) (h₁ : 0 < m₁) :
    (Joint.mk (m₁ / p ^ 2) (m₂ / p ^ 2)
      (m₃ / p ^ 2) (m₄ / p ^ 2)).reduced p 0 =
      narrowCoeff m₁ m₂ m₃ := by
  apply Coeff.ext <;>
    simp only [reduced, den, u, v, narrowCoeff,
      zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero,
      zero_sub] <;>
    field_simp [hp.ne', h₁.ne'] <;> ring

theorem reduced_tendsto {f : ℝ → Joint} {j₀ : Joint} {p : ℝ}
    (hp : 0 < p) (ha : 0 < j₀.a) (hc : 0 < j₀.c)
    (h₁ : Tendsto (fun x => (f x).a) (𝓝 0) (𝓝 j₀.a))
    (h₂ : Tendsto (fun x => (f x).b) (𝓝 0) (𝓝 j₀.b))
    (h₃ : Tendsto (fun x => (f x).c) (𝓝 0) (𝓝 j₀.c))
    (h₄ : Tendsto (fun x => (f x).d) (𝓝 0) (𝓝 j₀.d)) :
    Coeff.Approaches (fun x => (f x).reduced p x)
      (𝓝 0) (j₀.reduced p 0) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
  have hu : Tendsto (fun x => (f x).u x) (𝓝 0) (𝓝 (j₀.u 0)) :=
    h₁.add ((hx.pow 2).mul h₃)
  have hv : Tendsto (fun x => (f x).v x) (𝓝 0) (𝓝 (j₀.v 0)) :=
    h₂.add ((hx.pow 2).mul h₄)
  have hn : Tendsto (fun x => (f x).den p x) (𝓝 0) (𝓝 (j₀.den p 0)) :=
    ((hu.pow 2).const_mul (p ^ 2)).add ((hx.pow 2).mul (hv.pow 2))
  have hd := hn.const_mul 2
  have hd0 : 2 * j₀.den p 0 ≠ 0 :=
    (mul_pos (by norm_num) (j₀.den_pos ha hc hp 0)).ne'
  constructor
  · exact ((h₁.const_mul (p ^ 2)).add ((hx.pow 2).mul h₃)).div_const 2
  · exact ((((h₂.const_mul ((1 + p) * p)).mul hu).add
      (((((hx.pow 2).const_mul (1 + p)).mul h₃).sub
        (hu.const_mul p)).mul hv))).div hd hd0
  · exact ((((h₂.const_mul ((1 - p) * p)).mul hu).add
      (((((hx.pow 2).const_mul (p - 1)).mul h₃).sub
        (hu.const_mul p)).mul hv))).div hd hd0
  · exact h₃.div hd hd0

end Joint

namespace Spectrum

variable (S : Spectrum)

/-- The actual coefficients carry one common factor x. -/
def channel (p x : ℝ) : Coeff :=
  ((S.joint p x).reduced p x).scale x

/-- Scalar resolvent averages at the frequency ratio x/p. -/
def slice (k : ℕ) (p x : ℝ) : ℝ :=
  ∑' n, S.w n * S.t n ^ k / (p ^ 2 + (x * S.t n) ^ 2)

/-- Minus the imaginary part of f(x/p). -/
def loss (p x : ℝ) : ℝ :=
  p * x * S.slice 1 p x

/-- Real part of 1 - f(x/p). -/
def storage (p x : ℝ) : ℝ :=
  x ^ 2 * S.slice 2 p x

/-- The continuation of (Re fκ - Re fν)/(1 - p²). -/
def realMix (p x : ℝ) : ℝ :=
  x ^ 2 * S.mix 2 p x

/-- The continuation of (-Im fκ + p Im fν)/(1 - p²). -/
def lossMix (p x : ℝ) : ℝ :=
  x ^ 3 * S.mix 3 p x

def resistance (p x : ℝ) : ℝ :=
  S.loss p x / (2 * (S.storage p x ^ 2 + S.loss p x ^ 2))

theorem resolve_slices (k : ℕ) {p : ℝ} (hp : 0 < p) (x : ℝ) :
    S.slice k p x = S.mix k p x + x ^ 2 * S.mix (k + 2) p x ∧
    S.slice k 1 x = p ^ 2 * S.mix k p x + x ^ 2 * S.mix (k + 2) p x := by
  have hk := (S.term_summable k hp x).hasSum
  have hk2 := (S.term_summable (k + 2) hp x).hasSum.mul_left (x ^ 2)
  constructor
  · have hsum :
        HasSum (fun n => S.term k p x n + x ^ 2 * S.term (k + 2) p x n)
          (S.mix k p x + x ^ 2 * S.mix (k + 2) p x) :=
      hk.add hk2
    rw [← hsum.tsum_eq]
    unfold slice
    apply tsum_congr
    intro n
    unfold term
    rw [pow_add]
    field_simp
  · have hsum :
        HasSum (fun n =>
          p ^ 2 * S.term k p x n + x ^ 2 * S.term (k + 2) p x n)
          (p ^ 2 * S.mix k p x + x ^ 2 * S.mix (k + 2) p x) :=
      (hk.mul_left (p ^ 2)).add hk2
    rw [← hsum.tsum_eq]
    unfold slice
    apply tsum_congr
    intro n
    unfold term
    rw [pow_add]
    field_simp

theorem loss_eq {p : ℝ} (hp : 0 < p) (x : ℝ) :
    S.loss p x = p * x * (S.joint p x).u x := by
  unfold loss
  rw [(S.resolve_slices 1 hp x).1]
  rfl

theorem storage_eq {p : ℝ} (hp : 0 < p) (x : ℝ) :
    S.storage p x = x ^ 2 * (S.joint p x).v x := by
  unfold storage
  rw [(S.resolve_slices 2 hp x).1]
  rfl

theorem thermal_loss_eq {p : ℝ} (hp : 0 < p) (x : ℝ) :
    S.loss 1 x =
      x * (p ^ 2 * (S.joint p x).a + x ^ 2 * (S.joint p x).c) := by
  unfold loss
  rw [(S.resolve_slices 1 hp x).2, one_mul]
  rfl

theorem storage_sub {p : ℝ} (hp : 0 < p) (x : ℝ) :
    S.storage p x - S.storage 1 x = (1 - p ^ 2) * S.realMix p x := by
  unfold storage realMix
  rw [(S.resolve_slices 2 hp x).1, (S.resolve_slices 2 hp x).2]
  ring

theorem loss_sub {p : ℝ} (hp : 0 < p) (x : ℝ) :
    S.loss 1 x - p * S.loss p x = (1 - p ^ 2) * S.lossMix p x := by
  unfold loss lossMix
  rw [(S.resolve_slices 1 hp x).2, (S.resolve_slices 1 hp x).1]
  ring

theorem loss_pos {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    0 < S.loss p x := by
  rw [S.loss_eq hp]
  exact mul_pos (mul_pos hp hx)
    ((S.joint p x).u_pos (S.mix_pos 1 hp x) (S.mix_pos 3 hp x) x)

theorem resistance_pos {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    0 < S.resistance p x := by
  have hl := S.loss_pos hp hx
  unfold resistance
  exact div_pos hl
    (mul_pos (by norm_num)
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hl 2)))

theorem channel_valid (h : S.StrictMoments) {p x : ℝ}
    (hp : 0 < p) (hx : 0 < x) : (S.channel p x).Valid := by
  exact ((S.joint p x).reduced_valid
    (S.mix_pos 1 hp x) (S.mix_pos 3 hp x)
    (S.mixed_strict h hp x) hp x).scale hx

def eta (p x : ℝ) : ℝ :=
  (S.channel p x).highGradient (S.resistance p x)

theorem tendsto_optimized (h : S.StrictMoments) {p x : ℝ}
    (hp : 0 < p) (hx : 0 < x) :
    Tendsto (fun L : ℝ =>
      (S.channel p x).best (L * S.resistance p x))
      (𝓝[>] 0) (𝓝 (S.eta p x)) := by
  have hv := S.channel_valid h hp hx
  have hr := (S.resistance_pos hp hx).le
  unfold eta
  rw [hv.highGradient_eq hr]
  exact hv.tendsto_best hr

theorem eta_eq_peak (h : S.StrictMoments) {p x : ℝ}
    (hp : 0 < p) (hx : 0 < x) :
    S.eta p x = (S.channel p x).peak :=
  (S.channel_valid h hp hx).highGradient_eq (S.resistance_pos hp hx).le

theorem eta_lt_one (h : S.StrictMoments) {p x : ℝ}
    (hp : 0 < p) (hx : 0 < x) : S.eta p x < 1 :=
  (S.channel_valid h hp hx).highGradient_lt_one (S.resistance_pos hp hx).le

/-! ## Narrow-pore limit -/

theorem narrow_coefficients {p : ℝ} (hp : 0 < p) :
    Coeff.Approaches (fun x => (S.joint p x).reduced p x)
      (𝓝[>] (0 : ℝ))
      (narrowCoeff (S.moment 1) (S.moment 2) (S.moment 3)) := by
  let j₀ : Joint :=
    ⟨S.moment 1 / p ^ 2, S.moment 2 / p ^ 2,
      S.moment 3 / p ^ 2, S.moment 4 / p ^ 2⟩
  have ha : 0 < j₀.a := div_pos (S.moment_pos 1) (pow_pos hp 2)
  have hc : 0 < j₀.c := div_pos (S.moment_pos 3) (pow_pos hp 2)
  have ht :
      Coeff.Approaches (fun x => (S.joint p x).reduced p x)
        (𝓝 (0 : ℝ)) (j₀.reduced p 0) :=
    Joint.reduced_tendsto (f := S.joint p) (j₀ := j₀)
      hp ha hc (S.tendsto_mix_zero 1 hp) (S.tendsto_mix_zero 2 hp)
      (S.tendsto_mix_zero 3 hp) (S.tendsto_mix_zero 4 hp)
  have he :
      j₀.reduced p 0 =
        narrowCoeff (S.moment 1) (S.moment 2) (S.moment 3) :=
    Joint.reduced_at_zero hp (S.moment_pos 1)
  rw [he] at ht
  exact ht.mono_left nhdsWithin_le_nhds

theorem tendsto_narrow (h : S.StrictMoments) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x => S.eta p x) (𝓝[>] (0 : ℝ))
      (𝓝 (narrowValue S.K)) := by
  have h₁ := S.moment_pos 1
  have h₂ := S.moment_pos 2
  have h₃ := S.moment_pos 3
  have ha :
      0 < (narrowCoeff (S.moment 1) (S.moment 2) (S.moment 3)).A :=
    div_pos h₁ (by norm_num)
  have hd :
      0 < (narrowCoeff (S.moment 1) (S.moment 2) (S.moment 3)).D :=
    div_pos h₃ (mul_pos (by norm_num) (pow_pos h₁ 2))
  have he :
      ∀ᶠ x : ℝ in 𝓝[>] 0,
        (S.channel p x).Valid ∧ 0 ≤ S.resistance p x ∧
        x ≠ 0 ∧ S.channel p x = ((S.joint p x).reduced p x).scale x := by
    have hx : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    filter_upwards [hx] with x hx'
    exact ⟨S.channel_valid h hp hx', (S.resistance_pos hp hx').le,
      hx'.ne', rfl⟩
  have ht := (S.narrow_coefficients hp).tendsto_highGradient
    (Q := S.channel p) (r := S.resistance p) (t := fun x => x) ha hd he
  rw [narrow_peak h₁ h₂ h₃ h] at ht
  exact ht

theorem narrow_strict (h : S.StrictMoments) :
    narrowValue S.K < 1 :=
  narrowValue_lt_one (S.one_lt_K h)

end Spectrum

/-! ## Boundary-layer coordinates

Write a = -Im fκ, i = -Im fν, R = Re(1-fν), g = realMix,
and t = lossMix. In `response`, a, i and t have already been divided
by the common boundary-layer scale. The unscaled imaginary part I
is retained in the denominator.
-/

def response (p a i t g R I : ℝ) : Coeff :=
  ⟨a / 2,
    ((1 + p) * g * i + ((1 + p) * t - i) * R) /
      (2 * (R ^ 2 + I ^ 2)),
    ((1 - p) * g * i + ((p - 1) * t - i) * R) /
      (2 * (R ^ 2 + I ^ 2)),
    t / (2 * (R ^ 2 + I ^ 2))⟩

def wallMixedLoss (s : ℝ) : ℝ :=
  (1 + s + s ^ 2) / (2 * (1 + s) * (1 + s ^ 2))

theorem response_at_wall {s : ℝ} (hs : 0 < s) :
    response (s ^ 2) (1 / 2) (s / 2) (wallMixedLoss s) 0 1 0 =
      wallCoeff s := by
  apply Coeff.ext <;>
    dsimp [response, wallCoeff, wallMixedLoss] <;>
    field_simp <;> ring

theorem response_tendsto {ι : Type*} {l : Filter ι}
    {a i t g R I : ι → ℝ} {a₀ i₀ t₀ : ℝ} (p : ℝ)
    (ha : Tendsto a l (𝓝 a₀))
    (hi : Tendsto i l (𝓝 i₀))
    (ht : Tendsto t l (𝓝 t₀))
    (hg : Tendsto g l (𝓝 0))
    (hR : Tendsto R l (𝓝 1))
    (hI : Tendsto I l (𝓝 0)) :
    Coeff.Approaches
      (fun x => response p (a x) (i x) (t x) (g x) (R x) (I x))
      l (response p a₀ i₀ t₀ 0 1 0) := by
  have hd := ((hR.pow 2).add (hI.pow 2)).const_mul 2
  have hd0 : (2 : ℝ) * (1 ^ 2 + 0 ^ 2) ≠ 0 := by norm_num
  constructor
  · exact ha.div_const 2
  · exact ((((hg.const_mul (1 + p)).mul hi).add
      (((ht.const_mul (1 + p)).sub hi).mul hR))).div hd hd0
  · exact ((((hg.const_mul (1 - p)).mul hi).add
      (((ht.const_mul (p - 1)).sub hi).mul hR))).div hd hd0
  · exact ht.div hd hd0

namespace Joint

theorem response_scale (j : Joint) {p x δ : ℝ}
    (hx : 0 < x) (hδ : 0 < δ) (hn : 0 < j.den p x) :
    (j.reduced p x).scale x =
      (response p
        (x * (p ^ 2 * j.a + x ^ 2 * j.c) / δ)
        (p * x * j.u x / δ)
        (x ^ 3 * j.c / δ)
        (x ^ 2 * j.b)
        (x ^ 2 * j.v x)
        (p * x * j.u x)).scale δ := by
  have hd :
      (x ^ 2 * j.v x) ^ 2 + (p * x * j.u x) ^ 2 =
        x ^ 2 * j.den p x := by
    unfold den
    ring
  apply Coeff.ext <;>
    simp only [Coeff.scale, reduced, response, hd] <;>
    field_simp [hx.ne', hδ.ne', hn.ne']

end Joint

/-!
The next lemma removes a single exceptional parameter from a family
of limits by order comparison. It will be used at Pr = 1.
-/

theorem tendsto_of_antitone_parameter
    {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hmono : ∀ p q : ℝ, 0 < p → p ≤ q →
      ∀ᶠ x : ℝ in atTop, F q x ≤ F p x)
    (hlim : ∀ p : ℝ, 0 < p → p ≠ 1 →
      Tendsto (F p) atTop (𝓝 (g p)))
    (hc : ContinuousAt g 1) {p : ℝ} (hp : 0 < p) :
    Tendsto (F p) atTop (𝓝 (g p)) := by
  by_cases he : p = 1
  · subst p
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro b hb
      have ht : Tendsto g (𝓝[>] (1 : ℝ)) (𝓝 (g 1)) :=
        hc.tendsto.mono_left nhdsWithin_le_nhds
      have hr : ∀ᶠ q : ℝ in 𝓝[>] 1, 1 < q := self_mem_nhdsWithin
      obtain ⟨q, hq, hgq⟩ :=
        (hr.and ((tendsto_order.1 ht).1 b hb)).exists
      have hq0 : 0 < q := by linarith
      have hq' := hlim q hq0 (ne_of_gt hq)
      filter_upwards [(tendsto_order.1 hq').1 b hgq,
        hmono 1 q (by norm_num) hq.le] with x hx hle
      exact lt_of_lt_of_le hx hle
    · intro b hb
      have ht : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g 1)) :=
        hc.tendsto.mono_left nhdsWithin_le_nhds
      have hl : ∀ᶠ q : ℝ in 𝓝[<] 1, q < 1 := self_mem_nhdsWithin
      have hid : Tendsto (fun q : ℝ => q) (𝓝[<] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hpos : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q :=
        (tendsto_order.1 hid).1 0 (by norm_num)
      obtain ⟨q, hq, hq0, hgq⟩ :=
        (hl.and (hpos.and ((tendsto_order.1 ht).2 b hb))).exists
      have hq' := hlim q hq0 (ne_of_lt hq)
      filter_upwards [(tendsto_order.1 hq').2 b hgq,
        hmono q 1 hq0 hq.le] with x hx hle
      exact lt_of_le_of_lt hle hx
  · exact hlim p hp he

theorem one_sub_sq_ne_zero {p : ℝ} (hp : 0 < p) (hne : p ≠ 1) :
    1 - p ^ 2 ≠ 0 := by
  rw [show 1 - p ^ 2 = (1 - p) * (1 + p) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hne.symm) (by positivity)

theorem wallMixedLoss_ratio {p : ℝ} (hp : 0 < p) (hne : p ≠ 1) :
    (Real.sqrt 1 / 2 - p * (Real.sqrt p / 2)) / (1 - p ^ 2) =
      wallMixedLoss (Real.sqrt p) := by
  have hs := Real.sqrt_pos.2 hp
  have hsq := Real.sq_sqrt hp.le
  have hd := one_sub_sq_ne_zero hp hne
  rw [Real.sqrt_one]
  apply (div_eq_iff hd).2
  generalize Real.sqrt p = s at hs hsq ⊢
  subst p
  unfold wallMixedLoss
  field_simp
  ring

namespace Spectrum

variable (S : Spectrum)

/--
The boundary-layer scale is δκ/r_h. The hypotheses concern only
the real and imaginary parts of the original scalar transfer functions.
The auxiliary parameter q ranges over fixed positive viscosity ratios.
-/
structure FlatWall (δ : ℝ → ℝ) : Prop where
  pos : ∀ᶠ x : ℝ in atTop, 0 < δ x
  vanishes : Tendsto δ atTop (𝓝 0)
  real_part : ∀ q : ℝ, 0 < q →
    Tendsto (fun x => S.storage q x) atTop (𝓝 1)
  imag_part : ∀ q : ℝ, 0 < q →
    Tendsto (fun x => S.loss q x / δ x) atTop (𝓝 (Real.sqrt q / 2))

def wallNormalized (δ : ℝ → ℝ) (p x : ℝ) : Coeff :=
  response p (S.loss 1 x / δ x) (S.loss p x / δ x)
    (S.lossMix p x / δ x) (S.realMix p x)
    (S.storage p x) (S.loss p x)

theorem channel_eq_wallNormalized {δ : ℝ → ℝ} {p x : ℝ}
    (hp : 0 < p) (hx : 0 < x) (hδ : 0 < δ x) :
    S.channel p x = (S.wallNormalized δ p x).scale (δ x) := by
  have hn := (S.joint p x).den_pos
    (S.mix_pos 1 hp x) (S.mix_pos 3 hp x) hp x
  unfold channel wallNormalized
  rw [S.thermal_loss_eq hp, S.loss_eq hp, S.storage_eq hp]
  exact (S.joint p x).response_scale hx hδ hn

namespace FlatWall

variable {S : Spectrum} {δ : ℝ → ℝ} (h : S.FlatWall δ)

include h

theorem tendsto_loss {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x => S.loss p x) atTop (𝓝 0) := by
  have ht := (h.imag_part p hp).mul h.vanishes
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.pos] with x hx
  exact div_mul_cancel₀ _ hx.ne'

theorem tendsto_realMix_off {p : ℝ} (hp : 0 < p) (hne : p ≠ 1) :
    Tendsto (fun x => S.realMix p x) atTop (𝓝 0) := by
  have hd := one_sub_sq_ne_zero hp hne
  have ht := ((h.real_part p hp).sub
    (h.real_part 1 (by norm_num))).div_const (1 - p ^ 2)
  rw [sub_self, zero_div] at ht
  refine ht.congr' ?_
  filter_upwards with x
  rw [S.storage_sub hp]
  field_simp [hd]

theorem tendsto_realMix {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x => S.realMix p x) atTop (𝓝 0) := by
  refine tendsto_of_antitone_parameter
    (F := fun q x => S.realMix q x) (g := fun _ => 0)
    ?_ ?_ continuousAt_const hp
  · intro a b ha hab
    filter_upwards with x
    exact mul_le_mul_of_nonneg_left
      (S.mix_antitone 2 ha hab x) (sq_nonneg x)
  · intro q hq hne
    exact h.tendsto_realMix_off hq hne

theorem tendsto_lossMix_off {p : ℝ} (hp : 0 < p) (hne : p ≠ 1) :
    Tendsto (fun x => S.lossMix p x / δ x) atTop
      (𝓝 (wallMixedLoss (Real.sqrt p))) := by
  have hd := one_sub_sq_ne_zero hp hne
  have ht := ((h.imag_part 1 (by norm_num)).sub
    ((h.imag_part p hp).const_mul p)).div_const (1 - p ^ 2)
  rw [wallMixedLoss_ratio hp hne] at ht
  refine ht.congr' ?_
  filter_upwards [h.pos] with x hx
  rw [← mul_div_assoc, ← sub_div, S.loss_sub hp]
  field_simp [hd, hx.ne']

theorem tendsto_lossMix {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x => S.lossMix p x / δ x) atTop
      (𝓝 (wallMixedLoss (Real.sqrt p))) := by
  have hc : Continuous (fun q : ℝ => wallMixedLoss (Real.sqrt q)) := by
    unfold wallMixedLoss
    fun_prop (disch := intros; positivity)
  refine tendsto_of_antitone_parameter
    (F := fun q x => S.lossMix q x / δ x)
    (g := fun q => wallMixedLoss (Real.sqrt q))
    ?_ ?_ hc.continuousAt hp
  · intro a b ha hab
    filter_upwards [h.pos, eventually_gt_atTop (0 : ℝ)] with x hδ hx
    unfold lossMix
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (S.mix_antitone 3 ha hab x)
        (pow_nonneg hx.le 3)) hδ.le
  · intro q hq hne
    exact h.tendsto_lossMix_off hq hne

theorem coefficients {p : ℝ} (hp : 0 < p) :
    Coeff.Approaches (S.wallNormalized δ p) atTop
      (wallCoeff (Real.sqrt p)) := by
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have ha :
      Tendsto (fun x => S.loss 1 x / δ x) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [Real.sqrt_one] using h.imag_part 1 (by norm_num)
  have ht := response_tendsto p ha (h.imag_part p hp)
    (h.tendsto_lossMix hp) (h.tendsto_realMix hp)
    (h.real_part p hp) (h.tendsto_loss hp)
  have he :
      response p (1 / 2) (Real.sqrt p / 2)
        (wallMixedLoss (Real.sqrt p)) 0 1 0 =
        wallCoeff (Real.sqrt p) := by
    have hh := response_at_wall hs
    rw [Real.sq_sqrt hp.le] at hh
    exact hh
  rw [he] at ht
  exact ht

theorem tendsto_boundary (hm : S.StrictMoments) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x => S.eta p x) atTop (𝓝 (boundaryValue p)) := by
  have hs := Real.sqrt_pos.2 hp
  have ha : 0 < (wallCoeff (Real.sqrt p)).A := by
    dsimp [wallCoeff]
    norm_num
  have hd : 0 < (wallCoeff (Real.sqrt p)).D := by
    dsimp [wallCoeff]
    positivity
  have he :
      ∀ᶠ x : ℝ in atTop,
        (S.channel p x).Valid ∧ 0 ≤ S.resistance p x ∧
        δ x ≠ 0 ∧
        S.channel p x = (S.wallNormalized δ p x).scale (δ x) := by
    filter_upwards [h.pos, eventually_gt_atTop (0 : ℝ)] with x hδ hx
    exact ⟨S.channel_valid hm hp hx, (S.resistance_pos hp hx).le,
      hδ.ne', S.channel_eq_wallNormalized hp hx hδ⟩
  have ht := (h.coefficients hp).tendsto_highGradient
    (Q := S.channel p) (r := S.resistance p) (t := δ) ha hd he
  rw [wall_peak hs, wallValue_sqrt hp] at ht
  exact ht

end FlatWall

/-! ## Both iterated limits -/

theorem standing_wave_limits (hm : S.StrictMoments)
    {δ : ℝ → ℝ} (hw : S.FlatWall δ) {p : ℝ} (hp : 0 < p) :
    (∀ x : ℝ, 0 < x →
      Tendsto (fun L : ℝ => (S.channel p x).best (L * S.resistance p x))
        (𝓝[>] 0) (𝓝 (S.eta p x))) ∧
    (∀ x : ℝ, 0 < x → S.eta p x < 1) ∧
    1 < S.K ∧
    Tendsto (fun x => S.eta p x) (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.sqrt S.K - Real.sqrt (S.K - 1)) ^ 2)) ∧
    (Real.sqrt S.K - Real.sqrt (S.K - 1)) ^ 2 < 1 ∧
    Tendsto (fun x => S.eta p x) atTop (𝓝 (boundaryValue p)) ∧
    boundaryValue p < 1 := by
  exact ⟨fun _ hx => S.tendsto_optimized hm hp hx,
    fun _ hx => S.eta_lt_one hm hp hx,
    S.one_lt_K hm, S.tendsto_narrow hm hp, S.narrow_strict hm,
    hw.tendsto_boundary hm hp, boundaryValue_lt_one hp⟩

/-- Conversion from x = ω / α_th back to dimensional frequency. -/
theorem tendsto_narrow_frequency (hm : S.StrictMoments)
    {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    Tendsto (fun ω => S.eta p (ω / α)) (𝓝[>] (0 : ℝ))
      (𝓝 (narrowValue S.K)) := by
  have hid : Tendsto (fun ω : ℝ => ω) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun ω : ℝ => ω / α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using hid.div_const α
  have hpos : ∀ᶠ ω : ℝ in 𝓝[>] 0, 0 < ω := self_mem_nhdsWithin
  have ht' : Tendsto (fun ω : ℝ => ω / α) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨ht, hpos.mono fun _ hω => div_pos hω hα⟩
  exact (S.tendsto_narrow hm hp).comp ht'

theorem tendsto_boundary_frequency (hm : S.StrictMoments)
    {δ : ℝ → ℝ} (hw : S.FlatWall δ)
    {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    Tendsto (fun ω => S.eta p (ω / α)) atTop
      (𝓝 (boundaryValue p)) := by
  have ht : Tendsto (fun ω : ℝ => ω / α) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (b * α)] with ω hω
    exact (le_div_iff₀ hα).2 hω
  exact (hw.tendsto_boundary hm hp).comp ht

end Spectrum

/-! ## Canonical cross-sections -/

namespace Canonical

/-- On the half-gap 0 ≤ y ≤ 1 the normalized area measure is dy. -/
def plateFirst (y : ℝ) : ℝ :=
  (1 - y ^ 2) / 2

def plateSecond (y : ℝ) : ℝ :=
  (5 - 6 * y ^ 2 + y ^ 4) / 24

/-- On the unit disk the variable y = r² has normalized measure dy. -/
def tubeFirst (y : ℝ) : ℝ :=
  (1 - y) / 4

def tubeSecond (y : ℝ) : ℝ :=
  (3 - 4 * y + y ^ 2) / 64

def mean (f : ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, f y

def firstMoment (u : ℝ → ℝ) : ℝ :=
  mean u

def secondMoment (u : ℝ → ℝ) : ℝ :=
  mean (fun y => u y ^ 2)

def thirdMoment (u v : ℝ → ℝ) : ℝ :=
  mean (fun y => u y * v y)

private theorem mean_polynomial (f : ℝ → ℝ)
    (a b c d : ℝ) (i j k : ℕ)
    (hf : ∀ y : ℝ, f y = a + b * y ^ i + c * y ^ j + d * y ^ k) :
    mean f =
      a + b / ((i : ℝ) + 1) + c / ((j : ℝ) + 1) +
        d / ((k : ℝ) + 1) := by
  have ha : IntervalIntegrable (fun _ : ℝ => a) MeasureTheory.volume 0 1 :=
    (continuous_const : Continuous (fun _ : ℝ => a)).intervalIntegrable _ _
  have hb :
      IntervalIntegrable (fun y : ℝ => b * y ^ i) MeasureTheory.volume 0 1 :=
    (show Continuous (fun y : ℝ => b * y ^ i) by fun_prop).intervalIntegrable _ _
  have hc :
      IntervalIntegrable (fun y : ℝ => c * y ^ j) MeasureTheory.volume 0 1 :=
    (show Continuous (fun y : ℝ => c * y ^ j) by fun_prop).intervalIntegrable _ _
  have hd :
      IntervalIntegrable (fun y : ℝ => d * y ^ k) MeasureTheory.volume 0 1 :=
    (show Continuous (fun y : ℝ => d * y ^ k) by fun_prop).intervalIntegrable _ _
  unfold mean
  rw [show f = fun y : ℝ => a + b * y ^ i + c * y ^ j + d * y ^ k
      from funext hf]
  rw [intervalIntegral.integral_add ((ha.add hb).add hc) hd,
    intervalIntegral.integral_add (ha.add hb) hc,
    intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow]
  simp [smul_eq_mul, div_eq_mul_inv]

theorem plate_moments :
    firstMoment plateFirst = 1 / 3 ∧
    secondMoment plateFirst = 2 / 15 ∧
    thirdMoment plateFirst plateSecond = 17 / 315 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold firstMoment
    rw [mean_polynomial plateFirst (1 / 2) (-1 / 2) 0 0 2 4 6
      (by intro y; unfold plateFirst; ring)]
    norm_num
  · unfold secondMoment
    rw [mean_polynomial (fun y => plateFirst y ^ 2)
      (1 / 4) (-1 / 2) (1 / 4) 0 2 4 6
      (by intro y; unfold plateFirst; ring)]
    norm_num
  · unfold thirdMoment
    rw [mean_polynomial (fun y => plateFirst y * plateSecond y)
      (5 / 48) (-11 / 48) (7 / 48) (-1 / 48) 2 4 6
      (by intro y; unfold plateFirst plateSecond; ring)]
    norm_num

theorem tube_moments :
    firstMoment tubeFirst = 1 / 8 ∧
    secondMoment tubeFirst = 1 / 48 ∧
    thirdMoment tubeFirst tubeSecond = 11 / 3072 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold firstMoment
    rw [mean_polynomial tubeFirst (1 / 4) (-1 / 4) 0 0 1 2 3
      (by intro y; unfold tubeFirst; ring)]
    norm_num
  · unfold secondMoment
    rw [mean_polynomial (fun y => tubeFirst y ^ 2)
      (1 / 16) (-1 / 8) (1 / 16) 0 1 2 3
      (by intro y; unfold tubeFirst; ring)]
    norm_num
  · unfold thirdMoment
    rw [mean_polynomial (fun y => tubeFirst y * tubeSecond y)
      (3 / 256) (-7 / 256) (5 / 256) (-1 / 256) 1 2 3
      (by intro y; unfold tubeFirst tubeSecond; ring)]
    norm_num

theorem plate_kurtosis :
    kurtosis (firstMoment plateFirst) (secondMoment plateFirst)
      (thirdMoment plateFirst plateSecond) = 85 / 84 := by
  rw [plate_moments.1, plate_moments.2.1, plate_moments.2.2]
  norm_num [kurtosis]

theorem tube_kurtosis :
    kurtosis (firstMoment tubeFirst) (secondMoment tubeFirst)
      (thirdMoment tubeFirst tubeSecond) = 33 / 32 := by
  rw [tube_moments.1, tube_moments.2.1, tube_moments.2.2]
  norm_num [kurtosis]

theorem narrow_successor_ratio {n : ℝ} (hn : 0 < n) :
    narrowValue ((n + 1) / n) =
      (n + 2 - 2 * Real.sqrt (n + 1)) / n := by
  have hc : (n + 1) / n - 1 = 1 / n := by
    field_simp [hn.ne']
    ring
  have hn1 : 0 ≤ n + 1 := by linarith
  unfold narrowValue
  rw [hc, Real.sqrt_div hn1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
    Real.sqrt_one, ← sub_div, div_pow, Real.sq_sqrt hn.le]
  have he :
      (Real.sqrt (n + 1) - 1) ^ 2 = n + 2 - 2 * Real.sqrt (n + 1) := by
    nlinarith [Real.sq_sqrt hn1]
  rw [he]

theorem plate_radical :
    narrowValue (85 / 84) = (43 - Real.sqrt 85) / 42 := by
  have h := narrow_successor_ratio (n := 84) (by norm_num)
  norm_num at h
  rw [h]
  ring

theorem tube_radical :
    narrowValue (33 / 32) = (17 - Real.sqrt 33) / 16 := by
  have h := narrow_successor_ratio (n := 32) (by norm_num)
  norm_num at h
  rw [h]
  ring

theorem plate_efficiency :
    narrowValue
      (kurtosis (firstMoment plateFirst) (secondMoment plateFirst)
        (thirdMoment plateFirst plateSecond)) =
      (43 - Real.sqrt 85) / 42 := by
  rw [plate_kurtosis, plate_radical]

theorem tube_efficiency :
    narrowValue
      (kurtosis (firstMoment tubeFirst) (secondMoment tubeFirst)
        (thirdMoment tubeFirst tubeSecond)) =
      (17 - Real.sqrt 33) / 16 := by
  rw [tube_kurtosis, tube_radical]

theorem plate_radical_lt_one : (43 - Real.sqrt 85) / 42 < 1 := by
  rw [← plate_radical]
  exact narrowValue_lt_one (by norm_num)

theorem tube_radical_lt_one : (17 - Real.sqrt 33) / 16 < 1 := by
  rw [← tube_radical]
  exact narrowValue_lt_one (by norm_num)

theorem plate_limit (S : Spectrum) {p : ℝ} (hp : 0 < p)
    (h₁ : S.moment 1 = firstMoment plateFirst)
    (h₂ : S.moment 2 = secondMoment plateFirst)
    (h₃ : S.moment 3 = thirdMoment plateFirst plateSecond) :
    Tendsto (fun x => S.eta p x) (𝓝[>] (0 : ℝ))
      (𝓝 ((43 - Real.sqrt 85) / 42)) := by
  have hm : S.StrictMoments := by
    unfold Spectrum.StrictMoments
    rw [h₁, h₂, h₃, plate_moments.1, plate_moments.2.1,
      plate_moments.2.2]
    norm_num
  have ht := S.tendsto_narrow hm hp
  unfold Spectrum.K at ht
  rw [h₁, h₂, h₃, plate_efficiency] at ht
  exact ht

theorem tube_limit (S : Spectrum) {p : ℝ} (hp : 0 < p)
    (h₁ : S.moment 1 = firstMoment tubeFirst)
    (h₂ : S.moment 2 = secondMoment tubeFirst)
    (h₃ : S.moment 3 = thirdMoment tubeFirst tubeSecond) :
    Tendsto (fun x => S.eta p x) (𝓝[>] (0 : ℝ))
      (𝓝 ((17 - Real.sqrt 33) / 16)) := by
  have hm : S.StrictMoments := by
    unfold Spectrum.StrictMoments
    rw [h₁, h₂, h₃, tube_moments.1, tube_moments.2.1,
      tube_moments.2.2]
    norm_num
  have ht := S.tendsto_narrow hm hp
  unfold Spectrum.K at ht
  rw [h₁, h₂, h₃, tube_efficiency] at ht
  exact ht

end Canonical

end Thermoviscous.Kurtosis
