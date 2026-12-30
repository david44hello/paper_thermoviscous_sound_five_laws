-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace Thermoviscous.Geometry

open Filter Topology

/-!
Theorem 6.1(2), necessity and the equality example.

The ambient real Hilbert space is L² of a fixed outer domain, with constant
load e. All Dirichlet inverses act by restriction followed by zero extension.
The external PDE inputs are recorded in Duct, Perforations, Response and
Wave. ResolventLimit also describes the input from thin-neck convergence.
DiskBlock records the elementary radial Poisson solutions and radial
integration data. No spectral expansion or frequency asymptotic is assumed.

-/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Iterated application of a bounded real operator. -/
def opPower (T : H →L[ℝ] H) : ℕ → (H →L[ℝ] H)
  | 0 => ContinuousLinearMap.id ℝ H
  | n + 1 => T.comp (opPower T n)

theorem opPower_zero (T : H →L[ℝ] H) (x : H) :
    opPower T 0 x = x := rfl

theorem opPower_succ (T : H →L[ℝ] H) (n : ℕ) (x : H) :
    opPower T (n + 1) x = T (opPower T n x) := rfl

def rawMoment (T : H →L[ℝ] H) (x : H) (n : ℕ) : ℝ :=
  inner ℝ x (opPower T n x)

theorem inner_limit {ι : Type*} {l : Filter ι}
    {u v : ι → H} {x y : H}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun i => inner ℝ (u i) (v i)) l (𝓝 (inner ℝ x y)) := by
  exact hu.inner hv

/-- An elementary coercivity estimate used for both resolvent limits. -/
theorem norm_le_norm_add_of_inner_nonneg (x y : H)
    (h : 0 ≤ inner ℝ x y) :
    ‖x‖ ≤ ‖x + y‖ := by
  by_cases hx : x = 0
  · subst x
    simp
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc := (le_abs_self _).trans (abs_real_inner_le_norm x (x + y))
  rw [inner_add_right, real_inner_self_eq_norm_sq] at hc
  apply le_of_mul_le_mul_left _ hp
  calc
    ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (pow_two _).symm
    _ ≤ ‖x‖ ^ 2 + inner ℝ x y := le_add_of_nonneg_right h
    _ ≤ ‖x‖ * ‖x + y‖ := hc

/-! ### Strong convergence and normalized moments -/

/-- Uniform operator bounds allow the input vector to vary strongly. -/
theorem strong_apply_limit
    (T : ℕ → H →L[ℝ] H) (S : H →L[ℝ] H)
    (C : ℝ) (hC : ∀ n, ‖T n‖ ≤ C)
    (hs : ∀ x : H, Tendsto (fun n => T n x) atTop (𝓝 (S x)))
    {u : ℕ → H} {x : H} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => T n (u n)) atTop (𝓝 (S x)) := by
  have hsmall : Tendsto (fun n => T n (u n - x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hx : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) :=
      tendsto_const_nhds
    have hconst : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) :=
      tendsto_const_nhds
    have hb : Tendsto (fun n => C * ‖u n - x‖) atTop (𝓝 0) := by
      simpa using hconst.mul (hu.sub hx).norm
    refine squeeze_zero (fun n => norm_nonneg _) ?_ hb
    intro n
    exact ((T n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  simpa only [map_sub, sub_add_cancel, zero_add] using hsmall.add (hs x)

/-- Strong convergence of all fixed powers. -/
theorem strong_power_limit
    (T : ℕ → H →L[ℝ] H) (S : H →L[ℝ] H)
    (C : ℝ) (hC : ∀ n, ‖T n‖ ≤ C)
    (hs : ∀ x : H, Tendsto (fun n => T n x) atTop (𝓝 (S x)))
    (k : ℕ) (x : H) :
    Tendsto (fun n => opPower (T n) k x) atTop (𝓝 (opPower S k x)) := by
  induction k with
  | zero =>
      simpa only [opPower_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
  | succ k ih =>
      simp only [opPower_succ]
      exact strong_apply_limit T S C hC hs ih

/--
Dirichlet data on a cross-section, or on the unperforated domain with a
positive constant potential. The indicator is the extension of the constant
one on the section. The last condition follows from the zero trace of the
range and the nonzero trace of the constant.
-/
structure Duct (e : H) where
  R : H →L[ℝ] H
  area : ℝ
  area_pos : 0 < area
  symmetric : ∀ x y : H, inner ℝ (R x) y = inner ℝ x (R y)
  work_pos : 0 < inner ℝ e (R e)
  indicator : H
  indicator_mass : inner ℝ indicator indicator = area
  restriction : R indicator = R e
  zero_trace : ∀ x : H, R x ≠ indicator

variable {e : H}

def Duct.moment (D : Duct e) (k : ℕ) : ℝ :=
  rawMoment D.R e k / D.area

def Duct.tortuosity (D : Duct e) : ℝ :=
  D.moment 2 / (D.moment 1) ^ 2

theorem Duct.first_pos (D : Duct e) : 0 < D.moment 1 := by
  change 0 < inner ℝ e (D.R e) / D.area
  exact div_pos D.work_pos D.area_pos

theorem Duct.first_pairing (D : Duct e) :
    inner ℝ D.indicator (D.R e) = D.moment 1 * D.area := by
  change inner ℝ D.indicator (D.R e) =
    inner ℝ e (D.R e) / D.area * D.area
  rw [← D.symmetric D.indicator e, D.restriction, D.symmetric e e,
    div_mul_cancel₀ _ D.area_pos.ne']

theorem Duct.second_pairing (D : Duct e) :
    inner ℝ (D.R e) (D.R e) = D.moment 2 * D.area := by
  change inner ℝ (D.R e) (D.R e) =
    inner ℝ e (D.R (D.R e)) / D.area * D.area
  rw [div_mul_cancel₀ _ D.area_pos.ne']
  exact D.symmetric e (D.R e)

/-- The variance identity uses the actual section volume, including holes. -/
theorem Duct.variance (D : Duct e) :
    ‖D.R e - D.moment 1 • D.indicator‖ ^ 2 =
      D.area * (D.moment 2 - (D.moment 1) ^ 2) := by
  have hc : inner ℝ (D.R e) D.indicator = D.moment 1 * D.area := by
    rw [real_inner_comm]
    exact D.first_pairing
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    inner_smul_right, D.first_pairing, hc, D.second_pairing,
    D.indicator_mass]
  ring

theorem Duct.second_gt_first_sq (D : Duct e) :
    (D.moment 1) ^ 2 < D.moment 2 := by
  have hne : D.R e - D.moment 1 • D.indicator ≠ 0 := by
    intro h
    apply D.zero_trace ((D.moment 1)⁻¹ • e)
    rw [map_smul, sub_eq_zero.mp h, smul_smul,
      inv_mul_cancel₀ D.first_pos.ne', one_smul]
  have hp : 0 < ‖D.R e - D.moment 1 • D.indicator‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hne) 2
  rw [D.variance] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp D.area_pos.le)

theorem Duct.tortuosity_gt_one (D : Duct e) :
    1 < D.tortuosity := by
  unfold tortuosity
  exact (one_lt_div (pow_pos D.first_pos 2)).mpr D.second_gt_first_sq

/--
The analytic convergence input for one fixed capacity. The operator norm
bound is the usual common outer-domain Poincaré bound.
-/
structure ResolventLimit (F : ℕ → Duct e) (D : Duct e) : Prop where
  bounded : ∃ C : ℝ, ∀ n, ‖(F n).R‖ ≤ C
  strong : ∀ x : H, Tendsto (fun n => (F n).R x) atTop (𝓝 (D.R x))
  volume : Tendsto (fun n => (F n).area) atTop (𝓝 D.area)

variable {F : ℕ → Duct e} {D : Duct e}

theorem ResolventLimit.powers (L : ResolventLimit F D)
    (k : ℕ) (x : H) :
    Tendsto (fun n => opPower (F n).R k x) atTop
      (𝓝 (opPower D.R k x)) := by
  obtain ⟨C, hC⟩ := L.bounded
  exact strong_power_limit (fun n => (F n).R) D.R C hC L.strong k x

theorem ResolventLimit.moments (L : ResolventLimit F D) (k : ℕ) :
    Tendsto (fun n => (F n).moment k) atTop (𝓝 (D.moment k)) := by
  have he : Tendsto (fun _ : ℕ => e) atTop (𝓝 e) :=
    tendsto_const_nhds
  have h := inner_limit he (L.powers k e)
  exact h.div L.volume D.area_pos.ne'

theorem ResolventLimit.first_second (L : ResolventLimit F D) :
    Tendsto (fun n => (F n).moment 1) atTop (𝓝 (D.moment 1)) ∧
    Tendsto (fun n => (F n).moment 2) atTop (𝓝 (D.moment 2)) :=
  ⟨L.moments 1, L.moments 2⟩

theorem ResolventLimit.tortuosity (L : ResolventLimit F D) :
    Tendsto (fun n => (F n).tortuosity) atTop (𝓝 D.tortuosity) := by
  obtain ⟨h₁, h₂⟩ := L.first_second
  exact h₂.div (h₁.pow 2) (pow_ne_zero 2 D.first_pos.ne')

/-! ### The increasing-capacity limit -/

/--
B is the outer Dirichlet inverse, S is its shifted inverse at capacity μ.
For r = e - μ S e the resolvent identity gives B r = S e.
Compare r with μ⁻¹ z, where B z approximates e.
-/
theorem shifted_residual_estimate
    (B S : H →L[ℝ] H) (μ : ℝ) (hμ : 0 < μ)
    (hB : ∀ x : H, 0 ≤ inner ℝ x (B x))
    (hs : B (e - μ • S e) = S e) (z : H) :
    ‖e - μ • S e‖ ≤
      ‖e - B z‖ + ‖μ⁻¹ • z‖ + ‖μ⁻¹ • z‖ := by
  let r := e - μ • S e
  let w := μ⁻¹ • z
  have hid : (r - w) + μ • B (r - w) = (e - B z) - w := by
    dsimp only [r, w]
    rw [map_sub, hs, map_smul, smul_sub, smul_smul,
      mul_inv_cancel₀ hμ.ne', one_smul]
    abel
  have hinner : 0 ≤ inner ℝ (r - w) (μ • B (r - w)) := by
    rw [inner_smul_right]
    exact mul_nonneg hμ.le (hB _)
  have hbound := norm_le_norm_add_of_inner_nonneg
    (r - w) (μ • B (r - w)) hinner
  rw [hid] at hbound
  calc
    ‖r‖ = ‖r - w + w‖ := by rw [sub_add_cancel]
    _ ≤ ‖r - w‖ + ‖w‖ := norm_add_le _ _
    _ ≤ ‖(e - B z) - w‖ + ‖w‖ := add_le_add hbound le_rfl
    _ ≤ ‖e - B z‖ + ‖w‖ + ‖w‖ :=
      add_le_add (norm_sub_le _ _) le_rfl

/--
Cioranescu–Murat data on a sequence of increasing target capacities.
The predicate admissible identifies the genuine connected bounded
Lipschitz sections. Each row is a sequence of finer perforations.

The outer inverse is positive and its range approximates the constant load.
The shifted resolvent identity is the equation
B (I - μ S) = S for S = (-Δ + μ)⁻¹.
-/
structure Perforations (admissible : Duct e → Prop) where
  base : H →L[ℝ] H
  base_nonneg : ∀ x : H, 0 ≤ inner ℝ x (base x)
  approximate : ∀ ε : ℝ, 0 < ε → ∃ z : H, ‖e - base z‖ < ε
  capacity : ℕ → ℝ
  capacity_pos : ∀ j, 0 < capacity j
  capacity_top : Tendsto capacity atTop atTop
  shifted : ℕ → Duct e
  shifted_area : ∀ j, (shifted j).area = inner ℝ e e
  shifted_identity : ∀ j (x : H),
    base (x - capacity j • (shifted j).R x) = (shifted j).R x
  cell : ℕ → ℕ → Duct e
  genuine : ∀ j n, admissible (cell j n)
  mesh : ℕ → ℕ → ℝ
  mesh_pos : ∀ j n, 0 < mesh j n
  mesh_zero : ∀ j, Tendsto (mesh j) atTop (𝓝 0)
  row : ∀ j, ResolventLimit (cell j) (shifted j)

variable {admissible : Duct e → Prop}

theorem Perforations.inverse_capacity (P : Perforations admissible) :
    Tendsto (fun j => (P.capacity j)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp P.capacity_top

/-- Strong convergence of μ Sμ applied to the constant load. -/
theorem Perforations.scaled_load (P : Perforations admissible) :
    Tendsto (fun j => P.capacity j • (P.shifted j).R e)
      atTop (𝓝 e) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hthird : 0 < ε / 3 := by linarith
  obtain ⟨z, hz⟩ := P.approximate (ε / 3) hthird
  have hconst : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) :=
    tendsto_const_nhds
  have ht : Tendsto (fun j => ‖(P.capacity j)⁻¹ • z‖) atTop (𝓝 0) := by
    simpa using (P.inverse_capacity.smul hconst).norm
  filter_upwards [ht.eventually (gt_mem_nhds hthird)] with j hj
  rw [dist_comm, dist_eq_norm]
  have hb := shifted_residual_estimate P.base (P.shifted j).R
    (P.capacity j) (P.capacity_pos j) P.base_nonneg
    (P.shifted_identity j e) z
  exact lt_of_le_of_lt hb (by linarith only [hz, hj])

theorem Perforations.outer_mass_ne (P : Perforations admissible) :
    inner ℝ e e ≠ 0 := by
  rw [← P.shifted_area 0]
  exact (P.shifted 0).area_pos.ne'

theorem Perforations.scaled_first (P : Perforations admissible) :
    Tendsto (fun j => P.capacity j * (P.shifted j).moment 1)
      atTop (𝓝 1) := by
  have he : Tendsto (fun _ : ℕ => e) atTop (𝓝 e) :=
    tendsto_const_nhds
  have h := (inner_limit he P.scaled_load).div_const (inner ℝ e e)
  rw [div_self P.outer_mass_ne] at h
  refine h.congr' (Eventually.of_forall ?_)
  intro j
  change inner ℝ e (P.capacity j • (P.shifted j).R e) / inner ℝ e e =
    P.capacity j *
      (inner ℝ e ((P.shifted j).R e) / (P.shifted j).area)
  rw [inner_smul_right, P.shifted_area j]
  ring

theorem Perforations.scaled_second (P : Perforations admissible) :
    Tendsto (fun j => (P.capacity j) ^ 2 * (P.shifted j).moment 2)
      atTop (𝓝 1) := by
  have h := (inner_limit P.scaled_load P.scaled_load).div_const
    (inner ℝ e e)
  rw [div_self P.outer_mass_ne] at h
  refine h.congr' (Eventually.of_forall ?_)
  intro j
  change inner ℝ (P.capacity j • (P.shifted j).R e)
      (P.capacity j • (P.shifted j).R e) / inner ℝ e e =
    (P.capacity j) ^ 2 *
      (inner ℝ e ((P.shifted j).R ((P.shifted j).R e)) /
        (P.shifted j).area)
  rw [real_inner_smul_left, inner_smul_right,
    (P.shifted j).symmetric e ((P.shifted j).R e), P.shifted_area j]
  ring

theorem Perforations.shifted_tortuosity (P : Perforations admissible) :
    Tendsto (fun j => (P.shifted j).tortuosity) atTop (𝓝 1) := by
  have h := P.scaled_second.div (P.scaled_first.pow 2)
    (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  rw [one_pow, div_one] at h
  refine h.congr' (Eventually.of_forall ?_)
  intro j
  change (P.capacity j) ^ 2 * (P.shifted j).moment 2 /
      (P.capacity j * (P.shifted j).moment 1) ^ 2 =
    (P.shifted j).moment 2 / ((P.shifted j).moment 1) ^ 2
  have hm := (P.shifted j).first_pos.ne'
  have hμ := (P.capacity_pos j).ne'
  field_simp [hm, hμ]

/--
Choose the row index sufficiently far out to control both the actual mesh
and the tortuosity error by the inverse target capacity.
-/
theorem Perforations.diagonal (P : Perforations admissible) :
    ∃ r : ℕ → ℕ,
      Tendsto r atTop atTop ∧
      Tendsto (fun j => P.mesh j (r j)) atTop (𝓝[>] (0 : ℝ)) ∧
      Tendsto (fun j => (P.cell j (r j)).tortuosity)
        atTop (𝓝[>] (1 : ℝ)) := by
  have hpick : ∀ j : ℕ, ∃ n : ℕ,
      j ≤ n ∧ P.mesh j n < (P.capacity j)⁻¹ ∧
      dist (P.cell j n).tortuosity (P.shifted j).tortuosity <
        (P.capacity j)⁻¹ := by
    intro j
    have hδ := inv_pos.mpr (P.capacity_pos j)
    have hmesh := (P.mesh_zero j).eventually (gt_mem_nhds hδ)
    have hα := Metric.tendsto_nhds.mp (P.row j).tortuosity
      ((P.capacity j)⁻¹) hδ
    exact ((eventually_ge_atTop j).and (hmesh.and hα)).exists
  choose r hr using hpick
  have hrTop : Tendsto r atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    exact hj.trans (hr j).1
  have hmesh : Tendsto (fun j => P.mesh j (r j)) atTop (𝓝 0) := by
    exact squeeze_zero (fun j => (P.mesh_pos j (r j)).le)
      (fun j => (hr j).2.1.le) P.inverse_capacity
  have hdiff : Tendsto
      (fun j => (P.cell j (r j)).tortuosity - (P.shifted j).tortuosity)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) ?_ P.inverse_capacity
    intro j
    rw [← dist_eq_norm]
    exact (hr j).2.2.le
  have hα : Tendsto (fun j => (P.cell j (r j)).tortuosity)
      atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using
      hdiff.add P.shifted_tortuosity
  refine ⟨r, hrTop, ?_, ?_⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨hmesh, ?_⟩
    exact Eventually.of_forall (fun j => P.mesh_pos j (r j))
  · refine tendsto_nhdsWithin_iff.mpr ⟨hα, ?_⟩
    exact Eventually.of_forall (fun j =>
      (P.cell j (r j)).tortuosity_gt_one)

/-! ### Geometry-dependent and universal thresholds -/

def critical (g : ℝ) : ℝ := g / (g - 1)

def Duct.threshold (D : Duct e) (g : ℝ) : ℝ :=
  D.tortuosity * critical g

def Duct.leading (D : Duct e) (g p : ℝ) : ℝ :=
  g * D.moment 2 - (g - 1) * p * (D.moment 1) ^ 2

def Duct.quartic (D : Duct e) (g p : ℝ) : ℝ :=
  -g * D.moment 4 - (g - 1) * p ^ 2 * (D.moment 2) ^ 2 +
    (g - 1) * p * (1 + p ^ 2) * D.moment 1 * D.moment 3

theorem critical_pos {g : ℝ} (hg : 1 < g) : 0 < critical g := by
  unfold critical
  exact div_pos (by linarith) (sub_pos.mpr hg)

theorem Duct.threshold_gt_critical (D : Duct e) {g : ℝ} (hg : 1 < g) :
    critical g < D.threshold g := by
  unfold threshold
  simpa only [one_mul] using
    mul_lt_mul_of_pos_right D.tortuosity_gt_one (critical_pos hg)

theorem Duct.leading_factor (D : Duct e) {g : ℝ} (hg : 1 < g) (p : ℝ) :
    D.leading g p =
      ((g - 1) * (D.moment 1) ^ 2) * (D.threshold g - p) := by
  have hg' : g - 1 ≠ 0 := (sub_pos.mpr hg).ne'
  have hm := D.first_pos.ne'
  unfold leading threshold tortuosity critical
  field_simp [hg', hm]

theorem Duct.leading_neg_iff (D : Duct e) {g p : ℝ} (hg : 1 < g) :
    D.leading g p < 0 ↔ D.threshold g < p := by
  rw [D.leading_factor hg p]
  have ha : 0 < (g - 1) * (D.moment 1) ^ 2 :=
    mul_pos (sub_pos.mpr hg) (pow_pos D.first_pos 2)
  constructor
  · intro h
    by_contra hn
    have hnonneg : 0 ≤ D.threshold g - p :=
      sub_nonneg.mpr (le_of_not_gt hn)
    exact (not_le_of_gt h) (mul_nonneg ha.le hnonneg)
  · intro h
    exact mul_neg_of_pos_of_neg ha (sub_neg.mpr h)

theorem Duct.leading_at_threshold (D : Duct e) {g : ℝ} (hg : 1 < g) :
    D.leading g (D.threshold g) = 0 := by
  rw [D.leading_factor hg, sub_self, mul_zero]

theorem Perforations.below (P : Perforations admissible)
    {g p : ℝ} (hp : critical g < p) :
    ∃ D : Duct e, admissible D ∧ D.threshold g < p := by
  obtain ⟨r, _, _, hα⟩ := P.diagonal
  have ht : Tendsto (fun j => (P.cell j (r j)).tortuosity)
      atTop (𝓝 1) := (tendsto_nhdsWithin_iff.mp hα).1
  have hlim : Tendsto (fun j => (P.cell j (r j)).threshold g)
      atTop (𝓝 (critical g)) := by
    simpa only [Duct.threshold, one_mul] using ht.mul_const (critical g)
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hp)).exists
  exact ⟨P.cell j (r j), P.genuine j (r j), hj⟩

/-- The sharp infimum is valid even when admissibility requires connectedness. -/
theorem Perforations.threshold_isGLB (P : Perforations admissible)
    {g : ℝ} (hg : 1 < g) :
    IsGLB {x : ℝ | ∃ D : Duct e, admissible D ∧ D.threshold g = x}
      (critical g) := by
  constructor
  · rintro x ⟨D, _, rfl⟩
    exact (D.threshold_gt_critical hg).le
  · intro b hb
    by_contra hn
    obtain ⟨D, hD, ht⟩ := P.below (lt_of_not_ge hn)
    have hle : b ≤ D.threshold g := hb ⟨D, hD, rfl⟩
    exact (not_le_of_gt ht) hle

/-! ### The real oscillatory resolvent and the low-frequency coefficients -/

/--
The supplied state solves (I + t² R²) u(t) = e.
On a Dirichlet mode of eigenvalue λ, its multiplier is
λ² / (λ² + t²). This is the real resolvent equation obtained by eliminating
the imaginary component. The zero-extension complement contributes nothing
to any positive power of R.
-/
structure Response (D : Duct e) where
  state : ℝ → H
  equation : ∀ t : ℝ,
    state t + t ^ 2 • D.R (D.R (state t)) = e

def Response.kernel (U : Response D) (k : ℕ) (t : ℝ) : ℝ :=
  inner ℝ e (opPower D.R k (U.state t)) / D.area

/-- Real part of 1 - f(t). -/
def Response.drop (U : Response D) (t : ℝ) : ℝ :=
  t ^ 2 * U.kernel 2 t

/-- Imaginary part of 1 - f(t). -/
def Response.loss (U : Response D) (t : ℝ) : ℝ :=
  t * U.kernel 1 t

/-- The real part of (1 - conjugate(fν)) (1 + (g - 1) fκ). -/
def Response.test (U : Response D) (g p y : ℝ) : ℝ :=
  U.drop y * (g - (g - 1) * U.drop (p * y)) -
    U.loss y * ((g - 1) * U.loss (p * y))

/-- The state converges to the load, with a direct quadratic error bound. -/
theorem Response.state_error (U : Response D) (t : ℝ) :
    ‖U.state t - e‖ ≤ ‖-(t ^ 2 • D.R (D.R e))‖ := by
  let v := U.state t - e
  have hinner : 0 ≤ inner ℝ v (t ^ 2 • D.R (D.R v)) := by
    rw [inner_smul_right, ← D.symmetric v (D.R v),
      real_inner_self_eq_norm_sq]
    positivity
  have hid : v + t ^ 2 • D.R (D.R v) =
      -(t ^ 2 • D.R (D.R e)) := by
    dsimp only [v]
    rw [map_sub, map_sub, smul_sub]
    calc
      U.state t - e +
          (t ^ 2 • D.R (D.R (U.state t)) - t ^ 2 • D.R (D.R e)) =
        (U.state t + t ^ 2 • D.R (D.R (U.state t))) -
          e - t ^ 2 • D.R (D.R e) := by abel
      _ = _ := by rw [U.equation, sub_self, zero_sub]
  have hb := norm_le_norm_add_of_inner_nonneg v
    (t ^ 2 • D.R (D.R v)) hinner
  rw [hid] at hb
  exact hb

theorem Response.state_limit (U : Response D) :
    Tendsto U.state (𝓝 0) (𝓝 e) := by
  have hc : Continuous (fun t : ℝ => ‖-(t ^ 2 • D.R (D.R e))‖) := by
    fun_prop
  have hb : Tendsto (fun t : ℝ => ‖-(t ^ 2 • D.R (D.R e))‖)
      (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto (0 : ℝ)
  have hd : Tendsto (fun t => U.state t - e) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun t => norm_nonneg _) U.state_error hb
  have he : Tendsto (fun _ : ℝ => e) (𝓝 0) (𝓝 e) :=
    tendsto_const_nhds
  simpa only [sub_add_cancel, zero_add] using hd.add he

theorem Response.kernel_limit (U : Response D) (k : ℕ) :
    Tendsto (U.kernel k) (𝓝 0) (𝓝 (D.moment k)) := by
  have he : Tendsto (fun _ : ℝ => e) (𝓝 0) (𝓝 e) :=
    tendsto_const_nhds
  have hv : Tendsto (fun t => opPower D.R k (U.state t))
      (𝓝 0) (𝓝 (opPower D.R k e)) :=
    ((opPower D.R k).continuous.tendsto e).comp U.state_limit
  exact (inner_limit he hv).div_const D.area

theorem Response.kernel_scaled_limit (U : Response D) (k : ℕ) (p : ℝ) :
    Tendsto (fun y => U.kernel k (p * y)) (𝓝 0) (𝓝 (D.moment k)) := by
  have hc : Continuous (fun y : ℝ => p * y) := by fun_prop
  have ht : Tendsto (fun y : ℝ => p * y) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto (0 : ℝ)
  exact (U.kernel_limit k).comp ht

/-- The scalar resolvent recurrence follows before taking any limits. -/
theorem Response.kernel_recurrence (U : Response D) (k : ℕ) (t : ℝ) :
    U.kernel k t + t ^ 2 * U.kernel (k + 2) t = D.moment k := by
  have hv : ∀ n : ℕ,
      opPower D.R n (U.state t) +
        t ^ 2 • opPower D.R (n + 2) (U.state t) =
      opPower D.R n e := by
    intro n
    induction n with
    | zero =>
        exact U.equation t
    | succ n ih =>
        have h := congrArg (fun x : H => D.R x) ih
        simp only [map_add, map_smul] at h
        exact h
  have h := congrArg (fun x : H => inner ℝ e x) (hv k)
  simp only [inner_add_right, inner_smul_right] at h
  unfold kernel Duct.moment rawMoment
  rw [← mul_div_assoc, ← add_div, h]

/--
An exact remainder after the quadratic term, expressed through the same
real resolvent. In particular no fifth or sixth moment is needed.
-/
def Response.correction (U : Response D) (g p y : ℝ) : ℝ :=
  -g * U.kernel 4 y -
    (g - 1) * p ^ 2 * U.kernel 2 y * U.kernel 2 (p * y) +
    (g - 1) * p *
      (U.kernel 3 y * U.kernel 1 (p * y) +
        p ^ 2 * D.moment 1 * U.kernel 3 (p * y))

set_option maxHeartbeats 600000 in
theorem Response.exact_expansion (U : Response D) (g p y : ℝ) :
    U.test g p y =
      y ^ 2 * (D.leading g p + y ^ 2 * U.correction g p y) := by
  have h₂ : U.kernel 2 y + y ^ 2 * U.kernel 4 y = D.moment 2 :=
    U.kernel_recurrence 2 y
  have h₁ : U.kernel 1 y + y ^ 2 * U.kernel 3 y = D.moment 1 :=
    U.kernel_recurrence 1 y
  have hx : U.kernel 1 (p * y) + (p * y) ^ 2 * U.kernel 3 (p * y) =
      D.moment 1 := U.kernel_recurrence 1 (p * y)
  unfold test drop loss Duct.leading correction
  linear_combination
    g * y ^ 2 * h₂ -
    (g - 1) * p * y ^ 2 * U.kernel 1 (p * y) * h₁ -
    (g - 1) * p * y ^ 2 * D.moment 1 * hx

theorem Response.correction_limit (U : Response D) (g p : ℝ) :
    Tendsto (U.correction g p) (𝓝 0) (𝓝 (D.quartic g p)) := by
  have hc (a : ℝ) :
      Tendsto (fun _ : ℝ => a) (𝓝 0) (𝓝 a) :=
    tendsto_const_nhds
  have h₁ := U.kernel_scaled_limit 1 p
  have h₂ := U.kernel_limit 2
  have h₂x := U.kernel_scaled_limit 2 p
  have h₃ := U.kernel_limit 3
  have h₃x := U.kernel_scaled_limit 3 p
  have h₄ := U.kernel_limit 4
  have hq : D.quartic g p =
      -g * D.moment 4 -
        (g - 1) * p ^ 2 * D.moment 2 * D.moment 2 +
        (g - 1) * p *
          (D.moment 3 * D.moment 1 +
            p ^ 2 * D.moment 1 * D.moment 3) := by
    unfold Duct.quartic
    ring
  rw [hq]
  unfold correction
  exact (((hc (-g)).mul h₄).sub
    (((hc ((g - 1) * p ^ 2)).mul h₂).mul h₂x)).add
      ((hc ((g - 1) * p)).mul
        ((h₃.mul h₁).add ((hc (p ^ 2 * D.moment 1)).mul h₃x)))

theorem positive_right :
    ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), 0 < y :=
  self_mem_nhdsWithin

/-- The actual one-sided limit of the normalized sign test. -/
theorem Response.leading_limit (U : Response D) (g p : ℝ) :
    Tendsto (fun y => U.test g p y / y ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (D.leading g p)) := by
  have hy : Tendsto (fun y : ℝ => y ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ => y ^ 2) := by fun_prop
    simpa using hc.tendsto (0 : ℝ)
  have ha : Tendsto (fun _ : ℝ => D.leading g p)
      (𝓝 0) (𝓝 (D.leading g p)) := tendsto_const_nhds
  have h := ha.add (hy.mul (U.correction_limit g p))
  rw [zero_mul, add_zero] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [positive_right] with y hy'
  rw [U.exact_expansion]
  field_simp [hy'.ne']

/-- The fourth-order limit after cancellation of the leading coefficient. -/
theorem Response.quartic_limit (U : Response D) (g p : ℝ)
    (hL : D.leading g p = 0) :
    Tendsto (fun y => U.test g p y / y ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 (D.quartic g p)) := by
  refine ((U.correction_limit g p).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [positive_right] with y hy
  rw [U.exact_expansion, hL, zero_add]
  field_simp [hy.ne']

theorem eventually_negative_of_normalized_limit
    {f : ℝ → ℝ} {a : ℝ} {n : ℕ}
    (h : Tendsto (fun y => f y / y ^ n) (𝓝[>] (0 : ℝ)) (𝓝 a))
    (ha : a < 0) :
    ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), f y < 0 := by
  filter_upwards [positive_right, h.eventually (gt_mem_nhds ha)] with y hy hneg
  by_contra hn
  exact (not_le_of_gt hneg)
    (div_nonneg (le_of_not_gt hn) (pow_nonneg hy.le n))

theorem Response.negative_above (U : Response D) {g p : ℝ}
    (hg : 1 < g) (hp : D.threshold g < p) :
    ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), U.test g p y < 0 := by
  exact eventually_negative_of_normalized_limit
    (f := U.test g p) (n := 2) (U.leading_limit g p)
    ((D.leading_neg_iff hg).mpr hp)

theorem Response.negative_at_equality (U : Response D) {g : ℝ}
    (hg : 1 < g) (hJ : D.quartic g (D.threshold g) < 0) :
    ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), U.test g (D.threshold g) y < 0 := by
  exact eventually_negative_of_normalized_limit
    (f := U.test g (D.threshold g)) (n := 4)
    (U.quartic_limit g (D.threshold g) (D.leading_at_threshold hg)) hJ

/-! ### From the sign test to the physical attenuation ratio -/

/--
The outside acoustic input is the prismatic dispersion equation
k² (1 - fν) = (ω/c)² (1 + (g - 1) fκ), and the positive-real-part
propagation branch. Both relaxation factors use the same response.
-/
structure Wave (D : Duct e) (g p ν c : ℝ) where
  response : Response D
  k : ℝ → ℂ
  branch : ∀ ω : ℝ, 0 < ω → 0 < (k ω).re
  dispersion : ∀ ω : ℝ, 0 < ω →
    (k ω) ^ 2 *
      (⟨response.drop (ω / ν), response.loss (ω / ν)⟩ : ℂ) =
    (⟨(ω / c) ^ 2, 0⟩ : ℂ) *
      (⟨g - (g - 1) * response.drop (p * (ω / ν)),
        -((g - 1) * response.loss (p * (ω / ν)))⟩ : ℂ)

variable {g p ν c : ℝ}

def Wave.ratio (W : Wave D g p ν c) (ω : ℝ) : ℝ :=
  |(W.k ω).im| / (W.k ω).re

set_option maxHeartbeats 500000 in
theorem Wave.real_square_identity (W : Wave D g p ν c)
    {ω : ℝ} (hω : 0 < ω) :
    ((W.k ω).re ^ 2 - (W.k ω).im ^ 2) *
        (W.response.drop (ω / ν) ^ 2 + W.response.loss (ω / ν) ^ 2) =
      (ω / c) ^ 2 * W.response.test g p (ω / ν) := by
  have hre := congrArg Complex.re (W.dispersion ω hω)
  have him := congrArg Complex.im (W.dispersion ω hω)
  simp only [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  unfold Response.test
  linear_combination
    W.response.drop (ω / ν) * hre + W.response.loss (ω / ν) * him

theorem Wave.ratio_gt_one (W : Wave D g p ν c)
    (hc : 0 < c) {ω : ℝ} (hω : 0 < ω)
    (hI : W.response.test g p (ω / ν) < 0) :
    1 < W.ratio ω := by
  have hx := W.branch ω hω
  have hneg : (ω / c) ^ 2 * W.response.test g p (ω / ν) < 0 :=
    mul_neg_of_pos_of_neg (pow_pos (div_pos hω hc) 2) hI
  rw [← W.real_square_identity hω] at hneg
  unfold ratio
  apply (lt_div_iff₀ hx).mpr
  rw [one_mul]
  by_contra hn
  have habs : |(W.k ω).im| ≤ (W.k ω).re := le_of_not_gt hn
  have hsq := pow_le_pow_left₀ (abs_nonneg (W.k ω).im) habs 2
  rw [sq_abs] at hsq
  have hnonneg : 0 ≤ (W.k ω).re ^ 2 - (W.k ω).im ^ 2 :=
    sub_nonneg.mpr hsq
  exact (not_le_of_gt hneg) (mul_nonneg hnonneg (by positivity))

theorem frequency_scale_limit (hν : 0 < ν) :
    Tendsto (fun ω : ℝ => ω / ν) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun ω : ℝ => ω) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_div] using h.div_const ν
  · filter_upwards [positive_right] with ω hω
    exact div_pos hω hν

theorem Wave.violation_of_negative_test (W : Wave D g p ν c)
    (hν : 0 < ν) (hc : 0 < c)
    (hI : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), W.response.test g p y < 0) :
    ∀ᶠ ω : ℝ in 𝓝[>] (0 : ℝ), 1 < W.ratio ω := by
  filter_upwards [positive_right, (frequency_scale_limit hν).eventually hI]
    with ω hω hneg
  exact W.ratio_gt_one hc hω hneg

theorem Wave.above_threshold (W : Wave D g p ν c)
    (hg : 1 < g) (hν : 0 < ν) (hc : 0 < c)
    (hp : D.threshold g < p) :
    ∀ᶠ ω : ℝ in 𝓝[>] (0 : ℝ), 1 < W.ratio ω := by
  exact W.violation_of_negative_test hν hc
    (W.response.negative_above hg hp)

theorem Wave.at_threshold (W : Wave D g (D.threshold g) ν c)
    (hg : 1 < g) (hν : 0 < ν) (hc : 0 < c)
    (hJ : D.quartic g (D.threshold g) < 0) :
    ∀ᶠ ω : ℝ in 𝓝[>] (0 : ℝ), 1 < W.ratio ω := by
  exact W.violation_of_negative_test hν hc
    (W.response.negative_at_equality hg hJ)

/--
Above the universal threshold there is an admissible section exhibiting a
strict violation throughout a sufficiently small positive frequency interval.
-/
theorem Perforations.violation (P : Perforations admissible)
    (W : ∀ D : Duct e, admissible D → Wave D g p ν c)
    (hg : 1 < g) (hν : 0 < ν) (hc : 0 < c)
    (hp : critical g < p) :
    ∃ (D : Duct e) (hD : admissible D),
      D.leading g p < 0 ∧
      ∀ᶠ ω : ℝ in 𝓝[>] (0 : ℝ), 1 < (W D hD).ratio ω := by
  obtain ⟨D, hD, ht⟩ := P.below hp
  exact ⟨D, hD, (D.leading_neg_iff hg).mpr ht,
    (W D hD).above_threshold hg hν hc ht⟩

/-- The necessity implication of the universal prismatic barrier. -/
theorem prismatic_necessity (P : Perforations admissible)
    (W : ∀ D : Duct e, admissible D → Wave D g p ν c)
    (hg : 1 < g) (hν : 0 < ν) (hc : 0 < c)
    (hall : ∀ (D : Duct e) (hD : admissible D) (ω : ℝ),
      0 < ω → (W D hD).ratio ω < 1) :
    p ≤ g / (g - 1) := by
  change p ≤ critical g
  by_contra hn
  obtain ⟨D, hD, _, hviol⟩ :=
    P.violation W hg hν hc (lt_of_not_ge hn)
  obtain ⟨ω, hω, hstrict⟩ := (positive_right.and hviol).exists
  exact (not_lt_of_ge hstrict.le) (hall D hD ω hω)

/-! ### Exact radial moments for the equality example -/

/--
A collection of disjoint equal-radius disks.

Here a is its indicator, q is the squared radius and w is its total area.
The vectors s and s₂ restrict to r²/q and (r²/q)² on each disk.
The two Poisson identities follow from the radial Laplacian of r² and r⁴.
The six pairings are the elementary radial averages of powers of r²/q.
-/
structure DiskBlock (T : H →L[ℝ] H) (a : H) (w q : ℝ) where
  s : H
  s₂ : H
  poisson_one : T a = (q / 4) • (a - s)
  poisson_s : T s = (q / 16) • (a - s₂)
  aa : inner ℝ a a = w
  as₁ : inner ℝ a s = w / 2
  as₂ : inner ℝ a s₂ = w / 3
  s₁s₁ : inner ℝ s s = w / 3
  s₁s₂ : inner ℝ s s₂ = w / 4
  s₂s₂ : inner ℝ s₂ s₂ = w / 5

variable {T : H →L[ℝ] H} {a : H} {w q : ℝ}

theorem DiskBlock.second_solution (B : DiskBlock T a w q) :
    T (T a) = (q / 4) •
      ((q / 4) • (a - B.s) - (q / 16) • (a - B.s₂)) := by
  rw [B.poisson_one, map_smul, map_sub, B.poisson_one, B.poisson_s]

set_option maxHeartbeats 800000 in
theorem DiskBlock.raw_moments (B : DiskBlock T a w q)
    (hs : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y)) :
    rawMoment T a 1 = w * q / 8 ∧
    rawMoment T a 2 = w * q ^ 2 / 48 ∧
    rawMoment T a 3 = 11 * w * q ^ 3 / 3072 ∧
    rawMoment T a 4 = 19 * w * q ^ 4 / 30720 := by
  have hsa : inner ℝ B.s a = w / 2 := by
    rw [real_inner_comm]
    exact B.as₁
  have hta : inner ℝ B.s₂ a = w / 3 := by
    rw [real_inner_comm]
    exact B.as₂
  have hts : inner ℝ B.s₂ B.s = w / 4 := by
    rw [real_inner_comm]
    exact B.s₁s₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · change inner ℝ a (T a) = w * q / 8
    rw [B.poisson_one, inner_smul_right, inner_sub_right, B.aa, B.as₁]
    ring
  · change inner ℝ a (T (T a)) = w * q ^ 2 / 48
    rw [← hs a (T a), B.poisson_one]
    simp only [real_inner_smul_left, inner_smul_right, inner_sub_left,
      inner_sub_right, B.aa, B.as₁, hsa, B.s₁s₁]
    ring
  · change inner ℝ a (T (T (T a))) = 11 * w * q ^ 3 / 3072
    rw [← hs a (T (T a)), B.second_solution, B.poisson_one]
    simp only [real_inner_smul_left, inner_smul_right, inner_sub_left,
      inner_sub_right, B.aa, B.as₁, B.as₂, hsa, B.s₁s₁, B.s₁s₂]
    ring
  · change inner ℝ a (T (T (T (T a)))) = 19 * w * q ^ 4 / 30720
    rw [← hs a (T (T (T a))), ← hs (T a) (T (T a)),
      B.second_solution]
    simp only [real_inner_smul_left, inner_smul_right, inner_sub_left,
      inner_sub_right, B.aa, B.as₁, B.as₂, hsa, hta, hts,
      B.s₁s₁, B.s₁s₂, B.s₂s₂]
    ring

/--
The two blocks consist of 10⁸ unit disks and one radius-10 disk.
The common area unit is π in ordinary Lebesgue measure.
Disjointness and invariance of the two summands give the mixed pairings.
The ambient load may extend beyond the union of disks.
-/
structure DiskUnion (D : Duct e) where
  smallLoad : H
  largeLoad : H
  areaUnit : ℝ
  areaUnit_pos : 0 < areaUnit
  small : DiskBlock D.R smallLoad (100000000 * areaUnit) 1
  large : DiskBlock D.R largeLoad (100 * areaUnit) 100
  total_area : D.area = (100000000 + 100) * areaUnit
  load : D.R e = D.R (smallLoad + largeLoad)
  disjoint : ∀ n : ℕ,
    inner ℝ smallLoad (opPower D.R n largeLoad) = 0 ∧
    inner ℝ largeLoad (opPower D.R n smallLoad) = 0

/-- Additivity is proved for the unnormalized moments before division by area. -/
theorem DiskUnion.moment_add (M : DiskUnion D) (n : ℕ) :
    D.moment (n + 1) =
      (rawMoment D.R M.smallLoad (n + 1) +
        rawMoment D.R M.largeLoad (n + 1)) / D.area := by
  have hp : ∀ j : ℕ, opPower D.R (j + 1) e =
      opPower D.R (j + 1) (M.smallLoad + M.largeLoad) := by
    intro j
    induction j with
    | zero => exact M.load
    | succ j ih =>
        rw [opPower_succ D.R (j + 1), opPower_succ D.R (j + 1), ih]
  have hpair : inner ℝ e (opPower D.R (n + 1) e) =
      inner ℝ (M.smallLoad + M.largeLoad)
        (opPower D.R (n + 1) (M.smallLoad + M.largeLoad)) := by
    rw [hp n]
    rw [opPower_succ]
    rw [← D.symmetric e, M.load,
      D.symmetric (M.smallLoad + M.largeLoad)]
  unfold Duct.moment rawMoment
  rw [hpair, map_add, inner_add_left, inner_add_right, inner_add_right,
    (M.disjoint (n + 1)).1, (M.disjoint (n + 1)).2, add_zero, zero_add]

/- Exact inverse moments of the two-scale union. -/
set_option maxHeartbeats 600000 in
theorem DiskUnion.moments (M : DiskUnion D) :
    D.moment 1 = 250025 / 2000002 ∧
    D.moment 2 = 625 / 29703 ∧
    D.moment 3 = 171875 / 24000024 ∧
    D.moment 4 = 59375 / 950496 := by
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := M.small.raw_moments D.symmetric
  obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := M.large.raw_moments D.symmetric
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [M.moment_add 0, ha₁, hb₁]
    apply (div_eq_iff D.area_pos.ne').mpr
    rw [M.total_area]
    ring
  · rw [M.moment_add 1, ha₂, hb₂]
    apply (div_eq_iff D.area_pos.ne').mpr
    rw [M.total_area]
    ring
  · rw [M.moment_add 2, ha₃, hb₃]
    apply (div_eq_iff D.area_pos.ne').mpr
    rw [M.total_area]
    ring
  · rw [M.moment_add 3, ha₄, hb₄]
    apply (div_eq_iff D.area_pos.ne').mpr
    rw [M.total_area]
    ring

set_option maxHeartbeats 1000000 in
theorem DiskUnion.equality_constants (M : DiskUnion D) :
    D.threshold (7 / 5) = 1414001414 / 300060003 ∧
    -(52225 / 1000000) <
      D.quartic (7 / 5) (D.threshold (7 / 5)) ∧
    D.quartic (7 / 5) (D.threshold (7 / 5)) <
      -(52224 / 1000000) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := M.moments
  have hp : D.threshold (7 / 5) = 1414001414 / 300060003 := by
    unfold Duct.threshold Duct.tortuosity critical
    rw [h₁, h₂]
    norm_num
  refine ⟨hp, ?_⟩
  rw [hp]
  unfold Duct.quartic
  rw [h₁, h₂, h₃, h₄]
  norm_num

theorem DiskUnion.quartic_negative (M : DiskUnion D) :
    D.quartic (7 / 5) (D.threshold (7 / 5)) < 0 := by
  exact M.equality_constants.2.2.trans (by norm_num)

/-- The disconnected equality example gives strict low-frequency violation. -/
theorem DiskUnion.equality_violation (M : DiskUnion D)
    (W : Wave D (7 / 5) (D.threshold (7 / 5)) ν c)
    (hν : 0 < ν) (hc : 0 < c) :
    D.leading (7 / 5) (D.threshold (7 / 5)) = 0 ∧
    D.quartic (7 / 5) (D.threshold (7 / 5)) < 0 ∧
    ∀ᶠ ω : ℝ in 𝓝[>] (0 : ℝ), 1 < W.ratio ω := by
  have hg : (1 : ℝ) < 7 / 5 := by norm_num
  exact ⟨D.leading_at_threshold hg, M.quartic_negative,
    W.at_threshold hg hν hc M.quartic_negative⟩

/-! ### Stability under thin-neck convergence -/

theorem ResolventLimit.threshold (L : ResolventLimit F D) (g : ℝ) :
    Tendsto (fun n => (F n).threshold g) atTop (𝓝 (D.threshold g)) := by
  exact L.tortuosity.mul_const (critical g)

/-- The Prandtl number is retuned to the equality value of each section. -/
theorem ResolventLimit.quartic_at_threshold (L : ResolventLimit F D) (g : ℝ) :
    Tendsto
      (fun n => (F n).quartic g ((F n).threshold g))
      atTop (𝓝 (D.quartic g (D.threshold g))) := by
  have hc (a : ℝ) :
      Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have hp := L.threshold g
  have h₁ := L.moments 1
  have h₂ := L.moments 2
  have h₃ := L.moments 3
  have h₄ := L.moments 4
  unfold Duct.quartic
  exact (((hc (-g)).mul h₄).sub
    (((hc (g - 1)).mul (hp.pow 2)).mul (h₂.pow 2))).add
      (((((hc (g - 1)).mul hp).mul
        ((hc 1).add (hp.pow 2))).mul h₁).mul h₃)

theorem DiskUnion.neck_quartic_negative (M : DiskUnion D)
    (L : ResolventLimit F D) :
    ∀ᶠ n in atTop,
      (F n).quartic (7 / 5) ((F n).threshold (7 / 5)) < 0 := by
  exact (L.quartic_at_threshold (7 / 5)).eventually
    (gt_mem_nhds M.quartic_negative)

/--
The outside thin-neck input consists of connected Lipschitz realizations,
the common operator bound, strong convergence and volume convergence.
All four moment limits and the strict fourth-order sign are consequences.
-/
theorem DiskUnion.connected_equality_violation (M : DiskUnion D)
    (L : ResolventLimit F D)
    (hconnected : ∀ n, admissible (F n))
    (W : ∀ n, Wave (F n) (7 / 5) ((F n).threshold (7 / 5)) ν c)
    (hν : 0 < ν) (hc : 0 < c) :
    ∀ᶠ n in atTop,
      admissible (F n) ∧
      (F n).leading (7 / 5) ((F n).threshold (7 / 5)) = 0 ∧
      (F n).quartic (7 / 5) ((F n).threshold (7 / 5)) < 0 ∧
      ∀ᶠ ω : ℝ in 𝓝[>] (0 : ℝ), 1 < (W n).ratio ω := by
  have hg : (1 : ℝ) < 7 / 5 := by norm_num
  filter_upwards [M.neck_quartic_negative L] with n hn
  exact ⟨hconnected n, (F n).leading_at_threshold hg, hn,
    (W n).at_threshold hg hν hc hn⟩

end Thermoviscous.Geometry
