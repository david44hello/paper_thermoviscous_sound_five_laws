-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.FlowSpace
@[expose] public section
noncomputable section
namespace Thermoviscous.PlanarShape

open MeasureTheory
open scoped RealInnerProductSpace

set_option maxHeartbeats 1000000

/-!
## Theorem 4.6, static permeability and geometric equality

The scalar Hilbert space F is the periodic zero-wall-trace Dirichlet
space. Its inner product includes division by the whole cell volume.
The velocity space is its three-component Hilbert direct sum.

The analytical inputs in Cell are the volume properties of the flat
torus, the exterior boundary property of a Lipschitz open set, the
zero-extension and trace theorems, the Dirichlet realization, translation
of weak gradients, the translation characterization of a vanishing
weak partial derivative, and the strong maximum principle.

Weak supplies the two model equations and incompressibility.
Percolates is the nonzero-flux trial-field formulation of axial
percolation, as in DarcyBridge. The geometric equivalence itself
does not require this witness.

The positivity set is identified almost everywhere. Every individual
translation is then treated separately before recovering pointwise
membership of the open fluid domain.
-/

abbrev Period := AddCircle (1 : ℝ)
abbrev Plane := Period × Period
abbrev Point := Period × Plane
abbrev Coord := Fin 3 → ℝ

local instance periodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance pointBorel : MeasurableSpace Point := borel Point

def shift (a : Period) (p : Point) : Point :=
  (a + p.1, p.2)

theorem continuous_shift (a : Period) : Continuous (shift a) := by
  unfold shift
  fun_prop

def Straight (Ω : Set Point) : Prop :=
  ∃ S : Set Plane, IsOpen S ∧ Ω = (Set.univ : Set Period) ×ˢ S

theorem Straight.mem_shift {Ω : Set Point} (h : Straight Ω)
    (a : Period) (p : Point) :
    shift a p ∈ Ω ↔ p ∈ Ω := by
  obtain ⟨S, _, rfl⟩ := h
  simp [shift]

/-! ### Periodic weak partial derivatives -/

def wrap (x : ℝ × ℝ × ℝ) : Point :=
  ((x.1 : Period), (x.2.1 : Period), (x.2.2 : Period))

def axisStep (i : Fin 3) (r : ℝ) : Point :=
  wrap (if i = 0 then r else 0,
        if i = 1 then r else 0,
        if i = 2 then r else 0)

def SmoothTest (φ : Point → ℝ) : Prop :=
  ∀ n : ℕ, ContDiff ℝ n (fun x : ℝ × ℝ × ℝ => φ (wrap x))

def testPartial (φ : Point → ℝ) (i : Fin 3) (p : Point) : ℝ :=
  deriv (fun r : ℝ => φ (p + axisStep i r)) 0

/-- The distributional gradient on the entire periodic cell. -/
def WeakGrad (μ : Measure Point) (f : Point → ℝ)
    (g : Point → Coord) : Prop :=
  MemLp f 2 μ ∧
  (∀ i : Fin 3, MemLp (fun p => g p i) 2 μ) ∧
  ∀ φ : Point → ℝ, SmoothTest φ → ∀ i : Fin 3,
    (∫ p, g p i * φ p ∂μ) =
      -(∫ p, f p * testPartial φ i p ∂μ)

def avg (μ : Measure Point) (f : Point → ℝ) : ℝ :=
  (∫ p, f p ∂μ) / (μ Set.univ).toReal

def density (g h : Point → Coord) (p : Point) : ℝ :=
  g p 0 * h p 0 + (g p 1 * h p 1 + g p 2 * h p 2)

theorem avg_add {μ : Measure Point} {f g : Point → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    avg μ (fun p => f p + g p) = avg μ f + avg μ g := by
  unfold avg
  rw [integral_add hf hg, add_div]

/-! ### The component maps used by FlowSpace.darcy -/

abbrev Velocity (F : Type*) := PiLp 2 (fun _ : Fin 3 => F)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def X (v : Velocity F) : F := v 0

def J (u : F) : Velocity F :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then u else 0)

omit [InnerProductSpace ℝ F] in
theorem X_J (u : F) : X (J u) = u := by
  rfl

omit [InnerProductSpace ℝ F] in
theorem J_one (u : F) : J u 1 = 0 := by
  rfl

omit [InnerProductSpace ℝ F] in
theorem J_two (u : F) : J u 2 = 0 := by
  rfl

theorem inner_rows (v w : Velocity F) :
    ⟪v, w⟫ = ⟪X v, X w⟫ + (⟪v 1, w 1⟫ + ⟪v 2, w 2⟫) := by
  change (∑ i : Fin 3, ⟪v i, w i⟫) = _
  simp [Fin.sum_univ_succ, X]

theorem X_le (v : Velocity F) : ‖X v‖ ≤ ‖v‖ := by
  have he := inner_rows v v
  simp only [real_inner_self_eq_norm_sq] at he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [he]
  exact le_add_of_nonneg_right
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem X_adjoint (v : Velocity F) (u : F) :
    ⟪X v, u⟫ = ⟪v, J u⟫ := by
  rw [inner_rows, X_J, J_one, J_two]
  simp

theorem J_norm (u : F) : ‖J u‖ = ‖u‖ := by
  have he : ‖J u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (J u), ← X_adjoint,
      X_J, real_inner_self_eq_norm_sq]
  exact le_antisymm
    (le_of_sq_le_sq he.le (norm_nonneg _))
    (le_of_sq_le_sq he.ge (norm_nonneg _))

/-! ### Analytical boundary of the result

The representatives val and grad below live on the entire torus.
The condition outside records the zero trace extension, including
the absence of a surface term in its weak gradient.

The converse trace theorem realizes every H¹ pair whose value
vanishes off the fluid. In particular its statement has no premise
about torsion or the shape of the cell.

The exterior input is the qualitative consequence of an exterior
cone at every boundary point. Recovery from almost-everywhere
membership is proved below.

The maximum principle is stated for arbitrary positive constant
forcing. The translation inputs concern arbitrary weak gradients.
-/

structure Cell (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] where
  μ : Measure Point
  Ω : Set Point
  volume_pos : 0 < (μ Set.univ).toReal
  full : ∀ U : Set Point, IsOpen U → U.Nonempty → μ U ≠ 0
  null_shift : ∀ (a : Period) (N : Set Point),
    μ N = 0 → μ (shift a ⁻¹' N) = 0
  integral_shift : ∀ (a : Period) (f : Point → ℝ),
    (∫ p, f (shift a p) ∂μ) = ∫ p, f p ∂μ
  fluid_open : IsOpen Ω
  exterior : ∀ p ∈ frontier Ω, p ∈ closure ((closure Ω)ᶜ)
  val : F → Point → ℝ
  grad : F → Point → Coord
  weak : ∀ u, WeakGrad μ (val u) (grad u)
  outside : ∀ u, ∀ᵐ p ∂μ, p ∉ Ω → val u p = 0 ∧ grad u p = 0
  grad_zero : ∀ᵐ p ∂μ, grad 0 p = 0
  trace : ∀ (f : Point → ℝ) (g : Point → Coord),
    WeakGrad μ f g → (∀ᵐ p ∂μ, p ∉ Ω → f p = 0) →
    ∃ u : F, (∀ᵐ p ∂μ, val u p = f p) ∧
      (∀ᵐ p ∂μ, grad u p = g p)
  pair_integrable : ∀ u v,
    Integrable (density (grad u) (grad v)) μ
  metric : ∀ u v,
    ⟪u, v⟫ = avg μ (density (grad u) (grad v))
  translate_grad : ∀ (f : Point → ℝ) (g : Point → Coord),
    WeakGrad μ f g → ∀ a : Period,
    WeakGrad μ (fun p => f (shift a p)) (fun p => g (shift a p))
  axial_kernel : ∀ (f : Point → ℝ) (g : Point → Coord),
    WeakGrad μ f g →
    ((∀ᵐ p ∂μ, g p 0 = 0) ↔
      ∀ a : Period, ∀ᵐ p ∂μ, f (shift a p) = f p)
  strong_max : ∀ (u : F) (b : ℝ), 0 < b →
    (∀ v : F, ⟪u, v⟫ = b * avg μ (val v)) →
    ∀ᵐ p ∂μ, p ∈ Ω → 0 < val u p

namespace Cell

variable (d : Cell F)

def mean (u : F) : ℝ := avg d.μ (d.val u)

def dir (u v : F) : ℝ :=
  avg d.μ (density (d.grad u) (d.grad v))

def visc (v w : Velocity F) : ℝ :=
  avg d.μ (fun p =>
    density (d.grad (X v)) (d.grad (X w)) p +
      (density (d.grad (v 1)) (d.grad (w 1)) p +
       density (d.grad (v 2)) (d.grad (w 2)) p))

def Sol (v : Velocity F) : Prop :=
  ∀ᵐ p ∂d.μ, p ∈ d.Ω →
    d.grad (X v) p 0 +
      (d.grad (v 1) p 1 + d.grad (v 2) p 2) = 0

def DxZero (u : F) : Prop :=
  ∀ᵐ p ∂d.μ, d.grad u p 0 = 0

def Percolates : Prop :=
  ∃ v : Velocity F, d.Sol v ∧ d.mean (X v) ≠ 0

def k0 (w : Velocity F) : ℝ := d.mean (X w)

def kt (t : F) : ℝ := d.mean t

def tau (w : Velocity F) : ℝ :=
  d.visc w w / d.dir (X w) (X w)

theorem dir_eq (u v : F) : d.dir u v = ⟪u, v⟫ :=
  (d.metric u v).symm

theorem dir_self (u : F) : d.dir u u = ‖u‖ ^ 2 := by
  rw [d.dir_eq, real_inner_self_eq_norm_sq]

theorem visc_eq (v w : Velocity F) : d.visc v w = ⟪v, w⟫ := by
  have h₀ := d.pair_integrable (X v) (X w)
  have h₁ := d.pair_integrable (v 1) (w 1)
  have h₂ := d.pair_integrable (v 2) (w 2)
  have h₁₂ : Integrable (fun p =>
      density (d.grad (v 1)) (d.grad (w 1)) p +
      density (d.grad (v 2)) (d.grad (w 2)) p) d.μ :=
    h₁.add h₂
  unfold visc
  rw [avg_add h₀ h₁₂, avg_add h₁ h₂, inner_rows,
    d.metric (X v) (X w), d.metric (v 1) (w 1),
    d.metric (v 2) (w 2)]

theorem visc_self (v : Velocity F) : d.visc v v = ‖v‖ ^ 2 := by
  rw [d.visc_eq, real_inner_self_eq_norm_sq]

/-- The global derivative includes the zero extension across the wall. -/
theorem sol_J_iff (u : F) : d.Sol (J u) ↔ d.DxZero u := by
  unfold Sol DxZero
  simp only [X_J, J_one, J_two]
  constructor
  · intro hs
    filter_upwards [hs, d.outside u, d.grad_zero] with p hp ho hz
    by_cases hΩ : p ∈ d.Ω
    · simpa [hz] using hp hΩ
    · exact congrFun (ho hΩ).2 0
  · intro hx
    filter_upwards [hx, d.grad_zero] with p hp hz
    intro _
    simp [hz, hp]

theorem pull_ae (a : Period) {P : Point → Prop}
    (h : ∀ᵐ p ∂d.μ, P p) :
    ∀ᵐ p ∂d.μ, P (shift a p) :=
  ae_iff.mpr (d.null_shift a {p | ¬ P p} (ae_iff.mp h))

theorem avg_translate (a : Period) (f g : Point → ℝ)
    (h : ∀ᵐ p ∂d.μ, f p = g (shift a p)) :
    avg d.μ f = avg d.μ g := by
  have hi : (∫ p, f p ∂d.μ) = ∫ p, g (shift a p) ∂d.μ :=
    integral_congr_ae h
  unfold avg
  rw [hi, d.integral_shift]

/-! ### Recovery of the open domain -/

/-- Every open set contained almost everywhere in the fluid is contained
pointwise in the fluid. Full support first gives inclusion in its closure.
The exterior boundary property then removes the boundary points. -/
theorem recover {U : Set Point} (hU : IsOpen U)
    (h : ∀ᵐ p ∂d.μ, p ∈ U → p ∈ d.Ω) :
    U ⊆ d.Ω := by
  have hn : d.μ {p | ¬ (p ∈ U → p ∈ d.Ω)} = 0 := ae_iff.mp h
  have hc : U ⊆ closure d.Ω := by
    intro p hp
    by_contra hpc
    apply d.full (U ∩ (closure d.Ω)ᶜ)
      (hU.inter isClosed_closure.isOpen_compl) ⟨p, hp, hpc⟩
    refine measure_mono_null ?_ hn
    intro q hq
    change ¬ (q ∈ U → q ∈ d.Ω)
    intro him
    exact hq.2 (subset_closure (him hq.1))
  have he : (closure d.Ω)ᶜ ⊆ Uᶜ := by
    intro q hq hqu
    exact hq (hc hqu)
  have hec : closure ((closure d.Ω)ᶜ) ⊆ Uᶜ :=
    closure_minimal he hU.isClosed_compl
  intro p hp
  by_contra hpo
  have hb : p ∈ frontier d.Ω :=
    ⟨hc hp, fun hi => hpo (interior_subset hi)⟩
  exact hec (d.exterior p hb) hp

/-- Separate almost-everywhere invariance for each translation suffices. -/
theorem straight_of_ae
    (ha : ∀ a : Period, ∀ᵐ p ∂d.μ,
      shift a p ∈ d.Ω → p ∈ d.Ω) :
    Straight d.Ω := by
  have hb (a : Period) (p : Point)
      (hp : shift a p ∈ d.Ω) : p ∈ d.Ω := by
    have ho : IsOpen (shift a ⁻¹' d.Ω) :=
      d.fluid_open.preimage (continuous_shift a)
    have hs : shift a ⁻¹' d.Ω ⊆ d.Ω := d.recover ho (ha a)
    exact hs hp
  refine ⟨{z : Plane | ((0 : Period), z) ∈ d.Ω}, ?_, ?_⟩
  · have hc : Continuous (fun z : Plane => ((0 : Period), z)) := by
      fun_prop
    exact d.fluid_open.preimage hc
  · apply Set.ext
    rintro ⟨x, z⟩
    change (x, z) ∈ d.Ω ↔
      x ∈ (Set.univ : Set Period) ∧ ((0 : Period), z) ∈ d.Ω
    constructor
    · intro hp
      refine ⟨Set.mem_univ _, hb x (0, z) ?_⟩
      simpa [shift] using hp
    · rintro ⟨_, hp⟩
      apply hb (-x) (x, z)
      simpa [shift] using hp

/-- On a prism the translated zero extension is again admissible.
Its mean and Dirichlet energy are obtained by change of variables. -/
theorem translate_on_prism (hs : Straight d.Ω)
    (a : Period) (u : F) :
    ∃ v : F, (∀ᵐ p ∂d.μ, d.val v p = d.val u (shift a p)) ∧
      d.mean v = d.mean u ∧ ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
  have hg := d.translate_grad (d.val u) (d.grad u) (d.weak u) a
  have hout : ∀ᵐ p ∂d.μ, p ∉ d.Ω → d.val u (shift a p) = 0 := by
    filter_upwards [d.pull_ae a (d.outside u)] with p hp
    intro hn
    exact (hp (fun hm => hn ((hs.mem_shift a p).mp hm))).1
  obtain ⟨v, hv, hv'⟩ := d.trace
    (fun p => d.val u (shift a p))
    (fun p => d.grad u (shift a p)) hg hout
  refine ⟨v, hv, d.avg_translate a (d.val v) (d.val u) hv, ?_⟩
  rw [← d.dir_self v, ← d.dir_self u]
  apply d.avg_translate a
    (density (d.grad v) (d.grad v))
    (density (d.grad u) (d.grad u))
  filter_upwards [hv'] with p hp
  unfold density
  rw [hp]

end Cell

/-! ### Rayleigh quotients on an admissible class -/

def quotients {H : Type*} [Zero H] (S : Set H)
    (L D : H → ℝ) : Set ℝ :=
  {q | ∃ v ∈ S, v ≠ 0 ∧ q = (L v) ^ 2 / D v}

section Rayleigh

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The weak equation need only hold on the admissible tests. -/
theorem weak_max (S : Set H) (L D : H → ℝ) (u : H)
    (ha : u ∈ S) (hu : u ≠ 0)
    (hD : ∀ v, D v = ‖v‖ ^ 2)
    (hw : ∀ v ∈ S, ⟪u, v⟫ = L v) :
    IsGreatest (quotients S L D) (L u) := by
  have hk : L u = ‖u‖ ^ 2 :=
    (hw u ha).symm.trans (real_inner_self_eq_norm_sq u)
  constructor
  · refine ⟨u, ha, hu, ?_⟩
    rw [hD u, hk, eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))]
    ring
  · rintro q ⟨v, hv, hne, rfl⟩
    rw [hk, hD v, ← hw v hv,
      div_le_iff₀ (pow_pos (norm_pos_iff.mpr hne) 2)]
    simpa only [sq_abs, mul_pow] using
      (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2)

/-- The equality condition for a single trial follows by subtracting
its orthogonal projection onto the representing vector. -/
theorem quotient_sharp_iff (u v : H) (hu : u ≠ 0) (hv : v ≠ 0) :
    ⟪u, v⟫ ^ 2 / ‖v‖ ^ 2 = ‖u‖ ^ 2 ↔
      ∃ a : ℝ, v = a • u := by
  have hu' : ‖u‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hv' : ‖v‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hs (a : ℝ) : ‖a • u‖ ^ 2 = a * (a * ‖u‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq (a • u),
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [div_eq_iff hv']
  constructor
  · intro he
    let a := ⟪u, v⟫ / ‖u‖ ^ 2
    have ha : a * ‖u‖ ^ 2 = ⟪u, v⟫ := div_mul_cancel₀ _ hu'
    have hf : ⟪v, u⟫ = ⟪u, v⟫ := by rw [real_inner_comm]
    have hz : ‖v - a • u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, hf, hs, ← ha]
      rw [← ha] at he
      apply mul_left_cancel₀ hu'
      linear_combination -he
    exact ⟨a, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))⟩
  · rintro ⟨a, rfl⟩
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hs]
    ring

end Rayleigh

/-! ### The two static weak equations -/

/-- Pressure has been eliminated by testing Stokes on solenoidal fields.
Both loads and both Dirichlet forms use the same volume normalization. -/
structure Weak (d : Cell F) (w : Velocity F) (t : F) : Prop where
  sol : d.Sol w
  stokes : ∀ v, d.Sol v → d.visc w v = d.mean (X v)
  poisson : ∀ u, d.dir t u = d.mean u

namespace Weak

variable {d : Cell F} {w : Velocity F} {t : F} (h : Weak d w t)

include h

theorem momentum (v : Velocity F) (hv : d.Sol v) :
    ⟪w, v⟫ = d.mean (X v) := by
  rw [← d.visc_eq, h.stokes v hv]

theorem thermal (u : F) : ⟪t, u⟫ = d.mean u := by
  rw [← d.dir_eq, h.poisson]

theorem k0_energy : d.k0 w = ‖w‖ ^ 2 := by
  unfold Cell.k0
  rw [← h.momentum w h.sol, real_inner_self_eq_norm_sq]

theorem kt_energy : d.kt t = ‖t‖ ^ 2 := by
  unfold Cell.kt
  rw [← h.thermal t, real_inner_self_eq_norm_sq]

/-- This supplies the tested identity required by FlowSpace.darcy. -/
theorem tested : ⟪X w, t⟫ = ‖w‖ ^ 2 := by
  rw [real_inner_comm, h.thermal]
  exact h.k0_energy

theorem w_ne (hp : d.Percolates) : w ≠ 0 := by
  obtain ⟨v, hv, hn⟩ := hp
  intro hw
  have he := h.momentum v hv
  rw [hw, inner_zero_left] at he
  exact hn he.symm

theorem t_ne (hp : d.Percolates) : t ≠ 0 := by
  intro ht
  have he := h.tested
  rw [ht, inner_zero_right] at he
  exact (pow_pos (norm_pos_iff.mpr (h.w_ne hp)) 2).ne he

/-- Both physical maxima, including their admissible classes and
the common cell-volume normalization in numerator and denominator. -/
theorem rayleigh (hp : d.Percolates) :
    IsGreatest
      (quotients {v : Velocity F | d.Sol v}
        (fun v => d.mean (X v)) (fun v => d.visc v v))
      (d.k0 w) ∧
    IsGreatest
      (quotients (Set.univ : Set F) d.mean (fun u => d.dir u u))
      (d.kt t) := by
  constructor
  · exact weak_max {v : Velocity F | d.Sol v}
      (fun v => d.mean (X v)) (fun v => d.visc v v)
      w h.sol (h.w_ne hp) d.visc_self h.momentum
  · exact weak_max (Set.univ : Set F) d.mean (fun u => d.dir u u)
      t (Set.mem_univ _) (h.t_ne hp) d.dir_self
      (fun u _ => h.thermal u)

theorem comparison (hw : w ≠ 0) :
    0 < d.k0 w ∧ d.k0 w ≤ d.kt t ∧
    (d.k0 w = d.kt t ↔ w = J t) ∧
    0 < d.dir (X w) (X w) ∧
    1 ≤ d.tau w ∧ d.tau w ≤ d.kt t / d.k0 w ∧
    (w = J t → d.tau w = 1) := by
  rw [h.k0_energy, h.kt_energy, Cell.tau, d.visc_self, d.dir_self]
  exact FlowSpace.darcy X J w t X_le J_norm X_adjoint X_J hw h.tested

theorem eq_iff_field : d.k0 w = d.kt t ↔ w = J t := by
  by_cases hw : w = 0
  · rw [h.k0_energy, h.kt_energy]
    constructor
    · intro he
      have hz : ‖J t‖ ^ 2 = 0 := by
        rw [J_norm, ← he, hw, norm_zero]
        norm_num
      have hj : J t = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
      exact hw.trans hj.symm
    · intro he
      rw [he, J_norm]
  · exact (h.comparison hw).2.2.1

/-- If the axial torsion field is admissible, it can itself be used
as a Stokes test. This proves the reverse implication. -/
theorem eq_iff_dx : d.k0 w = d.kt t ↔ d.DxZero t := by
  rw [← d.sol_J_iff t]
  constructor
  · intro he
    rw [← h.eq_iff_field.mp he]
    exact h.sol
  · intro ha
    have hj := h.momentum (J t) ha
    rw [← X_adjoint, h.tested, X_J] at hj
    exact h.k0_energy.trans hj

/-! ### From the torsion field to the fluid domain and back -/

theorem torsion_positive_set :
    ∀ᵐ p ∂d.μ, (p ∈ d.Ω ↔ 0 < d.val t p) := by
  have hp := d.strong_max t 1 zero_lt_one (by
    intro u
    rw [one_mul]
    exact h.thermal u)
  filter_upwards [hp, d.outside t] with p hpos hout
  refine ⟨hpos, ?_⟩
  intro ht
  by_contra hn
  exact ht.ne' (hout hn).1

theorem straight_of_dx (hx : d.DxZero t) : Straight d.Ω := by
  have hi := (d.axial_kernel (d.val t) (d.grad t) (d.weak t)).mp hx
  apply d.straight_of_ae
  intro a
  filter_upwards [h.torsion_positive_set,
    d.pull_ae a h.torsion_positive_set, hi a] with p hp hpa he
  intro hs
  apply hp.mpr
  rw [← he]
  exact hpa.mp hs

/-- The weak Poisson equation fixes a field of the same mean and
energy uniquely. No uniqueness assumption on translated solutions
is needed. -/
theorem torsion_unique (v : F) (hm : d.mean v = d.mean t)
    (he : ‖v‖ ^ 2 = ‖t‖ ^ 2) : t = v := by
  have htt : d.mean t = ‖t‖ ^ 2 := h.kt_energy
  have hz : ‖t - v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, h.thermal v, hm, htt, he]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

theorem dx_of_straight (hs : Straight d.Ω) : d.DxZero t := by
  apply (d.axial_kernel (d.val t) (d.grad t) (d.weak t)).mpr
  intro a
  obtain ⟨v, hv, hm, he⟩ := d.translate_on_prism hs a t
  have ht := h.torsion_unique v hm he
  rw [← ht] at hv
  filter_upwards [hv] with p hp
  exact hp.symm

theorem dx_iff_straight : d.DxZero t ↔ Straight d.Ω :=
  ⟨h.straight_of_dx, h.dx_of_straight⟩

theorem eq_iff_straight : d.k0 w = d.kt t ↔ Straight d.Ω :=
  h.eq_iff_dx.trans h.dx_iff_straight

theorem field_iff_straight : w = J t ↔ Straight d.Ω :=
  h.eq_iff_field.symm.trans h.eq_iff_straight

/-- Equality for an individual nonzero solenoidal trial.
The scalar multiple has zero transverse components by construction. -/
theorem trial_equality (hp : d.Percolates) (v : Velocity F)
    (hs : d.Sol v) (hv : v ≠ 0) :
    d.mean (X v) ^ 2 / d.visc v v = d.kt t ↔
      (∃ a : ℝ, v = a • J t) ∧ d.DxZero t := by
  have hj : J t ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [J_norm]
    exact norm_ne_zero_iff.mpr (h.t_ne hp)
  have hl : d.mean (X v) = ⟪J t, v⟫ := by
    calc
      _ = ⟪t, X v⟫ := (h.thermal (X v)).symm
      _ = ⟪X v, t⟫ := by rw [real_inner_comm]
      _ = ⟪v, J t⟫ := X_adjoint v t
      _ = _ := by rw [real_inner_comm]
  have hsharp :
      d.mean (X v) ^ 2 / d.visc v v = d.kt t ↔
        ∃ a : ℝ, v = a • J t := by
    rw [hl, d.visc_self, h.kt_energy, ← J_norm t]
    exact quotient_sharp_iff (J t) v hj hv
  constructor
  · intro he
    have hle : d.kt t ≤ d.k0 w :=
      (h.rayleigh hp).1.2 ⟨v, hs, hv, he.symm⟩
    have hge := (h.comparison (h.w_ne hp)).2.1
    exact ⟨hsharp.mp he, h.eq_iff_dx.mp (le_antisymm hge hle)⟩
  · rintro ⟨ha, _⟩
    exact hsharp.mpr ha

/-- Static part of Theorem 4.6. The prism is an actual product of
open sets on the torus, with no exceptional axial fibres. -/
theorem static_comparison (hp : d.Percolates) :
    0 < d.k0 w ∧
    d.k0 w ≤ d.kt t ∧
    (d.k0 w = d.kt t ↔ w = J t) ∧
    (d.k0 w = d.kt t ↔ Straight d.Ω) ∧
    0 < d.dir (X w) (X w) ∧
    1 ≤ d.tau w ∧
    d.tau w ≤ d.kt t / d.k0 w ∧
    (Straight d.Ω → d.tau w = 1 ∧ d.kt t / d.k0 w = 1) := by
  obtain ⟨hk, hle, hf, hx, hlo, hhi, hτ⟩ :=
    h.comparison (h.w_ne hp)
  refine ⟨hk, hle, hf, h.eq_iff_straight, hx, hlo, hhi, ?_⟩
  intro hs
  have he := h.eq_iff_straight.mpr hs
  refine ⟨hτ (hf.mp he), ?_⟩
  rw [← he, div_self hk.ne']

theorem strict_of_not_straight (hp : d.Percolates)
    (hs : ¬ Straight d.Ω) : d.k0 w < d.kt t := by
  have hle := (h.comparison (h.w_ne hp)).2.1
  exact lt_of_le_of_ne hle (fun he => hs (h.eq_iff_straight.mp he))

end Weak

end Thermoviscous.PlanarShape
