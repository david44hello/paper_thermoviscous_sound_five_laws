-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.SquareCell
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Thermoviscous.DuctWave
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

@[expose] public section
noncomputable section
namespace Thermoviscous.SquareCell
open Set Filter Topology MeasureTheory Geometry

/-- Radius for target shift μ on a square lattice of period 1/n.
The logarithmic capacity per unit area tends to μ. -/
def radius (μ : ℝ) (n : ℕ) := Real.exp (-((Real.pi + Real.pi) / μ * (n:ℝ)^2))

theorem radius_pos (μ : ℝ) (n : ℕ) : 0 < radius μ n := Real.exp_pos _

theorem scaled_radius {μ : ℝ} (hp : 0 < μ) :
    Tendsto (fun n : ℕ => (n:ℝ) * radius μ n) atTop (𝓝 0) := by
  let a := (Real.pi + Real.pi) / μ
  have ha : 0 < a := by unfold a; positivity
  have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const a
  rw [zero_div] at ht
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (Nat.cast_nonneg n) (radius_pos μ n).le) ?_ ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh := Real.add_one_le_exp (a * (n:ℝ)^2)
  change (n:ℝ) * Real.exp (-(a * (n:ℝ)^2)) ≤ _
  rw [Real.exp_neg]
  field_simp
  rw [mul_comm a] at hh
  linarith

def Good (μ : ℝ) (n : ℕ) := 0 < n ∧ radius μ n < pitch n/3

theorem eventually_good {μ : ℝ} (hp : 0 < μ) : ∀ᶠ n in atTop, Good μ n := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (scaled_radius hp).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))] with n hn h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨hn,?_⟩
  unfold pitch
  field_simp at h ⊢
  linarith

theorem lattice {μ : ℝ} (hp : 0 < μ) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ ∀ k, Good μ (N k) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (eventually_good hp)
  exact ⟨fun k => k+a,tendsto_atTop_mono (fun k => Nat.le_add_right k a) tendsto_id,
    fun k => ha _ (Nat.le_add_left a k)⟩

/-- Connected square perforations with separated strictly interior
circular boundaries. The outer square has corners, and the holes are
smooth. The usual Lipschitz-domain Dirichlet theory applies to these
finite configurations. -/
structure Aperture (U : Set ℂ) : Prop where
  open_domain : IsOpen U
  bounded : Bornology.IsBounded U
  connected : IsConnected U
  pattern : ∃ (n : ℕ) (r : ℝ), 0 < n ∧ 0 < r ∧ r < pitch n/3 ∧ U = sectionAt n r

theorem valid {μ : ℝ} {n : ℕ} (h : Good μ n) : Aperture (sectionAt n (radius μ n)) where
  open_domain := section_open _ _
  bounded := Metric.isBounded_closedBall.subset (fun _ hz => square_subset hz.1)
  connected := section_connected h.1 (radius_pos _ _) h.2
  pattern := ⟨n,radius μ n,h.1,radius_pos _ _,h.2,rfl⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {e : H}

/-- Pointwise convergence of bounded linear maps on a complete space
gives the uniform operator bound needed for the moment argument. -/
theorem uniform_bound [CompleteSpace H] {F : ℕ → Duct e} {D : Duct e}
    (h : ∀ x : H, Tendsto (fun n => (F n).R x) atTop (𝓝 (D.R x))) :
    ∃ K : ℝ, ∀ n, ‖(F n).R‖ ≤ K := by
  apply banach_steinhaus
  intro x
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto (fun n => (F n).R x) (h x))
  exact ⟨K,Set.forall_mem_range.mp hK⟩

/-- Convergence of scalar pairings, together with compactness of the
range closure, suffices for strong convergence. -/
theorem strong_of_pairings {u : ℕ → H} {y : H}
    (hw : ∀ z, Tendsto (fun n => inner ℝ z (u n)) atTop (𝓝 (inner ℝ z y)))
    (hc : ∃ K : Set H, IsCompact K ∧ ∀ n, u n ∈ K) :
    Tendsto u atTop (𝓝 y) := by
  obtain ⟨K,hK,hu⟩ := hc
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hu) ?_
  intro x _ hx
  let l := 𝓝 x ⊓ Filter.map u atTop
  have : NeBot l := hx
  have ht : Tendsto (fun w => inner ℝ (x-y) w) l (𝓝 (inner ℝ (x-y) x)) :=
    (continuous_const.inner continuous_id).continuousAt.mono_left inf_le_left
  have ht' : Tendsto (fun w => inner ℝ (x-y) w) (Filter.map u atTop)
      (𝓝 (inner ℝ (x-y) y)) := tendsto_map'_iff.mpr (hw (x-y))
  have he := tendsto_nhds_unique ht (ht'.mono_left (show l ≤ _ from inf_le_right))
  have hz : inner ℝ (x-y) (x-y) = 0 := by rw [inner_sub_right,he,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

/-- Analytic data on the unit square. The unshifted inverse is B.
The operator supplied on an aperture is the zero-extended inverse
with its geometric area. The spectral pairings come from Dirichlet
resolution. At each fixed positive shift the two analytic inputs are
weak convergence of pairings (Cioranescu and Murat, §§1–2) and relative
compactness of bounded energy sets in the outer zero-trace space
(Rellich compact embedding with the outer Poincaré inequality). -/
structure Operators (e : H) where
  B : H →L[ℝ] H
  positive : ∀ v : H, v ≠ 0 → 0 < inner ℝ v (B v)
  outer : inner ℝ e e = volume.real square
  shifted : ∀ μ : ℝ, 0 < μ → Duct e
  area : ∀ μ hp, (shifted μ hp).area = inner ℝ e e
  resolvent : ∀ μ hp v, B (v - μ • (shifted μ hp).R v) = (shifted μ hp).R v
  onDomain : ∀ U : Set ℂ, Aperture U → Duct e
  domain_area : ∀ U h, (onDomain U h).area = volume.real U
  spectrum : ∀ U h, DirichletBasis (onDomain U h)
  fixed_shift : ∀ μ hp (N : ℕ → ℕ) (_hN : Tendsto N atTop atTop)
    (_good : ∀ k, Good μ (N k))
    (shape : ∀ k, Aperture (sectionAt (N k) (radius μ (N k)))) (v : H),
    ∀ z, Tendsto (fun k => inner ℝ z ((onDomain _ (shape k)).R v)) atTop
      (𝓝 (inner ℝ z ((shifted μ hp).R v)))
  outerSpace : Submodule ℝ H
  testSpace : ∀ U : Set ℂ, Aperture U → Submodule ℝ H
  energy : H → H → ℝ
  extend : ∀ U h, testSpace U h ≤ outerSpace
  poisson : ∀ U h v, (onDomain U h).R v ∈ testSpace U h ∧
    ∀ z ∈ testSpace U h, energy ((onDomain U h).R v) z = inner ℝ v z
  rellich : ∀ C : ℝ, 0 ≤ C → ∃ K : Set H, IsCompact K ∧
    ∀ z ∈ outerSpace, energy z z ≤ C → z ∈ K

namespace Operators
variable (A : Operators e)

def family (D : Duct e) : Prop := ∃ U h, A.onDomain U h = D

theorem basis {D : Duct e} (h : A.family D) : Nonempty (DirichletBasis D) := by
  obtain ⟨U,hU,rfl⟩ := h
  exact ⟨A.spectrum U hU⟩

/-- Test the Poisson equations with their solutions. Convergence of
the pairing with the fixed load bounds all these Dirichlet energies,
so the zero extensions lie in a single compact set. -/
theorem compact_responses {μ : ℝ} (hp : 0 < μ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (good : ∀ k, Good μ (N k)) (v : H) :
    ∃ K : Set H, IsCompact K ∧ ∀ k, (A.onDomain _ (valid (good k))).R v ∈ K := by
  let f := fun k => (A.onDomain _ (valid (good k))).R v
  have hweak := A.fixed_shift μ hp N hN good (fun k => valid (good k)) v v
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto (fun k => inner ℝ v (f k)) hweak)
  obtain ⟨K,hK,hsub⟩ := A.rellich (max C 0) (le_max_right _ _)
  refine ⟨K,hK,?_⟩
  intro k
  obtain ⟨ht,hw⟩ := A.poisson _ (valid (good k)) v
  apply hsub _ (A.extend _ (valid (good k)) ht)
  rw [hw _ ht]
  have hx := Set.forall_mem_range.mp hC k
  rw [Real.norm_eq_abs] at hx
  exact (le_abs_self _).trans (hx.trans (le_max_left C 0))

variable [CompleteSpace H]

omit [CompleteSpace H] in
theorem nonnegative (v : H) : 0 ≤ inner ℝ v (A.B v) := by
  by_cases hz : v = 0
  · simp [hz]
  · exact (A.positive v hz).le

theorem dense : ∀ ε : ℝ, 0 < ε → ∃ z : H, ‖e - A.B z‖ < ε := by
  let K := A.B.toLinearMap.range.topologicalClosure
  have ht : K = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    by_contra hne
    have hm : A.B v ∈ K := Submodule.le_topologicalClosure _ ⟨v,rfl⟩
    have he : inner ℝ (A.B v) v = 0 := hv _ hm
    rw [real_inner_comm] at he
    exact (A.positive v hne).ne he.symm
  have hd : DenseRange A.B := by
    intro x
    change x ∈ K
    rw [ht]
    trivial
  simpa only [dist_eq_norm] using Metric.denseRange_iff.mp hd e

theorem row {μ : ℝ} (hp : 0 < μ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (good : ∀ k, Good μ (N k)) :
    ResolventLimit (fun k => A.onDomain _ (valid (good k))) (A.shifted μ hp) := by
  have hs (v : H) := strong_of_pairings (A.fixed_shift μ hp N hN good (fun k => valid (good k)) v)
    (A.compact_responses hp N hN good v)
  refine ⟨uniform_bound hs,hs,?_⟩
  simp only [A.domain_area,A.area,A.outer]
  exact area_convergence (fun k => radius_pos _ _) (fun k => (good k).2)
    ((scaled_radius hp).comp hN)

def shifts (j : ℕ) := (j:ℝ)+1

theorem shifts_pos (j : ℕ) : 0 < shifts j := by unfold shifts; positivity

theorem shifts_top : Tendsto shifts atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

def perforations : Perforations A.family where
  base := A.B
  base_nonneg := A.nonnegative
  approximate := A.dense
  capacity := shifts
  capacity_pos := shifts_pos
  capacity_top := shifts_top
  shifted j := A.shifted _ (shifts_pos j)
  shifted_area _ := A.area _ _
  shifted_identity _ := A.resolvent _ _
  cell j k := A.onDomain _ (valid ((lattice (shifts_pos j)).choose_spec.2 k))
  genuine _ _ := ⟨_,_,rfl⟩
  mesh j k := pitch ((lattice (shifts_pos j)).choose k)
  mesh_pos j k := pitch_pos ((lattice (shifts_pos j)).choose_spec.2 k).1
  mesh_zero j := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (lattice (shifts_pos j)).choose_spec.1
  row j := A.row _ _ (lattice (shifts_pos j)).choose_spec.1
    (lattice (shifts_pos j)).choose_spec.2

/-- The converse needs only square ducts with the displayed holes.
The physical branch is constructed from the resolvent for every member. -/
theorem barrier {g p ν c : ℝ} (hg : 1 < g) (hp : 0 < p) (hν : 0 < ν) (hc : 0 < c) :
    ∃ W : ∀ D : Duct e, A.family D → Wave D g p ν c,
      ((∀ D hD, ∀ ω : ℝ, 0 < ω → (W D hD).ratio ω < 1) ↔ p ≤ g/(g-1)) ∧
      (g/(g-1) < p → ∃ (U : Set ℂ) (h : Aperture U) (ha : A.family (A.onDomain U h)),
        ∀ᶠ ω : ℝ in 𝓝[>] (0:ℝ), 1 < (W _ ha).ratio ω) := by
  let S := fun (D : Duct e) (h : A.family D) => (A.basis h).some
  let W := fun (D : Duct e) (h : A.family D) => ((S D h).wave hg hp hν hc).some
  refine ⟨W,spectral_barrier_iff A.perforations W S hg hp hν hc,?_⟩
  intro h
  obtain ⟨D,hD,_,hv⟩ := A.perforations.violation W hg hν hc h
  obtain ⟨U,hu,rfl⟩ := hD
  exact ⟨U,hu,⟨U,hu,rfl⟩,hv⟩

end Operators
end Thermoviscous.SquareCell
