-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Apertures
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section
noncomputable section
namespace Thermoviscous.Necks
open Set Metric MeasureTheory Filter Topology Geometry

/-! Place one large disk at zero and m unit disks at multiples of
30 on the real axis. An open horizontal rectangle joining their
centres cuts each circle transversely. Its vertical ends are inside
the first and last disks. -/

def ctr {m : ℕ} (i : Fin (m+1)) : ℂ := ⟨30*i.val,0⟩
def rad {m : ℕ} (i : Fin (m+1)) : ℝ := if i.val = 0 then 10 else 1
def disks (m : ℕ) := ⋃ i : Fin (m+1), ball (ctr i) (rad i)
def width (n : ℕ) := 1/((n:ℝ)+4)
def rail (m n : ℕ) : Set ℂ :=
  {z | z.re ∈ Ioo (-1/4:ℝ) (30*m+1/4) ∧ z.im ∈ Ioo (-width n) (width n)}
def joined (m n : ℕ) := disks m ∪ rail m n

theorem radii {m : ℕ} (i : Fin (m+1)) : 1 ≤ rad i ∧ rad i ≤ 10 := by
  unfold rad
  split <;> norm_num

theorem separation {m : ℕ} {i j : Fin (m+1)} (h : i ≠ j) :
    rad i + rad j < dist (ctr i) (ctr j) := by
  have hi := (radii i).2
  have hj := (radii j).2
  rw [dist_eq_norm]
  apply lt_of_lt_of_le _ (Complex.abs_re_le_norm _)
  change rad i + rad j < |30*(i.val:ℝ) - 30*(j.val:ℝ)|
  rcases lt_or_gt_of_ne h with h|h
  · have he : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · have he : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

theorem width_small (n : ℕ) : 0 < width n ∧ width n ≤ 1/4 := by
  unfold width
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by simp)⟩

theorem width_zero : Tendsto width atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n =>
    show (n:ℝ) ≤ n+4 by linarith) tendsto_natCast_atTop_atTop)

theorem in_rail {m : ℕ} (i : Fin (m+1)) (n : ℕ) : ctr i ∈ rail m n := by
  have hi : (i.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hp := (width_small n).1
  change 30*(i.val:ℝ) ∈ Ioo (-1/4:ℝ) (30*m+1/4) ∧ (0:ℝ) ∈ Ioo (-width n) (width n)
  exact ⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val],by linarith⟩,by exact ⟨by linarith,hp⟩⟩

theorem open_joined (m n : ℕ) : IsOpen (joined m n) :=
  (isOpen_iUnion (fun _ => isOpen_ball)).union
    ((isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im))

theorem rail_preconnected (m n : ℕ) : IsPreconnected (rail m n) := by
  have h : Convex ℝ (rail m n) := by
    rintro x ⟨xa,xb⟩ y ⟨ya,yb⟩ a b ha hb hab
    constructor
    · change Complex.reCLM (a • x + b • y) ∈ _
      rw [map_add,map_smul,map_smul]
      exact convex_Ioo _ _ xa ya ha hb hab
    · change Complex.imCLM (a • x + b • y) ∈ _
      rw [map_add,map_smul,map_smul]
      exact convex_Ioo _ _ xb yb ha hb hab
  exact h.isPreconnected

theorem connected_joined (m n : ℕ) : IsConnected (joined m n) := by
  let i₀ : Fin (m+1) := ⟨0,Nat.zero_lt_succ _⟩
  refine ⟨⟨ctr i₀,Or.inr (in_rail i₀ n)⟩,?_⟩
  unfold joined disks
  rw [iUnion_union]
  apply isPreconnected_iUnion
  · exact ⟨ctr i₀,mem_iInter.mpr (fun _ => Or.inr (in_rail i₀ n))⟩
  · intro i
    exact IsPreconnected.union (ctr i) (mem_ball_self (zero_lt_one.trans_le (radii i).1))
      (in_rail i n) isPreconnected_ball (rail_preconnected m n)

theorem enclosed (m n : ℕ) : joined m n ⊆ closedBall (0:ℂ) (30*m+12) := by
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  rcases hz with h|h
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have hi' : (i.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have he : ‖ctr i‖ = 30*(i.val:ℝ) := by
      change ‖((30*(i.val:ℝ):ℝ):ℂ)‖ = _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [mem_ball,dist_eq_norm] at hi
    linarith only [norm_sub_norm_le z (ctr i),he,hi,hi',(radii i).2]
  · obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := h
    have h1 : z.re^2 ≤ (30*(m:ℝ)+1)^2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : z.im^2 ≤ 1 := by nlinarith [(width_small n).2]
    apply le_of_sq_le_sq _ (by positivity)
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem nested (m : ℕ) : Antitone (joined m) := by
  intro i j hij z hz
  have hd : width j ≤ width i :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast add_le_add_left hij 4)
  rcases hz with h|⟨hr,ha,hb⟩
  · exact .inl h
  · exact .inr ⟨hr,by linarith,hb.trans_le hd⟩

theorem limiting_interior (m : ℕ) : interior (⋂ n, joined m n) = disks m := by
  have haxis (z : ℂ) (hz : z ∈ ⋂ n, joined m n) (ho : z ∉ disks m) : z.im = 0 := by
    by_contra h
    obtain ⟨n,hn⟩ := (width_zero.eventually (gt_mem_nhds (abs_pos.mpr h))).exists
    exact hn.not_ge (abs_le.mpr
      ⟨((mem_iInter.mp hz n).resolve_left ho).2.1.le,((mem_iInter.mp hz n).resolve_left ho).2.2.le⟩)
  apply Subset.antisymm _ (interior_maximal (subset_iInter fun _ => subset_union_left)
    (isOpen_iUnion fun _ => isOpen_ball))
  intro z hz
  by_contra ho
  have hzero := haxis z (interior_subset hz) ho
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let w : ℂ := ⟨z.re,ε/2⟩
  have hw : w ∈ ball z ε := by
    rw [mem_ball,dist_eq_norm]
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,w,hzero]
    nlinarith
  have hmem : w ∈ disks m := by
    by_contra h
    have hh : ε/2 = 0 := haxis w (hsub hw) h
    linarith
  obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
  apply ho
  refine mem_iUnion.mpr ⟨i,?_⟩
  rw [mem_ball,dist_eq_norm] at hi ⊢
  refine lt_of_le_of_lt (le_of_sq_le_sq ?_ (norm_nonneg _)) hi
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,ctr,w,hzero]
  nlinarith [sq_nonneg (ε/2)]

theorem area_rail (m n : ℕ) :
    volume.real (rail m n) = (30*m+1/2)*(2*width n) := by
  let s := Ioo (-1/4:ℝ) (30*m+1/4)
  let t := Ioo (-width n) (width n)
  have he : rail m n = Complex.measurableEquivRealProd ⁻¹' (s ×ˢ t) := rfl
  have hb : MeasurableSet (s ×ˢ t) := measurableSet_Ioo.prod measurableSet_Ioo
  rw [he,Measure.real,Complex.volume_preserving_equiv_real_prod.measure_preimage hb.nullMeasurableSet]
  change (volume.prod volume).real (s ×ˢ t) = _
  rw [measureReal_prod_prod,Real.volume_real_Ioo_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) m] :
    (-1/4:ℝ) ≤ 30*m+1/4), Real.volume_real_Ioo_of_le (by linarith [(width_small n).1] :
    -width n ≤ width n)]
  ring

theorem area_limit (m : ℕ) :
    Tendsto (fun n => volume.real (joined m n)) atTop (𝓝 (volume.real (disks m))) := by
  have h := (tendsto_const_nhds (x := volume.real (disks m))).add
    ((width_zero.const_mul 2).const_mul (30*(m:ℝ)+1/2))
  rw [mul_zero,mul_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
  · intro n
    exact measureReal_mono subset_union_left
      (measure_ne_top_of_subset (enclosed m n) measure_closedBall_lt_top.ne)
  · intro n
    dsimp only
    rw [← area_rail]
    exact measureReal_union_le _ _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {e : H}

/-- Dirichlet operators in a common ambient domain containing the
disk chain. The decreasing-domain input uses the stability of a
finite union of disks with disjoint closures. We require convergence
of area as well as nested domains (the Mosco criterion of Daners,
§§1 and 3, with a common outer Poincaré bound).
No connectivity or measure convergence of the tubes is postulated. -/
structure DomainData (e : H) (m : ℕ) where
  limit : Duct e
  area : limit.area = volume.real (disks m)
  sectionOp : ∀ U : Set ℂ, IsOpen U → IsConnected U →
    U ⊆ closedBall (0:ℂ) (30*m+12) → Duct e
  geometric : ∀ U ho hc hb, (sectionOp U ho hc hb).area = volume.real U
  basis : ∀ U ho hc hb, DirichletBasis (sectionOp U ho hc hb)
  decreasing : ∀ (U : ℕ → Set ℂ) (ho : ∀ n, IsOpen (U n))
      (hc : ∀ n, IsConnected (U n)) (hb : ∀ n, U n ⊆ closedBall (0:ℂ) (30*m+12)),
    (∀ i j : Fin (m+1), i ≠ j → rad i + rad j < dist (ctr i) (ctr j)) →
    (∀ n, disks m ⊆ U n) → Antitone U → interior (⋂ n, U n) = disks m →
    Tendsto (fun n => volume.real (U n)) atTop (𝓝 (volume.real (disks m))) →
    ∀ x : H, Tendsto (fun n => (sectionOp _ (ho n) (hc n) (hb n)).R x)
      atTop (𝓝 (limit.R x))

namespace DomainData
variable {m : ℕ} (A : DomainData e m)

def atWidth (n : ℕ) : Duct e :=
  A.sectionOp _ (open_joined m n) (connected_joined m n) (enclosed m n)

theorem convergence [CompleteSpace H] : ResolventLimit A.atWidth A.limit := by
  have hs := A.decreasing (joined m) (open_joined m) (connected_joined m) (enclosed m)
    (fun _ _ hij => separation hij) (fun _ => subset_union_left) (nested m) (limiting_interior m) (area_limit m)
  refine ⟨SquareCell.uniform_bound (F := A.atWidth) (D := A.limit) hs,hs,?_⟩
  simp only [atWidth,A.geometric,A.area]
  exact area_limit m

/-- One hundred million unit disks and a single disk of radius ten.
The disk inputs are radial Poisson and integration identities. Each
connected approximation has its own retuned critical parameter. -/
theorem connected_example [CompleteSpace H] (A : DomainData e 100000000)
    (M : DiskUnion A.limit) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    ∀ᶠ n in atTop,
      IsOpen (joined 100000000 n) ∧ IsConnected (joined 100000000 n) ∧
      Bornology.IsBounded (joined 100000000 n) ∧
      (A.atWidth n).leading (7/5) ((A.atWidth n).threshold (7/5)) = 0 ∧
      (A.atWidth n).quartic (7/5) ((A.atWidth n).threshold (7/5)) < 0 ∧
      ∃ W : Wave (A.atWidth n) (7/5) ((A.atWidth n).threshold (7/5)) ν c,
        ∀ᶠ ω : ℝ in 𝓝[>] (0:ℝ), 1 < W.ratio ω := by
  have hg : (1:ℝ) < 7/5 := by norm_num
  filter_upwards [M.neck_quartic_negative A.convergence] with n hn
  have hp := (critical_pos hg).trans ((A.atWidth n).threshold_gt_critical hg)
  have hS : DirichletBasis (A.atWidth n) := A.basis _ _ _ _
  obtain ⟨W⟩ := hS.wave hg hp hν hc
  exact ⟨open_joined _ _,connected_joined _ _,
    Metric.isBounded_closedBall.subset (enclosed _ _),
    (A.atWidth n).leading_at_threshold hg,hn,W,W.at_threshold hg hν hc hn⟩

end DomainData
end Thermoviscous.Necks
