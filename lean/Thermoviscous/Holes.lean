-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
noncomputable section
namespace Thermoviscous.Holes
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Set E} {c : E} {r R : ℝ}

omit [NormedSpace ℝ E] in
private theorem touches_sphere (hd : IsPreconnected D)
    (hr : 0 < r) (hball : closedBall c r ⊆ D)
    {u v : Set E} (hu : IsOpen u) (hv : IsOpen v)
    (cover : D \ ball c r ⊆ u ∪ v)
    (nonempty : ((D \ ball c r) ∩ v).Nonempty)
    (separated : ∀ z ∈ D \ ball c r, z ∈ u → z ∈ v → False) :
    (sphere c r ∩ v).Nonempty := by
  by_contra bad
  have hsub : D ⊆ (u ∪ ball c r) ∪ (v \ closedBall c r) := by
    intro x hx
    by_cases hin : x ∈ ball c r
    · exact .inl (.inr hin)
    rcases cover ⟨hx,hin⟩ with h|h
    · exact .inl (.inl h)
    refine .inr ⟨h,fun hcl => bad ⟨x,?_,h⟩⟩
    exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hcl) (not_lt.mp hin))
  obtain ⟨y,⟨hy,hyb⟩,hyv⟩ := nonempty
  have hnot : y ∉ closedBall c r := by
    intro hyc
    exact bad ⟨y,mem_sphere.mpr (le_antisymm (mem_closedBall.mp hyc) (not_lt.mp hyb)),hyv⟩
  obtain ⟨z,hz,hu',hv',hn⟩ :=
    hd _ _ (hu.union isOpen_ball) (hv.sdiff isClosed_closedBall) hsub
      ⟨c,hball (mem_closedBall_self hr.le),Or.inr (mem_ball_self hr)⟩ ⟨y,hy,hyv,hnot⟩
  have hnb : z ∉ ball c r := fun h => hn (ball_subset_closedBall h)
  exact separated z ⟨hz,hnb⟩ (hu'.resolve_right hnb) hv'

theorem puncture_open (rank : 1 < Module.rank ℝ E)
    (hd : IsPreconnected D) (hr : 0 < r) (hball : closedBall c r ⊆ D) :
    IsPreconnected (D \ ball c r) := by
  intro u v hu hv cov nu nv
  by_contra bad
  have sep : ∀ z ∈ D \ ball c r, z ∈ u → z ∈ v → False :=
    fun z hz h1 h2 => bad ⟨z,hz,h1,h2⟩
  have hs : sphere c r ⊆ D \ ball c r := by
    intro z hz
    exact ⟨hball (mem_closedBall.mpr (mem_sphere.mp hz).le),not_lt.mpr (mem_sphere.mp hz).ge⟩
  have hv' := touches_sphere hd hr hball hu hv cov nv sep
  have hu' := touches_sphere hd hr hball hv hu (by rwa [union_comm]) nu
    (fun z hz h1 h2 => sep z hz h2 h1)
  obtain ⟨z,hz,huv⟩ := isPreconnected_sphere rank c r u v hu hv (hs.trans cov) hu' hv'
  exact bad ⟨z,hs hz,huv⟩

theorem puncture_closed (rank : 1 < Module.rank ℝ E)
    (hd : IsPreconnected D) (hr : 0 ≤ r) (hrR : r < R) (hball : closedBall c R ⊆ D) :
    IsPreconnected (D \ closedBall c r) := by
  intro u v hu hv cov nu nv
  obtain ⟨x,⟨hx,hxr⟩,hxu⟩ := nu
  obtain ⟨y,⟨hy,hyr⟩,hyv⟩ := nv
  let s := min R (min (dist x c) (dist y c))
  have h : r < s :=
    lt_min hrR (lt_min (lt_of_not_ge hxr) (lt_of_not_ge hyr))
  have hsub : D \ ball c s ⊆ D \ closedBall c r :=
    fun z hz => ⟨hz.1,fun hzr => hz.2 ((mem_closedBall.mp hzr).trans_lt h)⟩
  have hp := puncture_open rank hd (hr.trans_lt h)
    ((closedBall_subset_closedBall (min_le_left R _)).trans hball :
      closedBall c s ⊆ D)
  obtain ⟨z,hz,huv⟩ := hp u v hu hv (hsub.trans cov)
    ⟨x,⟨hx,not_lt.mpr ((min_le_right R _).trans (min_le_left _ _))⟩,hxu⟩
    ⟨y,⟨hy,not_lt.mpr ((min_le_right R _).trans (min_le_right _ _))⟩,hyv⟩
  exact ⟨z,hsub hz,huv⟩

def cut {ι : Type*} (D : Set E) (s : Finset ι) (x : ι → E) (r : ℝ) : Set E :=
  D \ ⋃ i ∈ s, closedBall (x i) r

/-- An outer connected section with finitely many separated interior
disks removed. Each disk has a strictly larger closed collar inside
the section and disjoint from every other disk. -/
theorem connected_cut {ι : Type*} (rank : 1 < Module.rank ℝ E)
    (hd : IsPreconnected D) (hr : 0 ≤ r) (hrR : r < R)
    (s : Finset ι) (x : ι → E)
    (inside : ∀ i ∈ s, closedBall (x i) R ⊆ D)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R+r < dist (x i) (x j)) :
    IsPreconnected (cut D s x r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [cut] using hd
  | @insert i s hi ih =>
    have sub := Finset.subset_insert i s
    have h := ih (fun j hj => inside j (sub hj))
      (fun j hj k hk => apart j (sub hj) k (sub hk))
    have hball : closedBall (x i) R ⊆ cut D s x r := by
      intro z hz
      have hi' := Finset.mem_insert_self i s
      refine ⟨inside i hi' hz,?_⟩
      intro hbad
      obtain ⟨j,hj⟩ := mem_iUnion.mp hbad
      obtain ⟨hj,hzj⟩ := mem_iUnion.mp hj
      have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
      have hdist := apart i hi' j (sub hj) hne
      exact hdist.not_ge ((dist_triangle _ z _).trans (add_le_add
        (by rw [dist_comm]; exact mem_closedBall.mp hz) (mem_closedBall.mp hzj)))
    have heq : cut D (insert i s) x r = cut D s x r \ closedBall (x i) r := by
      ext z
      simp only [cut,mem_sdiff,mem_iUnion,Finset.mem_insert]
      aesop
    rw [heq]
    exact puncture_closed rank h hr hrR hball

end Thermoviscous.Holes
