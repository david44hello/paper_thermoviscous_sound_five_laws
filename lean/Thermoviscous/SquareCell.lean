-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Holes
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
noncomputable section
namespace Thermoviscous.SquareCell
open Set Metric MeasureTheory Filter Topology

def square : Set ℂ := {z | z.re ∈ Ioo (0:ℝ) 1 ∧ z.im ∈ Ioo (0:ℝ) 1}

theorem square_open : IsOpen square :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem square_conn : IsPreconnected square := by
  have hc : Convex ℝ square := by
    rintro x ⟨⟨xa,xb⟩,⟨xc,xd⟩⟩ y ⟨⟨ya,yb⟩,⟨yc,yd⟩⟩ a b ha hb hab
    have hi := convex_Ioo (𝕜 := ℝ) (0:ℝ) 1
    constructor
    · change Complex.reCLM (a • x + b • y) ∈ Ioo (0:ℝ) 1
      rw [map_add,map_smul,map_smul]
      exact hi ⟨xa,xb⟩ ⟨ya,yb⟩ ha hb hab
    · change Complex.imCLM (a • x + b • y) ∈ Ioo (0:ℝ) 1
      rw [map_add,map_smul,map_smul]
      exact hi ⟨xc,xd⟩ ⟨yc,yd⟩ ha hb hab
  exact hc.isPreconnected

theorem square_subset : square ⊆ closedBall (0 : ℂ) 2 := by
  rintro z ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
  rw [mem_closedBall,dist_zero_right]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith

abbrev Grid (n : ℕ) := Fin n × Fin n

def coord {n : ℕ} (i : Fin n) : ℝ := (i.val + 1/2 : ℝ) / n

def center {n : ℕ} (i : Grid n) : ℂ := ⟨coord i.1, coord i.2⟩

def pitch (n : ℕ) : ℝ := 1/(n:ℝ)

theorem pitch_pos {n : ℕ} (hn : 0 < n) : 0 < pitch n := by
  unfold pitch
  positivity

theorem coord_bounds {n : ℕ} (i : Fin n) :
    pitch n/2 ≤ coord i ∧ coord i ≤ 1-pitch n/2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have hi' : (0:ℝ) ≤ i.val := by positivity
  unfold pitch coord
  constructor <;> field_simp <;> linarith

theorem coord_gap {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    pitch n ≤ |coord i - coord j| := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  unfold coord pitch
  rw [← sub_div,abs_div,abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  rcases lt_or_gt_of_ne hne with h|h
  · have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    exact le_trans (by linarith) (neg_le_abs _)
  · have hi : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
    exact le_trans (by linarith) (le_abs_self _)

theorem gap {n : ℕ} (i j : Grid n) (hne : i ≠ j) :
    pitch n ≤ dist (center i) (center j) := by
  rw [dist_eq_norm]
  by_cases h : i.1 = j.1
  · exact (coord_gap _ _ (fun he => hne (Prod.ext h he))).trans (Complex.abs_im_le_norm (center i - center j))
  · exact (coord_gap _ _ h).trans (Complex.abs_re_le_norm (center i - center j))

theorem interior_margin {n : ℕ} (i : Fin n) {x : ℝ}
    (hx : |x-coord i| ≤ pitch n/3) : x ∈ Ioo (0:ℝ) 1 := by
  have hp := pitch_pos (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  obtain ⟨ha,hb⟩ := coord_bounds i
  constructor <;> linarith

theorem inside {n : ℕ} (i : Grid n) :
    closedBall (center i) (pitch n/3) ⊆ square := by
  intro x hx
  rw [mem_closedBall,dist_eq_norm] at hx
  exact ⟨interior_margin i.1 ((Complex.abs_re_le_norm _).trans hx),
    interior_margin i.2 ((Complex.abs_im_le_norm _).trans hx)⟩

def removed (n : ℕ) (r : ℝ) : Set ℂ :=
  ⋃ i : Grid n, closedBall (center i) r

def sectionAt (n : ℕ) (r : ℝ) := square \ removed n r

theorem removed_closed (n : ℕ) (r : ℝ) : IsClosed (removed n r) :=
  isClosed_iUnion_of_finite (fun _ => isClosed_closedBall)

theorem section_open (n : ℕ) (r : ℝ) : IsOpen (sectionAt n r) :=
  square_open.sdiff (removed_closed n r)

theorem section_connected {n : ℕ} {r : ℝ} (hn : 0 < n)
    (hr : 0 < r) (hu : r < pitch n/3) : IsConnected (sectionAt n r) := by
  have hp := pitch_pos hn
  constructor
  · let z : ℂ := ⟨pitch n/8,pitch n/8⟩
    have he : pitch n ≤ 1 := by
      have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
      exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr (by simpa using h)
    have hmem : pitch n/8 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    refine ⟨z,⟨hmem,hmem⟩,?_⟩
    intro hh
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    rw [mem_closedBall,dist_eq_norm] at hi
    have lo : |pitch n/8-coord i.1| ≤ r := (Complex.abs_re_le_norm _).trans hi
    linarith only [(coord_bounds i.1).1,(abs_le.mp lo).1,hu,hp]
  · have rank : 1 < Module.rank ℝ ℂ :=
      Module.one_lt_rank_of_one_lt_finrank (by simp)
    have h := Holes.connected_cut rank square_conn hr.le hu Finset.univ
      (center (n := n)) (fun i _ => inside i) (fun i _ j _ hij =>
        lt_of_lt_of_le (by linarith) (gap i j hij))
    simpa [Holes.cut,sectionAt,removed] using h

theorem square_finite : volume square ≠ ⊤ :=
  measure_ne_top_of_subset square_subset (measure_closedBall_lt_top.ne)

theorem area_bound (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (removed n r) ≤ ((n:ℝ) * r)^2 * Real.pi := by
  have h := measureReal_biUnion_finset_le (μ := volume) (Finset.univ : Finset (Grid n))
    (fun i => closedBall (center i) r)
  simpa [removed,Grid,Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hr,Fintype.card_prod,mul_pow,pow_two,mul_assoc,mul_left_comm,mul_comm] using h

theorem area_convergence {N : ℕ → ℕ} {r : ℕ → ℝ}
    (hn : ∀ k, 0 < r k) (hu : ∀ k, r k < pitch (N k)/3)
    (h : Tendsto (fun k => (N k:ℝ) * r k) atTop (𝓝 0)) :
    Tendsto (fun k => volume.real (sectionAt (N k) (r k))) atTop (𝓝 (volume.real square)) := by
  have hv : Tendsto (fun k => volume.real (removed (N k) (r k))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg)
      (fun k => area_bound (N k) (hn k).le) ?_
    simpa using (h.pow 2).mul_const Real.pi
  have hlim := (tendsto_const_nhds (x := volume.real square)).sub hv
  rw [sub_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun k => ?_)
  have hs : removed (N k) (r k) ⊆ square :=
    iUnion_subset fun i => (closedBall_subset_closedBall (hu k).le).trans (inside i)
  exact (measureReal_sdiff hs (removed_closed _ _).measurableSet square_finite).symm

end Thermoviscous.SquareCell
