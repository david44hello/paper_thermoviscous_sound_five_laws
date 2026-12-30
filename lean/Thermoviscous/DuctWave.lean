-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.GeometricBarrier
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace Thermoviscous.Geometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : H} {D : Duct e} {g p ν c : ℝ}

/-- The real two-step resolvent exists on any complete ambient space.
Coercivity uses symmetry of R, without requiring R to be invertible. -/
theorem Duct.solve [CompleteSpace H] (D : Duct e) (t : ℝ) :
    ∃ v : H, v + t^2 • D.R (D.R v) = e := by
  let T : H →L[ℝ] H := ContinuousLinearMap.id ℝ H + t^2 • D.R.comp D.R
  let B : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp T
  have hc : IsCoercive B := by
    refine ⟨1,one_pos,fun x => ?_⟩
    change 1 * ‖x‖ * ‖x‖ ≤ inner ℝ (x + t^2 • D.R (D.R x)) x
    rw [inner_add_left,real_inner_smul_left,D.symmetric (D.R x) x,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,one_mul,← pow_two]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨v,hv⟩ := hc.continuousLinearEquivOfBilin.surjective e
  refine ⟨v,?_⟩
  exact (hc.unique_continuousLinearEquivOfBilin (v := v) (fun _ => rfl)).trans hv

def Duct.stateResponse [CompleteSpace H] (D : Duct e) : Response D where
  state t := (D.solve t).choose
  equation t := (D.solve t).choose_spec

theorem DirichletBasis.response_signs (S : DirichletBasis D) (U : Response D)
    {t : ℝ} (ht : 0 < t) :
    0 < U.drop t ∧ 0 < U.loss t ∧ U.drop t < 1 := by
  let d := S.data U
  obtain ⟨ha,hb,hc,_⟩ := Prism.normalized ht d.mass d.weights d.positive (d.spectrum _ ht)
  exact ⟨mul_pos (pow_pos ht 2) ha,mul_pos ht hb,sub_pos.mp hc⟩

private theorem positive_root (q : ℝ) (Y X B C : ℝ)
    (hq : 0 < q) (hy : 0 < Y) (_hx : 0 < X) (hb : 0 < B) (_hc : 0 < C) :
    ∃ k : ℂ, 0 < k.re ∧ k^2 * (⟨Y,X⟩:ℂ) = (⟨q,0⟩:ℂ) * ⟨B,-C⟩ := by
  have hn : (⟨Y,X⟩:ℂ) ≠ 0 := fun h => hy.ne' (congrArg Complex.re h)
  obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq
    (((⟨q,0⟩:ℂ) * ⟨B,-C⟩) / ⟨Y,X⟩) (show 0 < 2 by decide)
  have he := (eq_div_iff hn).mp hk
  have hne : k.re ≠ 0 := by
    intro hz
    have h := congrArg Complex.re he
    simp only [sq,Complex.mul_re,Complex.mul_im,hz,zero_mul,mul_zero,
      add_zero,sub_zero,zero_sub,neg_mul] at h
    nlinarith only [h,mul_pos hq hb,mul_nonneg (sq_nonneg k.im) hy.le]
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨-k,by simpa using h,by rw [neg_sq,he]⟩
  · exact ⟨k,h,he⟩

/-- The physical branch exists for every positive frequency. Its values
at nonpositive frequencies are immaterial to the dispersion model. -/
theorem DirichletBasis.realize (S : DirichletBasis D) (U : Response D)
    (hg : 1 < g) (hp : 0 < p) (hν : 0 < ν) (hc : 0 < c) :
    ∃ W : Wave D g p ν c, W.response = U := by
  have aux (ω : ℝ) (hw : 0 < ω) :
      ∃ k : ℂ, 0 < k.re ∧
      k^2 * (⟨U.drop (ω/ν),U.loss (ω/ν)⟩:ℂ) =
      (⟨(ω/c)^2,0⟩:ℂ) *
      ⟨g-(g-1)*U.drop (p*(ω/ν)),-((g-1)*U.loss (p*(ω/ν)))⟩ := by
    have hy := div_pos hw hν
    have hv := S.response_signs U hy
    have ht := S.response_signs U (mul_pos hp hy)
    exact positive_root _ _ _ _ _ (by positivity) hv.1 hv.2.1
      (by nlinarith only [mul_pos (sub_pos.mpr hg) (sub_pos.mpr ht.2.2)])
      (mul_pos (sub_pos.mpr hg) ht.2.1)
  choose k hr he using aux
  refine ⟨⟨U,fun ω => if h : 0 < ω then k ω h else 0,?_,?_⟩,rfl⟩
  · intro ω hw
    simpa only [dite_eq_left hw] using hr ω hw
  · intro ω hw
    simpa only [dite_eq_left hw] using he ω hw

theorem DirichletBasis.wave [CompleteSpace H] (S : DirichletBasis D)
    (hg : 1 < g) (hp : 0 < p) (hν : 0 < ν) (hc : 0 < c) :
    Nonempty (Wave D g p ν c) :=
  ⟨(S.realize D.stateResponse hg hp hν hc).choose⟩

end Thermoviscous.Geometry
