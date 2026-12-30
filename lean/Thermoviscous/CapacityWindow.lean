-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.SeriesPenalty
public import Thermoviscous.UniformWindow

@[expose] public section
noncomputable section
namespace Thermoviscous.PhysicalExchange
open Harmonic Real

variable {P : Parameters} {V G M E : Type*}
variable [AddCommGroup V] [Module ℂ V]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Cell P V G M}

def geometryFactor (P : Parameters) :=
  P.phi / (P.kt * P.gap * min 1 (P.ks/P.kf))

def windowFactor (P : Parameters) (cap : ℝ) :=
  geometryFactor P * max 1 (P.Vf/P.Vs * cap / (1-cap))

def normFactor (D : PoissonPair A) :=
  √(P.k0/P.kt)*(‖A.grad D.exchange‖+‖A.grad D.shear‖)/√P.Rf

theorem geometry_pos (P : Parameters) : 0 < geometryFactor P :=
  div_pos P.phi_pos (mul_pos (mul_pos P.kt_pos P.gap_pos)
    (lt_min one_pos (div_pos P.ks_pos P.kf_pos)))

theorem capacity_ratio (P : Parameters) :
    P.cs / P.cf = (P.Vf/P.Vs) * P.chi/(1-P.chi) := by
  have hV := P.Vf_pos
  have hS := P.Vs_pos
  have hc := P.cf_pos
  have ht := P.total_pos
  have h : 1-P.chi = P.Cf/P.total := by
    unfold Parameters.chi
    field_simp
    unfold Parameters.total
    ring
  rw [h,Parameters.chi]
  have hf := P.Cf_pos
  field_simp
  unfold Parameters.Cf Parameters.Cs
  ring

theorem xConj_scaled (P : Parameters) :
    P.xConj = geometryFactor P * UniformWindow.thermal P.xR (P.Vf/P.Vs) P.chi := by
  rw [P.xConj_formula,capacity_ratio]
  have hφ := P.phi_pos
  have ht := P.kt_pos
  unfold geometryFactor UniformWindow.thermal Parameters.xR
  field_simp

theorem capacity_cap {cap : ℝ} (hu : cap < 1) (hc : P.chi ≤ cap) :
    P.xConj ≤ windowFactor P cap * P.xR := by
  rw [xConj_scaled, windowFactor, mul_assoc, mul_comm (max 1 _)]
  apply mul_le_mul_of_nonneg_left _ (geometry_pos P).le
  apply mul_le_mul_of_nonneg_left _ P.xR_pos.le
  apply max_le_max le_rfl
  rw [div_le_div_iff₀ (sub_pos.mpr P.chi_lt_one) (sub_pos.mpr hu)]
  linarith only [mul_le_mul_of_nonneg_left hc (div_pos P.Vf_pos P.Vs_pos).le]

theorem norm_cap (D : PoissonPair A) :
    D.epsilon ≤ normFactor D * (P.xR/coupling P) := by
  have hh : ‖D.mismatch‖ ≤ ‖A.grad D.exchange‖ + ‖A.grad D.shear‖ := by
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P.chi_pos]
    exact mul_le_of_le_one_left (norm_nonneg _) P.chi_lt_one.le
  rw [PoissonPair.epsilon, Parameters.epsilonRem, coupling, div_inv_eq_mul, normFactor]
  have hz := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ P.xR*P.invC*√(P.k0/P.kt) from
      mul_nonneg (mul_nonneg P.xR_pos.le P.invC_nonneg) (sqrt_nonneg _))
  refine (div_le_div_of_nonneg_right hz (sqrt_nonneg P.Rf)).trans_eq ?_
  ring

/-- Constants A₀ and B₀ bound the geometry and static representer
factors respectively. The window depends only on those bounds and c₀,
and is uniform down to arbitrarily small positive solid capacity. -/
theorem uniform_constants {A₀ B₀ c₀ : ℝ} (ha : 0 < A₀) (hb : 0 ≤ B₀) (hc : 0 < c₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {P : Parameters} {A : Cell P V G M} (D : PoissonPair A) (cap : ℝ),
      cap < 1 → P.chi ≤ cap → windowFactor P cap ≤ A₀ → normFactor D ≤ B₀ →
      c₀ ≤ coupling P → P.xR < δ →
        P.xConj ≤ 1/2 ∧ D.epsilon ≤ 1 ∧ 3/8 ≤ gammaErr D 0 ∧
        gammaErr D 0 ≤ 1 ∧
        1-gammaErr D 0 ≤ B₀/2*(P.xR/c₀)+P.xConj^2 := by
  refine ⟨min (1/2/A₀) (c₀/(1+B₀)),by positivity,?_⟩
  intro P A D cap hu hχ hA hB hC hr
  have hx := P.xConj_pos
  have hp := P.xR_pos
  have he := D.epsilon_nonneg
  have h1 : P.xConj ≤ 1/2 := by
    refine (capacity_cap hu hχ).trans ((mul_le_mul_of_nonneg_right hA hp.le).trans ?_)
    rw [mul_comm]
    exact ((lt_div_iff₀ ha).mp (lt_min_iff.mp hr).1).le
  have h2 : D.epsilon ≤ B₀*(P.xR/c₀) := by
    refine (norm_cap D).trans ?_
    exact (mul_le_mul_of_nonneg_right hB (div_pos hp (hc.trans_le hC)).le).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hp.le hc hC) hb)
  have h3 : D.epsilon ≤ 1 := by
    refine h2.trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hc]
    linarith only [hp,(lt_div_iff₀ (by positivity : 0 < 1+B₀)).mp (lt_min_iff.mp hr).2]
  have h4 : P.xConj^2 ≤ 1/4 := by nlinarith
  refine ⟨h1,h3,?_,?_,?_⟩
  · unfold gammaErr
    linarith only [mul_le_mul (show (1:ℝ)/2 ≤ 1-(1-0)*D.epsilon/2 by linarith)
      (show (3:ℝ)/4 ≤ 1-P.xConj^2 by linarith) (by norm_num) (by linarith)]
  · unfold gammaErr
    refine (mul_le_of_le_one_left (by linarith : 0 ≤ 1-P.xConj^2)
      (by linarith : 1-(1-0)*D.epsilon/2 ≤ 1)).trans ?_
    linarith [sq_nonneg P.xConj]
  · unfold gammaErr
    linarith only [h2,mul_nonneg he (sq_nonneg P.xConj)]

end Thermoviscous.PhysicalExchange
