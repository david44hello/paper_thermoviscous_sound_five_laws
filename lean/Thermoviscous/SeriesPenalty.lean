-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.PhysicalExchange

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

def Torsion.seriesRatio (T : Torsion A) :=
  permeabilityRatio P * (1+T.Rs/P.Rf)

theorem Torsion.seriesRatio_pos (T : Torsion A) : 0 < T.seriesRatio :=
  mul_pos (div_pos P.kt_pos P.k0_pos)
    (add_pos_of_pos_of_nonneg one_pos (div_nonneg T.Rs_nonneg P.Rf_pos.le))

theorem coupling_pos (d : Scaling P) : 0 < coupling P := by
  have hg := sq_pos_of_ne_zero d.gradient
  have ht := P.T0_pos
  have hk := P.kf_pos
  have hm := P.mu_pos
  have hw := P.omega_pos
  unfold coupling Parameters.invC
  positivity

def error (D : PoissonPair A) := P.xConj^2 + aEff D * D.epsilon/2

theorem series_lower (T : Torsion A) (D : PoissonPair A) (d : Scaling P)
    (hx : P.xConj < 1) :
    0 < CellEnergy.penalty (aEff D) P.xConj D.epsilon ∧
    2*coupling P*√T.seriesRatio * (1-error D) ≤
      CellEnergy.penalty (aEff D) P.xConj D.epsilon := by
  have ht := T.attenuation_le D
  have ha : 0 < aEff D := (mul_pos (mul_pos (by norm_num) (coupling_pos d))
    (sqrt_pos.mpr T.seriesRatio_pos)).trans_le ht
  obtain ⟨hp,hl,_⟩ := CellEnergy.penalty_window ha P.xConj_pos.le hx D.epsilon_nonneg
  refine ⟨hp,?_⟩
  rcases le_total (1-error D) 0 with he|he
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) (coupling_pos d).le) (sqrt_nonneg _)) he).trans hp.le
  · exact (mul_le_mul_of_nonneg_right ht he).trans hl

variable (R : RealCell A E) (D : PoissonPair A) (d : Scaling P)
include R

theorem series_engine (T : Torsion A) (B : PeriodicData A) {u : ℂ} {t : V}
    (h : A.IsHarmonic (d.p : ℂ) u t) (hx : P.xConj < 1) :
    let Q := A.drive (d.p : ℂ) u t
    let W := Q - (P.viscous u + A.thermal t)
    0 < W → 0 < Q ∧ W/Q ≤ 1 - 2*coupling P*√T.seriesRatio*(1-error D) ∧
      2*coupling P*√T.seriesRatio*(1-error D) < 1 := by
  intro Q W hw
  obtain ⟨hp,hl⟩ := series_lower T D d hx
  obtain ⟨hq,hu,he⟩ := (CellEnergy.consequences _ _ _ hp (R.joint D d B h hx)).1 hw
  exact ⟨hq,he.trans (sub_le_sub_left hl 1),hl.trans_lt hu⟩

/-- The cryogenic upper order holds independently of the sign
of the sharper finite-window bracket. A small drive remainder
suffices, without an additional relation between χ and frequency. -/
theorem uniform_envelope (B : PeriodicData A) {u : ℂ} {t : V}
    (h : A.IsHarmonic (d.p : ℂ) u t) (he : D.epsilon ≤ 1) :
    (A.drive (d.p : ℂ) u t - (P.viscous u + A.thermal t)) / P.volume ≤
      2 * P.chi^2 * d.P0 := by
  have hw := Harmonic.step_one B D h
  rw [R.work_density D d hw, mul_comm _ d.P0]
  apply mul_le_mul_of_nonneg_left _ d.P0_pos.le
  let a := u.re/d.speed
  let b := u.im/d.speed
  let U := R.U d t
  let W := R.W d t
  have hf := CellEnergy.fluctuation (R.g D d) U W a b P.chi
  rw [R.norm_g D d] at hf
  have hd : a^2 ≤ CellEnergy.diss U W a b := by
    unfold CellEnergy.diss
    linarith only [sq_nonneg b,sq_nonneg ‖U‖,sq_nonneg ‖W‖]
  have hh := mul_le_mul_of_nonneg_right he ((sq_nonneg a).trans hd)
  change CellEnergy.drive (R.g D d) U W a b P.chi - CellEnergy.diss U W a b ≤ _
  linarith only [(le_abs_self _).trans hf,hh,hd,sq_nonneg (a-2*P.chi)]

theorem gradient_floor (T : Torsion A) (B : PeriodicData A) {u : ℂ} {t : V}
    (h : A.IsHarmonic (d.p : ℂ) u t) (hx : P.xConj < 1)
    (hw : 0 < A.drive (d.p : ℂ) u t - (P.viscous u + A.thermal t))
    {cp γ : ℝ} (hcp : 0 < cp) (hγ : 1 < γ) :
    2*√(P.mu*cp/P.kf*(γ-1)*T.seriesRatio)*(1-error D) <
      √((γ-1)*cp*P.T0) / P.omega * |P.g| := by
  have hs := (series_engine R D d T B h hx hw).2.2
  have ht := P.T0_pos
  have hγ' := sub_pos.mpr hγ
  have hw' := P.omega_pos
  have hg := abs_pos.mpr d.gradient
  have hm := P.mu_pos
  have hk := P.kf_pos
  rw [coupling_eq P cp γ hcp hγ, Parameters.coupling] at hs
  rw [Real.sqrt_mul (by positivity : 0 ≤ P.mu*cp/P.kf*(γ-1))]
  field_simp at hs ⊢
  linarith only [hs]

end Thermoviscous.PhysicalExchange
