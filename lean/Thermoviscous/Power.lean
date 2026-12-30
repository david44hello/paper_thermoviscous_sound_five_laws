-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Modes
public import Thermoviscous.Envelope

@[expose] public section
noncomputable section
namespace Thermoviscous.Power
open Real Filter Topology

open Modes

/-- The entropy equation (1+ix)θ = ix a - x(u+iv), in the real
Dirichlet basis. The pressure projection a can vanish. -/
def projected (x a u v R J : ℝ) : Prop :=
  R - x*J = -x*u ∧ J+x*R = x*(a-v)

def objective (l c x a u v R J : ℝ) :=
  (1-l)*(a*u - R*u - J*v) - (R^2+J^2)/x - c^2*(u^2+v^2)/x

theorem reduce (l c x a u v R J : ℝ) (hx : 0 < x)
    (h : projected x a u v R J) :
    objective l c x a u v R J =
      ((1-l)*a*u + (1+l)*a*x*v - x*a^2 - l*x*(u^2+v^2))/(1+x^2)
      - c^2*(u^2+v^2)/x := by
  obtain ⟨hr,hi⟩ := h
  have h1 : (1+x^2)*R = x^2*(a-v)-x*u := by linear_combination hr + x*hi
  have h2 : (1+x^2)*J = x*(a-v)+x^2*u := by linear_combination hi - x*hr
  have h3 : (1+x^2)*(R^2+J^2) = x^2*(u^2+(a-v)^2) := by
    linear_combination (R-x*J-x*u)*hr + (J+x*R+x*(a-v))*hi
  unfold objective
  field_simp
  linear_combination x*u*(l-1)*h1 + x*v*(l-1)*h2 - h3

theorem mode_le (l c x a u v R J : ℝ) (hl : 0 ≤ l) (hc : 0 < c) (hx : 0 < x)
    (h : projected x a u v R J) :
    objective l c x a u v R J ≤ a^2*optimum c l x := by
  rw [reduce _ _ _ _ _ _ _ _ hx h]
  by_cases ha : a = 0
  · rw [ha]
    simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero,zero_sub]
    exact sub_nonpos.mpr (le_trans (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity)) (by positivity))
  have bound := (exact_max c l x hc hl hx).2 ⟨(u/a,v/a),rfl⟩
  calc
    _ = a^2 * (work c x (u/a) (v/a) - l * drive x (u/a) (v/a)) := by
      unfold work drive
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (sq_nonneg a)

/-- Normalized Dirichlet expansion. Energies are per unit fluid volume
and divided by the common acoustic pressure scale. The real coefficients
have unit sum of squares by Parseval. -/
structure Spectrum (c l total : ℝ) where
  x : ℕ → ℝ
  a : ℕ → ℝ
  u : ℕ → ℝ
  v : ℕ → ℝ
  R : ℕ → ℝ
  J : ℕ → ℝ
  hx : ∀ i, 0 < x i
  entropy : ∀ i, projected (x i) (a i) (u i) (v i) (R i) (J i)
  parseval : HasSum (fun i => (a i)^2) 1
  sum : HasSum (fun i => objective l c (x i) (a i) (u i) (v i) (R i) (J i)) total

theorem sum_bound {l c total : ℝ} (p : Spectrum c l total)
    (hl : 0 ≤ l) (hc : 0 < c) (hu : 2*c < 1-l) :
    total ≤ ((1-l)^2-4*c^2)/(8*c*√(c^2+l)) := by
  let M := ((1-l)^2-4*c^2)/(8*c*√(c^2+l))
  have h := p.parseval.mul_right M
  rw [one_mul] at h
  refine hasSum_le ?_ p.sum h
  intro i
  exact (mode_le _ _ _ _ _ _ _ _ hl hc (p.hx i) (p.entropy i)).trans
    (mul_le_mul_of_nonneg_left (best_frequency c l _ hc hl (p.hx i) hu).1 (sq_nonneg _))

theorem coupling {l c total : ℝ} (p : Spectrum c l total)
    (hl : 0 ≤ l) (hl1 : l < 1) (hc : 0 < c) (ht : 0 < total) : 2*c < 1-l := by
  by_contra! hh
  have hz : (1-l)^2-4*c^2 ≤ 0 := by nlinarith
  have he : total ≤ 0 := by
    refine hasSum_le ?_ p.sum hasSum_zero
    intro i
    refine (mode_le _ _ _ _ _ _ _ _ hl hc (p.hx i) (p.entropy i)).trans ?_
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    have hx := p.hx i
    unfold optimum
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx.le hz)
      (by positivity)
  exact ht.not_ge he

/-- Theorem 4.1. The work density W may be smaller than the projected
objective by transverse and compressional losses. -/
theorem relaxed_power {c total W γ ω pressure p₀ : ℝ}
    (spec : Spectrum c 0 total) (hg : 1 < γ) (hω : 0 < ω) (hp : 0 < p₀)
    (hc : 0 < c) (hu : c < 1/2)
    (hW : W ≤ (γ-1)/(2*γ*p₀)*ω*pressure^2 * total) :
    W ≤ (γ-1)/(16*γ) * (ω*pressure^2/p₀) * ((1-4*c^2)/c^2) := by
  have hg1 : 0 < γ-1 := by linarith
  have bound := sum_bound spec le_rfl hc (by linarith)
  rw [add_zero, Real.sqrt_sq hc.le] at bound
  refine hW.trans ((mul_le_mul_of_nonneg_left bound (by positivity)).trans ?_)
  apply le_of_eq
  field_simp
  ring

/-- Theorem 5.1(1). D is the positive conduction dissipation in the
same units. The efficiency constraint implies l D ≤ total. -/
theorem axial_envelope {c l total D : ℝ} (spec : Spectrum c l total)
    (hc : 0 < c) (hl : 0 < l) (hl1 : l < 1) (hd : 0 < D) (he : l*D ≤ total) :
    2*c < 1-l ∧ c^2*D ≤ Envelope.value l (Envelope.rad l) := by
  have h := coupling spec hl.le hl1 hc ((mul_pos hl hd).trans_le he)
  refine ⟨h, le_trans ?_ (Envelope.global_max l c hl hl1 hc h).1⟩
  have bound := he.trans (sum_bound spec hl.le hc h)
  calc
    _ ≤ c^2 * ((((1-l)^2-4*c^2)/(8*c*√(c^2+l))) / l) := by
      gcongr
      exact (le_div_iff₀ hl).mpr (by rw [mul_comm]; exact bound)
    _ = _ := by unfold Envelope.value; field_simp


/-- Substitution of the ideal gas and Prandtl relations in the
conduction figure of merit. The gradient magnitude g disappears. -/
theorem gradient_invariant (γ ρ cs cp M ν ω k ke g : ℝ)
    (hγ : 1 < γ) (hr : 0 < ρ) (hs : 0 < cs) (hp : 0 < cp)
    (hm : 0 < M) (hw : 0 < ω) (hk : 0 < k) (hg : 0 < g) :
    let T := cs^2/((γ-1)*cp)
    let p₀ := ρ*cs^2/γ
    let pressure := M*ρ*cs^2
    let pr := ρ*ν*cp/k
    let couplingSq := (γ-1)*pr*ω^2/(cs^2*g^2)
    couplingSq * (ke*T*g^2) / ((γ-1)/(2*γ*p₀)*ω*pressure^2) =
      2/((γ-1)*M^2)*(ke/k)*(ω*ν/cs^2) := by
  have : 0 < γ-1 := by linarith
  dsimp only
  field_simp

/-- The maximum at unit relaxation in the single-mode class. -/
theorem one_mode_peak (c : ℝ) (hc : 0 < c) :
    IsGreatest (Set.range fun p : ℝ × ℝ => work c 1 p.1 p.2)
      ((1-4*c^2)/(8*c^2)) := by
  have h := exact_max c 0 1 hc le_rfl (by norm_num)
  have he : optimum c 0 1 = (1-4*c^2)/(8*c^2) := by
    unfold optimum
    ring
  simpa only [zero_mul,sub_zero,he] using h

end Thermoviscous.Power
