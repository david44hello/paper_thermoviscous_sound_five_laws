-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Gram
public import Thermoviscous.HarmonicBound
public import Thermoviscous.Cryogenic

@[expose] public section
noncomputable section
namespace Thermoviscous.CellEnergy
open Real Filter Topology

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dimensionless harmonic cell equations in the Dirichlet energy metric.
Velocity is scaled by the bare Darcy pressure amplitude. The two
temperature components use the square root of the same power unit.
f is the pressure load and g the advective load. The operator C is
the capacity form represented in the energy metric. -/
structure Response (C : E → E) (f g U V : E) (u v ω τ : ℝ) : Prop where
  frequency : 0 < ω
  time_pos : 0 < τ
  symmetric : ∀ x y, ⟪x,C y⟫ = ⟪C x,y⟫
  capacity : ∀ x, ‖C x‖ ≤ τ*‖x‖
  real_eq : (-u) • g = U - ω • C V
  imag_eq : f - v • g = V + ω • C U

def diss (U V : E) (u v : ℝ) := (u^2+v^2)+(‖U‖^2+‖V‖^2)

def drive (g U V : E) (u v χ : ℝ) := 2*χ*u - (u*⟪g,U⟫+v*⟪g,V⟫)

def static (f g : E) (u v : ℝ) :=
  (1+‖g‖^2)*(u^2+v^2)-2*⟪f,g⟫*v+‖f‖^2

theorem static_identity (f g : E) (u v : ℝ) :
    static f g u v = diss ((-u) • g) (f-v • g) u v := by
  unfold static diss
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  ring

variable {C : E → E} {f g U V : E} {u v ω τ : ℝ}

theorem dynamic (h : Response C f g U V u v ω τ) :
    (1-(ω*τ)^2)*static f g u v ≤ diss U V u v := by
  have hs := (HarmonicBound.pythagoras C ω τ _ _ _ _ h.frequency h.time_pos
    h.symmetric h.capacity h.real_eq h.imag_eq).2
  rw [static_identity]
  unfold diss
  linarith only [hs, mul_nonneg (sq_nonneg (ω*τ)) (add_nonneg (sq_nonneg u) (sq_nonneg v))]

theorem fluctuation (g U V : E) (u v χ : ℝ) :
    |drive g U V u v χ - 2*χ*u| ≤ ‖g‖/2*diss U V u v := by
  rw [drive,sub_right_comm,sub_self,zero_sub,abs_neg]
  refine (HarmonicBound.fluctuation g U V u v).trans ?_
  have h₁ := Real.sq_sqrt (show 0 ≤ u^2+v^2 by positivity)
  have h₂ := Real.sq_sqrt (show 0 ≤ ‖U‖^2+‖V‖^2 by positivity)
  have hm : 2*√(u^2+v^2)*√(‖U‖^2+‖V‖^2) ≤ diss U V u v := by
    unfold diss
    nlinarith only [h₁,h₂,sq_nonneg (√(u^2+v^2)-√(‖U‖^2+‖V‖^2))]
  linarith only [mul_le_mul_of_nonneg_left hm (norm_nonneg g)]

def penalty (a x e : ℝ) := (1-x^2)*a/(1+(1-x^2)*a*e/2)

/-- The same estimate applies to the isothermal cell (χ = 1) and
to an exchange cell with positive solid heat capacity fraction χ. -/
theorem bound (h : Response C f g U V u v ω τ) (χ a : ℝ)
    (hχ : 0 < χ) (ha : 0 < a) (hn : ‖f‖ = χ*a) (hx : ω*τ < 1) :
    penalty a (ω*τ) ‖g‖ * |drive g U V u v χ| ≤ diss U V u v := by
  have hs : a*|2*χ*u| ≤ static f g u v := by
    have hh := Gram.eliminate_shear f g 1 u v 1 one_pos
    rw [one_mul, Real.sqrt_sq (norm_nonneg f),hn,one_mul] at hh
    unfold static
    rw [abs_mul,abs_of_pos (show 0 < 2*χ by positivity)]
    rw [hn]
    linarith only [hh]
  exact Gram.drive_error _ _ _ _ _ _ _ (mul_pos h.frequency h.time_pos).le hx
    (norm_nonneg _) ha hs (dynamic h) (fluctuation _ _ _ _ _ _)

/-- Explicit relative error from the rational finite-frequency penalty. -/
theorem penalty_window {a x e : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hu : x < 1)
    (he : 0 ≤ e) :
    0 < penalty a x e ∧ a*(1-(x^2+a*e/2)) ≤ penalty a x e ∧ penalty a x e ≤ a := by
  have h : 0 < 1-x^2 := by nlinarith
  let b := (1-x^2)*a*e/2
  have hb : 0 ≤ b := by unfold b; positivity
  have hu' : b ≤ a*e/2 := by
    unfold b
    linarith only [mul_nonneg (sq_nonneg x) (mul_nonneg ha.le he)]
  change 0 < (1-x^2)*a/(1+b) ∧ _ ≤ (1-x^2)*a/(1+b) ∧ (1-x^2)*a/(1+b) ≤ a
  refine ⟨by positivity,(le_div_iff₀ (by positivity)).mpr ?_,(div_le_iff₀ (by positivity)).mpr ?_⟩
  · have hle : a*(1-(x^2+a*e/2)) ≤ a := by
      nlinarith [mul_nonneg ha.le (add_nonneg (sq_nonneg x) (show 0 ≤ a*e/2 by positivity))]
    linarith only [mul_le_mul_of_nonneg_right hle hb, mul_le_mul_of_nonneg_left hu' ha.le]
  · linarith only [mul_nonneg ha.le hb,mul_nonneg ha.le (sq_nonneg x)]

theorem consequences (Q D a : ℝ) (ha : 0 < a) (hl : a*|Q| ≤ D) :
    (0 < Q-D → 0 < Q ∧ a < 1 ∧ (Q-D)/Q ≤ 1-a) ∧
    (Q < 0 → (-Q)/(D-Q) ≤ 1/(1+a)) := by
  have hd : 0 ≤ D := (mul_nonneg ha.le (abs_nonneg Q)).trans hl
  constructor
  · intro h
    have hp : 0 < Q := by linarith
    rw [abs_of_pos hp] at hl
    exact ⟨hp,lt_of_mul_lt_mul_right (by linarith : a*Q < 1*Q) hp.le,
      (div_le_iff₀ hp).2 (by linarith)⟩
  · intro h
    rw [abs_of_neg h] at hl
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith

/-- Theorem 4.6 in pressure-normalized isothermal Darcy coordinates.
The attenuation factor tends to 2c√(kt/k) as x and ‖g‖ vanish. -/
theorem regenerator (h : Response C f g U V u v ω τ)
    (c k kt : ℝ) (hc : 0 < c) (hk : 0 < k) (hkt : k ≤ kt)
    (hn : ‖f‖ = 2*c*√(kt/k)) (hx : ω*τ < 1) :
    let Q := drive g U V u v 1
    let D := diss U V u v
    let a := 2*c*√(kt/k)
    let b := penalty a (ω*τ) ‖g‖
    b*|Q| ≤ D ∧ a*(1-((ω*τ)^2+a*‖g‖/2)) ≤ b ∧
    (0 < Q-D → 0 < Q ∧ b < 1 ∧ (Q-D)/Q ≤ 1-b) ∧
    (Q < 0 → (-Q)/(D-Q) ≤ 1/(1+b)) := by
  intro Q D a b
  have hkt' := hk.trans_le hkt
  have ha : 0 < a := by unfold a; positivity
  have hb := bound h 1 a one_pos ha (by rw [one_mul]; exact hn) hx
  have hw := penalty_window ha (mul_pos h.frequency h.time_pos).le hx (norm_nonneg g)
  exact ⟨hb, hw.2.1, consequences Q D b hw.1 hb⟩

end Thermoviscous.CellEnergy
