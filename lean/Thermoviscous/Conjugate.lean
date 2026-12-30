-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.CellEnergy
public import Thermoviscous.UniformWindow

@[expose] public section
noncomputable section
namespace Thermoviscous.CellEnergy
open Real Filter Topology

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C : E → E} {f g U V : E} {u v ω τ χ c r : ℝ}

theorem cross_bound (f g : E) :
    ⟪f,g⟫^2 ≤ ((1+‖g‖^2)-1)*‖f‖^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm f g) 2
  rw [sq_abs,mul_pow] at h
  linarith only [h]

def gap (g : E) (x l : ℝ) := (1-(1-l)*‖g‖/2)*(1-x^2)

private theorem inputs (h : Response C f g U V u v ω τ) (hn : ‖f‖^2 = 4*χ^2*c^2*r) :
    ⟪f,g⟫^2 ≤ (1+‖g‖^2-1)*(4*χ^2*c^2*r) ∧
    (1-(ω*τ)^2)*1*Cryogenic.dissipation (1+‖g‖^2) u v ⟪f,g⟫ (4*χ^2*c^2*r) ≤
      diss U V u v ∧
    |drive g U V u v χ-2*χ*1*u| ≤ ‖g‖/2*diss U V u v := by
  rw [← hn,mul_one,mul_one]
  exact ⟨cross_bound f g, dynamic h, fluctuation g U V u v χ⟩

/-- Theorem 7.1(3) in the bare pressure-power units, including shear.
Since u,v are arbitrary, the estimate applies at a maximum as well. -/
theorem power (h : Response C f g U V u v ω τ) (hn : ‖f‖^2 = 4*χ^2*c^2*r)
    (hx : ω*τ < 1) (he : ‖g‖ < 2)
    (hs : 0 ≤ 1/gap g (ω*τ) 0 - 4*gap g (ω*τ) 0*c^2*r) :
    drive g U V u v χ - diss U V u v ≤
      χ^2*(1/gap g (ω*τ) 0 - 4*gap g (ω*τ) 0*c^2*r) := by
  obtain ⟨h₁,h₂,h₃⟩ := inputs h hn
  simp only [gap,sub_zero,one_mul] at hs ⊢
  simpa only [mul_one] using Cryogenic.collapse
    (show 1 ≤ 1+‖g‖^2 by nlinarith [sq_nonneg ‖g‖]) one_pos
    (mul_pos h.frequency h.time_pos).le hx he h₁ h₂ h₃ hs

theorem conduction (h : Response C f g U V u v ω τ) (hn : ‖f‖^2 = 4*χ^2*c^2*r)
    (hx : ω*τ < 1) (he : ‖g‖ < 2) (l H R xr Dₜ θ : ℝ)
    (hl : 0 < l) (hl1 : l < 1) (hχ : 0 < χ) (hr : H*(1+R) ≤ r)
    (hxr : 0 < xr) (hθ : 4*H*θ = xr*Dₜ)
    (hcond : l*Dₜ ≤ (1-l)*drive g U V u v χ - diss U V u v)
    (hs : 0 ≤ (1-l)^2/gap g (ω*τ) l - 4*gap g (ω*τ) l*c^2*(H*(1+R))) :
    H*θ/χ^2 ≤ xr/(4*l)*((1-l)^2/gap g (ω*τ) l - 4*gap g (ω*τ) l*c^2*(H*(1+R))) := by
  obtain ⟨h₁,h₂,h₃⟩ := inputs h hn
  exact Cryogenic.conduction (show 1 ≤ 1+‖g‖^2 by nlinarith [sq_nonneg ‖g‖])
    one_pos (mul_pos h.frequency h.time_pos).le hx (norm_nonneg _) he hl hl1
    hχ hr hxr h₁ h₂ h₃ (by simpa only [mul_one] using hθ) hcond hs

/-- In the finite error window the positive power ceiling is at most
8/3 times the bare pressure scale multiplied by the squared capacity fraction. -/
theorem uniform_power (h : Response C f g U V u v ω τ) (hn : ‖f‖^2 = 4*χ^2*c^2*r)
    (hr : 0 ≤ r) (hx : ω*τ ≤ 1/2) (he : ‖g‖ ≤ 1)
    (hs : 0 ≤ 1/gap g (ω*τ) 0 - 4*gap g (ω*τ) 0*c^2*r) :
    drive g U V u v χ - diss U V u v ≤ χ^2*(8/3) := by
  have hx0 := mul_pos h.frequency h.time_pos
  have hz : 3/8 ≤ gap g (ω*τ) 0 := by
    simp only [gap,sub_zero,one_mul]
    have hmul := mul_le_mul (show 1/2 ≤ 1-‖g‖/2 by linarith)
      (show 3/4 ≤ 1-(ω*τ)^2 by nlinarith) (by norm_num) (by linarith)
    linarith only [hmul]
  have hpos : 0 < gap g (ω*τ) 0 := by linarith
  refine (power h hn (by linarith) (by linarith) hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg χ)
  exact (sub_le_self _ (by positivity)).trans ((div_le_iff₀ hpos).2 (by linarith))

/-- Orthogonal drift in the truncated periodic-gradient ansatz can
only lower the work at a fixed drive. -/
theorem drift (micro steady : E) (q t : ℝ) (ho : ⟪micro,steady⟫ = 0) :
    ‖micro-t • steady‖^2 = ‖micro‖^2+t^2*‖steady‖^2 ∧
    q-‖micro-t • steady‖^2 ≤ q-‖micro‖^2 := by
  have h : ‖micro-t • steady‖^2 = ‖micro‖^2+t^2*‖steady‖^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,ho,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  exact ⟨h,by rw [h]; linarith only [mul_nonneg (sq_nonneg t) (sq_nonneg ‖steady‖)]⟩

end Thermoviscous.CellEnergy
