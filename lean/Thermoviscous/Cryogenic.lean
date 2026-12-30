-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Cryogenic
open Real Filter Topology

/-- Normalization by the bare Darcy pressure scale. The shear increases
the velocity coefficient from 1 to m. Its cross term B is retained. -/
def dissipation (m u v B L : ℝ) := m*(u^2+v^2) - 2*B*v + L

theorem shear_min (m u v B L : ℝ) (hg : B^2 ≤ (m-1)*L) :
    (m*u)^2+L ≤ m*dissipation m u v B L := by
  unfold dissipation
  linarith only [hg, sq_nonneg (m*v-B)]

/-- A weighted objective, allowing the same optimization at weight
one (power) and weight 1−λ (the conduction constraint). The sign
condition is used only after both velocity components have been eliminated. -/
theorem weighted {χ c r r₀ P m B u v a e z Q D : ℝ}
    (hm : 1 ≤ m) (hp : 0 < P) (he : 0 < e) (hz : 0 < z)
    (hg : B^2 ≤ (m-1)*(4*χ^2*c^2*r))
    (hd : z*P*dissipation m u v B (4*χ^2*c^2*r) ≤ D)
    (hq : Q ≤ 2*a*χ*P*u + (1-e)*D)
    (hr : r₀ ≤ r)
    (hsign : 0 ≤ a^2/(e*z) - 4*(e*z)*c^2*r₀) :
    Q-D ≤ χ^2*P*(a^2/(e*z) - 4*(e*z)*c^2*r₀) := by
  have hm0 : 0 < m := by linarith
  have hz' := mul_pos he hz
  have hD : z*P*((m*u)^2 + 4*χ^2*c^2*r) ≤ m*D := by
    have h := mul_le_mul_of_nonneg_left (shear_min m u v B _ hg) (mul_pos hz hp).le
    linarith only [h,mul_le_mul_of_nonneg_left hd hm0.le]
  have hQ : m*(Q-D) ≤ 2*a*χ*P*(m*u) - (e*z)*P*((m*u)^2+4*χ^2*c^2*r) := by
    linarith only [mul_le_mul_of_nonneg_left hD he.le, mul_le_mul_of_nonneg_left hq hm0.le]
  have hbound : m*(Q-D) ≤ χ^2*P*(a^2/(e*z) - 4*(e*z)*c^2*r) := by
    refine hQ.trans ?_
    apply le_of_mul_le_mul_left _ hz'
    rw [mul_left_comm (e*z) (χ^2*P), mul_sub (e*z) (a^2/(e*z)), mul_div_cancel₀ _ hz'.ne']
    linarith only [mul_nonneg hp.le (sq_nonneg (e*z*(m*u)-a*χ))]
  apply le_of_mul_le_mul_left _ hm0
  have hrr := mul_le_mul_of_nonneg_left hr (show 0 ≤ 4*(e*z)*c^2 by positivity)
  have h' := hbound.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hrr (a^2/(e*z)))
    (show 0 ≤ χ^2*P by positivity))
  exact h'.trans (le_mul_of_one_le_left (mul_nonneg (by positivity) hsign) hm)

/-- Theorem 7.1(3), power part. The normalized quasi-static pressure
term is 4χ²c²r, r = (k₀′/k₀)(R_eff/R_f). -/
theorem collapse {χ c r P m B u v x ε Q D : ℝ}
    (hm : 1 ≤ m) (hp : 0 < P) (hx : 0 ≤ x) (hxu : x < 1) (hε : ε < 2)
    (hg : B^2 ≤ (m-1)*(4*χ^2*c^2*r))
    (hd : (1-x^2)*P*dissipation m u v B (4*χ^2*c^2*r) ≤ D)
    (hq : |Q - 2*χ*P*u| ≤ ε/2*D)
    (hsign : 0 ≤ 1/((1-ε/2)*(1-x^2)) - 4*((1-ε/2)*(1-x^2))*c^2*r) :
    Q-D ≤ χ^2*P*(1/((1-ε/2)*(1-x^2)) - 4*((1-ε/2)*(1-x^2))*c^2*r) := by
  have hw : Q ≤ 2*1*χ*P*u+(1-(1-ε/2))*D := by
    linarith only [(abs_le.mp hq).2]
  simpa only [one_pow] using weighted hm hp (show 0 < 1-ε/2 by linarith)
    (show 0 < 1-x^2 by nlinarith) hg hd hw le_rfl (by simpa only [one_pow] using hsign)

/-- Theorem 7.1(3), conduction part. H is the permeability ratio,
Dₜ is the axial conduction loss. The equality hθ fixes the units of Θ. -/
theorem conduction {χ c r P m B u v x ε Q D l H R xr Dₜ θ : ℝ}
    (hm : 1 ≤ m) (hp : 0 < P) (hx : 0 ≤ x) (hxu : x < 1)
    (hε : 0 ≤ ε) (hεu : ε < 2) (hl : 0 < l) (hl1 : l < 1)
    (hχ : 0 < χ) (hr : H*(1+R) ≤ r) (hxr : 0 < xr)
    (hg : B^2 ≤ (m-1)*(4*χ^2*c^2*r))
    (hd : (1-x^2)*P*dissipation m u v B (4*χ^2*c^2*r) ≤ D)
    (hq : |Q - 2*χ*P*u| ≤ ε/2*D)
    (hθ : 4*P*H*θ = xr*Dₜ) (hcond : l*Dₜ ≤ (1-l)*Q - D)
    (hsign : 0 ≤ (1-l)^2/((1-(1-l)*ε/2)*(1-x^2)) -
      4*((1-(1-l)*ε/2)*(1-x^2))*c^2*(H*(1+R))) :
    H*θ/χ^2 ≤ xr/(4*l)*((1-l)^2/((1-(1-l)*ε/2)*(1-x^2)) -
      4*((1-(1-l)*ε/2)*(1-x^2))*c^2*(H*(1+R))) := by
  let e := 1-(1-l)*ε/2
  let z := 1-x^2
  have he : 0 < e := by unfold e; nlinarith
  have hz : 0 < z := by unfold z; nlinarith
  have hw : (1-l)*Q ≤ 2*(1-l)*χ*P*u+(1-e)*D := by
    unfold e
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hq).2 (sub_nonneg.mpr hl1.le)]
  have h' := hcond.trans (weighted hm hp he hz hg hd hw hr hsign)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  change _ ≤ P * (xr * ((1-l)^2/(e*z) - 4*(e*z)*c^2*(H*(1+R))) * χ^2)
  linarith only [mul_le_mul_of_nonneg_left h' hxr.le, congrArg (fun b : ℝ => l*b) hθ]

end Thermoviscous.Cryogenic
