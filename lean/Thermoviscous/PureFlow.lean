-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Limits

@[expose] public section
noncomputable section
namespace Thermoviscous.PureFlow
open Limits

/- The pressure is real. Scale the normalized velocity and the common
momentum forcing by c². The pure-phase condition is on the total
volume flow. Individual modes can have both components nonzero. -/
def gain (x u v : ℝ) := (u+x*v)/(1+x^2) - (u^2+v^2)/x
def cap (x : ℝ) := x/(4*(1+x^2))
def threshold (p : ℝ) := 4*(p+1)
def step (p : ℝ) := 1/(100*threshold p)
def gap (p : ℝ) := step p/100

theorem small {p : ℝ} (hp : 0 < p) : 0 < step p ∧ step p ≤ 1/100 := by
  have hm : 1 ≤ threshold p := by unfold threshold; linarith
  unfold step
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem gap_pos {p : ℝ} (hp : 0 < p) : 0 < gap p := div_pos (small hp).1 (by norm_num)

theorem tilted (x u v b d : ℝ) (hx : 0 < x) :
    gain x u v - (b*u+d*v) ≤
      cap x - x*(b+x*d)/(2*(1+x^2)) + x*(b^2+d^2)/4 := by
  have hh : 0 < 1+x^2 := by positivity
  have he : 4*x*(1+x^2)^2 *
      ((cap x - x*(b+x*d)/(2*(1+x^2)) + x*(b^2+d^2)/4) -
       (gain x u v - (b*u+d*v))) =
      (2*(1+x^2)*u-x+x*b*(1+x^2))^2 +
      (2*(1+x^2)*v-x^2+x*d*(1+x^2))^2 := by
    unfold gain cap
    field_simp
    ring
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_right (he.symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (by positivity : 0 < 4*x*(1+x^2)^2)

theorem basic {x : ℝ} (hx : 0 < x) (u v : ℝ) :
    gain x u v ≤ cap x ∧ cap x ≤ 1/8 := by
  refine ⟨by simpa using tilted x u v 0 0 hx, ?_⟩
  unfold cap
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (x-1)]

def near (x : ℝ) := 1/2 ≤ x ∧ x ≤ 2

theorem far {x : ℝ} (hx : 0 < x) (h : ¬ near x) (u v : ℝ) :
    gain x u v ≤ 1/10 := by
  refine (basic hx u v).1.trans ?_
  unfold cap
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have he : 0 ≤ (2*x-1)*(x-2) := by
    by_cases hb : 1/2 ≤ x
    · have : 2 < x := lt_of_not_ge (fun k => h ⟨hb,k⟩)
      exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  linarith

def phase (d b e : ℝ) := (b = d ∧ e = 0) ∨ (b = 0 ∧ e = d)

theorem near_tilt {x b e δ : ℝ} (hx : 0 < x) (hn : near x)
    (hd : 0 < δ) (hu : δ ≤ 1/100) (ht : phase δ b e) (u v : ℝ) :
    gain x u v - (b*u+e*v) ≤ 1/8 - δ/100 := by
  obtain ⟨hl,hr⟩ := hn
  have hs : b^2+e^2 = δ^2 := by
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have hm : δ/40 ≤ x*(b+x*e)/(2*(1+x^2)) := by
    rw [le_div_iff₀ (by positivity)]
    have hq : 1+x^2 ≤ 5 := by nlinarith
    have h1 : 1/4 ≤ x^2 := by nlinarith
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · nlinarith [mul_le_mul_of_nonneg_left hq hd.le,mul_le_mul_of_nonneg_left hl hd.le]
    · nlinarith [mul_le_mul_of_nonneg_left hq hd.le,mul_le_mul_of_nonneg_left h1 hd.le]
  refine (tilted x u v b e hx).trans ?_
  rw [hs]
  linarith only [(basic hx u v).2,hm,mul_le_mul_of_nonneg_right hr (sq_nonneg δ),
    mul_le_mul_of_nonneg_left hu hd.le,hd]

theorem energy {p x f g u v : ℝ} (h : MomentumEquation p x f g u v) :
    (p^2+x^2)*(u^2+v^2) = x^2*(f^2+g^2) := by
  linear_combination (p*u-x*v+x*f)*h.1 + (p*v+x*u+x*g)*h.2

theorem large {p x f g u v : ℝ} (hp : 0 < p) (hx : 0 < x)
    (h : MomentumEquation p x f g u v) (hf : threshold p ^ 2 < f^2+g^2) :
    gain x u v ≤ 1/10 := by
  by_cases hn : near x
  · obtain ⟨hl,hr⟩ := hn
    have he : p^2+x^2 ≤ x^2*threshold p^2 := by
      unfold threshold
      have hx2 : 1/4 ≤ x^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hx2 (sq_nonneg p),
        mul_nonneg hp.le (sq_nonneg x)]
    have hv : 1 ≤ u^2+v^2 := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < p^2+x^2)
      rw [mul_one,energy h]
      exact he.trans (mul_le_mul_of_nonneg_left hf.le (sq_nonneg x))
    have ha : x*(u+x*v) ≤ (1+x^2)*(u^2+v^2) := by
      linarith only [sq_nonneg u,sq_nonneg v,sq_nonneg (x*u-1),
        sq_nonneg (x*v-x),mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+x^2 by positivity)]
    refine le_trans (b := 0) ?_ (by norm_num)
    rw [gain, sub_nonpos,div_le_div_iff₀ (by positivity) hx]
    linarith
  exact far hx hn u v

theorem bounded {p x f g u v b e : ℝ} (hp : 0 < p) (hx : 0 < x)
    (h : MomentumEquation p x f g u v) (hf : f^2+g^2 ≤ threshold p^2)
    (ht : phase (step p) b e) :
    gain x u v - (b*u+e*v) ≤ 1/8-gap p := by
  obtain ⟨hd,hu⟩ := small hp
  by_cases hn : near x
  · exact near_tilt hx hn hd hu ht u v
  have hv : u^2+v^2 ≤ threshold p^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < x^2)
    linarith only [energy h,mul_le_mul_of_nonneg_left hf (sq_nonneg x),
      mul_nonneg (sq_nonneg p) (add_nonneg (sq_nonneg u) (sq_nonneg v))]
  have hm : 0 < threshold p := by unfold threshold; positivity
  have ht' : -threshold p ≤ u ∧ -threshold p ≤ v := by
    constructor <;> nlinarith [sq_nonneg u,sq_nonneg v]
  have hl : step p*(-threshold p) ≤ b*u+e*v := by
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using mul_le_mul_of_nonneg_left ht'.1 hd.le
    · simpa using mul_le_mul_of_nonneg_left ht'.2 hd.le
  have hi : step p*(-threshold p) = -(1/100) := by
    unfold step
    field_simp
  unfold gap
  linarith only [far hx hn u v,hi,hu,hl]

theorem scaled (c x u v : ℝ) (hx : 0 < x) :
    c^2*work c x u v ≤ gain x (c^2*u) (c^2*v) := by
  have hs : 0 ≤ c^2*x/(1+x^2) := by positivity
  rw [show gain x (c^2*u) (c^2*v) = c^2*work c x u v + c^2*x/(1+x^2) by
    unfold gain work
    ring]
  exact le_add_of_nonneg_right hs

/-- A uniform gap for the aggregate pure traveling or standing wave
at fixed positive Prandtl number. The nonnegative modal masses sum
to one, and every response has the same pressure gradient. -/
theorem aggregate (w x : ℕ → ℝ) (p c f g U V W : ℝ)
    (hp : 0 < p) (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i)
    (hm : HasSum w 1)
    (hU : HasSum (fun i => w i * responseRe p f g (x i)) U)
    (hV : HasSum (fun i => w i * responseIm p f g (x i)) V)
    (hW : HasSum (fun i => w i * poleWork p f g c (x i)) W)
    (hphase : U = 0 ∨ V = 0) :
    c^2*W ≤ 1/8-gap p := by
  let F := c^2*f
  let G := c^2*g
  have htilt : ∃ b e : ℝ, b*U+e*V = 0 ∧
      ∀ x u v : ℝ, 0 < x → MomentumEquation p x F G u v →
        gain x u v - (b*u+e*v) ≤ 1/8-gap p := by
    rcases le_or_gt (F^2+G^2) (threshold p ^ 2) with hf|hf
    · rcases hphase with hu|hv
      · refine ⟨step p,0,by rw [hu]; ring,fun x u v h k => ?_⟩
        exact bounded hp h k hf (Or.inl ⟨rfl,rfl⟩)
      · refine ⟨0,step p,by rw [hv]; ring,fun x u v h k => ?_⟩
        exact bounded hp h k hf (Or.inr ⟨rfl,rfl⟩)
    · refine ⟨0,0,by ring,fun x u v h k => ?_⟩
      simp only [zero_mul,zero_add,sub_zero,gap]
      linarith only [large hp h k hf,(small hp).2]
  obtain ⟨b,e,he,hb⟩ := htilt
  have hleft := (hW.mul_left (c^2)).sub
    (((hU.mul_left b).add (hV.mul_left e)).mul_left (c^2))
  rw [he,mul_zero,sub_zero] at hleft
  have hright := hm.mul_right (1/8-gap p)
  rw [one_mul] at hright
  refine hasSum_le ?_ hleft hright
  intro i
  have h := response_solves hp f g (x i)
  let u := responseRe p f g (x i)
  let v := responseIm p f g (x i)
  have hs : MomentumEquation p (x i) F G (c^2*u) (c^2*v) := by
    unfold F G u v
    constructor
    · linear_combination c^2*h.1
    · linear_combination c^2*h.2
  have hm' := hb _ _ _ (hx i) hs
  have hmode : c^2*work c (x i) u v - (b*(c^2*u)+e*(c^2*v)) ≤ 1/8-gap p := by
    linarith only [hm',scaled c _ u v (hx i)]
  rw [poleWork_eq (hx i)]
  exact le_trans (le_of_eq (by unfold u v; ring)) (mul_le_mul_of_nonneg_left hmode (hw i))

theorem pure_conduction {W Q D c p : ℝ}
    (hw : c^2*W ≤ 1/8-gap p) (hw' : 0 < W) (hq : 0 ≤ Q) (hd : 0 < D) :
    (c^2*D)*(W/(Q+D)) ≤ 1/8-gap p := by
  apply le_trans _ hw
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg c) hw'.le) hq]

end Thermoviscous.PureFlow
