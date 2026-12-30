-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.Energy
open Real Filter Topology

open MeasureTheory
open scoped ComplexConjugate

/-- Real pairing in the positive-frequency convention. -/
def pair (a b : ℂ) := (conj a * b).re

/-- Temperature is represented by θ = T₁/T₀. Here H is the heat
capacity density times T₀ and a is velocity dotted with ∇log T₀.
Extend p,a by zero into the solid. -/
def source (ω H : ℝ) (p θ a : ℂ) :=
  Complex.I * (ω : ℂ) * ((H:ℂ)*θ - p) + (H:ℂ)*a

def dilatation (ω p₀ : ℝ) (p θ a : ℂ) :=
  a - Complex.I * (ω : ℂ) * (p / (p₀:ℂ) - θ)

theorem pressure_split (ω p₀ H : ℝ) (p θ a : ℂ) :
    pair p (dilatation ω p₀ p θ a) =
      pair θ (source ω H p θ a) - pair ((H:ℂ)*θ-p) a := by
  simp only [pair, dilatation, source, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.conj_re,Complex.conj_im]
  ring

abbrev Grad := Fin 3 → ℂ
abbrev Vector := Fin 3 → ℝ

def heatGrad (T : ℝ) (θ : ℂ) (dT : Vector) (dθ : Grad) : Grad :=
  fun i => (T:ℂ)*dθ i + θ*(dT i:ℂ)

def dSquare (θ : ℂ) (dθ : Grad) : Vector := fun i => 2 * pair θ (dθ i)

def dot (a b : Grad) := ∑ i, pair (a i) (b i)
def dotR (a b : Vector) := ∑ i, a i * b i

theorem split_grad (T κ : ℝ) (θ : ℂ) (dT : Vector) (dθ : Grad) :
    κ * dot dθ (heatGrad T θ dT dθ) =
      κ*T * dot dθ dθ + (2:ℝ)⁻¹ * (κ * dotR dT (dSquare θ dθ)) := by
  unfold dot dotR
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pair,heatGrad,dSquare,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

theorem dissipation_nonneg (μ ζ dev div κ T : ℝ) (hμ : 0 ≤ μ)
    (hz : 0 ≤ ζ) (hk : 0 ≤ κ) (ht : 0 ≤ T) (z : Grad) :
    0 ≤ 2*μ*(dev^2+div^2/3)+(ζ-2*μ/3)*div^2 ∧ 0 ≤ κ*T*dot z z := by
  constructor
  · linarith only [mul_nonneg hμ (sq_nonneg dev),mul_nonneg hz (sq_nonneg div)]
  · refine mul_nonneg (mul_nonneg hk ht) (Finset.sum_nonneg ?_)
    intro i _
    simp only [pair, Complex.mul_re,Complex.conj_re,Complex.conj_im]
    nlinarith [sq_nonneg (z i).re,sq_nonneg (z i).im]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Theorem 3.1 in global weak form. The measure can include both phases.
The test relations encode which values and weak gradients are admissible.
Flux functionals include only the exterior boundary. A single conjugate
test spans the interface. The two Green formulas are stated for all
admissible tests. W and V denote port work and integrated viscous loss. -/
theorem balance (μ : Measure Ω) (ω p₀ W V : ℝ)
    (T κ H div₀ : Ω → ℝ) (p θ a : Ω → ℂ) (dT : Ω → Vector) (dθ : Ω → Grad)
    (thermal : (Ω → ℂ) → (Ω → Grad) → Prop)
    (steady : (Ω → ℝ) → (Ω → Vector) → Prop)
    (outer : (Ω → ℂ) → ℝ) (background : (Ω → ℝ) → ℝ)
    (hadm : thermal θ dθ)
    (hsq : steady (fun x => Complex.normSq (θ x)) (fun x => dSquare (θ x) (dθ x)))
    (hmom : 2*(W+V) = ∫ x, pair (p x) (dilatation ω p₀ (p x) (θ x) (a x)) ∂μ)
    (hheat : ∀ z dz, thermal z dz →
      (∫ x, pair (z x) (source ω (H x) (p x) (θ x) (a x)) ∂μ) =
        outer z - ∫ x, κ x * dot (dz x) (heatGrad (T x) (θ x) (dT x) (dθ x)) ∂μ)
    (hgreen : ∀ b db, steady b db →
      (∫ x, κ x * dotR (dT x) (db x) ∂μ) =
        background b - ∫ x, b x * div₀ x ∂μ)
    (hs : Integrable (fun x => pair (θ x) (source ω (H x) (p x) (θ x) (a x))) μ)
    (hq : Integrable (fun x => pair ((H x:ℂ)*θ x - p x) (a x)) μ)
    (hk : Integrable (fun x => κ x*T x * dot (dθ x) (dθ x)) μ)
    (hb : Integrable (fun x => κ x * dotR (dT x) (dSquare (θ x) (dθ x))) μ) :
    W = -(∫ x, pair ((H x:ℂ)*θ x-p x) (a x) ∂μ)/2 - V -
      (∫ x, κ x*T x * dot (dθ x) (dθ x) ∂μ)/2 +
      (outer θ/2 - background (fun x => Complex.normSq (θ x))/4) +
      (∫ x, Complex.normSq (θ x)*div₀ x ∂μ)/4 := by
  have he := hheat θ dθ hadm
  have split : (fun x => pair (p x) (dilatation ω p₀ (p x) (θ x) (a x))) =
      fun x => pair (θ x) (source ω (H x) (p x) (θ x) (a x)) -
        pair ((H x:ℂ)*θ x-p x) (a x) :=
    funext fun x => pressure_split ω p₀ (H x) (p x) (θ x) (a x)
  rw [split] at hmom
  rw [integral_sub hs hq] at hmom
  simp only [split_grad] at he
  rw [integral_add hk (hb.const_mul (2:ℝ)⁻¹),integral_const_mul,
    hgreen _ _ hsq] at he
  linarith only [hmom,he]

/-- Local interface contribution for opposing normals. The two fluxes
j and q use the same orientation on the two sides. -/
def boundary (T : ℝ) (w j : ℂ) (q : ℝ) :=
  pair w j / T / 2 - Complex.normSq w * q / T^2 / 4

theorem transmission (Tf Ts : ℝ) (w j : ℂ) (q : ℝ) :
    boundary Tf w j q + boundary Ts w (-j) (-q) =
      pair w j / 2 * (1/Tf-1/Ts) -
      Complex.normSq w * q / 4 * (1/Tf^2-1/Ts^2) := by
  simp only [boundary,pair,mul_neg,Complex.neg_re]
  ring

theorem matched (T : ℝ) (w j : ℂ) (q : ℝ) :
    boundary T w j q + boundary T w (-j) (-q) = 0 := by
  rw [transmission]; ring

end Thermoviscous.Energy
