-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.FixedCell
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section
noncomputable section
namespace Thermoviscous.PhysicalExchange
open MeasureTheory Harmonic
open scoped ENNReal

local instance sixTwo : ENNReal.HolderTriple 6 2 (3/2) := by
  constructor
  have hn : (3/2:ℝ≥0∞) ≠ 0 := (ENNReal.div_pos (by norm_num) (by finiteness)).ne'
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_inv,ENNReal.toReal_div]

local instance threeHalvesThree : ENNReal.HolderTriple (3/2) 3 1 := by
  constructor
  have hn : (3/2:ℝ≥0∞) ≠ 0 := (ENNReal.div_pos (by norm_num) (by finiteness)).ne'
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_inv,ENNReal.toReal_div]

local instance exp_ge : Fact (1 ≤ (3/2 : ℝ≥0∞)) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by finiteness))]; norm_num⟩

local instance exp_three : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A single component of the normalized advective density. -/
def component (w : Lp ℂ 6 μ) (b : Lp ℂ 2 μ) : Lp ℂ (3/2) μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holder (3/2) w b

theorem component_eq (w : Lp ℂ 6 μ) (b : Lp ℂ 2 μ) :
    component w b =ᵐ[μ] fun x => w x * b x :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder w b

def tested (w : Lp ℂ 6 μ) (b : Lp ℂ 2 μ) : StrongDual ℂ (Lp ℂ 3 μ) :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ (3/2) 3 (component w b)

theorem tested_eq (w : Lp ℂ 6 μ) (b : Lp ℂ 2 μ) (t : Lp ℂ 3 μ) :
    tested w b t = ∫ x, w x * b x * t x ∂μ := by
  unfold tested
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [component_eq w b] with x hx
  change component w b x * t x = _
  rw [hx]

variable {P : Parameters} {V G M : Type*}
variable [AddCommGroup V] [Module ℂ V]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- Step 1 of Theorem 7.1. The Sobolev inputs are the three L⁶
Darcy components w and the continuous embedding T of centred
temperatures into L³ on the finite fluid volume. The L² directions b
include the imposed field, the corrector gradient and the common
normalization. The last three identities are the integrals defining
the two phase means and advection in that same gauge. -/
theorem physical_pair (A : Cell P V G M) [CompleteSpace A.grad.range]
    (w : Fin 3 → Lp ℂ 6 μ) (b : Fin 3 → Lp ℂ 2 μ)
    (T : A.grad.range →L[ℂ] Lp ℂ 3 μ)
    (f s : StrongDual ℂ A.grad.range) (mean : V → ℂ)
    (hf : ∀ v, f (A.grad.rangeRestrict v) = A.fluid v - mean v)
    (hs : ∀ v, s (A.grad.rangeRestrict v) = A.solid v - mean v)
    (ha : ∀ v, A.adv v - mean v =
      ∑ i, ∫ x, w i x * b i x * T (A.grad.rangeRestrict v) x ∂μ) :
    Nonempty (PoissonPair A) := by
  let L : StrongDual ℂ A.grad.range :=
    ∑ i, (tested (w i) (b i)).comp T
  have hi (v : V) : L (A.grad.rangeRestrict v) = A.adv v - mean v := by
    unfold L
    rw [ha]
    simp only [Fin.sum_univ_three]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (tested_eq (w 0) (b 0) (T (A.grad.rangeRestrict v)))
        (tested_eq (w 1) (b 1) (T (A.grad.rangeRestrict v))))
      (tested_eq (w 2) (b 2) (T (A.grad.rangeRestrict v)))
  refine poisson_pair A (f-s) (f-L) ?_ ?_
  · intro v
    change f _ - s _ = _
    rw [hf,hs]
    ring
  · intro v
    change f _ - L _ = _
    rw [hf,hi,Cell.shearLoad]
    ring

end Thermoviscous.PhysicalExchange
