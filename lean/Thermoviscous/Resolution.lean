-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Thermoviscous.Resolution

/-- Parseval applied to two successive resolvent iterates gives
the frequency response of the Dirichlet modes. -/
theorem series (t b r s : ℕ → ℝ) (x area A B : ℝ)
    (ht : ∀ i, 0 < t i) (ha : 0 < area)
    (hm : HasSum (fun i => b i ^ 2) area)
    (he : ∀ i, t i * r i + x^2 * s i = b i)
    (hr : ∀ i, t i * s i = r i)
    (hA : HasSum (fun i => b i * s i) A)
    (hB : HasSum (fun i => b i * r i) B) :
    let w := fun i => (b i)^2/area
    let h := fun i => w i / ((t i)^2+x^2)
    HasSum w 1 ∧ HasSum h (A/area) ∧
    HasSum (fun i => t i * h i) (B/area) ∧
    HasSum (fun i => t i ^ 2 * h i) (1-x^2*(A/area)) := by
  intro w h
  have hw : HasSum w 1 := by
    simpa only [div_self ha.ne'] using hm.div_const area
  have hpoint (i : ℕ) : h i = b i * s i / area := by
    have he' : b i = ((t i)^2 + x^2)*s i := by
      linear_combination -(he i) - t i*(hr i)
    have hd : 0 < (t i)^2+x^2 := by have := ht i; positivity
    unfold h w
    rw [he']
    field_simp
  have hs : HasSum h (A/area) := by
    convert hA.div_const area using 1
    exact funext hpoint
  refine ⟨hw,hs,?_,?_⟩
  · convert hB.div_const area using 1
    funext i
    rw [hpoint, ← hr i]
    ring
  · convert hw.sub (hs.mul_left (x^2)) using 1
    funext i
    have hd : 0 < (t i)^2+x^2 := by have := ht i; positivity
    unfold h
    field_simp
    ring

end Thermoviscous.Resolution
