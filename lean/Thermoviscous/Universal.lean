-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Apertures

@[expose] public section
noncomputable section
namespace Thermoviscous.SquareCell
open Geometry Filter Topology

universe u

/-- Theorem 6.1(2) for γ > 1 and positive Prandtl number p,
kinematic viscosity ν and sound speed c. Assume the square and
perforated-domain operators with their stated area, shift, spectral
and fixed-capacity weak convergence properties, weak Poisson equations,
zero extension and outer compact embedding in a complete real inner
product space. The bound ranges over all represented ducts with the
listed spectral pairings and all waves satisfying the resolvent and
dispersion equations on the positive-real branch. Above threshold a
connected perforated square gives a strict low-frequency violation. -/
theorem universal {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {e : H} (A : Operators e)
    {g p ν c : ℝ} (hg : 1 < g) (hp : 0 < p) (hν : 0 < ν) (hc : 0 < c) :
    ((∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        (f : V) (D : Duct f), DirichletBasis D →
        ∀ (W : Wave D g p ν c) (ω : ℝ), 0 < ω → W.ratio ω < 1) ↔ p ≤ g/(g-1)) ∧
    (g/(g-1) < p → ∃ (U : Set ℂ) (h : Aperture U),
      Nonempty (Wave (A.onDomain U h) g p ν c) ∧
      ∀ W : Wave (A.onDomain U h) g p ν c, ∀ᶠ ω : ℝ in 𝓝[>] (0:ℝ), 1 < W.ratio ω) := by
  have violate (ht : g/(g-1) < p) :
      ∃ (U : Set ℂ) (h : Aperture U), Nonempty (Wave (A.onDomain U h) g p ν c) ∧
        ∀ W : Wave (A.onDomain U h) g p ν c, ∀ᶠ ω : ℝ in 𝓝[>] (0:ℝ), 1 < W.ratio ω := by
    obtain ⟨D,⟨U,h,rfl⟩,hD⟩ := A.perforations.below (g := g) ht
    exact ⟨U,h,(A.spectrum U h).wave hg hp hν hc,
      fun W => W.above_threshold hg hν hc hD⟩
  refine ⟨⟨?_,?_⟩,violate⟩
  · intro hall
    by_contra! ht
    obtain ⟨U,h,⟨W⟩,hW⟩ := violate ht
    obtain ⟨ω,hω,hr⟩ := (positive_right.and (hW W)).exists
    exact hr.not_ge (hall H e _ (A.spectrum U h) W ω hω).le
  · intro ht V _ _ f D S W ω hω
    exact W.below (S.data _) hg hp hν hc ht ω hω

end Thermoviscous.SquareCell
