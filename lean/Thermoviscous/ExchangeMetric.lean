-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.PhysicalExchange

@[expose] public section
noncomputable section
namespace Thermoviscous.PhysicalExchange
open Harmonic

variable {P : Parameters} {V G M : Type*}
variable [AddCommGroup V] [Module ℂ V]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M]
variable {A : Cell P V G M}

/-- Separate weak torsion equations in the joined cell. The fields
are extended by zero and already divided by conductivity times
phase volume. The supports have disjoint interiors. -/
structure Separate (A : Cell P V G M) where
  F : Submodule ℂ V
  S : Submodule ℂ V
  f : V
  s : V
  hf : f ∈ F
  hs : s ∈ S
  offF : ∀ v ∈ F, A.solid v = 0
  offS : ∀ v ∈ S, A.fluid v = 0
  disjoint : ∀ v ∈ F, ∀ w ∈ S, inner ℂ (A.grad v) (A.grad w) = 0
  fluid : ∀ v ∈ F, inner ℂ (A.grad f) (A.grad v) = A.fluid v
  solid : ∀ v ∈ S, inner ℂ (A.grad s) (A.grad v) = A.solid v
  permeability : P.kt = P.phi * P.kf * P.Vf * (A.fluid f).re

def Separate.torsion (T : Separate A) : Torsion A where
  f := T.f
  s := T.s
  solid_f := T.offF _ T.hf
  fluid_s := T.offS _ T.hs
  disjoint := T.disjoint _ T.hf _ T.hs
  fluid_work := by
    rw [← T.fluid _ T.hf, Auxiliary.inner_diag, Complex.ofReal_re]
  solid_work := by
    rw [← T.solid _ T.hs, Auxiliary.inner_diag, Complex.ofReal_re]
  permeability := T.permeability

def staticValues (A : Cell P V G M) :=
  {q : ℝ | ∃ v : V, A.grad v ≠ 0 ∧
    q = ‖A.fluid v - A.solid v‖ ^ 2 / ‖A.grad v‖ ^ 2}

theorem static_exchange (T : Separate A) (D : PoissonPair A) :
    IsGreatest (staticValues A) D.effectiveResistance ∧
      P.Rf + T.torsion.Rs ≤ D.effectiveResistance := by
  have h := T.torsion.series D
  have hp := (add_pos_of_pos_of_nonneg P.Rf_pos T.torsion.Rs_nonneg).trans_le h
  refine ⟨⟨?_,?_⟩,h⟩
  · have hn : A.grad D.exchange ≠ 0 := by
      intro hz
      unfold PoissonPair.effectiveResistance at hp
      simp [hz] at hp
    refine ⟨D.exchange, hn, ?_⟩
    rw [← D.exchange_energy, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    change _ = D.effectiveResistance ^ 2 / D.effectiveResistance
    field_simp
  · rintro _ ⟨v,hv,rfl⟩
    rw [← D.exchange_eq,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hv) 2)]
    simpa only [mul_pow,PoissonPair.effectiveResistance] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ)
        (A.grad D.exchange) (A.grad v)) 2

/-- Uniform rescaling of conductivity multiplies the energy form by
a. The load is held fixed. Uniqueness on the quotient is encoded
by testing the difference against itself. -/
theorem conductivity_scaling (a : ℝ) (ha : 0 < a)
    (source : V → ℂ) (z z' : V)
    (hz : ∀ v, inner ℂ (A.grad z) (A.grad v) = source v)
    (hz' : ∀ v, (a:ℂ) * inner ℂ (A.grad z') (A.grad v) = source v) :
    a * ‖A.grad z'‖^2 = ‖A.grad z‖^2 / a ∧
    (a * ‖A.grad z'‖^2) / (P.Rf/a) = ‖A.grad z‖^2 / P.Rf := by
  have he : A.grad ((a:ℂ) • z') = A.grad z := by
    apply A.grad_unique
    intro v
    rw [map_smul,inner_smul_left,Complex.conj_ofReal,hz',hz]
  rw [map_smul] at he
  have hs : ‖A.grad z‖^2 = a^2*‖A.grad z'‖^2 := by
    rw [← he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,mul_pow]
  rw [hs]
  have hf := P.Rf_pos
  constructor <;> field_simp

end Thermoviscous.PhysicalExchange
