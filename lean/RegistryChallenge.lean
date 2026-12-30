-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
noncomputable section

namespace Thermoviscous.Geometry

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def opPower (T : H →L[ℝ] H) : ℕ → (H →L[ℝ] H)
  | 0 => ContinuousLinearMap.id ℝ H
  | n + 1 => T.comp (opPower T n)

structure Duct (e : H) where
  R : H →L[ℝ] H
  area : ℝ
  area_pos : 0 < area
  symmetric : ∀ x y : H, inner ℝ (R x) y = inner ℝ x (R y)
  work_pos : 0 < inner ℝ e (R e)
  indicator : H
  indicator_mass : inner ℝ indicator indicator = area
  restriction : R indicator = R e
  zero_trace : ∀ x : H, R x ≠ indicator

variable {e : H}

variable {F : ℕ → Duct e} {D : Duct e}

variable {admissible : Duct e → Prop}

structure Response (D : Duct e) where
  state : ℝ → H
  equation : ∀ t : ℝ,
    state t + t ^ 2 • D.R (D.R (state t)) = e

def Response.kernel (U : Response D) (k : ℕ) (t : ℝ) : ℝ :=
  inner ℝ e (opPower D.R k (U.state t)) / D.area

def Response.drop (U : Response D) (t : ℝ) : ℝ :=
  t ^ 2 * U.kernel 2 t

def Response.loss (U : Response D) (t : ℝ) : ℝ :=
  t * U.kernel 1 t

structure Wave (D : Duct e) (g p ν c : ℝ) where
  response : Response D
  k : ℝ → ℂ
  branch : ∀ ω : ℝ, 0 < ω → 0 < (k ω).re
  dispersion : ∀ ω : ℝ, 0 < ω →
    (k ω) ^ 2 *
      (⟨response.drop (ω / ν), response.loss (ω / ν)⟩ : ℂ) =
    (⟨(ω / c) ^ 2, 0⟩ : ℂ) *
      (⟨g - (g - 1) * response.drop (p * (ω / ν)),
        -((g - 1) * response.loss (p * (ω / ν)))⟩ : ℂ)

variable {g p ν c : ℝ}

def Wave.ratio (W : Wave D g p ν c) (ω : ℝ) : ℝ :=
  |(W.k ω).im| / (W.k ω).re

variable {T : H →L[ℝ] H} {a : H} {w q : ℝ}

end Thermoviscous.Geometry

namespace Thermoviscous.Geometry

open Real Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : H} {D : Duct e} {g p ν c : ℝ}

structure DirichletBasis (D : Duct e) where
  rate : ℕ → ℝ
  positive : ∀ i, 0 < rate i
  coord : ℕ → H →ₗ[ℝ] ℝ
  normalize : HasSum (fun i => (coord i e)^2) D.area
  parseval : ∀ v : H, HasSum (fun i => coord i e * coord i (D.R v))
    (inner ℝ e (D.R v))
  eigen : ∀ (i : ℕ) (v : H), rate i * coord i (D.R v) = coord i v

end Thermoviscous.Geometry

namespace Thermoviscous.SquareCell

open Set Metric MeasureTheory Filter Topology

def square : Set ℂ := {z | z.re ∈ Ioo (0:ℝ) 1 ∧ z.im ∈ Ioo (0:ℝ) 1}

abbrev Grid (n : ℕ) := Fin n × Fin n

def coord {n : ℕ} (i : Fin n) : ℝ := (i.val + 1/2 : ℝ) / n

def center {n : ℕ} (i : Grid n) : ℂ := ⟨coord i.1, coord i.2⟩

def pitch (n : ℕ) : ℝ := 1/(n:ℝ)

def removed (n : ℕ) (r : ℝ) : Set ℂ :=
  ⋃ i : Grid n, closedBall (center i) r

def sectionAt (n : ℕ) (r : ℝ) := square \ removed n r

end Thermoviscous.SquareCell

namespace Thermoviscous.SquareCell

open Set Filter Topology MeasureTheory Geometry

def radius (μ : ℝ) (n : ℕ) := Real.exp (-((Real.pi + Real.pi) / μ * (n:ℝ)^2))

def Good (μ : ℝ) (n : ℕ) := 0 < n ∧ radius μ n < pitch n/3

structure Aperture (U : Set ℂ) : Prop where
  open_domain : IsOpen U
  bounded : Bornology.IsBounded U
  connected : IsConnected U
  pattern : ∃ (n : ℕ) (r : ℝ), 0 < n ∧ 0 < r ∧ r < pitch n/3 ∧ U = sectionAt n r

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {e : H}

structure Operators (e : H) where
  B : H →L[ℝ] H
  positive : ∀ v : H, v ≠ 0 → 0 < inner ℝ v (B v)
  outer : inner ℝ e e = volume.real square
  shifted : ∀ μ : ℝ, 0 < μ → Duct e
  area : ∀ μ hp, (shifted μ hp).area = inner ℝ e e
  resolvent : ∀ μ hp v, B (v - μ • (shifted μ hp).R v) = (shifted μ hp).R v
  onDomain : ∀ U : Set ℂ, Aperture U → Duct e
  domain_area : ∀ U h, (onDomain U h).area = volume.real U
  spectrum : ∀ U h, DirichletBasis (onDomain U h)
  fixed_shift : ∀ μ hp (N : ℕ → ℕ) (_hN : Tendsto N atTop atTop)
    (_good : ∀ k, Good μ (N k))
    (shape : ∀ k, Aperture (sectionAt (N k) (radius μ (N k)))) (v : H),
    ∀ z, Tendsto (fun k => inner ℝ z ((onDomain _ (shape k)).R v)) atTop
      (𝓝 (inner ℝ z ((shifted μ hp).R v)))
  outerSpace : Submodule ℝ H
  testSpace : ∀ U : Set ℂ, Aperture U → Submodule ℝ H
  energy : H → H → ℝ
  extend : ∀ U h, testSpace U h ≤ outerSpace
  poisson : ∀ U h v, (onDomain U h).R v ∈ testSpace U h ∧
    ∀ z ∈ testSpace U h, energy ((onDomain U h).R v) z = inner ℝ v z
  rellich : ∀ C : ℝ, 0 ≤ C → ∃ K : Set H, IsCompact K ∧
    ∀ z ∈ outerSpace, energy z z ≤ C → z ∈ K

namespace Operators

variable (A : Operators e)

variable [CompleteSpace H]

end Operators

end Thermoviscous.SquareCell

namespace Thermoviscous.SquareCell

open Geometry Filter Topology

universe u

theorem universal {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {e : H} (A : Operators e)
    {g p ν c : ℝ} (hg : 1 < g) (hp : 0 < p) (hν : 0 < ν) (hc : 0 < c) :
    ((∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        (f : V) (D : Duct f), DirichletBasis D →
        ∀ (W : Wave D g p ν c) (ω : ℝ), 0 < ω → W.ratio ω < 1) ↔ p ≤ g/(g-1)) ∧
    (g/(g-1) < p → ∃ (U : Set ℂ) (h : Aperture U),
      Nonempty (Wave (A.onDomain U h) g p ν c) ∧
      ∀ W : Wave (A.onDomain U h) g p ν c, ∀ᶠ ω : ℝ in 𝓝[>] (0:ℝ), 1 < W.ratio ω) := by
  sorry

end Thermoviscous.SquareCell
