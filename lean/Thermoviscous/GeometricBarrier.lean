-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Geometry
public import Thermoviscous.Resolution
public import Thermoviscous.Barrier

@[expose] public section
noncomputable section
namespace Thermoviscous.Geometry
open Real Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : H} {D : Duct e} {g p ν c : ℝ}

/-- Dirichlet spectral resolution of the two components of the
resolvent pairing. The same spectral measure governs both frequencies. -/
structure SpectralData (U : Response D) where
  w : ℕ → ℝ
  t : ℕ → ℝ
  weights : ∀ i, 0 ≤ w i
  positive : ∀ i, 0 < t i
  mass : HasSum w 1
  spectrum : ∀ y : ℝ, 0 < y →
    Prism.Data w t y (U.kernel 2 y) (U.kernel 1 y) (1-U.drop y)

/-- The Dirichlet eigenvalues and coefficient maps on the common
ambient space. The Parseval pairing only needs to hold on the range
of the zero-extended resolvent. -/
structure DirichletBasis (D : Duct e) where
  rate : ℕ → ℝ
  positive : ∀ i, 0 < rate i
  coord : ℕ → H →ₗ[ℝ] ℝ
  normalize : HasSum (fun i => (coord i e)^2) D.area
  parseval : ∀ v : H, HasSum (fun i => coord i e * coord i (D.R v))
    (inner ℝ e (D.R v))
  eigen : ∀ (i : ℕ) (v : H), rate i * coord i (D.R v) = coord i v

theorem DirichletBasis.formulas (B : DirichletBasis D) (U : Response D) (y : ℝ) :
    let w := fun i => (B.coord i e)^2/D.area
    HasSum w 1 ∧ Prism.Data w B.rate y (U.kernel 2 y) (U.kernel 1 y) (1-U.drop y) := by
  have he (i : ℕ) : B.rate i * B.coord i (D.R (U.state y)) +
      y^2 * B.coord i (D.R (D.R (U.state y))) = B.coord i e := by
    rw [B.eigen,← smul_eq_mul,← map_smul,← map_add,U.equation]
  obtain ⟨hm,ha,hb,hc⟩ := Resolution.series B.rate (fun i => B.coord i e)
    (fun i => B.coord i (D.R (U.state y)))
    (fun i => B.coord i (D.R (D.R (U.state y)))) y D.area _ _
    B.positive D.area_pos B.normalize he (fun i => B.eigen i (D.R (U.state y)))
    (B.parseval (D.R (U.state y))) (B.parseval (U.state y))
  exact ⟨hm,ha,hb,hc⟩

def DirichletBasis.data (B : DirichletBasis D) (U : Response D) : SpectralData U where
  w i := (B.coord i e)^2 / D.area
  t := B.rate
  weights _ := div_nonneg (sq_nonneg _) D.area_pos.le
  positive := B.positive
  mass := (B.formulas U 0).1
  spectrum y _ := (B.formulas U y).2

theorem Wave.below (W : Wave D g p ν c) (S : SpectralData W.response)
    (hg : 1 < g) (hp : 0 < p) (hν : 0 < ν) (hc : 0 < c)
    (hu : p ≤ g/(g-1)) (ω : ℝ) (hω : 0 < ω) :
    W.ratio ω < 1 := by
  let y := ω/ν
  have hy : 0 < y := div_pos hω hν
  have hx := mul_pos hp hy
  have hq := Prism.universal_barrier S.weights S.positive S.mass hg hx hy
    (by rwa [mul_div_cancel_right₀ p hy.ne']) (S.spectrum _ hx) (S.spectrum _ hy)
  have hs : 0 < W.response.test g p y := by
    unfold Response.test
    unfold Prism.signPart at hq
    unfold Response.drop Response.loss at *
    linarith only [hq]
  have hprod := W.real_square_identity hω
  have main : 0 < ((W.k ω).re^2-(W.k ω).im^2) := by
    apply pos_of_mul_pos_left _ (add_nonneg (sq_nonneg (W.response.drop y))
      (sq_nonneg (W.response.loss y)))
    rw [show y = ω/ν from rfl,hprod]
    exact mul_pos (by positivity) hs
  have hbranch := W.branch ω hω
  unfold Wave.ratio
  rw [div_lt_one hbranch]
  nlinarith [abs_nonneg (W.k ω).im,sq_abs (W.k ω).im]

/-- Theorem 6.1(2). The Cioranescu–Murat input is convergence at
fixed capacity, with a family of shifted problems on the outer domain.
The approach to the sharp threshold and the all-frequency sign are proved. -/
theorem spectral_barrier_iff {admissible : Duct e → Prop}
    (P : Perforations admissible)
    (W : ∀ D : Duct e, admissible D → Wave D g p ν c)
    (S : ∀ D : Duct e, admissible D → DirichletBasis D)
    (hg : 1 < g) (hp : 0 < p) (hν : 0 < ν) (hc : 0 < c) :
    (∀ D hD, ∀ ω : ℝ, 0 < ω → (W D hD).ratio ω < 1) ↔ p ≤ g/(g-1) :=
  ⟨prismatic_necessity P W hg hν hc,
    fun hu D hD => (W D hD).below ((S D hD).data _) hg hp hν hc hu⟩

end Thermoviscous.Geometry
