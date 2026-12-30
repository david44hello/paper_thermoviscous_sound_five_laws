-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Axial

@[expose] public section
noncomputable section
namespace Thermoviscous.Power
open Real Filter Topology

/-- Modal data in the normalized energy units. V is the viscous
contribution of the axial gradient. F covers the other components
and the compressibility correction. -/
structure Budget (c Q K V : ℝ) where
  x : ℕ → ℝ
  a : ℕ → ℝ
  u : ℕ → ℝ
  v : ℕ → ℝ
  R : ℕ → ℝ
  J : ℕ → ℝ
  hx : ∀ i, 0 < x i
  entropy : ∀ i, projected (x i) (a i) (u i) (v i) (R i) (J i)
  forcing : HasSum (fun i => (a i)^2) 1
  drive : HasSum (fun i => a i*u i - R i*u i-J i*v i) Q
  thermal : HasSum (fun i => ((R i)^2+(J i)^2)/(x i)) K
  viscous : HasSum (fun i => c^2*((u i)^2+(v i)^2)/(x i)) V

variable {c Q K V : ℝ}

def Budget.spectral (b : Budget c Q K V) (l : ℝ) :
    Spectrum c l ((1-l)*Q-K-V) where
  x := b.x
  a := b.a
  u := b.u
  v := b.v
  R := b.R
  J := b.J
  hx := b.hx
  entropy := b.entropy
  parseval := b.forcing
  sum := ((b.drive.mul_left (1-l)).sub b.thermal).sub b.viscous

/-- Unconstrained upper bound on acoustic work density. -/
theorem acoustic_power (b : Budget c Q K V) (γ ω pressure p₀ F : ℝ)
    (hg : 1 < γ) (hω : 0 < ω) (hp : 0 < p₀) (hc : 0 < c)
    (hu : c < 1/2) (hf : 0 ≤ F) :
    (γ-1)/(2*γ*p₀)*ω*pressure^2 * (Q-K-V-F) ≤
      (γ-1)/(16*γ) * (ω*pressure^2/p₀) * ((1-4*c^2)/c^2) := by
  have hγ : 0 < γ-1 := by linarith
  refine relaxed_power (b.spectral 0) hg hω hp hc hu ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [hf]) (by positivity)

/-- The efficiency is computed with axial conduction and all losses.
The bound follows by dropping the nonnegative residual viscous loss. -/
theorem with_conduction (b : Budget c Q K V) (D F : ℝ) (hc : 0 < c)
    (hd : 0 < D) (hf : 0 ≤ F) (hw : 0 < Q-K-V-F) :
    let l := (Q-K-V-F)/(Q+D)
    0 < l ∧ l < 1 ∧ 2*c < 1-l ∧ c^2*D ≤ Limits.thetaMax Limits.Wave.hybrid l ∧
      l ≤ Limits.lambdaMax Limits.Wave.hybrid (c^2*D) := by
  intro l
  have hk : 0 ≤ K := by
    refine hasSum_le ?_ hasSum_zero b.thermal
    intro i
    have hi := b.hx i
    positivity
  have hv : 0 ≤ V := by
    refine hasSum_le ?_ hasSum_zero b.viscous
    intro i
    have hi := b.hx i
    positivity
  have hp : 0 < Q+D := by linarith
  have hl : 0 < l := div_pos hw hp
  have hu : l < 1 := (div_lt_one hp).mpr (by linarith)
  have he : l*D ≤ (1-l)*Q-K-V := by
    have h : l*(Q+D) = Q-K-V-F := div_mul_cancel₀ _ hp.ne'
    linarith only [h,hf]
  have ha := axial_envelope (b.spectral l) hc hl hu hd he
  rw [← Axial.common_envelope (show l ∈ Set.Ioo 0 1 from ⟨hl,hu⟩)] at ha
  exact ⟨hl,hu,ha.1,ha.2,Axial.efficiency_bound (b.spectral l) hc hl hu hd he⟩

/-- At unit first-mode frequency a single pressure gradient drives the
whole spectrum. As its first weight tends to one the upper bound is
attained in the limit, for every positive Prandtl number. -/
theorem peak_approach {ι : Type*} {L : Filter ι} (pr c : ℝ)
    (hp : 0 < pr) (hc : 0 < c) (hu : c < 1/2)
    (S : Limits.SpectralFamily ι 1) (hw : Tendsto S.firstWeight L (𝓝 1)) :
    ∃ f g : ℝ, (∀ᶠ i in L, 0 < S.average (Limits.poleWork pr f g c) i) ∧
      Tendsto (S.average (Limits.poleWork pr f g c)) L (𝓝 ((1-4*c^2)/(8*c^2))) := by
  obtain ⟨⟨u,v⟩,he⟩ := (one_mode_peak c hc).1
  obtain ⟨f,g,hf,hg,_⟩ := Limits.forcing_for_velocity hp one_pos u v
  have h := S.tendsto_average (Limits.continuous_poleWork hp f g c) hw
  rw [Limits.poleWork_eq one_pos,hf,hg] at h
  change Modes.work c 1 u v = _ at he
  have heq : Limits.work c 1 u v = Modes.work c 1 u v := by
    simp [Limits.work,Modes.work]
  rw [heq] at h
  rw [he] at h
  have hpos : 0 < 1-4*c^2 := by nlinarith
  exact ⟨f,g,h.eventually (lt_mem_nhds (by positivity)),h⟩

end Thermoviscous.Power
