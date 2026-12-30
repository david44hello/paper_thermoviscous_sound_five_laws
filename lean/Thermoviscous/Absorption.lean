-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Rayleigh
public import Thermoviscous.Reflection

@[expose] public section
noncomputable section
namespace Thermoviscous.Absorption
open Real Filter Topology

open MeasureTheory Reflection Rayleigh

/-- Magnitude of (Zs − Z)/(Zs + Z) for Zs = R + iJ. -/
def amplitude (R J : ℝ → ℝ) (Z w : ℝ) :=
  √(((R w-Z)^2+(J w)^2)/((R w+Z)^2+(J w)^2))

def normalizedLoss (R J : ℝ → ℝ) (Z w : ℝ) :=
  -Real.log |amplitude R J Z w| / w^2

def area (R J : ℝ → ℝ) (Z : ℝ) :=
  ∫ w in Set.Ioi (0:ℝ), normalizedLoss R J Z w

theorem reflected (R J : ℝ → ℝ) (Z w : ℝ) (hz : 0 < Z) (hr : 0 < R w) :
    1-(amplitude R J Z w)^2 = absorption R J Z w := by
  have hd : 0 < (R w+Z)^2+(J w)^2 := by positivity
  unfold amplitude absorption
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  ring

def intercept (ρ c g kt α d φ ν k : ℝ) :=
  ρ*c^2*(g-1)*kt/(d*φ^2*g^2*α)+ρ*ν*d/(3*k)

def pole (ρ c g d φ : ℝ) := ρ*c^2/(d*φ*g)

theorem absorption_limit {R J : ℝ → ℝ} {ρ c g kt α d φ ν k : ℝ}
    (hρ : 0 < ρ) (hg : 1 < g) (hc : 0 < c) (hα : 0 < α) (hd : 0 < d)
    (hφ : 0 < φ) (hν : 0 < ν) (hk : 0 < k) (ht : k ≤ kt)
    (hre : Tendsto R (𝓝[>] 0) (𝓝 (intercept ρ c g kt α d φ ν k)))
    (him : Tendsto (fun w => w*J w) (𝓝[>] 0) (𝓝 (-pole ρ c g d φ))) :
    Tendsto (fun w => (1-amplitude R J (ρ*c) w ^ 2)/w^2) (𝓝[>] 0)
      (𝓝 (coefficient g c kt α d φ ν k * d^2/c^2)) := by
  have hγ : 0 < g-1 := by linarith
  have hkt := hk.trans_le ht
  have hpos : 0 < intercept ρ c g kt α d φ ν k := by unfold intercept; positivity
  have hp : 0 < pole ρ c g d φ := by unfold pole; positivity
  have h := scaled_absorption (Z := ρ*c) hp hre him
  have he : 4*(ρ*c)*intercept ρ c g kt α d φ ν k / (pole ρ c g d φ)^2 =
      coefficient g c kt α d φ ν k * d^2/c^2 := by
    unfold intercept pole coefficient
    field_simp
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [hre.eventually (lt_mem_nhds hpos)] with w hw
  exact congrArg (fun b : ℝ => b/w^2) (reflected R J (ρ*c) w (mul_pos hρ hc) hw).symm

/-- Published passive reflection sum-rule inequality, including the
finite integral required for the normalized loss to be meaningful. -/
def PassiveSumRule (R J : ℝ → ℝ) (ρ c φ g d : ℝ) : Prop :=
  IntegrableOn (normalizedLoss R J (ρ*c)) (Set.Ioi 0) volume ∧
  area R J (ρ*c) ≤ Real.pi*φ*g*d/c

/-- Corollary 6.2. The denominator is the positive low-frequency limit
of the integrand. The external sum rule is used only in the last step. -/
theorem bandwidth {R J : ℝ → ℝ} {ρ c g kt α d φ ν k : ℝ}
    (hρ : 0 < ρ) (hg : 1 < g) (hc : 0 < c) (hα : 0 < α) (hd : 0 < d)
    (hφ : 0 < φ) (hν : 0 < ν) (hk : 0 < k) (ht : k ≤ kt)
    (hre : Tendsto R (𝓝[>] 0) (𝓝 (intercept ρ c g kt α d φ ν k)))
    (him : Tendsto (fun w => w*J w) (𝓝[>] 0) (𝓝 (-pole ρ c g d φ)))
    (hpassive : PassiveSumRule R J ρ c φ g d) :
    let L := coefficient g c kt α d φ ν k * d^2/(2*c^2)
    Tendsto (normalizedLoss R J (ρ*c)) (𝓝[>] 0) (𝓝 L) ∧
      0 < L ∧ area R J (ρ*c)/L ≤ Real.pi*√3/4*(c/d)/√(ν/α*(g-1)*(kt/k)) ∧
      Real.pi*√3/4*(c/d)/√(ν/α*(g-1)*(kt/k)) ≤
        Real.pi*√3/4*(c/d)/√(ν/α*(g-1)) := by
  intro L
  have h := log_loss (absorption_limit hρ hg hc hα hd hφ hν hk ht hre him)
  rw [show coefficient g c kt α d φ ν k * d^2/c^2/2 = L by unfold L; ring] at h
  exact ⟨h,normalized _ _ _ _ _ _ _ _ _ _ hg hc hα hd hφ hν hk ht rfl hpassive.2⟩

/-- A sum of lower half-plane zero contributions has nonnegative sign. -/
theorem blaschke_deficit {ι : Type*} (z : ι → ℂ)
    (hz : ∀ i, (z i).im < 0) (S U : ℝ)
    (he : S = U - Real.pi * ∑' i, ((z i)⁻¹).im) :
    S ≤ U := by
  rw [he]
  apply sub_le_self
  refine mul_nonneg Real.pi_pos.le (tsum_nonneg fun i => ?_)
  rw [Complex.inv_im]
  exact div_nonneg (neg_nonneg.mpr (hz i).le) (Complex.normSq_nonneg _)

end Thermoviscous.Absorption
