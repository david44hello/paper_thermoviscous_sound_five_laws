-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.ClausiusLink

@[expose] public section
noncomputable section
namespace Thermoviscous.ClausiusLink
open Balance WeightedTests Filter Topology

/-- Express a common fourth-order energy allowance in entropy units
by dividing it by each family's actual hot temperature. Exact energy
conservation satisfies this allowance with zero error. -/
def inPowerUnits (b : Bounds) (r : Global.Baths) : Bounds :=
  { b with weighted := b.weighted / r.hot
           weighted_nonneg := div_nonneg b.weighted_nonneg r.hot_pos.le }

def common (b : Bounds) : ℝ :=
  max (max b.energy b.weighted) (max (b.thetaSq*b.divL1/4) (2*b.drive))

theorem common_nonneg (b : Bounds) : 0 ≤ common b :=
  b.energy_nonneg.trans ((le_max_left _ _).trans (le_max_left _ _))

theorem cop_ratio {r s : Global.Baths} (hr : r.ratio = s.ratio) :
    r.copC = s.copC := by
  have h (t : Global.Baths) : t.copC = t.ratio / (1-t.ratio) := by
    have ht := t.hot_pos
    have hd := sub_pos.mpr t.cold_lt_hot
    unfold Global.Baths.ratio Global.Baths.copC
    rw [show 1 - t.cold / t.hot = (t.hot-t.cold)/t.hot by field_simp]
    field_simp
  rw [h r,h s,hr]

theorem transfer_baths {r s : Global.Baths} {p : Global.Powers} {a ε : ℝ}
    {b : Bounds} (hr : r.ratio = s.ratio)
    (h : Global.Estimates r p a ((inPowerUnits b r).coefficient r * ε^4)) :
    Global.Estimates s p a (common b * ε^4) := by
  have hc : (inPowerUnits b r).coefficient r = common b := by
    simp only [Bounds.coefficient,inPowerUnits,mul_div_cancel₀ _ r.hot_pos.ne',common]
  rw [hc] at h
  have he (t : Global.Baths) :
      t.hot * p.portEntropy t = p.coldHeat/t.ratio - p.hotHeat := by
    have hh := t.hot_pos
    have ht := t.cold_pos
    unfold Global.Powers.portEntropy Global.Baths.ratio
    field_simp
  refine ⟨h.error_nonneg,h.fluid_nonneg,h.solid_nonneg,h.first_law,?_,h.acoustic,h.drive_loss⟩
  rw [he,← hr,← he r]
  exact h.clausius

variable {X B W Y E : Type}
variable [MeasurableSpace X] [MeasurableSpace B]
variable [MeasurableSpace Y] [MeasurableSpace E]


variable (r₀ : Global.Baths) (r : ℝ → Global.Baths) {b : Bounds} {m : ℝ}
variable {g : ℝ → Gas X B W} {s : ℝ → Phase Y E W}
variable {C : ℝ → Y → ℝ} {d : ℝ → WeightedTests.Flow X}
variable {c τ : ℝ → ℝ}

/-- Supply the global engine theorem directly with the weighted
fields at each ε. Its denominator estimate follows from the work
nondegeneracy and the constructed global comparisons. -/
theorem varying_engine (hm : 0 < m)
    (hr : ∀ ε, (r ε).ratio = r₀.ratio)
    (H : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      FourthOrder (r ε) (g ε) (s ε) (C ε) (d ε) (inPowerUnits b (r ε)) (c ε) (τ ε) ε ∧
      0 ≤ c ε ∧
      Global.globalLoss (c ε) (τ ε) < 1 ∧
      (g ε).fluid.boundary ≤ 0 ∧
      m * ε ^ 2 ≤ (g ε).acousticWork) :
    Global.UpperToSecondOrder
      (fun ε => (g ε).acousticWork / (d ε).hotHeat / (r ε).etaC)
      (fun ε =>
        (1 - 2 * c ε * Real.sqrt (τ ε)) /
          (1 - (r ε).etaC * (2 * c ε * Real.sqrt (τ ε)))) := by
  simp_rw [show ∀ ε, (r ε).etaC = r₀.etaC from fun ε => by rw [Global.Baths.etaC,hr]; rfl]
  refine Global.global_engine_asymptotic r₀
    (fun ε => powers (g ε) (s ε) (d ε))
    (fun ε => Global.globalLoss (c ε) (τ ε))
    (common_nonneg b) hm ?_
  filter_upwards [H] with ε hε
  obtain ⟨hu, hc, ha, hb, hw⟩ := hε
  exact ⟨transfer_baths (hr ε) hu.estimates, Global.globalLoss_nonneg hc, ha,
    (boundary_eq hu.data).le.trans hb, hw⟩

/-- Supply the global refrigerator theorem with the same construction.
The nondegenerate quantity is the extracted cold heat. The solid
thermal loss remains in the Clausius and acoustic inequalities. -/
theorem varying_refrigerator (hm : 0 < m)
    (hr : ∀ ε, (r ε).ratio = r₀.ratio)
    (H : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      FourthOrder (r ε) (g ε) (s ε) (C ε) (d ε) (inPowerUnits b (r ε)) (c ε) (τ ε) ε ∧
      0 ≤ c ε ∧
      (g ε).fluid.boundary = 0 ∧
      m * ε ^ 2 ≤ -(d ε).coldHeat) :
    Global.UpperToSecondOrder
      (fun ε =>
        (-(d ε).coldHeat) / (-(g ε).acousticWork) / (r ε).copC)
      (fun ε => 1 / (1 + 2 * c ε * Real.sqrt (τ ε))) := by
  simp_rw [show ∀ ε, (r ε).copC = r₀.copC from fun ε => cop_ratio (hr ε)]
  refine Global.global_refrigerator_asymptotic r₀
    (fun ε => powers (g ε) (s ε) (d ε))
    (fun ε => Global.globalLoss (c ε) (τ ε))
    (common_nonneg b) hm ?_
  filter_upwards [H] with ε hε
  obtain ⟨hu, hc, hb, hq⟩ := hε
  exact ⟨transfer_baths (hr ε) hu.estimates, Global.globalLoss_nonneg hc,
    (boundary_eq hu.data).trans hb, hq⟩


end Thermoviscous.ClausiusLink
