-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.WideSlit
public import Thermoviscous.SlitTaylor

@[expose] public section
noncomputable section
namespace Thermoviscous.SlitEscape
open Filter Topology SlitTaylor WideSlit

theorem actual_slits {p : ℝ} (hp : 0 < p) : Inputs p :=
  ⟨⟨narrow_taylor one_pos,wide_tail one_pos⟩,⟨narrow_taylor hp,wide_tail hp⟩,
    fun _ => ⟨prime_narrow_taylor,prime_wide_tail,narrow_prSlope,wide_prSlope⟩⟩

/-- Remark 4.3 for the exact parallel-slit transfer functions,
including the continued derivatives at Pr = 1. -/
theorem slit_limit {w p : ℝ} (hw : 0 < w) (hw' : w < 1) (hp : 0 < p) :
    Tendsto (fun t => (model w (1-w) p t).emp (-1)) (𝓝[>] 0) (𝓝 (1/2)) ∧
      ∀ᶠ t in 𝓝[>] 0, Wins (model w (1-w) p t) :=
  (twoSlit_limit hw hw' hp (actual_slits hp)).2.2.2

end Thermoviscous.SlitEscape
