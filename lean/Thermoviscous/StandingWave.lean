-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.ChannelLimit
public import Thermoviscous.Kurtosis

@[expose] public section
noncomputable section
namespace Thermoviscous.Standing
open Real Filter Topology

def channelSpectrum (S : Pin.Spectrum) : Kurtosis.Spectrum where
  w := S.weight
  t := S.tau
  w_nonneg := S.weight_nonneg
  t_pos := S.tau_pos
  total := S.mass
  bounded := ⟨S.tau 0, S.tau_le⟩

theorem channel_moments (S : Pin.Spectrum) (hs : nonzeroTrace S) :
    (channelSpectrum S).StrictMoments := by
  have h := strict_kurtosis S hs
  have hm := S.moment_pos 2
  unfold Pin.Spectrum.kurtosis at h
  rw [one_lt_div (by positivity)] at h
  exact h

/-- Theorem 4.4. The order of limits is explicit. The hypothesis on
the trace is the Dirichlet form-domain criterion for constant forcing.
The smooth-wall input concerns only scalar transfer functions. -/
theorem ordered_limits (S : Pin.Spectrum) (hs : nonzeroTrace S)
    {δ : ℝ → ℝ} (hw : (channelSpectrum S).FlatWall δ) {p : ℝ} (hp : 0 < p) :
    let q := channelSpectrum S
    (∀ x : ℝ, 0 < x →
      Tendsto (fun L : ℝ => (q.channel p x).best (L * q.resistance p x))
        (𝓝[>] 0) (𝓝 (q.eta p x))) ∧
    (∀ x : ℝ, 0 < x → q.eta p x < 1) ∧
    1 < S.kurtosis ∧
    Tendsto (fun x => q.eta p x) (𝓝[>] (0 : ℝ)) (𝓝 (Moment.eta S.kurtosis)) ∧
    Moment.eta S.kurtosis < 1 ∧
    Tendsto (fun x => q.eta p x) atTop (𝓝 (Kurtosis.boundaryValue p)) ∧
    Kurtosis.boundaryValue p < 1 := by
  exact (channelSpectrum S).standing_wave_limits (channel_moments S hs) hw hp

end Thermoviscous.Standing
