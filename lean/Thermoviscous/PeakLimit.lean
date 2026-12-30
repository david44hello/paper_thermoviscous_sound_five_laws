-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis

@[expose] public section
noncomputable section
namespace Thermoviscous.PeakLimit
open Real Filter Topology

def travel (c x : ℝ) := x/(1+x^2)*(1/(4*c^2*(1+x^2))-1)
def hybrid (c : ℝ) := (1-4*c^2)/(8*c^2)
def ratio (c x : ℝ) := travel c x / hybrid c
def limitProfile (x : ℝ) := 2*x/(1+x^2)^2

private theorem tendsto_at_zero_from_right {f : ℝ → ℝ} {L : ℝ}
    (hf : ContinuousAt f 0) (hzero : f 0 = L) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  rw [← hzero]
  exact hf.continuousWithinAt

private def adjustedProfile (x c : ℝ) :=
  limitProfile x * ((1 - 4*c^2*(1+x^2)) / (1 - 4*c^2))

private theorem ratio_eq_adjusted (c x : ℝ) (hc : 0 < c)
    (hd : 0 < 1 - 4*c^2) :
    ratio c x = adjustedProfile x c := by
  unfold ratio travel hybrid adjustedProfile limitProfile
  field_simp [hd.ne']
  ring

private theorem adjusted_le_profile (c x : ℝ) (hx : 0 < x)
    (hd : 0 < 1 - 4*c^2) :
    adjustedProfile x c ≤ limitProfile x := by
  have hp : 0 ≤ limitProfile x := by
    unfold limitProfile
    positivity
  have hf : (1 - 4*c^2*(1+x^2)) / (1 - 4*c^2) ≤ 1 := by
    apply (div_le_one hd).2
    nlinarith [sq_nonneg (c*x)]
  unfold adjustedProfile
  calc
    _ ≤ limitProfile x * 1 := mul_le_mul_of_nonneg_left hf hp
    _ = limitProfile x := mul_one _

private theorem adjusted_limit (x : ℝ) :
    Tendsto (adjustedProfile x) (𝓝[>] 0) (𝓝 (limitProfile x)) := by
  apply tendsto_at_zero_from_right
  · unfold adjustedProfile
    fun_prop (disch := norm_num)
  · simp [adjustedProfile]

theorem maximum_limit (M : ℝ)
    (hM : IsGreatest {y : ℝ | ∃ x : ℝ, 0 < x ∧ y = limitProfile x} M) :
    Tendsto (fun c => sSup {y : ℝ | ∃ x : ℝ, 0 < x ∧ y = ratio c x})
      (𝓝[>] 0) (𝓝 M) := by
  obtain ⟨x, hx, hMx⟩ := hM.1
  let S : ℝ → Set ℝ := fun c => {y : ℝ | ∃ t : ℝ, 0 < t ∧ y = ratio c t}
  have hl : Tendsto (adjustedProfile x) (𝓝[>] 0) (𝓝 M) := by
    rw [hMx]
    exact adjusted_limit x
  have hu : Tendsto (fun _ : ℝ => M) (𝓝[>] 0) (𝓝 M) :=
    tendsto_const_nhds
  have hpos : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c :=
    self_mem_nhdsWithin
  have hsmall : ∀ᶠ c : ℝ in 𝓝[>] 0, c < 1/2 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1/2 by norm_num)).filter_mono
      nhdsWithin_le_nhds
  have hb : ∀ᶠ c : ℝ in 𝓝[>] 0,
      adjustedProfile x c ≤ sSup (S c) ∧ sSup (S c) ≤ M := by
    filter_upwards [hpos, hsmall] with c hc hc'
    have hd : 0 < 1 - 4*c^2 := by
      nlinarith [mul_pos hc (sub_pos.mpr hc')]
    have hupper : ∀ y ∈ S c, y ≤ M := by
      rintro y ⟨t, ht, rfl⟩
      rw [ratio_eq_adjusted c t hc hd]
      exact (adjusted_le_profile c t ht hd).trans
        (hM.2 ⟨t, ht, rfl⟩)
    have hmem : ratio c x ∈ S c := ⟨x, hx, rfl⟩
    constructor
    · rw [← ratio_eq_adjusted c x hc hd]
      exact le_csSup ⟨M, fun _ hy => hupper _ hy⟩ hmem
    · exact csSup_le ⟨ratio c x, hmem⟩ hupper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

def empTW (c x : ℝ) :=
  let u := x/(2*c^2*(1+x^2))
  travel c x / ((u+x*u^2)/(1+x^2))

private def regularEMP (c x : ℝ) :=
  c^2*(1+x^2)*(1-4*c^2*(1+x^2)) / (2*c^2*(1+x^2)+x^2)

private theorem empTW_eq_regular (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    empTW c x = regularEMP c x := by
  dsimp only [empTW, travel, regularEMP]
  refine (div_eq_iff ?_).2 ?_
  · positivity
  · field_simp
    ring

private theorem regularEMP_zero (c : ℝ) (hc : 0 < c) :
    regularEMP c 0 = (1-4*c^2)/2 := by
  simp only [regularEMP, zero_pow (by decide : 2 ≠ 0), add_zero, mul_one]
  field_simp

theorem tw_limit (c : ℝ) (hc : 0 < c) :
    Tendsto (empTW c) (𝓝[>] 0) (𝓝 ((1-4*c^2)/2)) := by
  have hlim : Tendsto (regularEMP c) (𝓝[>] 0) (𝓝 ((1-4*c^2)/2)) := by
    apply tendsto_at_zero_from_right
    · unfold regularEMP
      fun_prop (disch := positivity)
    · exact regularEMP_zero c hc
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x :=
    self_mem_nhdsWithin
  apply hlim.congr'
  filter_upwards [hpos] with x hx
  exact (empTW_eq_regular c x hc hx).symm

theorem steep : Tendsto (fun c : ℝ => (1-4*c^2)/2) (𝓝[>] 0) (𝓝 (1/2)) := by
  apply tendsto_at_zero_from_right
  · fun_prop (disch := norm_num)
  · norm_num

end Thermoviscous.PeakLimit
