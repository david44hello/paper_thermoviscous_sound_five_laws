-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.StandingWave
public import Thermoviscous.CanonicalMoments

@[expose] public section
noncomputable section
namespace Thermoviscous.Multiscale
open Real Filter Topology Kurtosis

/-- Inverting the narrow-pore limit on its decreasing branch. -/
theorem threshold {k b : ℝ} (hk : 1 < k) (hb : 0 < b) (hu : b < 1) :
    narrowValue k < b ↔ (1+b)^2 / (4*b) < k := by
  have ha : 0 < narrowValue k ∧ narrowValue k < 1 := Moment.subunit k hk
  have h1 := Real.sq_sqrt (by linarith : 0 ≤ k)
  have h2 := Real.sq_sqrt (by linarith : 0 ≤ k-1)
  have he : 2 * √k * (√k - √(k-1)) = 1 + narrowValue k := by
    unfold narrowValue
    nlinarith only [h1,h2]
  have hx := congrArg (fun z : ℝ => z^2) he
  rw [mul_pow,mul_pow,h1] at hx
  change 2^2*k*narrowValue k = _ at hx
  have hp : 0 < 1-b*narrowValue k :=
    by nlinarith only [ha.2,mul_pos (sub_pos.mpr hu) ha.1]
  have hid : (b-narrowValue k)*(1-b*narrowValue k) =
      (k*(4*b)-(1+b)^2)*narrowValue k := by
    linear_combination -b*hx
  rw [div_lt_iff₀ (by positivity),← sub_pos,← sub_pos (a := k*(4*b)),
    ← mul_pos_iff_of_pos_right hp, hid,mul_pos_iff_of_pos_right ha.1]

theorem wall_pos {p : ℝ} (hp : 0 < p) : 0 < boundaryValue p := by
  have hh : √p < √(1+√p+p) := Real.sqrt_lt_sqrt hp.le (by linarith [sqrt_nonneg p])
  exact mul_pos (by positivity) (pow_pos (sub_pos.mpr hh) _)

/-- Remark 4.5. Frequencies can be chosen on opposite sides of any
prescribed finite scale. No numerical maximization is involved. -/
theorem rise (S : Spectrum) {p : ℝ} (hp : 0 < p) {δ : ℝ → ℝ}
    (hw : S.FlatWall δ) (h : (1+boundaryValue p)^2 / (4*boundaryValue p) < S.K) :
    narrowValue S.K < boundaryValue p ∧
    (∀ t : ℝ, 0 < t → ∃ x y, 0 < x ∧ x < t ∧ t < y ∧
      S.eta p x < S.eta p y ∧ narrowValue S.K < S.eta p y) ∧
    ¬ AntitoneOn (S.eta p) (Set.Ioi 0) := by
  have hb := wall_pos hp
  have hu := boundaryValue_lt_one hp
  have hk : 1 < S.K :=
    lt_trans ((lt_div_iff₀ (by positivity : 0 < 4*boundaryValue p)).mpr
      (by nlinarith only [sq_pos_of_pos (sub_pos.mpr hu)])) h
  have hs : S.StrictMoments :=
    (one_lt_div (pow_pos (S.moment_pos 2) 2)).mp hk
  obtain ⟨_,_,_,h0,_,hi,_⟩ := S.standing_wave_limits hs hw hp
  have hh := (threshold hk hb hu).mpr h
  obtain ⟨a,hlo,hhi⟩ := exists_between hh
  have pair (t : ℝ) (ht : 0 < t) : ∃ x y, 0 < x ∧ x < t ∧ t < y ∧
      S.eta p x < S.eta p y ∧ narrowValue S.K < S.eta p y := by
    have side : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x < t :=
      Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht))
    obtain ⟨x,⟨hx,xt⟩,ha⟩ := (side.and (h0.eventually (gt_mem_nhds hlo))).exists
    obtain ⟨y,hy,hb⟩ := ((eventually_gt_atTop t).and (hi.eventually (lt_mem_nhds hhi))).exists
    exact ⟨x,y,hx,xt,hy,ha.trans hb,hlo.trans hb⟩
  refine ⟨hh,pair,fun hn => ?_⟩
  obtain ⟨x,y,hx,ht,hy,he,_⟩ := pair _ one_pos
  exact he.not_ge (hn hx (zero_lt_one.trans hy) (ht.trans hy).le)

/-- The wall endpoint for air exceeds one eighth. -/
theorem air_wall : 1/8 < boundaryValue (71/100) := by
  let s := √(71/100:ℝ)
  have hs : 84/100 < s ∧ s < 85/100 := by
    have he : s^2 = 71/100 := Real.sq_sqrt (by norm_num)
    have hn : 0 ≤ s := sqrt_nonneg _
    constructor <;> nlinarith
  have ht : 159/100 < √(1+s+71/100) := by
    nlinarith [Real.sq_sqrt (by linarith [hs.1] : 0 ≤ 1+s+71/100),
      sqrt_nonneg (1+s+71/100)]
  change 1/8 < (1+71/100)/(1+s)^3 * (√(1+s+71/100)-s)^2
  rw [div_mul_eq_mul_div,lt_div_iff₀ (pow_pos (by linarith [hs.1] : 0 < 1+s) 3)]
  have h1 := pow_le_pow_left₀ (by linarith [hs.1] : 0 ≤ 1+s)
    (by linarith [hs.2] : 1+s ≤ 185/100) 3
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 74/100)
    (by linarith [hs.2] : 74/100 ≤ √(1+s+71/100)-s) 2
  linarith only [h1,h2]

/-- A concrete two-scale test using area fractions 99/100 and 1/100
and inverse-eigenvalue scale factors 1 and 10. The three moment inputs
are the dilation and disjoint-sum identities for the two components. -/
theorem air_bundle (S T : Spectrum) (hT : T.K = 33/32)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      S.moment j = (99/100 + (10:ℝ)^j/100)*T.moment j)
    {δ : ℝ → ℝ} (hw : S.FlatWall δ) :
    ¬ AntitoneOn (S.eta (71/100)) (Set.Ioi 0) := by
  have hk : 3 < S.K := by
    unfold Spectrum.K kurtosis at hT ⊢
    rw [h 1 (by decide) (by decide),h 2 (by decide) (by decide),h 3 (by decide) (by decide)]
    have ht := T.moment_pos 2
    rw [div_eq_iff (by positivity)] at hT
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [hT,sq_pos_of_pos ht]
  refine (rise S (by norm_num : (0:ℝ) < 71/100) hw ?_).2.2
  refine lt_trans ?_ hk
  have hu := boundaryValue_lt_one (by norm_num : (0:ℝ) < 71/100)
  have hl := air_wall
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

end Thermoviscous.Multiscale
