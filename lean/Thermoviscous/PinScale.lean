-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.TuningUnits

@[expose] public section
noncomputable section
namespace Thermoviscous.TuningUnits
open PhysicalModes Limits Filter Topology
open Limits.Wave (hybrid)

/-- Squared ratios of the actual scaled period to the acoustic and
temperature scales. All parameters are those of the tuned run. -/
theorem length_ratios (A : Pore) (G : Gas) (L : ℝ) {q : ℝ} (hq : 0 < q) :
    let a := stretch A G q * L
    (G.ω * a / G.cs)^2 = G.α/G.cs^2 * (A.s.eigen 0 * L^2) * (G.ω*q) ∧
    (G.g * a)^2 = G.α*(G.γ-1)*G.pr/G.cs^2 * (A.s.eigen 0 * L^2) *
      (G.ω*q/G.c^2) := by
  intro a
  have h1 := G.hω
  have h2 := G.α_pos
  have h3 := G.cs_pos
  have h4 := G.hg
  have h5 := G.pr_pos
  have h6 := G.gamma_sub_pos
  have hs : a^2 = q * A.s.eigen 0 / (G.ω/G.α) * L^2 := by
    unfold a
    rw [mul_pow,stretch_sq _ _ hq,areaFactor,TunedDuct.tuning,Pin.Spectrum.tau,
      div_inv_eq_mul,frequency]
  constructor
  · rw [div_pow,mul_pow,hs]
    field_simp
  · rw [mul_pow,hs,G.c_sq]
    field_simp

private theorem to_zero_of_square {f : ℕ → ℝ} (h : Tendsto (fun n => (f n)^2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def,Real.norm_eq_abs,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp h

theorem hybrid_multiplier {t : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (hz : Tendsto t atTop (𝓝[>] (0:ℝ))) :
    Tendsto (fun n => t n * radius hybrid (t n) / bestC (t n)^2) atTop (𝓝 0) := by
  let q := fun n => radius hybrid (t n)
  have hq : Tendsto q atTop (𝓝 0) := (radius_tendsto_small hybrid).comp hz
  have hr := ((continuous_R hybrid).tendsto 0).comp hq
  have hd := ((continuous_D hybrid).tendsto 0).comp hq
  rw [D_zero] at hd
  have h := ((hq.pow 2).mul (hr.pow 2)).div (hd.pow 3) (by norm_num)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have hv : Valid hybrid (q n) := (radius_spec hybrid (ht n)).1
  have hq' := hv.1
  have hd' := hv.2
  have hr' := hv.R_pos
  change q n ^ 2 * R hybrid (q n)^2 / D hybrid (q n)^3 =
    t n * q n / coupling hybrid (q n)^2
  have hl : t n = load hybrid (q n) := (radius_spec hybrid (ht n)).2.symm
  rw [hl,hv.coupling_sq,load,fraction]
  simp only [K,j,one_mul]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : ℕ → Pin.Spectrum} {r L : ℕ → ℝ} {c₀ : ℝ} {u : E} {φ : ℕ → E}
variable (holes : PinRates.SmallHole S r L c₀ atTop u φ)
include holes

theorem vanishing_eigen_area :
    Tendsto (fun i => (S i).eigen 0 * L i ^ 2) atTop (𝓝 0) := by
  have hi : Tendsto (fun i => L i / r i) atTop atTop := by
    simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp holes.sparse
  have ht := holes.capacity.mul (Real.tendsto_log_atTop.comp hi).inv_tendsto_atTop
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [holes.log_pos] with i h
  exact mul_inv_cancel_right₀ h.ne' _

theorem separated (hr : ∀ i, 0 < r i) (hl : ∀ i, 0 < L i)
    (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) :
    ∀ᶠ i in atTop, 0 < a i*r i ∧ 2*(a i*r i) < a i*L i := by
  have h := (tendsto_nhdsWithin_iff.mp holes.sparse).1
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi
  refine ⟨mul_pos (ha i) (hr i),?_⟩
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left (by linarith only [(div_lt_iff₀ (hl i)).1 hi]) (ha i)

/-- The power construction, with fixed positive frequency and coupling. -/
theorem fixed_eligibility (A : ℕ → Pore) (hs : ∀ i, (A i).s = S i) (G : Gas) :
    let a := fun i => stretch (A i) G 1 * L i
    Tendsto (fun i => G.ω * a i / G.cs) atTop (𝓝 0) ∧
    Tendsto (fun i => G.g * a i) atTop (𝓝 0) := by
  intro a
  have he := vanishing_eigen_area holes
  constructor
  · apply to_zero_of_square
    have h := (he.const_mul (G.α/G.cs^2)).mul_const (G.ω*1)
    rw [mul_zero,zero_mul] at h
    refine h.congr' (Eventually.of_forall fun i => ?_)
    simpa only [hs i] using (length_ratios (A i) G (L i) one_pos).1.symm
  · apply to_zero_of_square
    have h := (he.const_mul (G.α*(G.γ-1)*G.pr/G.cs^2)).mul_const (G.ω*1/G.c^2)
    rw [mul_zero,zero_mul] at h
    refine h.congr' (Eventually.of_forall fun i => ?_)
    simpa only [hs i] using (length_ratios (A i) G (L i) one_pos).2.symm

/-- Both separations of scale hold on every cofinal selection in the
joint small-conduction construction. The conductivity lower bound is
provided by pin_conductivity for parallel pin arrays. -/
theorem joint_eligibility (A : ℕ → Pore) (hs : ∀ i, (A i).s = S i) (G : Gas)
    (ha : ∀ i, G.κ ≤ (A i).ke) {P : ℝ} (hp : 0 < P)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (hz : Tendsto t atTop (𝓝[>] (0:ℝ)))
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    let Z := fun n => operatingGas (A (k n)) G hp (ht n)
    let a := fun n => stretch (A (k n)) (Z n) (radius hybrid (t n)) * L (k n)
    Tendsto (fun n => (Z n).ω * a n / (Z n).cs) atTop (𝓝 0) ∧
    Tendsto (fun n => (Z n).g * a n) atTop (𝓝 0) := by
  intro Z a
  let q := fun n => radius hybrid (t n)
  have hq : Tendsto q atTop (𝓝 0) := (radius_tendsto_small hybrid).comp hz
  have hq' (n : ℕ) : 0 < q n := (radius_spec hybrid (ht n)).1.1
  have he : Tendsto (fun n => (A (k n)).s.eigen 0 * L (k n)^2) atTop (𝓝 0) := by
    simp_rw [hs]
    exact (vanishing_eigen_area holes).comp hk
  have hw : Tendsto (fun n => (Z n).ω) atTop (𝓝 0) :=
    (vanishing_scale A G hp ha t ht hz k).1
  have hmul : Tendsto (fun n => (Z n).ω * q n / (Z n).c^2) atTop (𝓝 0) := by
    have ht' := (hybrid_multiplier ht hz).div_const (thetaSlope G P G.κ)
    rw [zero_div] at ht'
    refine squeeze_zero (fun n => div_nonneg (mul_pos (Z n).hω (hq' n)).le (sq_nonneg _)) ?_ ht'
    intro n
    have hθ : thetaSlope G P G.κ ≤ thetaSlope G P (A (k n)).ke := by
      unfold thetaSlope
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (ha _) G.hκ.le)
          (div_nonneg (by norm_num) (mul_nonneg G.gamma_sub_pos.le (sq_nonneg _))))
        (div_nonneg G.ν_pos.le (sq_nonneg _))
    rw [show (Z n).c = bestC (t n) from operatingGas_c _ _ _ _]
    change (t n / thetaSlope G P (A (k n)).ke * q n / bestC (t n)^2) ≤ _
    rw [div_mul_eq_mul_div,div_right_comm]
    exact div_le_div_of_nonneg_left (by
      exact div_nonneg (mul_pos (ht _) (hq' _)).le (sq_nonneg _))
      (thetaSlope_pos G hp G.hκ) hθ
  constructor
  · apply to_zero_of_square
    have h := (he.const_mul (G.α/G.cs^2)).mul (hw.mul hq)
    simp only [mul_zero] at h
    exact h.congr' (Eventually.of_forall fun n =>
      (length_ratios (A (k n)) (Z n) (L (k n)) (hq' n)).1.symm)
  · apply to_zero_of_square
    have h := (he.const_mul (G.α*(G.γ-1)*G.pr/G.cs^2)).mul hmul
    simp only [mul_zero] at h
    exact h.congr' (Eventually.of_forall fun n =>
      (length_ratios (A (k n)) (Z n) (L (k n)) (hq' n)).2.symm)

end Thermoviscous.TuningUnits
