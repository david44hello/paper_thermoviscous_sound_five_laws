-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Pin
public import Thermoviscous.Kurtosis
public import Thermoviscous.StandingWave
public import Thermoviscous.TransferMatch

@[expose] public section
noncomputable section
namespace Thermoviscous.PinRates

open Filter Topology Asymptotics
open Standing (channelSpectrum)
open scoped RealInnerProductSpace

set_option maxHeartbeats 800000

/-!
Theorem 4.4, sparse pins and the order of limits.

The analytical boundary consists of the Dirichlet spectral resolution
and Parseval data in Pin.Spectrum, the small-hole inputs in SmallHole,
and the classical form-domain criterion Standing.nonzeroTrace where
strictness and optimization are required.

The eigenfunction input is ordinary strong L² convergence after
rescaling the cell to unit side and extending by zero through the hole.
The projection identity uses the actual fluid area fraction.

The model boundary consists of H4, the spectral Rott response, and
the standing-wave work and drive equations in the imported modules.
The dimensional frequency is ω, the spectral frequency is ω / α,
and p is the Prandtl number. All positive p are included.

The logarithmically weighted errors below actually tend to zero.
No quantitative eigenfunction convergence is required.
-/

abbrev rightZero : Filter ℝ := 𝓝[>] (0 : ℝ)

private theorem positive_argument :
    ∀ᶠ t in rightZero, 0 < t :=
  self_mem_nhdsWithin

private theorem argument_limit :
    Tendsto (fun t : ℝ => t) rightZero (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem order_of_quotient {ι : Type*} {l : Filter ι}
    {f g : ι → ℝ} {b : ℝ}
    (h : Tendsto (fun i => f i / g i) l (𝓝 b))
    (hg : ∀ᶠ i in l, g i ≠ 0) :
    f =O[l] g := by
  refine IsBigO.of_bound (‖b‖ + 1) ?_
  filter_upwards [hg, (tendsto_order.1 h.norm).2 _ (lt_add_one _)]
    with i hi hb
  change ‖f i / g i‖ < ‖b‖ + 1 at hb
  rw [norm_div] at hb
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hi)).mp hb).le

private theorem order_of_product {ι : Type*} {l : Filter ι}
    {f g : ι → ℝ} {b : ℝ}
    (h : Tendsto (fun i => f i * g i) l (𝓝 b))
    (hg : ∀ᶠ i in l, g i ≠ 0) :
    f =O[l] (fun i => (g i)⁻¹) := by
  refine order_of_quotient (b := b) ?_
    (hg.mono fun _ hi => inv_ne_zero hi)
  simpa only [div_eq_mul_inv, inv_inv] using h

/-! ## Pointwise estimates on an actual probability spectrum -/

/-- The non-strict moment inequality also covers a single spectral atom. -/
theorem kurtosis_ge_one (S : Pin.Spectrum) :
    1 ≤ S.kurtosis := by
  let a := S.moment 1
  let b := S.moment 2
  have h :
      2 * a * b * S.moment 2 ≤
        a ^ 2 * S.moment 3 + b ^ 2 * S.moment 1 := by
    refine hasSum_le ?_ ((S.hasSum_moment 2).mul_left (2 * a * b))
      (((S.hasSum_moment 3).mul_left (a ^ 2)).add
        ((S.hasSum_moment 1).mul_left (b ^ 2)))
    intro i
    change 2 * a * b * S.momentTerm 2 i ≤
      a ^ 2 * S.momentTerm 3 i + b ^ 2 * S.momentTerm 1 i
    unfold Pin.Spectrum.momentTerm
    apply sub_nonneg.mp
    calc
      0 ≤ S.weight i * S.tau i * (a * S.tau i - b) ^ 2 :=
        mul_nonneg
          (mul_nonneg (S.weight_nonneg i) (S.tau_pos i).le)
          (sq_nonneg _)
      _ = _ := by ring
  rw [Pin.Spectrum.kurtosis,
    le_div_iff₀ (pow_pos (S.moment_pos 2) 2), one_mul]
  apply le_of_mul_le_mul_left _ (S.moment_pos 1)
  dsimp only [a, b] at h
  linear_combination h

/-- Remove the fundamental atom from both convergent series.
The higher-mode gap controls every inverse moment, including k = 0. -/
theorem moment_tail (S : Pin.Spectrum) {L c₀ : ℝ}
    (hc : 0 < c₀)
    (hg : ∀ n : ℕ, c₀ ≤ S.eigen (n + 1) * L ^ 2)
    (k : ℕ) :
    0 ≤ S.moment k - S.weight 0 / S.eigen 0 ^ k ∧
    S.moment k - S.weight 0 / S.eigen 0 ^ k ≤
      (1 - S.weight 0) * (L ^ 2 / c₀) ^ k := by
  have hw : HasSum (fun n : ℕ => S.weight (n + 1))
      (1 - S.weight 0) := by
    simpa only [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr S.mass
  have ht : HasSum
      (fun n : ℕ => S.weight (n + 1) / S.eigen (n + 1) ^ k)
      (S.moment k - S.weight 0 / S.eigen 0 ^ k) := by
    simpa only [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (S.hasSum_inverse_powers k)
  refine ⟨hasSum_le ?_ hasSum_zero ht,
    hasSum_le ?_ ht (hw.mul_right ((L ^ 2 / c₀) ^ k))⟩
  · intro n
    exact div_nonneg (S.weight_nonneg (n + 1))
      (pow_nonneg (S.eigen_pos (n + 1)).le k)
  · intro n
    have hτ : 1 / S.eigen (n + 1) ≤ L ^ 2 / c₀ := by
      rw [div_le_div_iff₀ (S.eigen_pos (n + 1)) hc,
        one_mul, mul_comm (L ^ 2)]
      exact hg n
    have hp := pow_le_pow_left₀
      (one_div_pos.mpr (S.eigen_pos (n + 1))).le hτ k
    rw [div_pow, one_pow] at hp
    simpa only [← mul_div_assoc, mul_one] using
      mul_le_mul_of_nonneg_left hp (S.weight_nonneg (n + 1))

/-- The normalized moments decrease with their order. -/
theorem scaled_succ_le (S : Pin.Spectrum) (k : ℕ) :
    S.scaledMoment (k + 1) ≤ S.scaledMoment k := by
  refine hasSum_le ?_ (S.hasSum_scaledMoment (k + 1))
    (S.hasSum_scaledMoment k)
  intro i
  apply mul_le_mul_of_nonneg_left _ (S.weight_nonneg i)
  rw [pow_succ]
  exact mul_le_of_le_one_right
    (pow_nonneg (S.normalized_ratio_bounds i).1 k)
    (S.normalized_ratio_bounds i).2

/-- Only the first normalized tail is needed to control the ratio.
The fundamental weight cancels from the leading terms. -/
theorem kurtosis_tail (S : Pin.Spectrum) {L c₀ : ℝ}
    (hc : 0 < c₀)
    (hg : ∀ n : ℕ, c₀ ≤ S.eigen (n + 1) * L ^ 2) :
    (S.kurtosis - 1) * S.scaledMoment 2 ≤
      (1 - S.weight 0) * (S.eigen 0 * L ^ 2) / c₀ := by
  have h₂ := S.scaledMoment_pos 2
  have h₃ : S.scaledMoment 3 ≤ S.scaledMoment 2 :=
    scaled_succ_le S 2
  have hu : S.kurtosis * S.scaledMoment 2 ≤ S.scaledMoment 1 := by
    rw [← S.scaled_kurtosis, pow_two, ← div_div,
      div_mul_cancel₀ _ h₂.ne']
    exact (div_le_iff₀ h₂).mpr
      (mul_le_mul_of_nonneg_left h₃ (S.scaledMoment_pos 1).le)
  have ht := (moment_tail S hc hg 1).2
  simp only [pow_one] at ht
  calc
    (S.kurtosis - 1) * S.scaledMoment 2 =
        S.kurtosis * S.scaledMoment 2 - S.scaledMoment 2 := by
      rw [sub_mul, one_mul]
    _ ≤ S.scaledMoment 1 - S.weight 0 :=
      sub_le_sub hu (S.scaledMoment_bounds 2).1
    _ = S.eigen 0 * (S.moment 1 - S.weight 0 / S.eigen 0) := by
      rw [Pin.Spectrum.scaledMoment, pow_one, mul_sub,
        mul_div_cancel₀ _ S.fundamental_pos.ne']
    _ ≤ S.eigen 0 * ((1 - S.weight 0) * (L ^ 2 / c₀)) :=
      mul_le_mul_of_nonneg_left ht S.fundamental_pos.le
    _ = (1 - S.weight 0) * (S.eigen 0 * L ^ 2) / c₀ := by
      ring

/-- Exact factorization of the efficiency deficit at the endpoint. -/
theorem deficit_identity {k : ℝ} (hk : 1 ≤ k) :
    1 - Moment.eta k =
      2 * (Real.sqrt k - Real.sqrt (k - 1)) * Real.sqrt (k - 1) := by
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hk₁ : 0 ≤ k - 1 := sub_nonneg.mpr hk
  unfold Moment.eta
  nlinarith only [Real.sq_sqrt hk₀, Real.sq_sqrt hk₁]

/-! ## Identification of the ordered narrow-pore optimum -/

/-- The viscous resistance in the printed transfer quotient. -/
def resistanceAt (S : Pin.Spectrum) (p α ω : ℝ) : ℝ :=
  Rott.r (S.response ((ω / α) / p))

theorem resistance_channel (S : Pin.Spectrum) {p : ℝ}
    (hp : 0 < p) (α ω : ℝ) :
    resistanceAt S p α ω =
      (channelSpectrum S).resistance p (ω / α) :=
  (TransferMatch.resistance_eq S hp.ne' (ω / α)).symm

/-- The inner limit in eta is the optimized positive-engine-domain
limit of Kurtosis.Coeff.best, with its empty-domain convention. -/
def optimizedNarrow (S : Pin.Spectrum) (p α : ℝ) : ℝ :=
  limUnder rightZero
    (fun ω => (channelSpectrum S).eta p (ω / α))

theorem optimized_limits (S : Pin.Spectrum)
    (hs : Standing.nonzeroTrace S) {p α : ℝ}
    (hp : 0 < p) (hα : 0 < α) :
    (∀ ω : ℝ, 0 < ω →
      Tendsto (fun t : ℝ =>
        ((channelSpectrum S).channel p (ω / α)).best
          (t * resistanceAt S p α ω))
        rightZero (𝓝 ((channelSpectrum S).eta p (ω / α)))) ∧
    Tendsto (fun ω => (channelSpectrum S).eta p (ω / α))
      rightZero (𝓝 (Moment.eta S.kurtosis)) := by
  have hm := Standing.channel_moments S hs
  refine ⟨?_, (channelSpectrum S).tendsto_narrow_frequency hm hp hα⟩
  intro ω hω
  rw [resistance_channel S hp α ω]
  exact (channelSpectrum S).tendsto_optimized hm hp (div_pos hω hα)

theorem optimizedNarrow_eq (S : Pin.Spectrum)
    (hs : Standing.nonzeroTrace S) {p α : ℝ}
    (hp : 0 < p) (hα : 0 < α) :
    optimizedNarrow S p α = Moment.eta S.kurtosis :=
  (optimized_limits S hs hp hα).2.limUnder_eq

/-! ## Small-hole perturbation inputs and their consequences -/

section Sparse

variable {ι E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
Use the unit square torus with its unit-norm constant u.
The function φ i is the rescaled, normalized, zero-extended
fundamental eigenfunction, with the sign chosen toward u.

The classical perturbation inputs are capacity, gap and ground.
The projection field is the definition of the normalized constant
forcing weight, using the circular hole's exact area.

The eigenvalues in F retain their dimensional normalization.
The gap is written for all indices above zero because Pin.Spectrum
itself only encodes minimality of the fundamental eigenvalue.
-/
structure SmallHole (F : ι → Pin.Spectrum) (r L : ι → ℝ)
    (c₀ : ℝ) (l : Filter ι) (u : E) (φ : ι → E) : Prop where
  sparse : Tendsto (fun i => r i / L i) l rightZero
  capacity : Tendsto
    (fun i => (F i).eigen 0 * L i ^ 2 * Real.log (L i / r i))
    l (𝓝 (2 * Real.pi))
  gap_pos : 0 < c₀
  gap : ∀ᶠ i in l, ∀ n : ℕ, c₀ ≤ (F i).eigen (n + 1) * L i ^ 2
  unit_norm : ‖u‖ = 1
  ground : Tendsto φ l (𝓝 u)
  projection : ∀ᶠ i in l,
    (F i).weight 0 =
      ⟪u, φ i⟫ ^ 2 / (1 - Real.pi * (r i / L i) ^ 2)

namespace SmallHole

variable {F : ι → Pin.Spectrum} {r L : ι → ℝ}
variable {c₀ : ℝ} {l : Filter ι} {u : E} {φ : ι → E}
variable (h : SmallHole F r L c₀ l u φ)

include h

theorem log_pos :
    ∀ᶠ i in l, 0 < Real.log (L i / r i) := by
  have ht : ∀ᶠ t in rightZero, t < 1 :=
    argument_limit.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [h.sparse.eventually positive_argument,
    h.sparse.eventually ht] with i hlo hhi
  apply Real.log_pos
  rw [← inv_div, ← one_div]
  exact (one_lt_div hlo).mpr hhi

/-- Derive concentration from the L² eigenfunction input and area. -/
theorem weight_limit :
    Tendsto (fun i => (F i).weight 0) l (𝓝 1) := by
  have hρ : Tendsto (fun i => r i / L i) l (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp h.sparse).1
  have hi : Tendsto (fun i => ⟪u, φ i⟫) l (𝓝 ⟪u, u⟫) :=
    tendsto_const_nhds.inner h.ground
  rw [real_inner_self_eq_norm_sq, h.unit_norm, one_pow] at hi
  have hd : Tendsto (fun i => 1 - Real.pi * (r i / L i) ^ 2)
      l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((hρ.pow 2).const_mul Real.pi)
  have hw := (hi.pow 2).div hd one_ne_zero
  rw [one_pow, div_one] at hw
  exact hw.congr' (h.projection.mono fun _ he => he.symm)

/-- The printed dimensional moment remainder O(L^(2k)). -/
theorem moment_order (k : ℕ) :
    (fun i => (F i).moment k -
      (F i).weight 0 / (F i).eigen 0 ^ k) =O[l]
        (fun i => L i ^ (2 * k)) := by
  refine IsBigO.of_bound ((c₀⁻¹) ^ k) ?_
  filter_upwards [h.gap] with i hi
  obtain ⟨ha, hb⟩ := moment_tail (F i) h.gap_pos hi k
  rw [Real.norm_eq_abs, abs_of_nonneg ha, Real.norm_eq_abs,
    pow_mul, abs_of_nonneg (pow_nonneg (sq_nonneg (L i)) k)]
  calc
    _ ≤ (1 - (F i).weight 0) * (L i ^ 2 / c₀) ^ k := hb
    _ ≤ (L i ^ 2 / c₀) ^ k := by
      have hn := pow_nonneg
        (div_nonneg (sq_nonneg (L i)) h.gap_pos.le) k
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (sub_le_self (1 : ℝ) ((F i).weight_nonneg 0)) hn
    _ = (c₀⁻¹) ^ k * (L i ^ 2) ^ k := by
      rw [div_eq_mul_inv, mul_pow, mul_comm]

/-- Retaining the vanishing higher-mode mass gives a little-o
improvement over the printed kurtosis bound. -/
theorem log_kurtosis :
    Tendsto
      (fun i => ((F i).kurtosis - 1) * Real.log (L i / r i))
      l (𝓝 0) := by
  have hw := h.weight_limit
  have h₂ := Pin.pin_moment_concentration F hw 2
  have hone : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1) :=
    tendsto_const_nhds
  have hu := (((hone.sub hw).mul h.capacity).div_const c₀).div
    h₂ one_ne_zero
  simp only [sub_self, zero_mul, zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu ?_ ?_
  · filter_upwards [h.log_pos] with i hi
    exact mul_nonneg (sub_nonneg.mpr (kurtosis_ge_one (F i))) hi.le
  · filter_upwards [h.gap, h.log_pos] with i hi hl
    change ((F i).kurtosis - 1) * Real.log (L i / r i) ≤
      ((1 - (F i).weight 0) *
        ((F i).eigen 0 * L i ^ 2 * Real.log (L i / r i)) / c₀) /
          (F i).scaledMoment 2
    apply (le_div_iff₀ ((F i).scaledMoment_pos 2)).mpr
    calc
      _ = ((F i).kurtosis - 1) * (F i).scaledMoment 2 *
          Real.log (L i / r i) := by ring
      _ ≤ ((1 - (F i).weight 0) *
          ((F i).eigen 0 * L i ^ 2) / c₀) *
          Real.log (L i / r i) :=
        mul_le_mul_of_nonneg_right
          (kurtosis_tail (F i) h.gap_pos hi) hl.le
      _ = _ := by ring

/-- The square-root loss of rate comes from the efficiency radical. -/
theorem sqrt_log_deficit :
    Tendsto
      (fun i => (1 - Moment.eta (F i).kurtosis) *
        Real.sqrt (Real.log (L i / r i)))
      l (𝓝 0) := by
  have hk := Pin.pin_kurtosis_limit F h.weight_limit
  have hf : Continuous
      (fun k : ℝ => 2 * (Real.sqrt k - Real.sqrt (k - 1))) := by
    fun_prop
  have ht := ((hf.tendsto 1).comp hk).mul
    ((Real.continuous_sqrt.tendsto 0).comp h.log_kurtosis)
  rw [Real.sqrt_zero, mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  have hi := kurtosis_ge_one (F i)
  change 2 * (Real.sqrt (F i).kurtosis -
      Real.sqrt ((F i).kurtosis - 1)) *
      Real.sqrt (((F i).kurtosis - 1) * Real.log (L i / r i)) =
    (1 - Moment.eta (F i).kurtosis) * Real.sqrt (Real.log (L i / r i))
  rw [deficit_identity hi, Real.sqrt_mul (sub_nonneg.mpr hi)]
  ring

/-- Both logarithmic error orders for sparse pins. -/
theorem logarithmic_rates :
    ((fun i => (F i).kurtosis - 1) =O[l]
      (fun i => (Real.log (L i / r i))⁻¹)) ∧
    ((fun i => 1 - Moment.eta (F i).kurtosis) =O[l]
      (fun i => (Real.sqrt (Real.log (L i / r i)))⁻¹)) := by
  refine ⟨order_of_product h.log_kurtosis ?_,
    order_of_product h.sqrt_log_deficit ?_⟩
  · exact h.log_pos.mono fun _ hi => hi.ne'
  · exact h.log_pos.mono fun _ hi => (Real.sqrt_pos.mpr hi).ne'

/-- The one-sided statements use the Dirichlet form-domain obstruction.
The quantitative estimates above do not require this strictness. -/
theorem strict_limits
    (hs : ∀ᶠ i in l, Standing.nonzeroTrace (F i)) :
    Tendsto (fun i => (F i).kurtosis) l (𝓝[>] (1 : ℝ)) ∧
    Tendsto (fun i => 1 - Moment.eta (F i).kurtosis) l rightZero := by
  refine ⟨tendsto_nhdsWithin_iff.mpr
    ⟨Pin.pin_kurtosis_limit F h.weight_limit, ?_⟩,
    tendsto_nhdsWithin_iff.mpr
      ⟨Pin.pin_efficiency_deficit_limit F h.weight_limit, ?_⟩⟩
  · filter_upwards [hs] with i hi
    exact Standing.strict_kurtosis (F i) hi
  · filter_upwards [hs] with i hi
    exact sub_pos.mpr
      (Moment.subunit _ (Standing.strict_kurtosis (F i) hi)).2

/-- Transfer the rate to the actual iterated optimized limit. -/
theorem optimized_rate
    (hs : ∀ᶠ i in l, Standing.nonzeroTrace (F i))
    {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    (∀ᶠ i in l,
      optimizedNarrow (F i) p α = Moment.eta (F i).kurtosis) ∧
    Tendsto (fun i => optimizedNarrow (F i) p α)
      l (𝓝[<] (1 : ℝ)) ∧
    ((fun i => 1 - optimizedNarrow (F i) p α) =O[l]
      (fun i => (Real.sqrt (Real.log (L i / r i)))⁻¹)) := by
  have he : ∀ᶠ i in l,
      optimizedNarrow (F i) p α = Moment.eta (F i).kurtosis :=
    hs.mono fun i hi => optimizedNarrow_eq (F i) hi hp hα
  refine ⟨he, tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · refine (Pin.pin_efficiency_limit F h.weight_limit).congr' ?_
    filter_upwards [he] with i hi
    exact hi.symm
  · filter_upwards [hs, he] with i hi hei
    change optimizedNarrow (F i) p α < 1
    rw [hei]
    exact (Moment.subunit _ (Standing.strict_kurtosis (F i) hi)).2
  · have ht : Tendsto
        (fun i => (1 - optimizedNarrow (F i) p α) *
          Real.sqrt (Real.log (L i / r i)))
        l (𝓝 0) := by
      refine h.sqrt_log_deficit.congr' ?_
      filter_upwards [he] with i hi
      rw [hi]
    exact order_of_product ht
      (h.log_pos.mono fun _ hi => (Real.sqrt_pos.mpr hi).ne')

end SmallHole

end Sparse

/-! ## Fixed imposed gradient and the order of limits -/

/-- H4 with cs the sound speed and g the magnitude of the
logarithmic background gradient. -/
def lambdaAt (γ cs g ω : ℝ) : ℝ :=
  (γ - 1) * (ω / (cs * g)) ^ 2

def lambdaFactor (γ cs g : ℝ) : ℝ :=
  (γ - 1) / (cs * g) ^ 2

def fixedDrag (S : Pin.Spectrum) (p α γ cs g ω : ℝ) : ℝ :=
  lambdaAt γ cs g ω * resistanceAt S p α ω

def dragSlope (S : Pin.Spectrum) (p α γ cs g : ℝ) : ℝ :=
  lambdaFactor γ cs g * (α * p / (2 * S.moment 1))

theorem lambda_factor (γ cs g ω : ℝ) :
    lambdaAt γ cs g ω = lambdaFactor γ cs g * ω ^ 2 := by
  unfold lambdaAt lambdaFactor
  rw [div_pow]
  ring

/-- The H4 coupling c = sqrt(Λ p) gives exactly the drag of the
continued Rott element, including p = 1. -/
theorem drag_element (S : Pin.Spectrum) {p γ : ℝ}
    (hp : 0 < p) (hγ : 1 < γ) (α cs g ω : ℝ) :
    fixedDrag S p α γ cs g ω =
      (TransferMatch.element S p
        (Real.sqrt (lambdaAt γ cs g ω * p)) (ω / α)).drag := by
  have hn : 0 ≤ lambdaAt γ cs g ω :=
    mul_nonneg (sub_nonneg.mpr hγ.le) (sq_nonneg _)
  change lambdaAt γ cs g ω * resistanceAt S p α ω =
    (Real.sqrt (lambdaAt γ cs g ω * p)) ^ 2 / p *
      resistanceAt S p α ω
  rw [Real.sq_sqrt (mul_nonneg hn hp.le), mul_div_cancel_right₀ _ hp.ne']

theorem lambda_limit (γ cs g : ℝ) :
    Tendsto (fun ω => lambdaAt γ cs g ω / ω ^ 2)
      rightZero (𝓝 (lambdaFactor γ cs g)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [positive_argument] with ω hω
  rw [lambda_factor, mul_div_cancel_right₀ _ (pow_ne_zero 2 hω.ne')]

/-- The pole is obtained by cancelling the frequency factor in the
actual squared modulus of the viscous complement. -/
theorem resistance_limit (S : Pin.Spectrum) {p α : ℝ}
    (hp : 0 < p) (hα : 0 < α) :
    Tendsto (fun ω => resistanceAt S p α ω * ω)
      rightZero (𝓝 (α * p / (2 * S.moment 1))) := by
  have hy : Tendsto (fun ω : ℝ => ω / α / p)
      rightZero (𝓝 0) := by
    simpa only [zero_div] using
      (argument_limit.div_const α).div_const p
  have hr := S.damped_tendsto_moment 1 hy
  have hd := S.modulusSq_tendsto hy
  rw [S.modulusSq_zero] at hd
  have hm := S.moment_pos 1
  have ht := (hr.const_mul (α * p)).div
    (hd.const_mul 2) (by positivity)
  have he : α * p * S.moment 1 / (2 * S.moment 1 ^ 2) =
      α * p / (2 * S.moment 1) := by
    field_simp
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [positive_argument] with ω hω
  change α * p * S.damped 1 (ω / α / p) /
      (2 * S.modulusSq (ω / α / p)) =
    resistanceAt S p α ω * ω
  rw [resistance_channel S hp α ω,
    TransferMatch.resistance_pin S hp (div_pos hω hα)]
  have hn := S.modulusSq_pos (ω / α / p)
  field_simp

/-- At fixed gradient the normalized drag has a finite linear slope. -/
theorem fixed_drag_limit (S : Pin.Spectrum) (γ cs g : ℝ)
    {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    Tendsto (fun ω => fixedDrag S p α γ cs g ω / ω)
      rightZero (𝓝 (dragSlope S p α γ cs g)) := by
  unfold dragSlope
  refine ((resistance_limit S hp hα).const_mul
    (lambdaFactor γ cs g)).congr' ?_
  filter_upwards [positive_argument] with ω hω
  rw [fixedDrag, lambda_factor, eq_div_iff hω.ne']
  ring

theorem dragSlope_pos (S : Pin.Spectrum) {p α γ cs g : ℝ}
    (hp : 0 < p) (hα : 0 < α) (hγ : 1 < γ)
    (hc : 0 < cs) (hg : 0 < g) :
    0 < dragSlope S p α γ cs g := by
  have hm := S.moment_pos 1
  have hγ' := sub_pos.mpr hγ
  unfold dragSlope lambdaFactor
  positivity

/-- The channel drag rates in the stated order of limits. -/
theorem fixed_gradient_orders (S : Pin.Spectrum) (γ cs g : ℝ)
    {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    (lambdaAt γ cs g =O[rightZero] (fun ω => ω ^ 2)) ∧
    (resistanceAt S p α =O[rightZero] (fun ω => ω⁻¹)) ∧
    (fixedDrag S p α γ cs g =O[rightZero] (fun ω => ω)) := by
  have hn : ∀ᶠ ω in rightZero, ω ≠ 0 :=
    positive_argument.mono fun _ hω => hω.ne'
  exact ⟨order_of_quotient (lambda_limit γ cs g)
      (hn.mono fun _ hω => pow_ne_zero 2 hω),
    order_of_product (resistance_limit S hp hα) hn,
    order_of_quotient (fixed_drag_limit S γ cs g hp hα) hn⟩

/-- At fixed frequency, t denotes the independent parameter Λ. -/
theorem drag_first (S : Pin.Spectrum) (p α ω : ℝ) :
    Tendsto (fun t : ℝ => t * resistanceAt S p α ω)
      rightZero (𝓝 0) ∧
    Tendsto (fun t : ℝ => t * resistanceAt S p α ω / ω)
      rightZero (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t * resistanceAt S p α ω)
      rightZero (𝓝 0) := by
    simpa only [zero_mul] using
      argument_limit.mul_const (resistanceAt S p α ω)
  exact ⟨ht, by simpa only [zero_div] using ht.div_const ω⟩

/-- The iterated and fixed-gradient paths differ already in the
coefficient of ω in the drag. Both underlying limits exist. -/
theorem drag_order_of_limits (S : Pin.Spectrum) {p α γ cs g : ℝ}
    (hp : 0 < p) (hα : 0 < α) (hγ : 1 < γ)
    (hc : 0 < cs) (hg : 0 < g) :
    Tendsto (fun ω => limUnder rightZero
        (fun t : ℝ => t * resistanceAt S p α ω / ω))
      rightZero (𝓝 0) ∧
    Tendsto (fun ω => fixedDrag S p α γ cs g ω / ω)
      rightZero (𝓝 (dragSlope S p α γ cs g)) ∧
    0 < dragSlope S p α γ cs g := by
  refine ⟨?_, fixed_drag_limit S γ cs g hp hα,
    dragSlope_pos S hp hα hγ hc hg⟩
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun ω => ?_)
  exact (drag_first S p α ω).2.limUnder_eq.symm

/-! ## Comparison with all four narrow-pore transfer coefficients -/

private theorem frequency_slope {f : ℝ → ℝ} {a α : ℝ}
    (hα : 0 < α)
    (hf : Tendsto (fun x => f x / x) rightZero (𝓝 a)) :
    Tendsto (fun ω => f (ω / α) / ω)
      rightZero (𝓝 (a / α)) := by
  have hx : Tendsto (fun ω : ℝ => ω / α) rightZero rightZero := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [zero_div] using argument_limit.div_const α
    · filter_upwards [positive_argument] with ω hω
      exact div_pos hω hα
  refine ((hf.comp hx).div_const α).congr'
    (Eventually.of_forall fun ω => ?_)
  change f (ω / α) / (ω / α) / α = f (ω / α) / ω
  rw [div_div, div_mul_cancel₀ _ hα.ne']

private theorem compare_slope {d f : ℝ → ℝ} {a b α : ℝ}
    (hα : 0 < α)
    (hd : Tendsto (fun ω => d ω / ω) rightZero (𝓝 a))
    (hf : Tendsto (fun x => f x / x) rightZero (𝓝 b))
    (hb : b ≠ 0) :
    Tendsto (fun ω => d ω / f (ω / α))
      rightZero (𝓝 (a / (b / α))) := by
  have ht := hd.div (frequency_slope hα hf) (div_ne_zero hb hα.ne')
  refine ht.congr' ?_
  filter_upwards [positive_argument] with ω hω
  change d ω / ω / (f (ω / α) / ω) = d ω / f (ω / α)
  rw [div_div_div_cancel_right₀ hω.ne']

/-- The four ratios have nonzero finite limits. The negative ratio
for C records the standard standing-wave branch near zero frequency.
All coefficients are computed from the same spectrum as the drag. -/
theorem fixed_gradient_comparison (S : Pin.Spectrum)
    {p α γ cs g : ℝ}
    (hp : 0 < p) (hα : 0 < α) (hγ : 1 < γ)
    (hc : 0 < cs) (hg : 0 < g) :
    let d := dragSlope S p α γ cs g
    let a := S.moment 1 / 2
    let b := S.moment 2 / (2 * S.moment 1)
    let e := S.moment 3 / (2 * S.moment 1 ^ 2)
    let R := fixedDrag S p α γ cs g
    0 < d ∧ 0 < a ∧ 0 < b ∧ 0 < e ∧
    Tendsto (fun ω => R ω / S.A (ω / α))
      rightZero (𝓝 (d / (a / α))) ∧
    Tendsto (fun ω => R ω / S.B p (ω / α))
      rightZero (𝓝 (d / (b / α))) ∧
    Tendsto (fun ω => R ω / S.C p (ω / α))
      rightZero (𝓝 (d / ((-b) / α))) ∧
    Tendsto (fun ω => R ω / S.D p (ω / α))
      rightZero (𝓝 (d / (e / α))) := by
  intro d a b e R
  have h₁ := S.moment_pos 1
  have h₂ := S.moment_pos 2
  have h₃ := S.moment_pos 3
  have ha : 0 < a := by
    unfold a
    positivity
  have hb : 0 < b := by
    unfold b
    positivity
  have he : 0 < e := by
    unfold e
    positivity
  have hd : Tendsto (fun ω => R ω / ω) rightZero (𝓝 d) :=
    fixed_drag_limit S γ cs g hp hα
  obtain ⟨hA, hB, hC, hD⟩ := S.leading_coefficients p hp
  exact ⟨dragSlope_pos S hp hα hγ hc hg, ha, hb, he,
    compare_slope hα hd hA ha.ne',
    compare_slope hα hd hB hb.ne',
    compare_slope hα hd hC (neg_ne_zero.mpr hb.ne'),
    compare_slope hα hd hD he.ne'⟩

end Thermoviscous.PinRates
