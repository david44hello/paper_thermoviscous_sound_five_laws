-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis
@[expose] public section
noncomputable section
namespace Thermoviscous.Pin

open Filter Topology
open scoped ComplexConjugate

/-!
The frequency variable is x = ω / α_th and p is the Prandtl number.
The fundamental mode has index 0.

The spectral resolution of the Dirichlet operator and Parseval's identity
are outside inputs, represented by `Spectrum`. No moment summability,
Taylor coefficients or transfer-function limits are assumed.

The two-frequency resolvent kernel below permits cancellation before
division by 1 - p. This gives the continuous extension at p = 1 directly.
-/

structure Spectrum where
  weight : ℕ → ℝ
  eigen : ℕ → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  mass : HasSum weight 1
  fundamental_pos : 0 < eigen 0
  minimal : ∀ i, eigen 0 ≤ eigen i

namespace Spectrum

variable (S : Spectrum)

theorem eigen_pos (i : ℕ) : 0 < S.eigen i :=
  S.fundamental_pos.trans_le (S.minimal i)

def tau (i : ℕ) : ℝ := (S.eigen i)⁻¹

theorem tau_pos (i : ℕ) : 0 < S.tau i :=
  inv_pos.mpr (S.eigen_pos i)

theorem tau_le (i : ℕ) : S.tau i ≤ S.tau 0 := by
  simpa only [tau, one_div] using
    (one_div_le_one_div_of_le S.fundamental_pos (S.minimal i))

theorem exists_positive_weight : ∃ i, 0 < S.weight i := by
  by_contra hn
  have hz : S.weight = fun _ => 0 := by
    funext i
    exact le_antisymm (le_of_not_gt (fun hi => hn ⟨i, hi⟩))
      (S.weight_nonneg i)
  have hs := S.mass
  rw [hz] at hs
  exact one_ne_zero (hs.unique hasSum_zero)

def momentTerm (k i : ℕ) : ℝ := S.weight i * S.tau i ^ k

def moment (k : ℕ) : ℝ := ∑' i, S.momentTerm k i

theorem momentTerm_nonneg (k i : ℕ) : 0 ≤ S.momentTerm k i :=
  mul_nonneg (S.weight_nonneg i) (pow_nonneg (S.tau_pos i).le k)

theorem momentTerm_le (k i : ℕ) :
    S.momentTerm k i ≤ S.weight i * S.tau 0 ^ k :=
  mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (S.tau_pos i).le (S.tau_le i) k)
    (S.weight_nonneg i)

theorem hasSum_moment (k : ℕ) :
    HasSum (S.momentTerm k) (S.moment k) := by
  have hu : Summable (fun i => S.weight i * S.tau 0 ^ k) :=
    (S.mass.mul_right (S.tau 0 ^ k)).summable
  exact (Summable.of_nonneg_of_le
    (S.momentTerm_nonneg k) (S.momentTerm_le k) hu).hasSum

theorem hasSum_inverse_powers (k : ℕ) :
    HasSum (fun i => S.weight i / S.eigen i ^ k) (S.moment k) := by
  have he : (fun i => S.weight i / S.eigen i ^ k) =
      S.momentTerm k := by
    funext i
    simp only [momentTerm, tau, div_eq_mul_inv, inv_pow]
  rw [he]
  exact S.hasSum_moment k

theorem moment_zero : S.moment 0 = 1 := by
  simpa [moment, momentTerm] using S.mass.tsum_eq

theorem moment_pos (k : ℕ) : 0 < S.moment k := by
  obtain ⟨i, hi⟩ := S.exists_positive_weight
  have ht : 0 < S.momentTerm k i :=
    mul_pos hi (pow_pos (S.tau_pos i) k)
  have hs := S.hasSum_moment k
  have hle : S.momentTerm k i ≤ ∑' j, S.momentTerm k j :=
    hs.summable.le_tsum i (fun j _ => S.momentTerm_nonneg k j)
  exact ht.trans_le hle

theorem moment_upper (k : ℕ) : S.moment k ≤ S.tau 0 ^ k := by
  have h := hasSum_le (S.momentTerm_le k)
    (S.hasSum_moment k) (S.mass.mul_right (S.tau 0 ^ k))
  simpa only [one_mul] using h

/-!
Write Rₖ(x) for the single-frequency sum and Jₖ(x,y) for
the sum with both real resolvent denominators. In particular,

  Rₖ(x) = Σ wᵢ τᵢᵏ / (1 + x² τᵢ²),
  Jₖ(x,y) = Σ wᵢ τᵢᵏ / ((1 + x² τᵢ²)(1 + y² τᵢ²)).

All these series converge absolutely, uniformly under the same
summable majorant for fixed k.
-/

def kernelTerm (k : ℕ) (x y : ℝ) (i : ℕ) : ℝ :=
  S.momentTerm k i /
    ((1 + (x * S.tau i) ^ 2) * (1 + (y * S.tau i) ^ 2))

def kernel (k : ℕ) (x y : ℝ) : ℝ :=
  ∑' i, S.kernelTerm k x y i

def damped (k : ℕ) (x : ℝ) : ℝ := S.kernel k x 0

theorem kernelTerm_nonneg (k : ℕ) (x y : ℝ) (i : ℕ) :
    0 ≤ S.kernelTerm k x y i := by
  unfold kernelTerm
  exact div_nonneg (S.momentTerm_nonneg k i) (by positivity)

theorem kernelTerm_le (k : ℕ) (x y : ℝ) (i : ℕ) :
    S.kernelTerm k x y i ≤ S.momentTerm k i := by
  have hx : 1 ≤ 1 + (x * S.tau i) ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  have hy : 1 ≤ 1 + (y * S.tau i) ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  unfold kernelTerm
  apply div_le_self (S.momentTerm_nonneg k i)
  exact hx.trans (le_mul_of_one_le_right (zero_le_one.trans hx) hy)

theorem hasSum_kernel (k : ℕ) (x y : ℝ) :
    HasSum (S.kernelTerm k x y) (S.kernel k x y) := by
  exact (Summable.of_nonneg_of_le
    (S.kernelTerm_nonneg k x y) (S.kernelTerm_le k x y)
    (S.hasSum_moment k).summable).hasSum

theorem kernel_pos (k : ℕ) (x y : ℝ) : 0 < S.kernel k x y := by
  obtain ⟨i, hi⟩ := S.exists_positive_weight
  have ht : 0 < S.kernelTerm k x y i := by
    unfold kernelTerm momentTerm
    exact div_pos (mul_pos hi (pow_pos (S.tau_pos i) k)) (by positivity)
  have hle : S.kernelTerm k x y i ≤ ∑' j, S.kernelTerm k x y j :=
    (S.hasSum_kernel k x y).summable.le_tsum i
      (fun j _ => S.kernelTerm_nonneg k x y j)
  exact ht.trans_le hle

theorem kernel_le_moment (k : ℕ) (x y : ℝ) :
    S.kernel k x y ≤ S.moment k :=
  hasSum_le (S.kernelTerm_le k x y)
    (S.hasSum_kernel k x y) (S.hasSum_moment k)

theorem damped_pos (k : ℕ) (x : ℝ) : 0 < S.damped k x :=
  S.kernel_pos k x 0

theorem damped_le_moment (k : ℕ) (x : ℝ) :
    S.damped k x ≤ S.moment k :=
  S.kernel_le_moment k x 0

theorem kernel_zero (k : ℕ) : S.kernel k 0 0 = S.moment k := by
  simp [kernel, kernelTerm, moment]

theorem damped_zero (k : ℕ) : S.damped k 0 = S.moment k :=
  S.kernel_zero k

theorem kernel_swap (k : ℕ) (x y : ℝ) :
    S.kernel k x y = S.kernel k y x := by
  unfold kernel
  apply tsum_congr
  intro i
  unfold kernelTerm
  rw [mul_comm (1 + (x * S.tau i) ^ 2) (1 + (y * S.tau i) ^ 2)]

theorem damped_neg (k : ℕ) (x : ℝ) :
    S.damped k (-x) = S.damped k x := by
  unfold damped kernel
  apply tsum_congr
  intro i
  simp [kernelTerm, neg_mul]

/-- Exact decomposition obtained by inserting the second denominator. -/
theorem split_first (k : ℕ) (x y : ℝ) :
    S.damped k x =
      S.kernel k x y + y ^ 2 * S.kernel (k + 2) x y := by
  have he : S.kernelTerm k x 0 =
      (fun i => S.kernelTerm k x y i +
        y ^ 2 * S.kernelTerm (k + 2) x y i) := by
    funext i
    have hx : 0 < 1 + (x * S.tau i) ^ 2 := by positivity
    have hy : 0 < 1 + (y * S.tau i) ^ 2 := by positivity
    simp only [kernelTerm, momentTerm, pow_add, zero_mul,
      zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_one]
    field_simp
  have hs := S.hasSum_kernel k x 0
  rw [he] at hs
  exact hs.unique ((S.hasSum_kernel k x y).add
    ((S.hasSum_kernel (k + 2) x y).mul_left (y ^ 2)))

theorem split_second (k : ℕ) (x y : ℝ) :
    S.damped k y =
      S.kernel k x y + x ^ 2 * S.kernel (k + 2) x y := by
  rw [S.split_first k y x, S.kernel_swap k y x,
    S.kernel_swap (k + 2) y x]

/-- Exact Stieltjes moment expansion with a bounded remainder. -/
theorem moment_decomposition (k : ℕ) (x : ℝ) :
    S.moment k = S.damped k x + x ^ 2 * S.damped (k + 2) x := by
  have h := S.split_second k x 0
  rw [S.damped_zero] at h
  exact h

theorem damped_error (k : ℕ) (x : ℝ) :
    0 ≤ S.moment k - S.damped k x ∧
    S.moment k - S.damped k x ≤ x ^ 2 * S.moment (k + 2) := by
  have he : S.moment k - S.damped k x =
      x ^ 2 * S.damped (k + 2) x := by
    rw [S.moment_decomposition k x]
    ring
  rw [he]
  exact ⟨mul_nonneg (sq_nonneg _) (S.damped_pos (k + 2) x).le,
    mul_le_mul_of_nonneg_left (S.damped_le_moment (k + 2) x)
      (sq_nonneg _)⟩

section KernelLimits

variable {ι : Type*} {L : Filter ι}
variable {u v : ι → ℝ} {a b : ℝ}

private theorem real_const_limit (L : Filter ι) (c : ℝ) :
    Tendsto (fun _ : ι => c) L (𝓝 c) :=
  tendsto_const_nhds

/-- Joint continuity follows from domination by the genuine inverse moment. -/
theorem kernel_tendsto (k : ℕ)
    (hu : Tendsto u L (𝓝 a)) (hv : Tendsto v L (𝓝 b)) :
    Tendsto (fun z => S.kernel k (u z) (v z)) L
      (𝓝 (S.kernel k a b)) := by
  unfold kernel
  refine tendsto_tsum_of_dominated_convergence
    (S.hasSum_moment k).summable ?_ ?_
  · intro i
    have ht := real_const_limit L (S.tau i)
    have h1 := real_const_limit L 1
    have hx := h1.add ((hu.mul ht).pow 2)
    have hy := h1.add ((hv.mul ht).pow 2)
    unfold kernelTerm
    exact (real_const_limit L (S.momentTerm k i)).div
      (hx.mul hy) (by positivity)
  · refine Eventually.of_forall ?_
    intro z i
    rw [Real.norm_eq_abs,
      abs_of_nonneg (S.kernelTerm_nonneg k (u z) (v z) i)]
    exact S.kernelTerm_le k (u z) (v z) i

theorem damped_tendsto (k : ℕ) (hu : Tendsto u L (𝓝 a)) :
    Tendsto (fun z => S.damped k (u z)) L (𝓝 (S.damped k a)) :=
  S.kernel_tendsto k hu (real_const_limit L 0)

theorem kernel_tendsto_moment (k : ℕ)
    (hu : Tendsto u L (𝓝 0)) (hv : Tendsto v L (𝓝 0)) :
    Tendsto (fun z => S.kernel k (u z) (v z)) L (𝓝 (S.moment k)) := by
  have h := S.kernel_tendsto k hu hv
  rw [S.kernel_zero] at h
  exact h

theorem damped_tendsto_moment (k : ℕ) (hu : Tendsto u L (𝓝 0)) :
    Tendsto (fun z => S.damped k (u z)) L (𝓝 (S.moment k)) := by
  have h := S.damped_tendsto k hu
  rw [S.damped_zero] at h
  exact h

end KernelLimits

/-!
The modal response is f(x) = Σ wᵢ/(1 + i x τᵢ).
The following two HasSum statements establish both coordinates of that
complex series. The expansion has explicit fourth and fifth order
remainders bounded by the corresponding inverse moments.
-/

def pole (x : ℝ) (i : ℕ) : ℂ :=
  (S.weight i : ℂ) / (⟨1, x * S.tau i⟩ : ℂ)

def response (x : ℝ) : ℂ :=
  ⟨S.damped 0 x, -(x * S.damped 1 x)⟩

theorem response_modes (x : ℝ) :
    HasSum (fun i => (S.pole x i).re) (S.response x).re ∧
    HasSum (fun i => (S.pole x i).im) (S.response x).im := by
  constructor
  · have he : (fun i => (S.pole x i).re) =
        S.kernelTerm 0 x 0 := by
      funext i
      simp [pole, Complex.div_re, Complex.normSq_apply,
        kernelTerm, momentTerm, pow_two]
    rw [he]
    exact S.hasSum_kernel 0 x 0
  · have he : (fun i => (S.pole x i).im) =
        (fun i => (-x) * S.kernelTerm 1 x 0 i) := by
      funext i
      simp [pole, Complex.div_im, Complex.normSq_apply,
        kernelTerm, momentTerm, pow_two]; ring
    rw [he]
    change HasSum (fun i => (-x) * S.kernelTerm 1 x 0 i)
      (-(x * S.damped 1 x))
    rw [← neg_mul]
    exact (S.hasSum_kernel 1 x 0).mul_left (-x)

theorem response_neg (x : ℝ) :
    S.response (-x) = conj (S.response x) := by
  apply Complex.ext <;> simp [response, S.damped_neg, neg_mul]

theorem response_real_loss (x : ℝ) :
    1 - (S.response x).re = x ^ 2 * S.damped 2 x := by
  have h : (1 : ℝ) = S.damped 0 x + x ^ 2 * S.damped 2 x :=
    S.moment_zero.symm.trans (S.moment_decomposition 0 x)
  change 1 - S.damped 0 x = _
  rw [h]
  ring

theorem response_expansion (x : ℝ) :
    (S.response x).re =
      1 - S.moment 2 * x ^ 2 + x ^ 4 * S.damped 4 x ∧
    (S.response x).im =
      -S.moment 1 * x + S.moment 3 * x ^ 3 -
        x ^ 5 * S.damped 5 x := by
  have h0 : (1 : ℝ) = S.damped 0 x + x ^ 2 * S.damped 2 x :=
    S.moment_zero.symm.trans (S.moment_decomposition 0 x)
  have h1 : S.moment 1 = S.damped 1 x + x ^ 2 * S.damped 3 x :=
    S.moment_decomposition 1 x
  have h2 : S.moment 2 = S.damped 2 x + x ^ 2 * S.damped 4 x :=
    S.moment_decomposition 2 x
  have h3 : S.moment 3 = S.damped 3 x + x ^ 2 * S.damped 5 x :=
    S.moment_decomposition 3 x
  constructor
  · change S.damped 0 x = _
    rw [h0, h2]
    ring
  · change -(x * S.damped 1 x) = _
    rw [h1, h3]
    ring

theorem response_remainder_bounds (x : ℝ) :
    |(S.response x).re - (1 - S.moment 2 * x ^ 2)| ≤
      |x| ^ 4 * S.moment 4 ∧
    |(S.response x).im -
      (-S.moment 1 * x + S.moment 3 * x ^ 3)| ≤
      |x| ^ 5 * S.moment 5 := by
  obtain ⟨hr, hi⟩ := S.response_expansion x
  constructor
  · have he : (S.response x).re - (1 - S.moment 2 * x ^ 2) =
        x ^ 4 * S.damped 4 x := by
      rw [hr]
      ring
    rw [he, abs_mul, abs_pow, abs_of_pos (S.damped_pos 4 x)]
    exact mul_le_mul_of_nonneg_left (S.damped_le_moment 4 x)
      (by positivity)
  · have he : (S.response x).im -
        (-S.moment 1 * x + S.moment 3 * x ^ 3) =
        -(x ^ 5 * S.damped 5 x) := by
      rw [hi]
      ring
    rw [he, abs_neg, abs_mul, abs_pow, abs_of_pos (S.damped_pos 5 x)]
    exact mul_le_mul_of_nonneg_left (S.damped_le_moment 5 x)
      (by positivity)

/-!
The reduced denominator Z satisfies 1 - f(y) = y Z(y).
Its squared modulus remains strictly positive at zero frequency.
-/

def reducedDen (y : ℝ) : ℂ :=
  ⟨y * S.damped 2 y, S.damped 1 y⟩

def modulusSq (y : ℝ) : ℝ :=
  (y * S.damped 2 y) ^ 2 + S.damped 1 y ^ 2

theorem reducedDen_ne (y : ℝ) : S.reducedDen y ≠ 0 := by
  intro h
  have he : S.damped 1 y = 0 := congrArg Complex.im h
  exact (S.damped_pos 1 y).ne' he

theorem modulusSq_pos (y : ℝ) : 0 < S.modulusSq y :=
  add_pos_of_nonneg_of_pos (sq_nonneg _)
    (pow_pos (S.damped_pos 1 y) 2)

theorem modulusSq_zero : S.modulusSq 0 = S.moment 1 ^ 2 := by
  simp [modulusSq, S.damped_zero]

theorem normSq_reducedDen (y : ℝ) :
    Complex.normSq (S.reducedDen y) = S.modulusSq y := by
  simp [Complex.normSq_apply, reducedDen, modulusSq, pow_two]

theorem loss_factor (y : ℝ) :
    1 - S.response y = (y : ℂ) * S.reducedDen y := by
  apply Complex.ext
  · rw [Complex.sub_re, Complex.one_re, S.response_real_loss]
    simp [reducedDen, Complex.mul_re]; ring
  · simp [response, reducedDen, Complex.mul_im]

theorem normSq_loss (y : ℝ) :
    Complex.normSq (1 - S.response y) = y ^ 2 * S.modulusSq y := by
  rw [S.loss_factor]
  simp [Complex.normSq_apply, reducedDen, modulusSq,
    Complex.mul_re, Complex.mul_im]; ring

theorem loss_ne_zero (y : ℝ) (hy : y ≠ 0) :
    1 - S.response y ≠ 0 := by
  rw [S.loss_factor]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  exact mul_ne_zero hy' (S.reducedDen_ne y)

/-!
For x = p y the divided numerator is defined without division by 1 - p.
The same expression at -p gives the conjugate transfer function H.
-/

def dividedNumerator (p x y : ℝ) : ℂ :=
  ⟨(1 + p) * y * S.kernel 2 x y,
    S.kernel 1 x y - x * y * S.kernel 3 x y⟩

theorem response_difference (p y : ℝ) :
    S.response (p * y) - S.response y =
      ((1 - (p : ℂ)) * (y : ℂ)) *
        S.dividedNumerator p (p * y) y := by
  apply Complex.ext
  · rw [Complex.sub_re]
    change S.damped 0 (p * y) - S.damped 0 y = _
    rw [S.split_first 0 (p * y) y, S.split_second 0 (p * y) y]
    simp [dividedNumerator, Complex.mul_re, Complex.mul_im]; ring
  · rw [Complex.sub_im]
    change -(p * y * S.damped 1 (p * y)) -
      (-(y * S.damped 1 y)) = _
    rw [S.split_first 1 (p * y) y, S.split_second 1 (p * y) y]
    simp [dividedNumerator, Complex.mul_re, Complex.mul_im]; ring

/-- The numerator of D has an exact cubic factor. -/
theorem dissipation_difference (p y : ℝ) :
    -(S.response (p * y)).im + p * (S.response y).im =
      ((1 - p ^ 2) * y ^ 2) *
        ((p * y) * S.kernel 3 (p * y) y) := by
  change -(-(p * y * S.damped 1 (p * y))) +
    p * (-(y * S.damped 1 y)) = _
  rw [S.split_first 1 (p * y) y, S.split_second 1 (p * y) y]
  ring

def G (p x : ℝ) : ℂ :=
  S.dividedNumerator p x (x / p) / S.reducedDen (x / p)

def H (p x : ℝ) : ℂ := S.G (-p) x

def A (x : ℝ) : ℝ := -(S.response x).im / 2

def B (p x : ℝ) : ℝ := -(S.G p x).im / 2

def C (p x : ℝ) : ℝ := (S.H p x).im / 2

def dSlope (p x : ℝ) : ℝ :=
  S.kernel 3 x (x / p) / (2 * S.modulusSq (x / p))

def D (p x : ℝ) : ℝ := x * S.dSlope p x

/-- Agreement with the printed Rott quotient off the removable singularity. -/
theorem G_formula (p x : ℝ) (hp : p ≠ 0) (hp1 : p ≠ 1)
    (hx : x ≠ 0) :
    S.G p x =
      (S.response x - S.response (x / p)) /
        ((1 - (p : ℂ)) * (1 - S.response (x / p))) := by
  have hxy : p * (x / p) = x := by
    field_simp
  have hf := S.response_difference p (x / p)
  rw [hxy] at hf
  have hc : (1 : ℂ) - (p : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hp1.symm
  have hy : ((x / p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_ne_zero hx hp)
  unfold G
  rw [hf, S.loss_factor (x / p),
    ← mul_assoc (1 - (p : ℂ)) ((x / p : ℝ) : ℂ) (S.reducedDen (x / p))]
  exact (mul_div_mul_left _ _ (mul_ne_zero hc hy)).symm

theorem H_formula (p x : ℝ) (hp : 0 < p) (hx : x ≠ 0) :
    S.H p x =
      (S.response x - conj (S.response (x / p))) /
        ((1 + (p : ℂ)) * (1 - conj (S.response (x / p)))) := by
  unfold H
  rw [S.G_formula (-p) x (neg_ne_zero.mpr hp.ne') (by linarith) hx,
    div_neg, S.response_neg, Complex.ofReal_neg, sub_neg_eq_add]

theorem A_formula (x : ℝ) :
    S.A x = (-S.response x).im / 2 := by
  simp [A]

theorem B_formula (p x : ℝ) (hp : 0 < p) (hp1 : p ≠ 1)
    (hx : x ≠ 0) :
    S.B p x =
      -((S.response x - S.response (x / p)) /
        ((1 - (p : ℂ)) * (1 - S.response (x / p)))).im / 2 := by
  rw [B, S.G_formula p x hp.ne' hp1 hx]

theorem C_formula (p x : ℝ) (hp : 0 < p) (hx : x ≠ 0) :
    S.C p x =
      ((S.response x - conj (S.response (x / p))) /
        ((1 + (p : ℂ)) * (1 - conj (S.response (x / p))))).im / 2 := by
  rw [C, S.H_formula p x hp hx]

theorem D_formula (p x : ℝ) (hp : 0 < p) (hp1 : p ≠ 1)
    (hx : x ≠ 0) :
    S.D p x =
      (-(S.response x).im + p * (S.response (x / p)).im) /
        (2 * (1 - p ^ 2) * Complex.normSq (1 - S.response (x / p))) := by
  have hxy : p * (x / p) = x := by
    field_simp
  have hn := S.dissipation_difference p (x / p)
  rw [hxy] at hn
  have hp2 : 1 - p ^ 2 ≠ 0 := by
    rw [show 1 - p ^ 2 = (1 - p) * (1 + p) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hp1.symm) (by positivity)
  have hy : x / p ≠ 0 := div_ne_zero hx hp.ne'
  have hf : (1 - p ^ 2) * (x / p) ^ 2 ≠ 0 :=
    mul_ne_zero hp2 (pow_ne_zero 2 hy)
  have he :
      2 * (1 - p ^ 2) * ((x / p) ^ 2 * S.modulusSq (x / p)) =
        ((1 - p ^ 2) * (x / p) ^ 2) * (2 * S.modulusSq (x / p)) := by
    ring
  unfold D dSlope
  rw [hn, S.normSq_loss (x / p), he, mul_div_mul_left _ _ hf]
  ring

theorem A_pos (x : ℝ) (hx : 0 < x) : 0 < S.A x := by
  change 0 < -(-(x * S.damped 1 x)) / 2
  rw [neg_neg]
  exact div_pos (mul_pos hx (S.damped_pos 1 x)) (by norm_num)

theorem D_pos (p x : ℝ) (hx : 0 < x) : 0 < S.D p x := by
  unfold D dSlope
  exact mul_pos hx (div_pos (S.kernel_pos 3 x (x / p))
    (mul_pos (by norm_num) (S.modulusSq_pos (x / p))))

/-!
The imaginary part of the reduced transfer function has a factor x.
Keeping the factor outside the quotient avoids a singular limit at x = 0.
-/

def imSlope (p x : ℝ) : ℝ :=
  let y := x / p
  ((S.kernel 1 x y - x * y * S.kernel 3 x y) * S.damped 2 y -
    (1 + p) * S.kernel 2 x y * S.damped 1 y) /
      S.modulusSq y / p

theorem G_im (p x : ℝ) :
    (S.G p x).im = x * S.imSlope p x := by
  unfold G
  rw [Complex.div_im, S.normSq_reducedDen]
  dsimp [dividedNumerator, reducedDen, imSlope]
  ring

theorem imSlope_zero (p : ℝ) (hp : p ≠ 0) :
    S.imSlope p 0 = -(S.moment 2 / S.moment 1) := by
  have hm := (S.moment_pos 1).ne'
  simp only [imSlope, zero_div, S.kernel_zero, S.damped_zero,
    S.modulusSq_zero, zero_mul, sub_zero]
  field_simp; ring

theorem dSlope_zero (p : ℝ) :
    S.dSlope p 0 = S.moment 3 / (2 * S.moment 1 ^ 2) := by
  simp only [dSlope, zero_div, S.kernel_zero, S.modulusSq_zero]

theorem A_factor (x : ℝ) :
    S.A x = x * (S.damped 1 x / 2) := by
  change -(-(x * S.damped 1 x)) / 2 = _
  ring

theorem B_factor (p x : ℝ) :
    S.B p x = x * (-S.imSlope p x / 2) := by
  rw [B, S.G_im]
  ring

theorem C_factor (p x : ℝ) :
    S.C p x = x * (S.imSlope (-p) x / 2) := by
  rw [C, H, S.G_im]
  ring

section TransferLimits

variable {ι : Type*} {L : Filter ι}
variable {u q : ι → ℝ} {a b : ℝ}

private theorem complex_pair_limit
    {r s : ι → ℝ} {c d : ℝ}
    (hr : Tendsto r L (𝓝 c)) (hs : Tendsto s L (𝓝 d)) :
    Tendsto (fun z => (⟨r z, s z⟩ : ℂ)) L (𝓝 (⟨c, d⟩ : ℂ)) := by
  have hcoe : Continuous (fun t : ℝ => (t : ℂ)) := by
    fun_prop
  have hr' : Tendsto (fun z => (r z : ℂ)) L (𝓝 (c : ℂ)) :=
    (hcoe.tendsto c).comp hr
  have hs' : Tendsto (fun z => (s z : ℂ)) L (𝓝 (d : ℂ)) :=
    (hcoe.tendsto d).comp hs
  have hI : Tendsto (fun _ : ι => Complex.I) L (𝓝 Complex.I) :=
    tendsto_const_nhds
  have he (v w : ℝ) :
      (v : ℂ) + (w : ℂ) * Complex.I = (⟨v, w⟩ : ℂ) := by
    apply Complex.ext <;> simp
  simpa only [he] using hr'.add (hs'.mul hI)

theorem modulusSq_tendsto (hu : Tendsto u L (𝓝 a)) :
    Tendsto (fun z => S.modulusSq (u z)) L (𝓝 (S.modulusSq a)) := by
  have hr := hu.mul (S.damped_tendsto 2 hu)
  have hi := S.damped_tendsto 1 hu
  exact (hr.pow 2).add (hi.pow 2)

theorem reducedDen_tendsto (hu : Tendsto u L (𝓝 a)) :
    Tendsto (fun z => S.reducedDen (u z)) L (𝓝 (S.reducedDen a)) := by
  exact complex_pair_limit (hu.mul (S.damped_tendsto 2 hu))
    (S.damped_tendsto 1 hu)

theorem G_tendsto
    (hq : Tendsto q L (𝓝 b)) (hu : Tendsto u L (𝓝 a)) (hb : b ≠ 0) :
    Tendsto (fun z => S.G (q z) (u z)) L (𝓝 (S.G b a)) := by
  have hy := hu.div hq hb
  have h1 := S.kernel_tendsto 1 hu hy
  have h2 := S.kernel_tendsto 2 hu hy
  have h3 := S.kernel_tendsto 3 hu hy
  have hr := (((real_const_limit L 1).add hq).mul hy).mul h2
  have hi := h1.sub ((hu.mul hy).mul h3)
  have hn :
      Tendsto (fun z => S.dividedNumerator (q z) (u z) (u z / q z))
        L (𝓝 (S.dividedNumerator b a (a / b))) :=
    complex_pair_limit hr hi
  exact hn.div (S.reducedDen_tendsto hy) (S.reducedDen_ne (a / b))

theorem imSlope_tendsto
    (hq : Tendsto q L (𝓝 b)) (hu : Tendsto u L (𝓝 a)) (hb : b ≠ 0) :
    Tendsto (fun z => S.imSlope (q z) (u z)) L
      (𝓝 (S.imSlope b a)) := by
  have hy := hu.div hq hb
  have h1 := S.kernel_tendsto 1 hu hy
  have h2 := S.kernel_tendsto 2 hu hy
  have h3 := S.kernel_tendsto 3 hu hy
  have hv := S.damped_tendsto 1 hy
  have hr := S.damped_tendsto 2 hy
  have ht := (h1.sub ((hu.mul hy).mul h3)).mul hr
  have hs := (((real_const_limit L 1).add hq).mul h2).mul hv
  exact ((ht.sub hs).div (S.modulusSq_tendsto hy)
    (S.modulusSq_pos (a / b)).ne').div hq hb

theorem dSlope_tendsto
    (hq : Tendsto q L (𝓝 b)) (hu : Tendsto u L (𝓝 a)) (hb : b ≠ 0) :
    Tendsto (fun z => S.dSlope (q z) (u z)) L
      (𝓝 (S.dSlope b a)) := by
  have hy := hu.div hq hb
  have hn := S.kernel_tendsto 3 hu hy
  have hd := (real_const_limit L 2).mul (S.modulusSq_tendsto hy)
  exact hn.div hd (mul_ne_zero (by norm_num) (S.modulusSq_pos (a / b)).ne')

theorem D_tendsto
    (hq : Tendsto q L (𝓝 b)) (hu : Tendsto u L (𝓝 a)) (hb : b ≠ 0) :
    Tendsto (fun z => S.D (q z) (u z)) L (𝓝 (S.D b a)) :=
  hu.mul (S.dSlope_tendsto hq hu hb)

end TransferLimits

/-- Both printed quotients have the stated removable extension at Pr = 1. -/
theorem removable_pr_one (x : ℝ) (hx : x ≠ 0) :
    Tendsto
      (fun p : ℝ =>
        (S.response x - S.response (x / p)) /
          ((1 - (p : ℂ)) * (1 - S.response (x / p))))
      (𝓝[≠] (1 : ℝ)) (𝓝 (S.G 1 x)) ∧
    Tendsto
      (fun p : ℝ =>
        (-(S.response x).im + p * (S.response (x / p)).im) /
          (2 * (1 - p ^ 2) * Complex.normSq (1 - S.response (x / p))))
      (𝓝[≠] (1 : ℝ)) (𝓝 (S.D 1 x)) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[≠] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ p in 𝓝[≠] (1 : ℝ), 0 < p :=
    hp.eventually (Ioi_mem_nhds zero_lt_one)
  have hne : ∀ᶠ p in 𝓝[≠] (1 : ℝ), p ≠ 1 :=
    self_mem_nhdsWithin
  have hu := real_const_limit (𝓝[≠] (1 : ℝ)) x
  constructor
  · refine (S.G_tendsto hp hu one_ne_zero).congr' ?_
    filter_upwards [hpos, hne] with p hp' hp1
    exact S.G_formula p x hp'.ne' hp1 hx
  · refine (S.D_tendsto hp hu one_ne_zero).congr' ?_
    filter_upwards [hpos, hne] with p hp' hp1
    exact S.D_formula p x hp' hp1 hx

theorem G_at_one (x : ℝ) :
    S.G 1 x =
      (⟨2 * x * S.kernel 2 x x,
        S.kernel 1 x x - x ^ 2 * S.kernel 3 x x⟩ : ℂ) /
        S.reducedDen x := by
  unfold G
  rw [div_one]
  have he : S.dividedNumerator 1 x x =
      (⟨2 * x * S.kernel 2 x x,
        S.kernel 1 x x - x ^ 2 * S.kernel 3 x x⟩ : ℂ) := by
    apply Complex.ext <;> simp only [dividedNumerator] <;> ring
  rw [he]

theorem D_at_one (x : ℝ) :
    S.D 1 x = x * S.kernel 3 x x / (2 * S.modulusSq x) := by
  simp only [D, dSlope, div_one]
  ring

/-!
The following limit lemma converts the exact factorizations into
first-order asymptotics on the positive-frequency side.
-/

private theorem linear_ratio_limit {g : ℝ → ℝ} {c : ℝ}
    (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 c))
    (f : ℝ → ℝ) (hf : ∀ x, f x = x * g x) :
    Tendsto (fun x => f x / x) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  refine hg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  change g x = f x / x
  rw [hf x]
  field_simp

/-- The four leading coefficients in the dimensional spectral frequency. -/
theorem leading_coefficients (p : ℝ) (hp : 0 < p) :
    Tendsto (fun x => S.A x / x) (𝓝[>] (0 : ℝ))
      (𝓝 (S.moment 1 / 2)) ∧
    Tendsto (fun x => S.B p x / x) (𝓝[>] (0 : ℝ))
      (𝓝 (S.moment 2 / (2 * S.moment 1))) ∧
    Tendsto (fun x => S.C p x / x) (𝓝[>] (0 : ℝ))
      (𝓝 (-(S.moment 2 / (2 * S.moment 1)))) ∧
    Tendsto (fun x => S.D p x / x) (𝓝[>] (0 : ℝ))
      (𝓝 (S.moment 3 / (2 * S.moment 1 ^ 2))) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h2 := real_const_limit (𝓝[>] (0 : ℝ)) 2
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hp' := real_const_limit (𝓝[>] (0 : ℝ)) p
  have hn' := real_const_limit (𝓝[>] (0 : ℝ)) (-p)
  have hn : -p ≠ 0 := neg_ne_zero.mpr hp.ne'
  have ha := (S.damped_tendsto_moment 1 hx).div h2 h2ne
  have hb := (S.imSlope_tendsto hp' hx hp.ne').neg.div h2 h2ne
  have hc := (S.imSlope_tendsto hn' hx hn).div h2 h2ne
  have hd := S.dSlope_tendsto hp' hx hp.ne'
  have hm := (S.moment_pos 1).ne'
  have hb0 : -S.imSlope p 0 / 2 =
      S.moment 2 / (2 * S.moment 1) := by
    rw [S.imSlope_zero p hp.ne']
    field_simp
  have hc0 : S.imSlope (-p) 0 / 2 =
      -(S.moment 2 / (2 * S.moment 1)) := by
    rw [S.imSlope_zero (-p) hn]
    field_simp
  rw [hb0] at hb
  rw [hc0] at hc
  rw [S.dSlope_zero] at hd
  refine ⟨linear_ratio_limit ha S.A (S.A_factor),
    linear_ratio_limit hb (S.B p) (S.B_factor p),
    linear_ratio_limit hc (S.C p) (S.C_factor p), ?_⟩
  exact linear_ratio_limit hd (S.D p) (fun _ => rfl)

/-- The positive standing-wave branch is selected at sufficiently small x. -/
theorem eventually_standard_branch (p : ℝ) (hp : 0 < p) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < S.B p x ∧ S.C p x < 0 := by
  obtain ⟨_, hb, hc, _⟩ := S.leading_coefficients p hp
  have hm : 0 < S.moment 2 / (2 * S.moment 1) :=
    div_pos (S.moment_pos 2) (mul_pos (by norm_num) (S.moment_pos 1))
  have hbe : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < S.B p x / x :=
    hb.eventually (Ioi_mem_nhds hm)
  have hce : ∀ᶠ x in 𝓝[>] (0 : ℝ), S.C p x / x < 0 :=
    hc.eventually (Iio_mem_nhds (neg_neg_of_pos hm))
  filter_upwards [self_mem_nhdsWithin, hbe, hce] with x hx hbx hcx
  have hx' : 0 < x := hx
  constructor
  · simpa only [zero_mul] using (lt_div_iff₀ hx').mp hbx
  · simpa only [zero_mul] using (div_lt_iff₀ hx').mp hcx

def kurtosis : ℝ :=
  S.moment 1 * S.moment 3 / S.moment 2 ^ 2

theorem leading_ratio :
    (S.moment 1 / 2) * (S.moment 3 / (2 * S.moment 1 ^ 2)) /
      ((S.moment 2 / (2 * S.moment 1)) *
        (S.moment 2 / (2 * S.moment 1))) = S.kurtosis := by
  have h1 := (S.moment_pos 1).ne'
  have h2 := (S.moment_pos 2).ne'
  unfold kurtosis
  field_simp

/-- The low-frequency value of AD/(B|C|) is the spectral kurtosis. -/
theorem low_frequency_kurtosis (p : ℝ) (hp : 0 < p) :
    Tendsto (fun x => S.A x * S.D p x / (S.B p x * |S.C p x|))
      (𝓝[>] (0 : ℝ)) (𝓝 S.kurtosis) := by
  obtain ⟨ha, hb, hc, hd⟩ := S.leading_coefficients p hp
  have hm : 0 < S.moment 2 / (2 * S.moment 1) :=
    div_pos (S.moment_pos 2) (mul_pos (by norm_num) (S.moment_pos 1))
  have hcn := hc.neg
  rw [neg_neg] at hcn
  have ht := (ha.mul hd).div (hb.mul hcn) (mul_ne_zero hm.ne' hm.ne')
  rw [S.leading_ratio] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    S.eventually_standard_branch p hp] with x hx hbc
  have hx' : 0 < x := hx
  have hB : S.B p x ≠ 0 := hbc.1.ne'
  have hC : S.C p x ≠ 0 := hbc.2.ne
  change (S.A x / x) * (S.D p x / x) /
      ((S.B p x / x) * (-(S.C p x / x))) =
    S.A x * S.D p x / (S.B p x * |S.C p x|)
  rw [abs_of_neg hbc.2]
  field_simp

/-!
For pin arrays the relevant moments are normalized by λ₀ᵏ.
Ordering alone puts every normalized modal contribution between zero
and its probability weight. The fundamental contribution equals w₀.
-/

def scaledMoment (k : ℕ) : ℝ :=
  S.eigen 0 ^ k * S.moment k

theorem hasSum_scaledMoment (k : ℕ) :
    HasSum (fun i => S.weight i * (S.eigen 0 / S.eigen i) ^ k)
      (S.scaledMoment k) := by
  have he : (fun i => S.weight i * (S.eigen 0 / S.eigen i) ^ k) =
      (fun i => S.eigen 0 ^ k * S.momentTerm k i) := by
    funext i
    unfold momentTerm tau
    rw [div_eq_mul_inv, mul_pow]
    ring
  rw [he]
  exact (S.hasSum_moment k).mul_left (S.eigen 0 ^ k)

theorem normalized_ratio_bounds (i : ℕ) :
    0 ≤ S.eigen 0 / S.eigen i ∧ S.eigen 0 / S.eigen i ≤ 1 := by
  exact ⟨div_nonneg S.fundamental_pos.le (S.eigen_pos i).le,
    (div_le_iff₀ (S.eigen_pos i)).mpr
      (by simpa only [one_mul] using S.minimal i)⟩

theorem scaledTerm_nonneg (k i : ℕ) :
    0 ≤ S.weight i * (S.eigen 0 / S.eigen i) ^ k :=
  mul_nonneg (S.weight_nonneg i)
    (pow_nonneg (S.normalized_ratio_bounds i).1 k)

theorem scaledTerm_le (k i : ℕ) :
    S.weight i * (S.eigen 0 / S.eigen i) ^ k ≤ S.weight i := by
  obtain ⟨hl, hu⟩ := S.normalized_ratio_bounds i
  have hpow : (S.eigen 0 / S.eigen i) ^ k ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hl hu k
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hpow (S.weight_nonneg i)

/-- The exact squeeze, valid for every nonnegative integer moment. -/
theorem scaledMoment_bounds (k : ℕ) :
    S.weight 0 ≤ S.scaledMoment k ∧ S.scaledMoment k ≤ 1 := by
  have hs := S.hasSum_scaledMoment k
  constructor
  · have hl := hs.summable.le_tsum 0
      (fun j _ => S.scaledTerm_nonneg k j)
    rw [hs.tsum_eq, div_self S.fundamental_pos.ne',
      one_pow, mul_one] at hl
    exact hl
  · exact hasSum_le (S.scaledTerm_le k) hs S.mass

theorem scaledMoment_error (k : ℕ) :
    0 ≤ 1 - S.scaledMoment k ∧
    1 - S.scaledMoment k ≤ 1 - S.weight 0 := by
  obtain ⟨hl, hu⟩ := S.scaledMoment_bounds k
  exact ⟨sub_nonneg.mpr hu, sub_le_sub_left hl 1⟩

theorem scaledMoment_pos (k : ℕ) : 0 < S.scaledMoment k :=
  mul_pos (pow_pos S.fundamental_pos k) (S.moment_pos k)

theorem scaled_kurtosis :
    S.scaledMoment 1 * S.scaledMoment 3 / S.scaledMoment 2 ^ 2 =
      S.kurtosis := by
  have he := S.fundamental_pos.ne'
  have hm := (S.moment_pos 2).ne'
  unfold scaledMoment kurtosis
  field_simp

end Spectrum

/-!
The parameter filter can be the right-hand limit of r/L at zero,
or a sequence of perforated cells. The geometric input is convergence
of the fundamental weight to one. A uniform higher-mode gap and a
small-hole eigenvalue rate are unnecessary for these qualitative limits.
-/

section PinConcentration

variable {ι : Type*} {L : Filter ι}
variable (F : ι → Spectrum)

theorem pin_moment_concentration
    (hw : Tendsto (fun z => (F z).weight 0) L (𝓝 1)) (k : ℕ) :
    Tendsto (fun z => (F z).scaledMoment k) L (𝓝 1) := by
  have hu : Tendsto (fun _ : ι => (1 : ℝ)) L (𝓝 1) :=
    tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hw hu
    (fun z => ((F z).scaledMoment_bounds k).1)
    (fun z => ((F z).scaledMoment_bounds k).2)

theorem pin_inverse_moment_limit
    (hw : Tendsto (fun z => (F z).weight 0) L (𝓝 1)) (k : ℕ) :
    Tendsto (fun z => (F z).eigen 0 ^ k * (F z).moment k) L (𝓝 1) :=
  pin_moment_concentration F hw k

theorem pin_relative_moment_error
    (hw : Tendsto (fun z => (F z).weight 0) L (𝓝 1)) (k : ℕ) :
    Tendsto (fun z => 1 - (F z).eigen 0 ^ k * (F z).moment k)
      L (𝓝 0) := by
  have h1 : Tendsto (fun _ : ι => (1 : ℝ)) L (𝓝 1) :=
    tendsto_const_nhds
  have h := h1.sub (pin_inverse_moment_limit F hw k)
  rw [sub_self] at h
  exact h

theorem pin_kurtosis_limit
    (hw : Tendsto (fun z => (F z).weight 0) L (𝓝 1)) :
    Tendsto (fun z => (F z).kurtosis) L (𝓝 1) := by
  have h1 := pin_moment_concentration F hw 1
  have h2 := pin_moment_concentration F hw 2
  have h3 := pin_moment_concentration F hw 3
  have h := (h1.mul h3).div (h2.pow 2) (by norm_num)
  rw [show (1 : ℝ) * 1 / 1 ^ 2 = 1 by norm_num] at h
  exact h.congr' (Eventually.of_forall (fun z => (F z).scaled_kurtosis))

def narrowEfficiency (k : ℝ) : ℝ :=
  (Real.sqrt k - Real.sqrt (k - 1)) ^ 2

theorem narrowEfficiency_continuous : Continuous narrowEfficiency := by
  unfold narrowEfficiency
  fun_prop

theorem narrowEfficiency_one : narrowEfficiency 1 = 1 := by
  simp [narrowEfficiency]

theorem pin_efficiency_limit
    (hw : Tendsto (fun z => (F z).weight 0) L (𝓝 1)) :
    Tendsto (fun z => narrowEfficiency (F z).kurtosis) L (𝓝 1) := by
  have h := (narrowEfficiency_continuous.tendsto 1).comp
    (pin_kurtosis_limit F hw)
  rw [narrowEfficiency_one] at h
  exact h

theorem pin_efficiency_deficit_limit
    (hw : Tendsto (fun z => (F z).weight 0) L (𝓝 1)) :
    Tendsto (fun z => 1 - narrowEfficiency (F z).kurtosis) L (𝓝 0) := by
  have h1 : Tendsto (fun _ : ι => (1 : ℝ)) L (𝓝 1) :=
    tendsto_const_nhds
  have h := h1.sub (pin_efficiency_limit F hw)
  rw [sub_self] at h
  exact h

/-- The low-frequency coefficient ratio followed by pin concentration. -/
theorem pin_iterated_ratio_limit (p : ℝ) (hp : 0 < p)
    (hw : Tendsto (fun z => (F z).weight 0) L (𝓝 1)) :
    (∀ z, Tendsto
      (fun x => (F z).A x * (F z).D p x /
        ((F z).B p x * |(F z).C p x|))
      (𝓝[>] (0 : ℝ)) (𝓝 (F z).kurtosis)) ∧
    Tendsto (fun z => (F z).kurtosis) L (𝓝 1) :=
  ⟨fun z => (F z).low_frequency_kurtosis p hp,
    pin_kurtosis_limit F hw⟩

end PinConcentration

/-!
The small-hole PDE theorem giving w₀ → 1,
quantitative logarithmic rates, strict spectral nondegeneracy, and
optimization over the engine domain are separate results. The efficiency
limit here concerns the paper's explicit narrow-pore expression.
The Pr = 1 extension is proved by continuous divided differences,
without invoking differentiability in the Prandtl parameter.
-/

end Thermoviscous.Pin
