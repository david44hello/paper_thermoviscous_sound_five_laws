-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Kurtosis

@[expose] public section
noncomputable section
namespace Thermoviscous.CanonicalMoments

open Filter
open scoped Topology
open Thermoviscous.Kurtosis
open Thermoviscous.Kurtosis.Canonical

/-!
Canonical Dirichlet moments for Theorem 4.4.

The analytical boundary is the structure `Resolution`. Its inputs are
the classical Dirichlet spectral resolution, Parseval, Green's identity
and the weak eigenfunction equation. The scalar product uses normalized
area measure, so the modes have unit norm in that convention.

The wall predicate specifies admissible classical Dirichlet tests.
For the plates and disk we work in the even and radial subspaces,
respectively. Modes orthogonal to these subspaces may be retained with
zero projection. The reduced operators are the ordinary half-gap
operator and the radial Laplacian in the squared-radius coordinate.

No torsion solution, moment identification or numerical moment value
is a field of `Resolution`. The differential equations, wall conditions
and polynomial integrals are proved below.

-/

section Bridge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def avgPair (avg : (X → ℝ) → ℝ) (u v : X → ℝ) : ℝ :=
  avg (fun x => u x * v x)

structure Poisson (wall : (X → ℝ) → Prop)
    (op : (X → ℝ) → X → ℝ) (u f : X → ℝ) : Prop where
  smooth : ContDiff ℝ 2 u
  boundary : wall u
  equation : op u = f

/-- The form is the normalized Dirichlet energy pairing of a test
function with mode n. Green's identity moves the operator onto the
classical test. The weak eigenfunction equation moves it onto the mode. -/
structure Resolution (avg : (X → ℝ) → ℝ)
    (wall : (X → ℝ) → Prop) (op : (X → ℝ) → X → ℝ)
    (S : Spectrum) where
  mode : ℕ → X → ℝ
  form : (X → ℝ) → ℕ → ℝ
  weight : ∀ n, S.w n = avgPair avg (fun _ => 1) (mode n) ^ 2
  parseval : ∀ u v : X → ℝ, ContDiff ℝ 2 u → ContDiff ℝ 2 v →
    HasSum (fun n => avgPair avg u (mode n) * avgPair avg v (mode n))
      (avgPair avg u v)
  green : ∀ u : X → ℝ, ContDiff ℝ 2 u → wall u → ∀ n,
    form u n = avgPair avg (op u) (mode n)
  eigen : ∀ u : X → ℝ, ContDiff ℝ 2 u → wall u → ∀ n,
    form u n = (S.t n)⁻¹ * avgPair avg u (mode n)

namespace Resolution

variable {avg : (X → ℝ) → ℝ} {wall : (X → ℝ) → Prop}
variable {op : (X → ℝ) → X → ℝ} {S : Spectrum}

/-- Modal characterization of the k-th inverse iterate of the unit load. -/
def Represents (R : Resolution avg wall op S) (k : ℕ) (u : X → ℝ) :
    Prop :=
  ContDiff ℝ 2 u ∧ ∀ n,
    avgPair avg u (R.mode n) =
      S.t n ^ k * avgPair avg (fun _ => 1) (R.mode n)

theorem start (R : Resolution avg wall op S) :
    R.Represents 0 (fun _ => 1) := by
  refine ⟨contDiff_const, ?_⟩
  intro n
  rw [pow_zero, one_mul]

theorem coefficient (R : Resolution avg wall op S)
    {u f : X → ℝ} (hu : Poisson wall op u f) (n : ℕ) :
    avgPair avg u (R.mode n) =
      S.t n * avgPair avg f (R.mode n) := by
  calc
    avgPair avg u (R.mode n) = S.t n * R.form u n := by
      rw [R.eigen u hu.smooth hu.boundary n, ← mul_assoc,
        mul_inv_cancel₀ (S.t_pos n).ne', one_mul]
    _ = _ := by
      rw [R.green u hu.smooth hu.boundary n, hu.equation]

theorem step (R : Resolution avg wall op S)
    {k : ℕ} {f u : X → ℝ} (hf : R.Represents k f)
    (hu : Poisson wall op u f) : R.Represents (k + 1) u := by
  refine ⟨hu.smooth, ?_⟩
  intro n
  rw [R.coefficient hu n, hf.2 n, pow_succ]
  ring

/-- Splitting the inverse power between two classical profiles. -/
theorem identify (R : Resolution avg wall op S)
    {i j : ℕ} {u v : X → ℝ}
    (hu : R.Represents i u) (hv : R.Represents j v) :
    S.moment (i + j) = avgPair avg u v := by
  have he : (fun n => S.w n * S.t n ^ (i + j)) =
      (fun n => avgPair avg u (R.mode n) * avgPair avg v (R.mode n)) := by
    funext n
    rw [R.weight n, hu.2 n, hv.2 n, pow_add]
    ring
  unfold Spectrum.moment
  rw [he]
  exact (R.parseval u v hu.1 hv.1).tsum_eq

/-- Two successive Poisson solves determine four spectral moments. -/
theorem moments (R : Resolution avg wall op S)
    {u v : X → ℝ}
    (hu : Poisson wall op u (fun _ => 1))
    (hv : Poisson wall op v u) :
    S.moment 1 = avg u ∧
    S.moment 2 = avg (fun x => u x ^ 2) ∧
    S.moment 3 = avg (fun x => u x * v x) ∧
    S.moment 4 = avg (fun x => v x ^ 2) := by
  have h₀ := R.start
  have h₁ := R.step h₀ hu
  have h₂ := R.step h₁ hv
  refine ⟨?_, ?_, R.identify h₁ h₂, ?_⟩
  · simpa only [avgPair, one_mul] using R.identify h₀ h₁
  · simpa only [avgPair, pow_two] using R.identify h₁ h₁
  · simpa only [avgPair, pow_two] using R.identify h₂ h₂

end Resolution
end Bridge

/-! ## Elementary polynomial calculus -/

private def poly5 (a b c d e f x : ℝ) : ℝ :=
  a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 + f * x ^ 5

private theorem deriv_poly5 (a b c d e f : ℝ) :
    deriv (poly5 a b c d e f) =
      poly5 b (2 * c) (3 * d) (4 * e) (5 * f) 0 := by
  funext x
  have hx := hasDerivAt_id' x
  have h₁ := (hasDerivAt_const x a).add (hx.const_mul b)
  have h₂ := h₁.add ((hx.pow 2).const_mul c)
  have h₃ := h₂.add ((hx.pow 3).const_mul d)
  have h₄ := h₃.add ((hx.pow 4).const_mul e)
  have h₅ := h₄.add ((hx.pow 5).const_mul f)
  unfold poly5
  exact h₅.deriv.trans (by norm_num; ring)

private theorem deriv2_poly5 (a b c d e f x : ℝ) :
    deriv (deriv (poly5 a b c d e f)) x =
      2 * c + 6 * d * x + 12 * e * x ^ 2 + 20 * f * x ^ 3 := by
  rw [deriv_poly5, deriv_poly5]
  unfold poly5
  ring

private theorem integral_five (l r : ℝ) (f u : ℝ → ℝ)
    (hu : Continuous u) (a b c d e : ℝ) (i j k m n : ℕ)
    (hf : ∀ x, f x = a * u x ^ i + b * u x ^ j + c * u x ^ k +
      d * u x ^ m + e * u x ^ n) :
    (∫ x in l..r, f x) =
      a * (∫ x in l..r, u x ^ i) +
      b * (∫ x in l..r, u x ^ j) +
      c * (∫ x in l..r, u x ^ k) +
      d * (∫ x in l..r, u x ^ m) +
      e * (∫ x in l..r, u x ^ n) := by
  have hi (s : ℝ) (p : ℕ) :
      IntervalIntegrable (fun x => s * u x ^ p) MeasureTheory.volume l r :=
    (show Continuous (fun x => s * u x ^ p) by fun_prop).intervalIntegrable _ _
  rw [show f = fun x => a * u x ^ i + b * u x ^ j + c * u x ^ k +
      d * u x ^ m + e * u x ^ n from funext hf]
  rw [intervalIntegral.integral_add
        ((((hi a i).add (hi b j)).add (hi c k)).add (hi d m)) (hi e n),
    intervalIntegral.integral_add
        (((hi a i).add (hi b j)).add (hi c k)) (hi d m),
    intervalIntegral.integral_add ((hi a i).add (hi b j)) (hi c k),
    intervalIntegral.integral_add (hi a i) (hi b j)]
  simp only [intervalIntegral.integral_const_mul]

private theorem even_slice (f : ℝ → ℝ) (w a b c d : ℝ)
    (hf : ∀ x, f x = a + b * x ^ 2 + c * x ^ 4 + d * x ^ 6) :
    (∫ x in (-w)..w, f x) =
      2 * w * (a + b * w ^ 2 / 3 + c * (w ^ 2) ^ 2 / 5 +
        d * (w ^ 2) ^ 3 / 7) := by
  rw [integral_five (-w) w f (fun x => x) continuous_id
    a b c d 0 0 2 4 6 8 (fun x => (hf x).trans (by ring))]
  norm_num [integral_pow, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ## The equilateral triangle in the coordinates of Theorem 4.4 -/

def depth (y : ℝ) : ℝ := (2 - y) / 3

def halfWidth (y : ℝ) : ℝ := Real.sqrt 3 * depth y

theorem halfWidth_sq (y : ℝ) :
    halfWidth y ^ 2 = 3 * depth y ^ 2 := by
  unfold halfWidth
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- The base endpoints are (±√3,-1) and the apex is (0,2).
The last two equalities give the squared lengths of the base and
either sloping side. -/
theorem triangle_geometry :
    halfWidth (-1) = Real.sqrt 3 ∧ halfWidth 2 = 0 ∧
    (2 * halfWidth (-1)) ^ 2 = 12 ∧
    halfWidth (-1) ^ 2 + (2 - (-1 : ℝ)) ^ 2 = 12 := by
  have h : halfWidth (-1) = Real.sqrt 3 := by
    norm_num [halfWidth, depth]
  refine ⟨h, by norm_num [halfWidth, depth], ?_, ?_⟩
  · rw [h, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  · rw [h, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num

def triangleWall (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, -1 ≤ y → y ≤ 2 → -halfWidth y ≤ x → x ≤ halfWidth y →
    (y = -1 ∨ x = -halfWidth y ∨ x = halfWidth y) → u (x, y) = 0

def planeOp (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(deriv (deriv (fun x => u (x, p.2))) p.1 +
    deriv (deriv (fun y => u (p.1, y))) p.2)

def triangleFirst (p : ℝ × ℝ) : ℝ :=
  (p.2 + 1) * ((2 - p.2) ^ 2 - 3 * p.1 ^ 2) / 12

def triangleSecond (p : ℝ × ℝ) : ℝ :=
  12 * triangleFirst p * (1 / 48 - (p.1 ^ 2 + p.2 ^ 2) / 192)

theorem triangleFirst_wall : triangleWall triangleFirst := by
  intro x y _ _ _ _ h
  change (y + 1) * ((2 - y) ^ 2 - 3 * x ^ 2) / 12 = 0
  rcases h with h | h | h
  · rw [h]
    ring
  · rw [h, neg_sq, halfWidth_sq]
    unfold depth
    ring
  · rw [h, halfWidth_sq]
    unfold depth
    ring

theorem triangleSecond_wall : triangleWall triangleSecond := by
  intro x y hy₁ hy₂ hx₁ hx₂ h
  unfold triangleSecond
  rw [triangleFirst_wall x y hy₁ hy₂ hx₁ hx₂ h]
  ring

theorem triangleFirst_equation :
    planeOp triangleFirst = fun _ => 1 := by
  funext p
  rcases p with ⟨x, y⟩
  have hx : (fun t => triangleFirst (t, y)) =
      poly5 ((y + 1) * (2 - y) ^ 2 / 12) 0 (-(y + 1) / 4) 0 0 0 := by
    funext t
    simp only [triangleFirst, poly5]
    ring
  have hy : (fun t => triangleFirst (x, t)) =
      poly5 ((4 - 3 * x ^ 2) / 12) (-(x ^ 2) / 4) (-1 / 4)
        (1 / 12) 0 0 := by
    funext t
    simp only [triangleFirst, poly5]
    ring
  dsimp only [planeOp]
  rw [hx, hy, deriv2_poly5, deriv2_poly5]
  ring

theorem triangleSecond_equation :
    planeOp triangleSecond = triangleFirst := by
  funext p
  rcases p with ⟨x, y⟩
  let a := (y + 1) * (2 - y) ^ 2 / 12
  let b := -(y + 1) / 4
  let c := (4 - 3 * x ^ 2) / 12
  let d := -(x ^ 2) / 4
  let r := (4 - y ^ 2) / 16
  let s := (4 - x ^ 2) / 16
  have hx : (fun t => triangleSecond (t, y)) =
      poly5 (a * r) 0 (b * r - a / 16) 0 (-b / 16) 0 := by
    funext t
    simp only [triangleSecond, triangleFirst, poly5, a, b, r]
    ring
  have hy : (fun t => triangleSecond (x, t)) =
      poly5 (c * s) (d * s) (-s / 4 - c / 16)
        (s / 12 - d / 16) (1 / 64) (-1 / 192) := by
    funext t
    simp only [triangleSecond, triangleFirst, poly5, c, d, s]
    ring
  dsimp only [planeOp]
  rw [hx, hy, deriv2_poly5, deriv2_poly5]
  simp only [triangleFirst, a, b, c, d, r, s]
  ring

theorem triangle_first :
    Poisson triangleWall planeOp triangleFirst (fun _ => 1) := by
  refine ⟨?_, triangleFirst_wall, triangleFirst_equation⟩
  unfold triangleFirst
  simp only [div_eq_mul_inv]
  fun_prop

theorem triangle_second :
    Poisson triangleWall planeOp triangleSecond triangleFirst := by
  refine ⟨?_, triangleSecond_wall, triangleSecond_equation⟩
  unfold triangleSecond triangleFirst
  simp only [div_eq_mul_inv]
  fun_prop

/-! ## Cartesian area integrals -/

private theorem integral_depth (n : ℕ) :
    (∫ y in (-1 : ℝ)..2, depth y ^ n) = 3 / ((n : ℝ) + 1) := by
  let F := fun y : ℝ => (-3 / ((n : ℝ) + 1)) * depth y ^ (n + 1)
  have hd (y : ℝ) : HasDerivAt depth (-1 / 3) y := by
    unfold depth
    simpa using ((hasDerivAt_const y (2 : ℝ)).sub
      (hasDerivAt_id' y)).div_const 3
  have hF : ∀ y ∈ Set.uIcc (-1 : ℝ) 2, HasDerivAt F (depth y ^ n) y := by
    intro y _
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    convert ((hd y).pow (n + 1)).const_mul (-3 / ((n : ℝ) + 1)) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp [hn]
  have hi : IntervalIntegrable (fun y => depth y ^ n)
      MeasureTheory.volume (-1) 2 :=
    (show Continuous (fun y => depth y ^ n) by
      unfold depth
      fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi]
  norm_num [F, depth, pow_succ]
  ring

theorem triangle_area :
    (∫ y in (-1 : ℝ)..2,
      ∫ _x in (-halfWidth y)..halfWidth y, (1 : ℝ)) =
      3 * Real.sqrt 3 := by
  have h : (fun y : ℝ => ∫ _x in (-halfWidth y)..halfWidth y, (1 : ℝ)) =
      (fun y => (2 * Real.sqrt 3) * depth y ^ 1) := by
    funext y
    rw [intervalIntegral.integral_const, smul_eq_mul]
    unfold halfWidth
    ring
  rw [h, intervalIntegral.integral_const_mul, integral_depth]
  norm_num
  ring

def triangleMean (f : ℝ × ℝ → ℝ) : ℝ :=
  (∫ y in (-1 : ℝ)..2,
    ∫ x in (-halfWidth y)..halfWidth y, f (x, y)) / (3 * Real.sqrt 3)

theorem triangleMean_one : triangleMean (fun _ => 1) = 1 := by
  unfold triangleMean
  rw [triangle_area, div_self (by positivity)]

private theorem rows (f : ℝ × ℝ → ℝ)
    (a b c d : ℝ) (i j k m : ℕ)
    (hf : ∀ y, (∫ x in (-halfWidth y)..halfWidth y, f (x, y)) =
      Real.sqrt 3 * (a * depth y ^ i + b * depth y ^ j +
        c * depth y ^ k + d * depth y ^ m)) :
    triangleMean f =
      a / ((i : ℝ) + 1) + b / ((j : ℝ) + 1) +
      c / ((k : ℝ) + 1) + d / ((m : ℝ) + 1) := by
  unfold triangleMean
  rw [integral_five (-1) 2
    (fun y => ∫ x in (-halfWidth y)..halfWidth y, f (x, y))
    depth (by unfold depth; fun_prop)
    (Real.sqrt 3 * a) (Real.sqrt 3 * b) (Real.sqrt 3 * c)
    (Real.sqrt 3 * d) 0 i j k m 0
    (fun y => (hf y).trans (by ring))]
  simp only [integral_depth]
  apply (div_eq_iff (show (3 : ℝ) * Real.sqrt 3 ≠ 0 by positivity)).2
  ring

private def rowA (y : ℝ) : ℝ := 9 / 4 * (1 - depth y) * depth y ^ 2
private def rowB (y : ℝ) : ℝ := -3 / 4 * (1 - depth y)
private def rowC (y : ℝ) : ℝ := (12 * depth y - 9 * depth y ^ 2) / 16

private theorem first_row (x y : ℝ) :
    triangleFirst (x, y) = rowA y + rowB y * x ^ 2 := by
  simp only [triangleFirst, rowA, rowB, depth]
  ring

private theorem second_row (x y : ℝ) :
    triangleSecond (x, y) =
      (rowA y + rowB y * x ^ 2) * (rowC y - x ^ 2 / 16) := by
  unfold triangleSecond
  rw [first_row]
  simp only [rowC, depth]
  ring

theorem triangle_integral_one :
    triangleMean triangleFirst = 3 / 20 := by
  refine (rows triangleFirst 3 (-3) 0 0 3 4 5 6 ?_).trans (by norm_num)
  intro y
  rw [even_slice (fun x => triangleFirst (x, y)) (halfWidth y)
    (rowA y) (rowB y) 0 0 (by
      intro x
      rw [first_row]
      ring), halfWidth_sq]
  simp only [halfWidth, rowA, rowB]
  ring

theorem triangle_integral_two :
    triangleMean (fun p => triangleFirst p ^ 2) = 9 / 280 := by
  refine (rows (fun p => triangleFirst p ^ 2)
    (27 / 5) (-54 / 5) (27 / 5) 0 5 6 7 8 ?_).trans (by norm_num)
  intro y
  rw [even_slice (fun x => triangleFirst (x, y) ^ 2) (halfWidth y)
    (rowA y ^ 2) (2 * rowA y * rowB y) (rowB y ^ 2) 0 (by
      intro x
      rw [first_row]
      ring), halfWidth_sq]
  simp only [halfWidth, rowA, rowB]
  ring

set_option maxHeartbeats 800000 in
theorem triangle_integral_three :
    triangleMean (fun p => triangleFirst p * triangleSecond p) =
      81 / 11200 := by
  refine (rows (fun p => triangleFirst p * triangleSecond p)
    (81 / 20) (-3159 / 280) (729 / 70) (-891 / 280)
    6 7 8 9 ?_).trans (by norm_num)
  intro y
  rw [even_slice (fun x => triangleFirst (x, y) * triangleSecond (x, y))
    (halfWidth y)
    (rowA y ^ 2 * rowC y)
    (2 * rowA y * rowB y * rowC y - rowA y ^ 2 / 16)
    (rowB y ^ 2 * rowC y - 2 * rowA y * rowB y / 16)
    (-(rowB y ^ 2) / 16) (by
      intro x
      rw [first_row, second_row]
      ring), halfWidth_sq]
  simp only [halfWidth, rowA, rowB, rowC]
  ring

theorem triangle_kurtosis :
    kurtosis (triangleMean triangleFirst)
      (triangleMean (fun p => triangleFirst p ^ 2))
      (triangleMean (fun p => triangleFirst p * triangleSecond p)) =
      21 / 20 := by
  rw [triangle_integral_one, triangle_integral_two, triangle_integral_three]
  norm_num [kurtosis]

theorem triangle_radical :
    narrowValue (21 / 20) = (11 - Real.sqrt 21) / 10 := by
  have h := narrow_successor_ratio (n := 20) (by norm_num)
  norm_num at h
  rw [h]
  ring

theorem triangle_spectral {S : Spectrum}
    (R : Resolution triangleMean triangleWall planeOp S) :
    S.moment 1 = 3 / 20 ∧ S.moment 2 = 9 / 280 ∧
    S.moment 3 = 81 / 11200 ∧ S.K = 21 / 20 := by
  obtain ⟨h₁, h₂, h₃, _⟩ := R.moments triangle_first triangle_second
  refine ⟨h₁.trans triangle_integral_one, h₂.trans triangle_integral_two,
    h₃.trans triangle_integral_three, ?_⟩
  unfold Spectrum.K
  rw [h₁, h₂, h₃]
  exact triangle_kurtosis

theorem triangle_limit {S : Spectrum}
    (R : Resolution triangleMean triangleWall planeOp S)
    {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x => S.eta p x) (𝓝[>] (0 : ℝ))
      (𝓝 ((11 - Real.sqrt 21) / 10)) := by
  obtain ⟨h₁, h₂, h₃, hK⟩ := triangle_spectral R
  have hs : S.StrictMoments := by
    unfold Spectrum.StrictMoments
    rw [h₁, h₂, h₃]
    norm_num
  have ht := S.tendsto_narrow hs hp
  rw [hK, triangle_radical] at ht
  exact ht

/-! ## Parallel plates with unit half-gap -/

def plateWall (u : ℝ → ℝ) : Prop := u 1 = 0 ∧ deriv u 0 = 0

def plateOp (u : ℝ → ℝ) (y : ℝ) : ℝ := -deriv (deriv u) y

theorem plate_first :
    Poisson plateWall plateOp plateFirst (fun _ => 1) := by
  have h : plateFirst = poly5 (1 / 2) 0 (-1 / 2) 0 0 0 := by
    funext y
    unfold plateFirst poly5
    ring
  refine ⟨?_, ⟨by norm_num [plateFirst], ?_⟩, ?_⟩
  · unfold plateFirst
    simp only [div_eq_mul_inv]
    fun_prop
  · rw [h, deriv_poly5]
    norm_num [poly5]
  · funext y
    unfold plateOp
    rw [h, deriv2_poly5]
    ring

theorem plate_second :
    Poisson plateWall plateOp plateSecond plateFirst := by
  have h : plateSecond = poly5 (5 / 24) 0 (-1 / 4) 0 (1 / 24) 0 := by
    funext y
    unfold plateSecond poly5
    ring
  refine ⟨?_, ⟨by norm_num [plateSecond], ?_⟩, ?_⟩
  · unfold plateSecond
    simp only [div_eq_mul_inv]
    fun_prop
  · rw [h, deriv_poly5]
    norm_num [poly5]
  · funext y
    unfold plateOp plateFirst
    rw [h, deriv2_poly5]
    ring

theorem plate_spectral {S : Spectrum}
    (R : Resolution mean plateWall plateOp S) :
    S.moment 1 = 1 / 3 ∧ S.moment 2 = 2 / 15 ∧
    S.moment 3 = 17 / 315 ∧ S.K = 85 / 84 := by
  obtain ⟨h₁, h₂, h₃, _⟩ := R.moments plate_first plate_second
  refine ⟨h₁.trans plate_moments.1, h₂.trans plate_moments.2.1,
    h₃.trans plate_moments.2.2, ?_⟩
  unfold Spectrum.K
  rw [h₁, h₂, h₃]
  exact plate_kurtosis

theorem plate_narrow {S : Spectrum}
    (R : Resolution mean plateWall plateOp S) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x => S.eta p x) (𝓝[>] (0 : ℝ))
      (𝓝 ((43 - Real.sqrt 85) / 42)) := by
  obtain ⟨h₁, h₂, h₃, _⟩ := R.moments plate_first plate_second
  exact plate_limit S hp h₁ h₂ h₃

/-! ## Unit disk

For y = r² the normalized radial area element is dy. On regular profiles
the negative Laplacian is -4(y u'' + u'). Regularity at the origin is
built into the C² profile class, and the radial flux y u' vanishes there.
-/

def tubeWall (u : ℝ → ℝ) : Prop := u 1 = 0

def tubeOp (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  -4 * (y * deriv (deriv u) y + deriv u y)

theorem tube_center_flux (u : ℝ → ℝ) :
    (0 : ℝ) * deriv u 0 = 0 := zero_mul _

theorem tube_first :
    Poisson tubeWall tubeOp tubeFirst (fun _ => 1) := by
  have h : tubeFirst = poly5 (1 / 4) (-1 / 4) 0 0 0 0 := by
    funext y
    unfold tubeFirst poly5
    ring
  refine ⟨?_, by norm_num [tubeWall, tubeFirst], ?_⟩
  · unfold tubeFirst
    simp only [div_eq_mul_inv]
    fun_prop
  · funext y
    unfold tubeOp
    rw [h, deriv2_poly5, deriv_poly5]
    unfold poly5
    ring

theorem tube_second :
    Poisson tubeWall tubeOp tubeSecond tubeFirst := by
  have h : tubeSecond = poly5 (3 / 64) (-1 / 16) (1 / 64) 0 0 0 := by
    funext y
    unfold tubeSecond poly5
    ring
  refine ⟨?_, by norm_num [tubeWall, tubeSecond], ?_⟩
  · unfold tubeSecond
    simp only [div_eq_mul_inv]
    fun_prop
  · funext y
    unfold tubeOp tubeFirst
    rw [h, deriv2_poly5, deriv_poly5]
    unfold poly5
    ring

theorem disk_fourth_integral :
    mean (fun y => tubeSecond y ^ 2) = 19 / 30720 := by
  unfold mean
  rw [integral_five 0 1 (fun y => tubeSecond y ^ 2)
    (fun y => y) continuous_id
    (9 / 4096) (-24 / 4096) (22 / 4096) (-8 / 4096) (1 / 4096)
    0 1 2 3 4 (by
      intro y
      unfold tubeSecond
      ring)]
  norm_num [integral_pow, intervalIntegral.integral_const, smul_eq_mul]

theorem disk_spectral {S : Spectrum}
    (R : Resolution mean tubeWall tubeOp S) :
    S.moment 1 = 1 / 8 ∧ S.moment 2 = 1 / 48 ∧
    S.moment 3 = 11 / 3072 ∧ S.moment 4 = 19 / 30720 ∧
    S.K = 33 / 32 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := R.moments tube_first tube_second
  refine ⟨h₁.trans tube_moments.1, h₂.trans tube_moments.2.1,
    h₃.trans tube_moments.2.2, h₄.trans disk_fourth_integral, ?_⟩
  unfold Spectrum.K
  rw [h₁, h₂, h₃]
  exact tube_kurtosis

theorem tube_narrow {S : Spectrum}
    (R : Resolution mean tubeWall tubeOp S) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x => S.eta p x) (𝓝[>] (0 : ℝ))
      (𝓝 ((17 - Real.sqrt 33) / 16)) := by
  obtain ⟨h₁, h₂, h₃, _⟩ := R.moments tube_first tube_second
  exact tube_limit S hp h₁ h₂ h₃

end Thermoviscous.CanonicalMoments
