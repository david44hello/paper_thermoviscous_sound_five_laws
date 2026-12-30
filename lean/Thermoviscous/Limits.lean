-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Analysis
@[expose] public section
noncomputable section
namespace Thermoviscous.Limits

open Filter Set Asymptotics Real
open scoped Topology

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

/-!
Theorem 5.1, Part 2.

The starting data are the normalized, isothermal, single-pole momentum
and thermal equations. The pressure is real and positive. The velocity
coordinates a and b are its in-phase and quadrature components, in units
of the critical velocity.

The geometric realization of concentrating spectral weights, the passage
from the PDE to modal data and the physical conversion between relaxation
frequency and hydraulic radius are outside this module. The modal
convergence result below takes spectral concentration as an input.

-/

section ModalData

/-- Normalized thermal amplitude, real component. -/
def temperatureRe (x a b : ℝ) : ℝ :=
  (-x * a + x ^ 2 * (1 - b)) / (1 + x ^ 2)

/-- Normalized thermal amplitude, imaginary component. -/
def temperatureIm (x a b : ℝ) : ℝ :=
  (x * (1 - b) + x ^ 2 * a) / (1 + x ^ 2)

/-- The projected isothermal thermal equation. -/
def ThermalEquation (x a b u v : ℝ) : Prop :=
  u - x * v = -x * a ∧ v + x * u = x * (1 - b)

theorem temperature_solves (x a b : ℝ) :
    ThermalEquation x a b (temperatureRe x a b) (temperatureIm x a b) := by
  have h : 0 < 1 + x ^ 2 := by positivity
  unfold ThermalEquation temperatureRe temperatureIm
  constructor <;> field_simp <;> ring

theorem temperature_unique {x a b u v : ℝ}
    (h : ThermalEquation x a b u v) :
    u = temperatureRe x a b ∧ v = temperatureIm x a b := by
  have hd : 0 < 1 + x ^ 2 := by positivity
  unfold temperatureRe temperatureIm
  constructor
  · apply (eq_div_iff hd.ne').2
    linear_combination h.1 + x * h.2
  · apply (eq_div_iff hd.ne').2
    linear_combination h.2 - x * h.1

/-- The normalized drive and dissipation in a single relaxation mode. -/
def drive (x a b : ℝ) : ℝ :=
  (a - x * b + x * (a ^ 2 + b ^ 2)) / (1 + x ^ 2)

def loss (c x a b : ℝ) : ℝ :=
  x * (a ^ 2 + (1 - b) ^ 2) / (1 + x ^ 2) +
    c ^ 2 / x * (a ^ 2 + b ^ 2)

def work (c x a b : ℝ) : ℝ :=
  (a + x * b - x) / (1 + x ^ 2) -
    c ^ 2 / x * (a ^ 2 + b ^ 2)

theorem drive_from_temperature (x a b : ℝ) :
    a - a * temperatureRe x a b - b * temperatureIm x a b =
      drive x a b := by
  have hd : 0 < 1 + x ^ 2 := by positivity
  unfold temperatureRe temperatureIm drive
  field_simp
  ring

theorem thermal_loss_from_temperature {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    (temperatureRe x a b ^ 2 + temperatureIm x a b ^ 2) / x =
      x * (a ^ 2 + (1 - b) ^ 2) / (1 + x ^ 2) := by
  have hd : 0 < 1 + x ^ 2 := by positivity
  unfold temperatureRe temperatureIm
  field_simp
  ring

theorem modal_balance (c x a b : ℝ) :
    work c x a b = drive x a b - loss c x a b := by
  have hd : 0 < 1 + x ^ 2 := by positivity
  unfold work drive loss
  rw [← sub_sub]
  congr 1
  field_simp
  ring

theorem loss_nonneg {x : ℝ} (hx : 0 < x) (c a b : ℝ) :
    0 ≤ loss c x a b := by
  unfold loss
  positivity

theorem work_le_drive {x : ℝ} (hx : 0 < x) (c a b : ℝ) :
    work c x a b ≤ drive x a b := by
  rw [modal_balance]
  exact sub_le_self _ (loss_nonneg hx c a b)

/-- The real and imaginary momentum equations, with a common complex
pressure-gradient forcing f + i g. -/
def MomentumEquation (pr x f g a b : ℝ) : Prop :=
  pr * a - x * b = x * f ∧ pr * b + x * a = x * g

def responseRe (pr f g x : ℝ) : ℝ :=
  x * ((pr * f + x * g) / (pr ^ 2 + x ^ 2))

def responseIm (pr f g x : ℝ) : ℝ :=
  x * ((pr * g - x * f) / (pr ^ 2 + x ^ 2))

theorem response_solves {pr : ℝ} (hp : 0 < pr) (f g x : ℝ) :
    MomentumEquation pr x f g
      (responseRe pr f g x) (responseIm pr f g x) := by
  have hd : 0 < pr ^ 2 + x ^ 2 := by positivity
  unfold MomentumEquation responseRe responseIm
  constructor <;> field_simp <;> ring

theorem forcing_for_velocity {pr x : ℝ} (hp : 0 < pr) (hx : 0 < x)
    (a b : ℝ) :
    ∃ f g : ℝ, responseRe pr f g x = a ∧ responseIm pr f g x = b ∧
      MomentumEquation pr x f g a b := by
  have hd : 0 < pr ^ 2 + x ^ 2 := by positivity
  refine ⟨pr * a / x - b, pr * b / x + a, ?_, ?_, ?_⟩
  · unfold responseRe
    field_simp
    ring
  · unfold responseIm
    field_simp
    ring
  · unfold MomentumEquation
    constructor <;> field_simp

/-- At target fraction l, this is the largest conduction parameter
allowed by the specified velocity. -/
def capacity (l c x a b : ℝ) : ℝ :=
  c ^ 2 * (work c x a b - l * drive x a b) / l

def efficiency (T c x a b : ℝ) : ℝ :=
  c ^ 2 * work c x a b / (c ^ 2 * drive x a b + T)

theorem capacity_eq_objective (l c x a b : ℝ) :
    capacity l c x a b =
      c ^ 2 / l * ((1 - l) * drive x a b - loss c x a b) := by
  unfold capacity
  rw [modal_balance]
  ring

theorem capacity_le_iff {l T c x a b : ℝ} (hl : 0 < l)
    (hd : 0 < c ^ 2 * drive x a b + T) :
    capacity l c x a b ≤ T ↔ efficiency T c x a b ≤ l := by
  unfold capacity efficiency
  rw [div_le_iff₀ hl, div_le_iff₀ hd]
  constructor <;> intro h <;> linarith

theorem capacity_realizes {l T c x a b : ℝ}
    (hl : 0 < l) (hl' : l < 1) (hT : 0 < T)
    (hc : 0 < c) (hx : 0 < x) (he : capacity l c x a b = T) :
    0 < work c x a b ∧ efficiency T c x a b = l := by
  have hm := (div_eq_iff hl.ne').mp he
  have hpos : 0 < work c x a b - l * drive x a b := by
    by_contra! hn
    have hn' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hn
    have ht := mul_pos hT hl
    linarith
  have hw : 0 < work c x a b := by
    by_contra! hn
    have h₁ := mul_le_mul_of_nonneg_left (work_le_drive hx c a b) hl.le
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl'.le) hn
    linarith
  have hq : 0 < drive x a b := lt_of_lt_of_le hw (work_le_drive hx c a b)
  have hd : 0 < c ^ 2 * drive x a b + T := by positivity
  refine ⟨hw, ?_⟩
  unfold efficiency
  apply (div_eq_iff hd.ne').2
  linarith

end ModalData

/-! Exact optimization of the modal quadratic. -/

inductive Wave where
  | hybrid
  | traveling
  deriving DecidableEq

open Wave

def allowed : Wave → ℝ → Prop
  | hybrid, _ => True
  | traveling, b => b = 0

def modalDen (l c x : ℝ) : ℝ :=
  c ^ 2 + (c ^ 2 + l) * x ^ 2

def optimalRe (l c x : ℝ) : ℝ :=
  x * (1 - l) / (2 * modalDen l c x)

def optimalIm (l c x : ℝ) : ℝ :=
  x ^ 2 * (1 + l) / (2 * modalDen l c x)

def chosenIm : Wave → ℝ → ℝ → ℝ → ℝ
  | hybrid, l, c, x => optimalIm l c x
  | traveling, _, _, _ => 0

def hybridPeak (l c x : ℝ) : ℝ :=
  c ^ 2 * x * ((1 - l) ^ 2 - 4 * c ^ 2) /
    (4 * l * modalDen l c x)

def travelingPeak (l c x : ℝ) : ℝ :=
  c ^ 2 * x * ((1 - l) ^ 2 - 4 * modalDen l c x) /
    (4 * l * (1 + x ^ 2) * modalDen l c x)

def peak : Wave → ℝ → ℝ → ℝ → ℝ
  | hybrid => hybridPeak
  | traveling => travelingPeak

theorem modalDen_pos {l c : ℝ} (hl : 0 < l) (hc : 0 < c) (x : ℝ) :
    0 < modalDen l c x := by
  unfold modalDen
  positivity

theorem hybrid_square {l c x : ℝ} (hl : 0 < l) (hc : 0 < c)
    (hx : 0 < x) (a b : ℝ) :
    hybridPeak l c x - capacity l c x a b =
      c ^ 2 * modalDen l c x / (l * x * (1 + x ^ 2)) *
        ((a - optimalRe l c x) ^ 2 + (b - optimalIm l c x) ^ 2) := by
  have hd : 0 < c ^ 2 + (c ^ 2 + l) * x ^ 2 := by positivity
  have he : 0 < 1 + x ^ 2 := by positivity
  unfold hybridPeak capacity work drive optimalRe optimalIm modalDen
  field_simp
  ring

theorem traveling_square {l c x : ℝ} (hl : 0 < l) (hc : 0 < c)
    (hx : 0 < x) (a : ℝ) :
    travelingPeak l c x - capacity l c x a 0 =
      c ^ 2 * modalDen l c x / (l * x * (1 + x ^ 2)) *
        (a - optimalRe l c x) ^ 2 := by
  have hd : 0 < c ^ 2 + (c ^ 2 + l) * x ^ 2 := by positivity
  have he : 0 < 1 + x ^ 2 := by positivity
  unfold travelingPeak capacity work drive optimalRe modalDen
  field_simp
  ring

theorem travelingPeak_formula {l c x : ℝ} (hl : 0 < l) (hc : 0 < c) :
    travelingPeak l c x =
      c ^ 2 * x / (l * (1 + x ^ 2)) *
        ((1 - l) ^ 2 / (4 * (c ^ 2 + (c ^ 2 + l) * x ^ 2)) - 1) := by
  have hd : 0 < c ^ 2 + (c ^ 2 + l) * x ^ 2 := by positivity
  have he : 0 < 1 + x ^ 2 := by positivity
  unfold travelingPeak modalDen
  field_simp

theorem capacity_le_peak (m : Wave) {l c x a b : ℝ}
    (hl : 0 < l) (hc : 0 < c) (hx : 0 < x) (hb : allowed m b) :
    capacity l c x a b ≤ peak m l c x := by
  have hd := modalDen_pos hl hc x
  cases m with
  | hybrid =>
      apply sub_nonneg.mp
      rw [peak, hybrid_square hl hc hx]
      positivity
  | traveling =>
      change b = 0 at hb
      subst b
      apply sub_nonneg.mp
      rw [peak, traveling_square hl hc hx]
      positivity

theorem capacity_at_peak (m : Wave) {l c x : ℝ}
    (hl : 0 < l) (hc : 0 < c) (hx : 0 < x) :
    capacity l c x (optimalRe l c x) (chosenIm m l c x) = peak m l c x := by
  cases m with
  | hybrid =>
      have h := hybrid_square hl hc hx (optimalRe l c x) (optimalIm l c x)
      norm_num at h
      exact (sub_eq_zero.mp h).symm
  | traveling =>
      have h := traveling_square hl hc hx (optimalRe l c x)
      norm_num at h
      exact (sub_eq_zero.mp h).symm

theorem chosenIm_allowed (m : Wave) (l c x : ℝ) :
    allowed m (chosenIm m l c x) := by
  cases m <;> simp [allowed, chosenIm]

theorem optimalRe_pos {l c x : ℝ} (hl : 0 < l) (hl' : l < 1)
    (hc : 0 < c) (hx : 0 < x) :
    0 < optimalRe l c x := by
  have hd := modalDen_pos hl hc x
  have he := sub_pos.mpr hl'
  unfold optimalRe
  positivity

theorem optimal_phase_ratio {l c x : ℝ} (hl : 0 < l) (hl' : l < 1)
    (hc : 0 < c) (hx : 0 < x) :
    optimalIm l c x / optimalRe l c x = (1 + l) * x / (1 - l) := by
  have hd := modalDen_pos hl hc x
  have he := sub_pos.mpr hl'
  unfold optimalIm optimalRe
  field_simp

/-!
A common exact parametrization for both optimizations.

Write s = (1-l)/(2√l), v = c²/l. In the traveling case put
y = v(1+x²). At the optimal relaxation x = q the two branches have

  hybrid      s = q√(3-q²)/(1-q²),    T = q³/(1-q²)²,
  traveling   s = q(3-q²)/(1-3q²),    T = 4q³/(1-3q²)².

The following definitions keep the inversions free of cancellations.
-/

def scale (l : ℝ) : ℝ := (1 - l) / (2 * √l)

def k : Wave → ℝ
  | hybrid => 1
  | traveling => 3

def K : Wave → ℝ
  | hybrid => 1
  | traveling => 4

def j : Wave → ℝ
  | hybrid => 1
  | traveling => 2

def D (m : Wave) (q : ℝ) : ℝ := 1 - k m * q ^ 2

def B : Wave → ℝ → ℝ
  | hybrid, q => √(3 - q ^ 2)
  | traveling, q => 3 - q ^ 2

def A (m : Wave) (q : ℝ) : ℝ :=
  √(D m q ^ 2 + (q * B m q) ^ 2)

def R (m : Wave) (q : ℝ) : ℝ :=
  A m q + q * B m q

def chartScale (m : Wave) (q : ℝ) : ℝ :=
  q * B m q / D m q

def fraction (m : Wave) (q : ℝ) : ℝ :=
  (D m q / R m q) ^ 2

def load (m : Wave) (q : ℝ) : ℝ :=
  K m * q ^ 3 / D m q ^ 2

def coupling (m : Wave) (q : ℝ) : ℝ :=
  √(j m) * q * √(D m q) / R m q

def Valid (m : Wave) (q : ℝ) : Prop :=
  0 < q ∧ 0 < D m q

theorem k_bounds (m : Wave) : 1 ≤ k m ∧ k m ≤ 3 := by
  cases m <;> norm_num [k]

theorem K_bounds (m : Wave) : 1 ≤ K m ∧ K m ≤ 4 := by
  cases m <;> norm_num [K]

theorem j_pos (m : Wave) : 0 < j m := by
  cases m <;> norm_num [j]

theorem k_pos (m : Wave) : 0 < k m := by
  linarith [(k_bounds m).1]

theorem K_pos (m : Wave) : 0 < K m := by
  linarith [(K_bounds m).1]

theorem D_zero (m : Wave) : D m 0 = 1 := by
  simp [D]

theorem A_zero (m : Wave) : A m 0 = 1 := by
  simp [A, D]

theorem R_zero (m : Wave) : R m 0 = 1 := by
  simp [R, A_zero]

theorem B_bounds (m : Wave) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    1 ≤ B m q ∧ B m q ≤ 3 := by
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  have ht : 0 ≤ 3 - q ^ 2 := by linarith
  cases m with
  | hybrid =>
      change 1 ≤ √(3 - q ^ 2) ∧ √(3 - q ^ 2) ≤ 3
      have hs := Real.sq_sqrt ht
      have hn := Real.sqrt_nonneg (3 - q ^ 2)
      constructor <;> nlinarith [sq_nonneg q]
  | traveling =>
      change 1 ≤ 3 - q ^ 2 ∧ 3 - q ^ 2 ≤ 3
      constructor <;> nlinarith [sq_nonneg q]

theorem B_zero_bounds (m : Wave) : 1 ≤ B m 0 ∧ B m 0 ≤ 3 :=
  B_bounds m le_rfl (by norm_num)

theorem B_zero_pos (m : Wave) : 0 < B m 0 := by
  linarith [(B_zero_bounds m).1]

theorem B_variation (m : Wave) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ B m 0 - B m q ∧ B m 0 - B m q ≤ q ^ 2 := by
  have hb := B_bounds m hq hq'
  have hb0 := B_zero_bounds m
  cases m with
  | hybrid =>
      have ht : 0 ≤ 3 - q ^ 2 := by nlinarith
      have he : (B hybrid 0 - B hybrid q) *
          (B hybrid 0 + B hybrid q) = q ^ 2 := by
        rw [show (B hybrid 0 - B hybrid q) * (B hybrid 0 + B hybrid q) =
            B hybrid 0 ^ 2 - B hybrid q ^ 2 by ring]
        simp only [B,show (0:ℝ)^2 = 0 by norm_num,sub_zero]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt ht]
        ring
      have hp : 0 < B hybrid 0 + B hybrid q := by
        linarith [hb.1, hb0.1]
      have hn : 0 ≤ B hybrid 0 - B hybrid q := by
        by_contra! h
        have := mul_neg_of_neg_of_pos h hp
        nlinarith [sq_nonneg q]
      refine ⟨hn, ?_⟩
      have hh := mul_nonneg hn
        (show 0 ≤ B hybrid 0 + B hybrid q - 1 by linarith [hb.1, hb0.1])
      nlinarith
  | traveling =>
      simp only [B]
      constructor <;> nlinarith [sq_nonneg q]

theorem continuous_D (m : Wave) : Continuous (D m) := by
  unfold D
  fun_prop

theorem continuous_B (m : Wave) : Continuous (B m) := by
  cases m <;> unfold B <;> fun_prop

theorem continuous_A (m : Wave) : Continuous (A m) := by
  unfold A
  exact Real.continuous_sqrt.comp
    (((continuous_D m).pow 2).add
      ((continuous_id.mul (continuous_B m)).pow 2))

theorem continuous_R (m : Wave) : Continuous (R m) :=
  (continuous_A m).add (continuous_id.mul (continuous_B m))

namespace Valid

variable {m : Wave} {q : ℝ}

theorem lt_one (h : Valid m q) : q < 1 := by
  have hk := mul_le_mul_of_nonneg_right (k_bounds m).1 (sq_nonneg q)
  have hd := h.2
  unfold D at hd
  nlinarith [h.1]

theorem D_le_one (_h : Valid m q) : D m q ≤ 1 := by
  unfold D
  exact sub_le_self _ (mul_nonneg (k_pos m).le (sq_nonneg q))

theorem B_pos (h : Valid m q) : 0 < B m q := by
  linarith [(B_bounds m h.1.le h.lt_one.le).1]

theorem A_sq (_h : Valid m q) :
    A m q ^ 2 = D m q ^ 2 + (q * B m q) ^ 2 := by
  unfold A
  exact Real.sq_sqrt (by positivity)

theorem D_le_A (h : Valid m q) : D m q ≤ A m q := by
  have hn : 0 ≤ A m q := Real.sqrt_nonneg _
  nlinarith [h.A_sq, sq_nonneg (q * B m q), h.2]

theorem A_le (h : Valid m q) : A m q ≤ D m q + q * B m q := by
  have hp := mul_pos h.1 h.B_pos
  have hd := h.2
  nlinarith [h.A_sq, mul_pos hd hp]

theorem D_lt_R (h : Valid m q) : D m q < R m q := by
  unfold R
  linarith [h.D_le_A, mul_pos h.1 h.B_pos]

theorem R_pos (h : Valid m q) : 0 < R m q :=
  lt_trans h.2 h.D_lt_R

theorem R_upper (h : Valid m q) : R m q ≤ 1 + 6 * q := by
  have hb := (B_bounds m h.1.le h.lt_one.le).2
  have hh := mul_le_mul_of_nonneg_left hb h.1.le
  unfold R
  linarith [h.A_le, h.D_le_one]

theorem R_le_seven (h : Valid m q) : R m q ≤ 7 := by
  linarith [h.R_upper, h.lt_one]

theorem R_lower_small (h : Valid m q) (hq : q ≤ 1 / 3) :
    1 ≤ R m q := by
  have hb := (B_bounds m h.1.le h.lt_one.le).1
  have hh := mul_le_mul_of_nonneg_left hb h.1.le
  have hk := mul_le_mul_of_nonneg_right (k_bounds m).2 (sq_nonneg q)
  have hq' := mul_nonneg h.1.le (show 0 ≤ 1 / 3 - q by linarith)
  have ha := h.D_le_A
  unfold D at ha
  unfold R
  nlinarith

theorem fraction_mem (h : Valid m q) :
    fraction m q ∈ Ioo (0 : ℝ) 1 := by
  have hp := div_pos h.2 h.R_pos
  have hu : D m q / R m q < 1 := (div_lt_one h.R_pos).2 h.D_lt_R
  unfold fraction
  exact ⟨pow_pos hp 2, by nlinarith⟩

theorem sqrt_fraction (h : Valid m q) :
    √(fraction m q) = D m q / R m q := by
  unfold fraction
  exact Real.sqrt_sq (div_pos h.2 h.R_pos).le

theorem R_identity (h : Valid m q) :
    R m q ^ 2 = D m q ^ 2 + 2 * q * B m q * R m q := by
  unfold R
  linear_combination h.A_sq

theorem gap (h : Valid m q) :
    1 - fraction m q = 2 * q * B m q / R m q := by
  have hr := h.R_pos
  unfold fraction
  field_simp
  linarith [h.R_identity]

theorem sum_fraction (h : Valid m q) :
    1 + fraction m q = 2 * A m q / R m q := by
  have hr := h.R_pos
  have he : R m q = A m q + q * B m q := rfl
  have hg := h.gap
  have hi : 2 * A m q / R m q =
      2 - 2 * q * B m q / R m q := by
    field_simp
    linarith
  linarith

theorem scale_eq (h : Valid m q) :
    scale (fraction m q) = chartScale m q := by
  have hd := h.2
  have hr := h.R_pos
  unfold scale chartScale
  rw [h.sqrt_fraction, h.gap]
  field_simp

theorem le_scale (h : Valid m q) : q ≤ chartScale m q := by
  unfold chartScale
  apply (le_div_iff₀ h.2).2
  exact mul_le_mul_of_nonneg_left
    (h.D_le_one.trans (B_bounds m h.1.le h.lt_one.le).1) h.1.le

theorem load_pos (h : Valid m q) : 0 < load m q := by
  have hk := K_pos m
  have hq := h.1
  have hd := h.2
  unfold load
  positivity

theorem coupling_pos (h : Valid m q) : 0 < coupling m q := by
  have hj := j_pos m
  have hq := h.1
  have hd := h.2
  have hr := h.R_pos
  unfold coupling
  positivity

theorem coupling_sq (h : Valid m q) :
    coupling m q ^ 2 = fraction m q * (j m * q ^ 2 / D m q) := by
  have hd := h.2
  have hr := h.R_pos
  unfold coupling fraction
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (j_pos m).le,
    Real.sq_sqrt hd.le]
  field_simp

theorem coupling_ratio (h : Valid m q) :
    coupling m q ^ 2 / fraction m q = j m * q ^ 2 / D m q := by
  rw [h.coupling_sq]
  have hl := h.fraction_mem.1
  field_simp

theorem load_mul_fraction (h : Valid m q) :
    load m q * fraction m q = K m * q ^ 3 / R m q ^ 2 := by
  have hd := h.2
  have hr := h.R_pos
  unfold load fraction
  field_simp

theorem load_identity (h : Valid m q) :
    load m q * D m q ^ 2 = K m * q ^ 3 := by
  have hd := h.2
  unfold load
  field_simp

theorem gap_ratio (h : Valid m q) :
    q / (1 - fraction m q) = R m q / (2 * B m q) := by
  have hq := h.1
  have hb := h.B_pos
  have hr := h.R_pos
  rw [h.gap]
  field_simp

theorem coupling_gap_ratio (h : Valid m q) :
    coupling m q / (1 - fraction m q) =
      √(j m) * √(D m q) / (2 * B m q) := by
  have hq := h.1
  have hb := h.B_pos
  have hr := h.R_pos
  rw [h.gap]
  unfold coupling
  field_simp

theorem load_gap_ratio (h : Valid m q) :
    load m q / (1 - fraction m q) ^ 3 =
      K m * (R m q / (2 * B m q)) ^ 3 / D m q ^ 2 := by
  have hq := h.1
  have hb := h.B_pos
  have hr := h.R_pos
  have hd := h.2
  rw [h.gap]
  unfold load
  field_simp

end Valid

/-! Optimization in the rescaled variables. -/

def hybridValue (s v x : ℝ) : ℝ :=
  x * v * (s ^ 2 - v) / (v + (v + 1) * x ^ 2)

def travelingValue (s y x : ℝ) : ℝ :=
  x * y * (s ^ 2 - (y + x ^ 2)) /
    ((1 + x ^ 2) ^ 2 * (y + x ^ 2))

theorem scale_sq {l : ℝ} (hl : 0 < l) :
    scale l ^ 2 = (1 - l) ^ 2 / (4 * l) := by
  unfold scale
  rw [div_pow, mul_pow, Real.sq_sqrt hl.le]
  ring

theorem hybrid_reduction {l c : ℝ} (hl : 0 < l) (hc : 0 < c) (x : ℝ) :
    hybridPeak l c x = hybridValue (scale l) (c ^ 2 / l) x := by
  have hd : 0 < c ^ 2 + (c ^ 2 + l) * x ^ 2 := by positivity
  have he : 0 < c ^ 2 / l + (c ^ 2 / l + 1) * x ^ 2 := by positivity
  unfold hybridPeak hybridValue modalDen
  rw [scale_sq hl]
  apply (div_eq_div_iff (by positivity) he.ne').2
  field_simp

theorem traveling_reduction {l c : ℝ} (hl : 0 < l) (hc : 0 < c) (x : ℝ) :
    travelingPeak l c x =
      travelingValue (scale l) (c ^ 2 / l * (1 + x ^ 2)) x := by
  have hd : 0 < c ^ 2 + (c ^ 2 + l) * x ^ 2 := by positivity
  have he : 0 < c ^ 2 / l * (1 + x ^ 2) + x ^ 2 := by positivity
  unfold travelingPeak travelingValue modalDen
  rw [scale_sq hl]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  field_simp
  ring

theorem hybrid_chart_scale_sq {q : ℝ} (h : Valid hybrid q) :
    chartScale hybrid q ^ 2 =
      q ^ 2 * (3 - q ^ 2) / (1 - q ^ 2) ^ 2 := by
  have ht : 0 ≤ 3 - q ^ 2 := by nlinarith [h.1, h.lt_one]
  unfold chartScale
  rw [div_pow, mul_pow]
  simp only [B, D, k, one_mul, Real.sq_sqrt ht]

/-- The exact supporting inequality for all positive velocity scales. -/
theorem hybrid_support {q v t : ℝ} (h : Valid hybrid q)
    (hv : 0 < v) (ht : 0 < t) (he : (v + 1) * t ^ 2 = v) :
    t * (chartScale hybrid q ^ 2 - v) ≤ 2 * load hybrid q := by
  have hd : 0 < 1 - q ^ 2 := by simpa [D, k] using h.2
  have hq := h.1
  have ht' : 0 < 1 - t ^ 2 := by
    by_contra! hn
    have hn' := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ v + 1 by linarith) hn
    nlinarith
  have hv' : v = t ^ 2 / (1 - t ^ 2) := by
    apply (eq_div_iff ht'.ne').2
    linarith
  have hid :
      (2 * load hybrid q -
          t * (chartScale hybrid q ^ 2 - t ^ 2 / (1 - t ^ 2))) *
          ((1 - t ^ 2) * (1 - q ^ 2) ^ 2) =
        (t - q) ^ 2 * ((1 + q ^ 2) * t + 2 * q) := by
    rw [hybrid_chart_scale_sq h]
    simp only [load, K, D, k, one_mul]
    field_simp
    ring
  rw [hv']
  by_contra! hn
  have hn' := mul_neg_of_neg_of_pos (sub_neg.mpr hn)
    (show 0 < (1 - t ^ 2) * (1 - q ^ 2) ^ 2 by positivity)
  rw [hid] at hn'
  exact (not_lt_of_ge (by positivity)) hn'

theorem hybrid_global {q v x : ℝ} (h : Valid hybrid q)
    (hv : 0 < v) (hx : 0 < x) :
    hybridValue (chartScale hybrid q) v x ≤ load hybrid q := by
  let t := √(v / (v + 1))
  have ht : 0 < t := by unfold t; positivity
  have he : (v + 1) * t ^ 2 = v := by
    unfold t
    rw [Real.sq_sqrt (by positivity)]
    have hv' : 0 < v + 1 := by positivity
    field_simp
  have hs := hybrid_support h hv ht he
  have hp := h.load_pos
  have h₁ := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ x * (v + 1) * t by positivity)
  have h₂ : 0 ≤ (v + 1) * load hybrid q * (x - t) ^ 2 := by positivity
  have h₃ := congrArg
    (fun z : ℝ => z * (load hybrid q - x * (chartScale hybrid q ^ 2 - v))) he
  unfold hybridValue
  apply (div_le_iff₀ (by positivity)).2
  linarith only [h₁, h₂, h₃]

theorem hybrid_global_eq {q : ℝ} (h : Valid hybrid q) :
    hybridValue (chartScale hybrid q) (q ^ 2 / (1 - q ^ 2)) q =
      load hybrid q := by
  have hd : 0 < 1 - q ^ 2 := by simpa [D, k] using h.2
  have hq := h.1
  unfold hybridValue
  rw [hybrid_chart_scale_sq h]
  apply (div_eq_iff (by positivity)).2
  simp only [load, K, D, k, one_mul]
  field_simp
  ring

/-- A polynomial supporting inequality in the square roots of x and q. -/
theorem traveling_support_polynomial {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b * (a ^ 2 * (3 - (a ^ 2) ^ 2) -
        b ^ 2 * (1 - 3 * (a ^ 2) ^ 2)) ≤
      2 * a ^ 2 * a * (1 + (b ^ 2) ^ 2) := by
  have h : 0 ≤ (b - a) ^ 2 *
      (b + 2 * a + a ^ 3 * b * (2 * b + a)) := by positivity
  linarith only [h]

theorem traveling_support {q x : ℝ} (h : Valid traveling q)
    (hx : 0 < x) (hs : x ≤ chartScale traveling q) :
    x * (chartScale traveling q - x) ^ 2 ≤
      load traveling q * (1 + x ^ 2) ^ 2 := by
  have hd : 0 < 1 - 3 * q ^ 2 := by simpa [D, k] using h.2
  have hq := h.1
  have hp := traveling_support_polynomial (Real.sqrt_nonneg q) (Real.sqrt_nonneg x)
  rw [Real.sq_sqrt hq.le, Real.sq_sqrt hx.le] at hp
  have he : (chartScale traveling q - x) * (1 - 3 * q ^ 2) =
      q * (3 - q ^ 2) - x * (1 - 3 * q ^ 2) := by
    simp only [chartScale, B, D, k]
    rw [sub_mul,div_mul_cancel₀ _ hd.ne']
  have hr : √x * (chartScale traveling q - x) ≤
      2 * q * √q * (1 + x ^ 2) / (1 - 3 * q ^ 2) := by
    apply (le_div_iff₀ hd).2
    rw [mul_assoc, he]
    exact hp
  have hn := mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr hs)
  have hh := pow_le_pow_left₀ hn hr 2
  rw [mul_pow, Real.sq_sqrt hx.le] at hh
  refine hh.trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hq.le]
  simp only [load, K, D, k]
  ring

/-- Elimination of the traveling-wave velocity scale y. -/
theorem traveling_scale_identity (s y x : ℝ) :
    y * (s ^ 2 - (y + x ^ 2)) =
      (s - x) ^ 2 * (y + x ^ 2) - (y - x * (s - x)) ^ 2 := by
  ring

theorem traveling_global {q y x : ℝ} (h : Valid traveling q)
    (hy : 0 < y) (hx : 0 < x) :
    travelingValue (chartScale traveling q) y x ≤ load traveling q := by
  have ht := h.load_pos
  have hs0 : 0 < chartScale traveling q := by
    have hq := h.1
    have hb := h.B_pos
    have hd := h.2
    unfold chartScale
    positivity
  unfold travelingValue
  apply (div_le_iff₀ (by positivity)).2
  by_cases hs : x ≤ chartScale traveling q
  · have hr := traveling_support h hx hs
    have hr' := mul_le_mul_of_nonneg_right hr
      (show 0 ≤ y + x ^ 2 by positivity)
    have hn : 0 ≤ x * (y - x * (chartScale traveling q - x)) ^ 2 := by
      positivity
    have he := congrArg (fun z : ℝ => x * z)
      (traveling_scale_identity (chartScale traveling q) y x)
    linarith only [hr', hn, he]
  · have hneg : chartScale traveling q ^ 2 - (y + x ^ 2) ≤ 0 := by
      nlinarith [lt_of_not_ge hs]
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ x * y by positivity) hneg
    exact hn.trans (by positivity)

theorem traveling_global_eq {q : ℝ} (h : Valid traveling q) :
    travelingValue (chartScale traveling q)
        (2 * q ^ 2 / (1 - 3 * q ^ 2) * (1 + q ^ 2)) q =
      load traveling q := by
  have hd : 0 < 1 - 3 * q ^ 2 := by simpa [D, k] using h.2
  have hq := h.1
  unfold travelingValue
  apply (div_eq_iff (by positivity)).2
  simp only [chartScale, load, B, D, k, K]
  generalize he : 1 - 3 * q^2 = d at hd ⊢
  field_simp
  rw [← he]
  ring

namespace Valid

variable {m : Wave} {q : ℝ}

theorem peak_le (h : Valid m q) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    peak m (fraction m q) c x ≤ load m q := by
  have hl := h.fraction_mem.1
  cases m with
  | hybrid =>
      rw [peak, hybrid_reduction hl hc, h.scale_eq]
      exact hybrid_global h (by positivity) hx
  | traveling =>
      rw [peak, traveling_reduction hl hc, h.scale_eq]
      exact traveling_global h (by positivity) hx

theorem peak_eq (h : Valid m q) :
    peak m (fraction m q) (coupling m q) q = load m q := by
  have hl := h.fraction_mem.1
  have hc := h.coupling_pos
  cases m with
  | hybrid =>
      rw [peak, hybrid_reduction hl hc, h.scale_eq, h.coupling_ratio]
      simpa [j, D, k] using hybrid_global_eq h
  | traveling =>
      rw [peak, traveling_reduction hl hc, h.scale_eq, h.coupling_ratio]
      simpa [j, D, k] using traveling_global_eq h

theorem capacity_bound (h : Valid m q) {c x a b : ℝ}
    (hc : 0 < c) (hx : 0 < x) (hb : allowed m b) :
    capacity (fraction m q) c x a b ≤ load m q :=
  (capacity_le_peak m h.fraction_mem.1 hc hx hb).trans (h.peak_le hc hx)

theorem capacity_exact (h : Valid m q) :
    capacity (fraction m q) (coupling m q) q
      (optimalRe (fraction m q) (coupling m q) q)
      (chosenIm m (fraction m q) (coupling m q) q) = load m q := by
  rw [capacity_at_peak m h.fraction_mem.1 h.coupling_pos h.1, h.peak_eq]

theorem efficiency_exact (h : Valid m q) :
    let l := fraction m q
    let c := coupling m q
    let a := optimalRe l c q
    let b := chosenIm m l c q
    0 < work c q a b ∧ efficiency (load m q) c q a b = l := by
  exact capacity_realizes h.fraction_mem.1 h.fraction_mem.2 h.load_pos
    h.coupling_pos h.1 h.capacity_exact

end Valid

def capacitySet (m : Wave) (l : ℝ) : Set ℝ :=
  {z | ∃ c x a b : ℝ, 0 < c ∧ 0 < x ∧ allowed m b ∧
      capacity l c x a b = z}

def efficiencySet (m : Wave) (T : ℝ) : Set ℝ :=
  {z | ∃ c x a b : ℝ, 0 < c ∧ 0 < x ∧ allowed m b ∧
      0 < work c x a b ∧ efficiency T c x a b = z}

theorem Valid.greatest_capacity {m : Wave} {q : ℝ} (h : Valid m q) :
    IsGreatest (capacitySet m (fraction m q)) (load m q) := by
  constructor
  · exact ⟨coupling m q, q, optimalRe (fraction m q) (coupling m q) q,
      chosenIm m (fraction m q) (coupling m q) q, h.coupling_pos,
      h.1, chosenIm_allowed _ _ _ _, h.capacity_exact⟩
  · rintro z ⟨c, x, a, b, hc, hx, hb, rfl⟩
    exact h.capacity_bound hc hx hb

theorem Valid.greatest_efficiency {m : Wave} {q : ℝ} (h : Valid m q) :
    IsGreatest (efficiencySet m (load m q)) (fraction m q) := by
  constructor
  · exact ⟨coupling m q, q, optimalRe (fraction m q) (coupling m q) q,
      chosenIm m (fraction m q) (coupling m q) q, h.coupling_pos,
      h.1, chosenIm_allowed _ _ _ _, h.efficiency_exact.1, h.efficiency_exact.2⟩
  · rintro z ⟨c, x, a, b, hc, hx, hb, hw, rfl⟩
    have hq := lt_of_lt_of_le hw (work_le_drive hx c a b)
    have ht := h.load_pos
    have hd : 0 < c ^ 2 * drive x a b + load m q := by positivity
    exact (capacity_le_iff h.fraction_mem.1 hd).mp (h.capacity_bound hc hx hb)

/-! Existence and uniqueness of the two inverse parametrizations. -/

theorem scale_strict {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    scale b < scale a := by
  have hb0 := lt_trans ha hab
  have hsa : 0 < 2 * √a := by positivity
  have hsb : 0 < 2 * √b := by positivity
  have hs : 2 * √a ≤ 2 * √b :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab.le) (by norm_num)
  unfold scale
  calc
    (1 - b) / (2 * √b) ≤ (1 - b) / (2 * √a) :=
      div_le_div_of_nonneg_left (by linarith) hsa hs
    _ < (1 - a) / (2 * √a) :=
      (div_lt_div_iff_of_pos_right hsa).2 (by linarith)

theorem scale_injective {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) (he : scale a = scale b) :
    a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim ((scale_strict ha.1 h hb.2).ne he.symm)
  · exact h
  · exact False.elim ((scale_strict hb.1 h ha.2).ne he)

def chartEnd (m : Wave) : ℝ := √(1 / k m)

theorem chartEnd_pos (m : Wave) : 0 < chartEnd m := by
  have hk := k_pos m
  unfold chartEnd
  positivity

theorem chartEnd_sq (m : Wave) : chartEnd m ^ 2 = 1 / k m := by
  have hk := k_pos m
  unfold chartEnd
  exact Real.sq_sqrt (by positivity)

theorem chartEnd_le_one (m : Wave) : chartEnd m ≤ 1 := by
  have hk := k_pos m
  have hr : 1 / k m ≤ 1 := (div_le_one hk).2 (k_bounds m).1
  nlinarith [chartEnd_sq m, chartEnd_pos m]

theorem D_chartEnd (m : Wave) : D m (chartEnd m) = 0 := by
  have hk := k_pos m
  unfold D
  rw [chartEnd_sq]
  field_simp
  ring

theorem valid_of_between {m : Wave} {q : ℝ}
    (hq : 0 < q) (he : q < chartEnd m) : Valid m q := by
  have ht := chartEnd_pos m
  have hl : q ^ 2 < chartEnd m ^ 2 := by nlinarith
  have hm := mul_lt_mul_of_pos_left hl (k_pos m)
  have hd := D_chartEnd m
  unfold D at hd
  exact ⟨hq, by unfold D; linarith⟩

theorem exists_chart_zero {m : Wave} {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : f 0 < 0) (h1 : 0 < f (chartEnd m)) :
    ∃ q : ℝ, Valid m q ∧ f q = 0 := by
  obtain ⟨q, hq, he⟩ := intermediate_value_Icc (chartEnd_pos m).le
    hf.continuousOn (show (0 : ℝ) ∈ Icc (f 0) (f (chartEnd m)) from
      ⟨h0.le, h1.le⟩)
  have hq0 : 0 < q := by
    rcases hq.1.eq_or_lt with h | h
    · subst q
      linarith
    · exact h
  have hq1 : q < chartEnd m := by
    rcases hq.2.eq_or_lt with h | h
    · subst q
      linarith
    · exact h
  exact ⟨q, valid_of_between hq0 hq1, he⟩

theorem exists_fraction_chart (m : Wave) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    ∃ q : ℝ, Valid m q ∧ fraction m q = l := by
  have hl0 := hl.1
  have hl1 := hl.2
  have hs : 0 < scale l := by
    unfold scale
    have := sub_pos.mpr hl1
    positivity
  let f := fun q : ℝ => q * B m q - scale l * D m q
  have hf : Continuous f :=
    (continuous_id.mul (continuous_B m)).sub
      (continuous_const.mul (continuous_D m))
  have h0 : f 0 < 0 := by
    simp only [f, D_zero, zero_mul, mul_one]
    linarith
  have h1 : 0 < f (chartEnd m) := by
    have hb := (B_bounds m (chartEnd_pos m).le (chartEnd_le_one m)).1
    have hb' : 0 < B m (chartEnd m) := by linarith
    simp only [f, D_chartEnd, mul_zero, sub_zero]
    exact mul_pos (chartEnd_pos m) hb'
  obtain ⟨q, hq, he⟩ := exists_chart_zero (m := m) hf h0 h1
  refine ⟨q, hq, scale_injective hq.fraction_mem hl ?_⟩
  rw [hq.scale_eq]
  unfold chartScale
  apply (div_eq_iff hq.2.ne').2
  exact sub_eq_zero.mp he

theorem exists_load_chart (m : Wave) {T : ℝ} (hT : 0 < T) :
    ∃ q : ℝ, Valid m q ∧ load m q = T := by
  let f := fun q : ℝ => K m * q ^ 3 - T * D m q ^ 2
  have hf : Continuous f :=
    (continuous_const.mul (continuous_id.pow 3)).sub
      (continuous_const.mul ((continuous_D m).pow 2))
  have h0 : f 0 < 0 := by
    simp [f, D_zero, hT]
  have h1 : 0 < f (chartEnd m) := by
    have hk := K_pos m
    have he := chartEnd_pos m
    simp only [f, D_chartEnd, show (0 : ℝ)^2 = 0 by norm_num,
      mul_zero, sub_zero]
    positivity
  obtain ⟨q, hq, he⟩ := exists_chart_zero (m := m) hf h0 h1
  refine ⟨q, hq, ?_⟩
  unfold load
  apply (div_eq_iff (pow_ne_zero 2 hq.2.ne')).2
  exact sub_eq_zero.mp he

theorem load_strict {m : Wave} {p q : ℝ}
    (hp : Valid m p) (hq : Valid m q) (hpq : p < q) :
    load m p < load m q := by
  have hp0 := hp.1
  have hq0 := hq.1
  have hd : D m q < D m p := by
    unfold D
    have hh : p ^ 2 < q ^ 2 := by nlinarith
    linarith [mul_lt_mul_of_pos_left hh (k_pos m)]
  have hds : D m q ^ 2 ≤ D m p ^ 2 := by
    nlinarith [hp.2, hq.2]
  have hc : p ^ 3 < q ^ 3 := by
    have h := mul_pos (sub_pos.mpr hpq)
      (show 0 < q ^ 2 + q * p + p ^ 2 by positivity)
    linarith
  have hk := K_pos m
  unfold load
  calc
    K m * p ^ 3 / D m p ^ 2 < K m * q ^ 3 / D m p ^ 2 :=
      (div_lt_div_iff_of_pos_right (pow_pos hp.2 2)).2
        (mul_lt_mul_of_pos_left hc hk)
    _ ≤ K m * q ^ 3 / D m q ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hq.2 2) hds

theorem load_injective {m : Wave} {p q : ℝ}
    (hp : Valid m p) (hq : Valid m q) (he : load m p = load m q) :
    p = q := by
  rcases lt_trichotomy p q with h | h | h
  · exact False.elim ((load_strict hp hq h).ne he)
  · exact h
  · exact False.elim ((load_strict hq hp h).ne he.symm)

theorem fraction_injective {m : Wave} {p q : ℝ}
    (hp : Valid m p) (hq : Valid m q) (he : fraction m p = fraction m q) :
    p = q := by
  have hp' := hp.greatest_capacity
  have hq' := hq.greatest_capacity
  rw [he] at hp'
  exact load_injective hp hq (le_antisymm (hq'.2 hp'.1) (hp'.2 hq'.1))

/-- Optimal relaxation at a specified efficiency fraction. -/
def xOpt (m : Wave) (l : ℝ) : ℝ :=
  Classical.epsilon (fun q : ℝ => Valid m q ∧ fraction m q = l)

/-- Optimal relaxation at a specified conduction parameter. -/
def radius (m : Wave) (T : ℝ) : ℝ :=
  Classical.epsilon (fun q : ℝ => Valid m q ∧ load m q = T)

def cOpt (m : Wave) (l : ℝ) : ℝ :=
  coupling m (xOpt m l)

def thetaMax (m : Wave) (l : ℝ) : ℝ :=
  load m (xOpt m l)

def lambdaMax (m : Wave) (T : ℝ) : ℝ :=
  fraction m (radius m T)

theorem xOpt_spec (m : Wave) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    Valid m (xOpt m l) ∧ fraction m (xOpt m l) = l :=
  Classical.epsilon_spec (exists_fraction_chart m hl)

theorem radius_spec (m : Wave) {T : ℝ} (hT : 0 < T) :
    Valid m (radius m T) ∧ load m (radius m T) = T :=
  Classical.epsilon_spec (exists_load_chart m hT)

theorem xOpt_fraction {m : Wave} {q : ℝ} (h : Valid m q) :
    xOpt m (fraction m q) = q := by
  have hs := xOpt_spec m h.fraction_mem
  exact fraction_injective hs.1 h hs.2

theorem radius_load {m : Wave} {q : ℝ} (h : Valid m q) :
    radius m (load m q) = q := by
  have hs := radius_spec m h.load_pos
  exact load_injective hs.1 h hs.2

theorem thetaMax_pos (m : Wave) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    0 < thetaMax m l :=
  (xOpt_spec m hl).1.load_pos

theorem lambdaMax_mem (m : Wave) {T : ℝ} (hT : 0 < T) :
    lambdaMax m T ∈ Ioo (0 : ℝ) 1 :=
  (radius_spec m hT).1.fraction_mem

theorem thetaMax_greatest (m : Wave) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    IsGreatest (capacitySet m l) (thetaMax m l) := by
  have hs := xOpt_spec m hl
  have hg := hs.1.greatest_capacity
  rw [hs.2] at hg
  exact hg

theorem lambdaMax_greatest (m : Wave) {T : ℝ} (hT : 0 < T) :
    IsGreatest (efficiencySet m T) (lambdaMax m T) := by
  have hs := radius_spec m hT
  have hg := hs.1.greatest_efficiency
  rw [hs.2] at hg
  exact hg

theorem thetaMax_lambdaMax (m : Wave) {T : ℝ} (hT : 0 < T) :
    thetaMax m (lambdaMax m T) = T := by
  have hs := radius_spec m hT
  unfold thetaMax lambdaMax
  rw [xOpt_fraction hs.1, hs.2]

theorem lambdaMax_thetaMax (m : Wave) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    lambdaMax m (thetaMax m l) = l := by
  have hs := xOpt_spec m hl
  unfold lambdaMax thetaMax
  rw [radius_load hs.1, hs.2]

theorem xOpt_lambdaMax (m : Wave) {T : ℝ} (hT : 0 < T) :
    xOpt m (lambdaMax m T) = radius m T :=
  xOpt_fraction (radius_spec m hT).1

theorem cOpt_pos (m : Wave) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    0 < cOpt m l :=
  (xOpt_spec m hl).1.coupling_pos

theorem xOpt_pos (m : Wave) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    0 < xOpt m l :=
  (xOpt_spec m hl).1.1

/-! Identification with the quartic and the envelope in Part 1. -/

theorem hybrid_coupling_relation {q : ℝ} (h : Valid hybrid q) :
    coupling hybrid q ^ 2 =
      fraction hybrid q * q ^ 2 / (1 - q ^ 2) := by
  rw [h.coupling_sq]
  simp only [j, D, k, one_mul]
  ring

theorem hybrid_quartic_chart {q : ℝ} (h : Valid hybrid q) :
    8 * coupling hybrid q ^ 4 +
        12 * fraction hybrid q * coupling hybrid q ^ 2 =
      fraction hybrid q * (1 - fraction hybrid q) ^ 2 := by
  have hd : 0 < 1 - q ^ 2 := by simpa [D, k] using h.2
  have hl := h.fraction_mem.1
  have hs : (1 - fraction hybrid q) ^ 2 =
      4 * fraction hybrid q * (q ^ 2 * (3 - q ^ 2) / (1 - q ^ 2) ^ 2) := by
    have he := scale_sq hl
    rw [h.scale_eq, hybrid_chart_scale_sq h] at he
    have he' := (eq_div_iff (show 4 * fraction hybrid q ≠ 0 by positivity)).mp he
    linarith
  rw [show coupling hybrid q ^ 4 = (coupling hybrid q ^ 2) ^ 2 by ring,
    hybrid_coupling_relation h, hs]
  field_simp
  ring

theorem cOpt_quartic {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    8 * cOpt hybrid l ^ 4 + 12 * l * cOpt hybrid l ^ 2 =
      l * (1 - l) ^ 2 := by
  have hs := xOpt_spec hybrid hl
  have he := hybrid_quartic_chart hs.1
  rw [hs.2] at he
  exact he

theorem cOpt_closed_form {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    cOpt hybrid l ^ 2 =
      (√(l * (9 * l + 2 * (1 - l) ^ 2)) - 3 * l) / 4 := by
  have hq := cOpt_quartic hl
  have hl0 := hl.1
  have h : l * (9 * l + 2 * (1 - l) ^ 2) =
      (4 * cOpt hybrid l ^ 2 + 3 * l) ^ 2 := by
    linear_combination -2 * hq
  rw [h, Real.sqrt_sq (by positivity)]
  ring

theorem cOpt_interior {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    cOpt hybrid l ∈ Ioo (0 : ℝ) ((1 - l) / 2) := by
  have hc := cOpt_pos hybrid hl
  have hl0 := hl.1
  have hl1 := hl.2
  have he := cOpt_quartic hl
  have hp : 0 < 8 * cOpt hybrid l ^ 4 +
      8 * l * cOpt hybrid l ^ 2 := by positivity
  have hsq : 4 * cOpt hybrid l ^ 2 < (1 - l) ^ 2 := by
    apply lt_of_mul_lt_mul_left _ hl0.le
    linarith
  exact ⟨hc, by nlinarith⟩

theorem xOpt_hybrid_formula {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    xOpt hybrid l = cOpt hybrid l / √(cOpt hybrid l ^ 2 + l) := by
  have hs := xOpt_spec hybrid hl
  have hc := cOpt_pos hybrid hl
  have hx := hs.1.1
  have hl0 := hl.1
  have hd : 0 < 1 - xOpt hybrid l ^ 2 := by
    simpa [D, k] using hs.1.2
  have he := hybrid_coupling_relation hs.1
  rw [hs.2] at he
  change cOpt hybrid l ^ 2 = _ at he
  have hm := (eq_div_iff hd.ne').mp he
  have hm' : xOpt hybrid l ^ 2 * (cOpt hybrid l ^ 2 + l) =
      cOpt hybrid l ^ 2 := by linarith
  have hr : 0 < √(cOpt hybrid l ^ 2 + l) := by positivity
  apply (eq_div_iff hr.ne').2
  have hsq : (xOpt hybrid l * √(cOpt hybrid l ^ 2 + l)) ^ 2 =
      cOpt hybrid l ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hm'
  have hp : 0 < xOpt hybrid l * √(cOpt hybrid l ^ 2 + l) := by positivity
  nlinarith

def envelope (l c : ℝ) : ℝ :=
  c * ((1 - l) ^ 2 - 4 * c ^ 2) / (8 * l * √(c ^ 2 + l))

theorem thetaMax_eq_envelope {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    thetaMax hybrid l = envelope l (cOpt hybrid l) := by
  have hs := xOpt_spec hybrid hl
  have hc := cOpt_pos hybrid hl
  have hl0 := hl.1
  have hx := xOpt_hybrid_formula hl
  have hpeak := hs.1.peak_eq
  rw [hs.2] at hpeak
  change hybridPeak l (cOpt hybrid l) (xOpt hybrid l) = thetaMax hybrid l at hpeak
  have hr : 0 < √(cOpt hybrid l ^ 2 + l) := by positivity
  have hden : modalDen l (cOpt hybrid l) (xOpt hybrid l) =
      2 * cOpt hybrid l ^ 2 := by
    unfold modalDen
    rw [hx, div_pow, Real.sq_sqrt (by positivity)]
    have hh : 0 < cOpt hybrid l ^ 2 + l := by positivity
    field_simp
    ring
  rw [← hpeak]
  unfold hybridPeak envelope
  rw [hden, hx]
  field_simp
  ring

/-! The leading traveling-wave optimization in the paper's t,r coordinates. -/

def travelingLeading (u r : ℝ) : ℝ :=
  u * r * (1 / (4 * (u + r ^ 2)) - 1)

theorem travelingLeading_identity {u r : ℝ} (hu : 0 < u) :
    (u + r ^ 2) * (1 / 54 - travelingLeading u r) =
      r * (u + r ^ 2 - r / 2) ^ 2 +
        (u + r ^ 2) * (r - 1 / 6) ^ 2 * (2 / 3 - r) := by
  have hd : 0 < u + r ^ 2 := by positivity
  unfold travelingLeading
  field_simp
  ring

theorem travelingLeading_max {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    travelingLeading u r ≤ 1 / 54 := by
  have hd : 0 < u + r ^ 2 := by positivity
  by_cases h : r ≤ 1 / 2
  · have hn : 0 ≤ 2 / 3 - r := by linarith
    have hh : 0 ≤ (u + r ^ 2) * (1 / 54 - travelingLeading u r) := by
      rw [travelingLeading_identity hu]
      positivity
    by_contra! hp
    exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg hd (by linarith))
  · have h₁ : 1 / (4 * (u + r ^ 2)) ≤ 1 := by
      apply (div_le_one (by positivity)).2
      nlinarith
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (mul_pos hu hr).le
      (sub_nonpos.mpr h₁)
    unfold travelingLeading
    linarith

theorem travelingLeading_eq_iff {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    travelingLeading u r = 1 / 54 ↔ u = 1 / 18 ∧ r = 1 / 6 := by
  constructor
  · intro he
    have hr' : r < 1 / 2 := by
      by_contra! hn
      have h₁ : 1 / (4 * (u + r ^ 2)) ≤ 1 := by
        apply (div_le_one (by positivity)).2
        nlinarith
      have h₂ := mul_nonpos_of_nonneg_of_nonpos (mul_pos hu hr).le
        (sub_nonpos.mpr h₁)
      unfold travelingLeading at he
      linarith
    have hid := travelingLeading_identity (r := r) hu
    rw [he] at hid
    have h₁ : 0 ≤ r * (u + r ^ 2 - r / 2) ^ 2 := by positivity
    have h₂ : 0 < 2 / 3 - r := by linarith
    have h₃ : 0 ≤ (u + r ^ 2) * (r - 1 / 6) ^ 2 * (2 / 3 - r) := by
      positivity
    have hrr : r = 1 / 6 := by
      by_contra hn
      have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      have hp : 0 < (u + r ^ 2) * (r - 1 / 6) ^ 2 * (2 / 3 - r) := by
        positivity
      linarith
    have huu : u + r ^ 2 - r / 2 = 0 := by
      by_contra hn
      have hp := mul_pos hr (sq_pos_of_ne_zero hn)
      linarith
    rw [hrr] at huu
    exact ⟨by linarith, hrr⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [travelingLeading]

theorem travelingLeading_paper (t r : ℝ) :
    travelingLeading (t ^ 2) r =
      t ^ 2 * r * (1 / (4 * (t ^ 2 + r ^ 2)) - 1) := rfl

/-! Endpoint filters and direct asymptotics. -/

theorem eventually_unit_left :
    ∀ᶠ l : ℝ in 𝓝[<] (1 : ℝ), l ∈ Ioo (0 : ℝ) 1 := by
  have hi : Tendsto (fun l : ℝ => l) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    hi.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with l hl hu
  exact ⟨hu, hl⟩

theorem eventually_unit_right :
    ∀ᶠ l : ℝ in 𝓝[>] (0 : ℝ), l ∈ Ioo (0 : ℝ) 1 := by
  have hi : Tendsto (fun l : ℝ => l) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    hi.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with l hl hu
  exact ⟨hl, hu⟩

theorem eventually_positive_right :
    ∀ᶠ T : ℝ in 𝓝[>] (0 : ℝ), 0 < T :=
  self_mem_nhdsWithin

theorem eventually_positive_top :
    ∀ᶠ T : ℝ in atTop, 0 < T :=
  eventually_gt_atTop 0

theorem limit_via_chart {ι : Type*} {F : Filter ι}
    {x f : ι → ℝ} {a b : ℝ} (g : ℝ → ℝ)
    (hx : Tendsto x F (𝓝 a)) (hg : ContinuousAt g a) (hv : g a = b)
    (he : ∀ᶠ i in F, g (x i) = f i) :
    Tendsto f F (𝓝 b) := by
  rw [← hv]
  exact (hg.tendsto.comp hx).congr' he

theorem scale_tendsto_one :
    Tendsto scale (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have h : ContinuousAt scale 1 := by
    unfold scale
    fun_prop (disch := norm_num)
  have he : scale 1 = 0 := by norm_num [scale]
  rw [← he]
  exact h.tendsto.mono_left nhdsWithin_le_nhds

theorem xOpt_tendsto_one (m : Wave) :
    Tendsto (xOpt m) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_unit_left] with l hl
    exact lt_trans ha (xOpt_pos m hl)
  · intro b hb
    filter_upwards [eventually_unit_left,
      scale_tendsto_one.eventually (Iio_mem_nhds hb)] with l hl hs
    have he := xOpt_spec m hl
    have hu := he.1.le_scale
    rw [← he.1.scale_eq, he.2] at hu
    exact lt_of_le_of_lt hu hs

theorem xOpt_tendsto_one_right (m : Wave) :
    Tendsto (xOpt m) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨xOpt_tendsto_one m, ?_⟩
  filter_upwards [eventually_unit_left] with l hl
  exact xOpt_pos m hl

theorem cOpt_tendsto_one (m : Wave) :
    Tendsto (cOpt m) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  apply limit_via_chart (coupling m) (xOpt_tendsto_one m)
  · have hd := (continuous_D m).continuousAt (x := 0)
    have hr := (continuous_R m).continuousAt (x := 0)
    have hre : R m 0 ≠ 0 := by rw [R_zero]; norm_num
    unfold coupling
    exact ((continuousAt_const.mul continuousAt_id).mul
      (Real.continuous_sqrt.continuousAt.comp hd)).div hr hre
  · simp [coupling]
  · exact Eventually.of_forall fun _ => rfl

theorem cOpt_tendsto_one_right (m : Wave) :
    Tendsto (cOpt m) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨cOpt_tendsto_one m, ?_⟩
  filter_upwards [eventually_unit_left] with l hl
  exact cOpt_pos m hl

theorem xOpt_gap_limit (m : Wave) :
    Tendsto (fun l : ℝ => xOpt m l / (1 - l))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 / (2 * B m 0))) := by
  apply limit_via_chart (fun q => R m q / (2 * B m q)) (xOpt_tendsto_one m)
  · have hb := B_zero_pos m
    exact (continuous_R m).continuousAt.div
      (continuousAt_const.mul (continuous_B m).continuousAt) (by positivity)
  · rw [R_zero]
  · filter_upwards [eventually_unit_left] with l hl
    have hs := xOpt_spec m hl
    have he := hs.1.gap_ratio
    rw [hs.2] at he
    exact he.symm

theorem cOpt_gap_limit (m : Wave) :
    Tendsto (fun l : ℝ => cOpt m l / (1 - l))
      (𝓝[<] (1 : ℝ)) (𝓝 (√(j m) / (2 * B m 0))) := by
  apply limit_via_chart
    (fun q => √(j m) * √(D m q) / (2 * B m q)) (xOpt_tendsto_one m)
  · have hb := B_zero_pos m
    exact (continuousAt_const.mul
      (Real.continuous_sqrt.continuousAt.comp (continuous_D m).continuousAt)).div
        (continuousAt_const.mul (continuous_B m).continuousAt) (by positivity)
  · simp [D_zero]
  · filter_upwards [eventually_unit_left] with l hl
    have hs := xOpt_spec m hl
    have he := hs.1.coupling_gap_ratio
    rw [hs.2] at he
    exact he.symm

theorem thetaMax_gap_limit (m : Wave) :
    Tendsto (fun l : ℝ => thetaMax m l / (1 - l) ^ 3)
      (𝓝[<] (1 : ℝ)) (𝓝 (K m * (1 / (2 * B m 0)) ^ 3)) := by
  apply limit_via_chart
    (fun q => K m * (R m q / (2 * B m q)) ^ 3 / D m q ^ 2)
      (xOpt_tendsto_one m)
  · have hb := B_zero_pos m
    have hd : D m 0 ≠ 0 := by rw [D_zero]; norm_num
    have hc : ContinuousAt (fun q => R m q / (2 * B m q)) 0 :=
      (continuous_R m).continuousAt.div
        (continuousAt_const.mul (continuous_B m).continuousAt) (by positivity)
    exact (continuousAt_const.mul (hc.pow 3)).div
      ((continuous_D m).continuousAt.pow 2) (pow_ne_zero 2 hd)
  · simp [D_zero, R_zero]
  · filter_upwards [eventually_unit_left] with l hl
    have hs := xOpt_spec m hl
    have he := hs.1.load_gap_ratio
    rw [hs.2] at he
    exact he.symm

theorem cOpt_hybrid_asymptotic :
    Tendsto (fun l : ℝ => cOpt hybrid l / (1 - l))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 / (2 * √3))) := by
  simpa [j, B] using cOpt_gap_limit hybrid

theorem xOpt_hybrid_asymptotic :
    Tendsto (fun l : ℝ => xOpt hybrid l / (1 - l))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 / (2 * √3))) := by
  simpa [B] using xOpt_gap_limit hybrid

theorem thetaMax_hybrid_asymptotic :
    Tendsto (fun l : ℝ => thetaMax hybrid l / (1 - l) ^ 3)
      (𝓝[<] (1 : ℝ)) (𝓝 (1 / (24 * √3))) := by
  have he : K hybrid * (1 / (2 * B hybrid 0)) ^ 3 = 1 / (24 * √3) := by
    simp only [K, B, show (0 : ℝ)^2 = 0 by norm_num, sub_zero,
      one_mul]
    have hs : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have ht : 0 < √(3 : ℝ) := by positivity
    field_simp
    linarith only [hs]
  rw [← he]
  exact thetaMax_gap_limit hybrid

theorem xOpt_traveling_asymptotic :
    Tendsto (fun l : ℝ => xOpt traveling l / (1 - l))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 / 6)) := by
  have he : 1 / (2 * B traveling 0) = 1 / 6 := by norm_num [B]
  rw [← he]
  exact xOpt_gap_limit traveling

theorem cOpt_traveling_asymptotic :
    Tendsto (fun l : ℝ => cOpt traveling l / (1 - l))
      (𝓝[<] (1 : ℝ)) (𝓝 (√2 / 6)) := by
  have he : √(j traveling) / (2 * B traveling 0) = √2 / 6 := by
    norm_num [j, B]
  rw [← he]
  exact cOpt_gap_limit traveling

theorem cOpt_traveling_squared_limit :
    Tendsto (fun l : ℝ => cOpt traveling l ^ 2 / (1 - l) ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 (1 / 18)) := by
  have h := cOpt_traveling_asymptotic.pow 2
  have he : (√(2 : ℝ) / 6) ^ 2 = 1 / 18 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [he] at h
  simpa only [div_pow] using h

theorem xOpt_traveling_squared_limit :
    Tendsto (fun l : ℝ => xOpt traveling l ^ 2 / (1 - l) ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 (1 / 36)) := by
  have h := xOpt_traveling_asymptotic.pow 2
  have he : ((1 : ℝ) / 6) ^ 2 = 1 / 36 := by norm_num
  rw [he] at h
  simpa only [div_pow] using h

theorem thetaMax_traveling_asymptotic :
    Tendsto (fun l : ℝ => thetaMax traveling l / (1 - l) ^ 3)
      (𝓝[<] (1 : ℝ)) (𝓝 (1 / 54)) := by
  have he : K traveling * (1 / (2 * B traveling 0)) ^ 3 = 1 / 54 := by
    norm_num [K, B]
  rw [← he]
  exact thetaMax_gap_limit traveling

theorem thetaMax_tendsto_one (m : Wave) :
    Tendsto (thetaMax m) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  apply limit_via_chart (load m) (xOpt_tendsto_one m)
  · have hd : D m 0 ≠ 0 := by rw [D_zero]; norm_num
    unfold load
    exact (continuousAt_const.mul (continuousAt_id.pow 3)).div
      ((continuous_D m).continuousAt.pow 2) (pow_ne_zero 2 hd)
  · simp [load]
  · exact Eventually.of_forall fun _ => rfl

theorem hybrid_D_bound {q : ℝ} (h : Valid hybrid q) :
    1 - q ≤ D hybrid q := by
  simp only [D, k, one_mul]
  nlinarith [h.1, h.lt_one]

theorem xOpt_hybrid_tendsto_zero :
    Tendsto (xOpt hybrid) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hi : Tendsto (fun l : ℝ => l) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun l : ℝ => √l * 7) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht := (Real.continuous_sqrt.continuousAt.tendsto.comp hi).mul
      (tendsto_const_nhds (x := (7 : ℝ)))
    simpa using ht
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_unit_right,
      hs.eventually (Iio_mem_nhds (show 0 < 1 - a by linarith))] with l hl ht
    have he := xOpt_spec hybrid hl
    have hd := he.1.sqrt_fraction
    rw [he.2] at hd
    have heq := (eq_div_iff he.1.R_pos.ne').mp hd
    have hu := mul_le_mul_of_nonneg_left he.1.R_le_seven (Real.sqrt_nonneg l)
    have hv := hybrid_D_bound he.1
    change √l * 7 < 1 - a at ht
    linarith
  · intro b hb
    filter_upwards [eventually_unit_right] with l hl
    exact lt_trans (xOpt_spec hybrid hl).1.lt_one hb

theorem xOpt_hybrid_tendsto_zero_left :
    Tendsto (xOpt hybrid) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨xOpt_hybrid_tendsto_zero, ?_⟩
  filter_upwards [eventually_unit_right] with l hl
  exact (xOpt_spec hybrid hl).1.lt_one

theorem hybrid_A_sq {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    A hybrid q ^ 2 = 1 + q ^ 2 := by
  have ht : 0 ≤ 3 - q ^ 2 := by nlinarith
  unfold A
  rw [Real.sq_sqrt (by positivity)]
  simp only [D, k, B, one_mul, mul_pow, Real.sq_sqrt ht]
  ring

theorem hybrid_R_one : R hybrid 1 = 2 * √2 := by
  have ha : A hybrid 1 = √2 := by
    unfold A
    norm_num [D, k, B, Real.sq_sqrt]
  unfold R
  rw [ha]
  norm_num [B]
  ring

theorem hybrid_R_one_sq : R hybrid 1 ^ 2 = 8 := by
  rw [hybrid_R_one, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem hybrid_R_one_pos : 0 < R hybrid 1 := by
  rw [hybrid_R_one]
  positivity

theorem cOpt_hybrid_quarter_limit :
    Tendsto (fun l : ℝ => cOpt hybrid l / √(√l))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / √(2 * √2))) := by
  apply limit_via_chart (fun q => q / √(R hybrid q)) xOpt_hybrid_tendsto_zero
  · have hr := hybrid_R_one_pos
    exact continuousAt_id.div
      (Real.continuous_sqrt.continuousAt.comp (continuous_R hybrid).continuousAt)
      (by positivity)
  · rw [hybrid_R_one]
  · filter_upwards [eventually_unit_right] with l hl
    have hs := xOpt_spec hybrid hl
    have hd := hs.1.2
    have hr := hs.1.R_pos
    have he := hs.1.sqrt_fraction
    rw [hs.2] at he
    unfold cOpt coupling
    rw [he, Real.sqrt_div hd.le]
    simp only [j, Real.sqrt_one, one_mul]
    have hrd := Real.sq_sqrt hr.le
    have hdp : 0 < √(D hybrid (xOpt hybrid l)) := by positivity
    have hrp : 0 < √(R hybrid (xOpt hybrid l)) := by positivity
    field_simp
    nlinarith [congrArg (fun z : ℝ => xOpt hybrid l * z) hrd]

theorem cOpt_hybrid_squared_limit :
    Tendsto (fun l : ℝ => cOpt hybrid l ^ 2 / √l)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (2 * √2))) := by
  have h := cOpt_hybrid_quarter_limit.pow 2
  have he : (1 / √(2 * √(2 : ℝ))) ^ 2 = 1 / (2 * √2) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  rw [he] at h
  refine h.congr' ?_
  filter_upwards with l
  rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg l)]

theorem thetaMax_hybrid_tendsto_zero :
    Tendsto (fun l : ℝ => l * thetaMax hybrid l)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 8)) := by
  apply limit_via_chart
    (fun q => K hybrid * q ^ 3 / R hybrid q ^ 2) xOpt_hybrid_tendsto_zero
  · have hr := hybrid_R_one_pos
    exact (continuousAt_const.mul (continuousAt_id.pow 3)).div
      ((continuous_R hybrid).continuousAt.pow 2) (by positivity)
  · rw [hybrid_R_one_sq]
    norm_num [K]
  · filter_upwards [eventually_unit_right] with l hl
    have hs := xOpt_spec hybrid hl
    have he := hs.1.load_mul_fraction
    rw [hs.2, mul_comm] at he
    exact he.symm

/-! Optimal pressure-velocity phase. -/

def phaseRatio (l : ℝ) : ℝ :=
  (1 + l) * xOpt hybrid l / (1 - l)

/-- For positive real velocity component, arctan of the slope is
the principal pressure-relative phase. -/
def phaseAngle (l : ℝ) : ℝ := Real.arctan (phaseRatio l)

theorem phaseRatio_velocity {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    optimalIm l (cOpt hybrid l) (xOpt hybrid l) /
        optimalRe l (cOpt hybrid l) (xOpt hybrid l) =
      phaseRatio l :=
  optimal_phase_ratio hl.1 hl.2 (cOpt_pos hybrid hl) (xOpt_pos hybrid hl)

theorem phaseRatio_chart {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    phaseRatio l = A hybrid (xOpt hybrid l) / B hybrid (xOpt hybrid l) := by
  have hs := xOpt_spec hybrid hl
  have hg := hs.1.gap
  have hp := hs.1.sum_fraction
  rw [hs.2] at hg hp
  have hq := hs.1.1
  have hb := hs.1.B_pos
  have hr := hs.1.R_pos
  unfold phaseRatio
  rw [hg, hp]
  field_simp

theorem phaseRatio_tendsto_one :
    Tendsto phaseRatio (𝓝[<] (1 : ℝ)) (𝓝 (1 / √3)) := by
  apply limit_via_chart
    (fun q => A hybrid q / B hybrid q) (xOpt_tendsto_one hybrid)
  · exact (continuous_A hybrid).continuousAt.div
      (continuous_B hybrid).continuousAt (B_zero_pos hybrid).ne'
  · simp [A_zero, B]
  · filter_upwards [eventually_unit_left] with l hl
    exact (phaseRatio_chart hl).symm

theorem arctan_inv_sqrt_three :
    Real.arctan (1 / √3) = Real.pi / 6 := by
  have hp := Real.pi_pos
  have ht : Real.tan (Real.pi / 6) = 1 / √3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
    have hs : 0 < √(3 : ℝ) := by positivity
    field_simp
  rw [← ht]
  apply Real.arctan_tan <;> linarith

theorem phaseAngle_tendsto_one :
    Tendsto phaseAngle (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi / 6)) := by
  rw [← arctan_inv_sqrt_three]
  exact Real.continuous_arctan.continuousAt.tendsto.comp phaseRatio_tendsto_one

theorem phaseRatio_tendsto_zero :
    Tendsto phaseRatio (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hi : Tendsto (fun l : ℝ => l) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).add hi).mul
    xOpt_hybrid_tendsto_zero).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hi)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
  unfold phaseRatio
  simpa [Pi.div_def] using h

theorem phaseAngle_tendsto_zero :
    Tendsto phaseAngle (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 4)) := by
  have h := Real.continuous_arctan.continuousAt.tendsto.comp phaseRatio_tendsto_zero
  unfold phaseAngle
  simpa [Function.comp_def, Real.arctan_one] using h

/-! Cubic inversion with quantitative remainders. -/

def cubeRoot (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)

theorem cubeRoot_pos {x : ℝ} (hx : 0 < x) : 0 < cubeRoot x := by
  unfold cubeRoot
  exact Real.rpow_pos_of_pos hx _

theorem cubeRoot_cube {x : ℝ} (hx : 0 ≤ x) : cubeRoot x ^ 3 = x := by
  unfold cubeRoot
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem cubeRoot_square {x : ℝ} (hx : 0 ≤ x) :
    cubeRoot x ^ 2 = x ^ (2 / 3 : ℝ) := by
  unfold cubeRoot
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num


theorem le_of_cube_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) :
    a ≤ b := by
  by_contra! hh
  have ha := lt_of_le_of_lt hb hh
  have hp := mul_pos (sub_pos.mpr hh)
    (show 0 < a ^ 2 + a * b + b ^ 2 by positivity)
  linarith

theorem cube_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    a ^ 3 ≤ b ^ 3 :=
  pow_le_pow_left₀ ha h 3

theorem cubeRoot_tendsto_zero :
    Tendsto cubeRoot (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_positive_right] with x hx
    exact lt_trans ha (cubeRoot_pos hx)
  · intro b hb
    filter_upwards [eventually_positive_right,
      hi.eventually (Iio_mem_nhds (pow_pos hb 3))] with x hx he
    change x < b ^ 3 at he
    by_contra! hn
    have hh := cube_mono hb.le hn
    rw [cubeRoot_cube hx.le] at hh
    exact (not_lt_of_ge hh) he

def leading : Wave → ℝ
  | hybrid => 2 * √3
  | traveling => cubeRoot 54

theorem leading_pos (m : Wave) : 0 < leading m := by
  cases m with
  | hybrid => simp only [leading]; positivity
  | traveling => exact cubeRoot_pos (by norm_num)

theorem leading_cube (m : Wave) :
    leading m ^ 3 * K m = (2 * B m 0) ^ 3 := by
  cases m with
  | hybrid => simp [leading, K, B]
  | traveling =>
      simp only [leading, K, B, cubeRoot_cube (by norm_num : (0 : ℝ) ≤ 54)]
      norm_num

theorem hybrid_leading_cube : leading hybrid ^ 3 = 24 * √3 := by
  simp only [leading]
  have hs : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination 8 * √(3 : ℝ) * hs

theorem traveling_leading_cube : leading traveling ^ 3 = 54 :=
  cubeRoot_cube (by norm_num)

theorem leading_bounds (m : Wave) : 2 ≤ leading m ∧ leading m ≤ 4 := by
  have hp := leading_pos m
  cases m with
  | hybrid =>
      have hs : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hn := Real.sqrt_nonneg 3
      simp only [leading]
      constructor <;> nlinarith
  | traveling =>
      constructor
      · apply le_of_cube_le hp.le
        rw [traveling_leading_cube]
        norm_num
      · apply le_of_cube_le (by norm_num)
        rw [traveling_leading_cube]
        norm_num

theorem traveling_penalty_strict :
    2 * √3 < cubeRoot 54 := by
  have h₁ := hybrid_leading_cube
  have h₂ := traveling_leading_cube
  have hs : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht : √(3 : ℝ) < 2 := by nlinarith
  change leading hybrid < leading traveling
  by_contra! hn
  have hh := cube_mono (leading_pos traveling).le hn
  linarith

namespace Valid

variable {m : Wave} {q : ℝ}

theorem q_cube_le_load (h : Valid m q) : q ^ 3 ≤ load m q := by
  have hd := h.2
  have hq := h.1
  unfold load
  apply (le_div_iff₀ (by positivity)).2
  have hd2 : D m q ^ 2 ≤ 1 := by nlinarith [h.D_le_one]
  have he : D m q ^ 2 ≤ K m := hd2.trans (K_bounds m).1
  simpa [mul_comm] using mul_le_mul_of_nonneg_left he (pow_pos hq 3).le

theorem q_le_cubeRoot (h : Valid m q) : q ≤ cubeRoot (load m q) := by
  apply le_of_cube_le (cubeRoot_pos h.load_pos).le
  rw [cubeRoot_cube h.load_pos.le]
  exact h.q_cube_le_load

theorem scaled_cube_identity (h : Valid m q) :
    (leading m * cubeRoot (load m q)) ^ 3 * D m q ^ 2 =
      (2 * q * B m 0) ^ 3 := by
  rw [mul_pow, cubeRoot_cube h.load_pos.le]
  calc
    leading m ^ 3 * load m q * D m q ^ 2 =
        leading m ^ 3 * (load m q * D m q ^ 2) := by ring
    _ = leading m ^ 3 * (K m * q ^ 3) := by rw [h.load_identity]
    _ = (leading m ^ 3 * K m) * q ^ 3 := by ring
    _ = _ := by rw [leading_cube]; ring

theorem scaled_cube_bounds (h : Valid m q) :
    let u := leading m * cubeRoot (load m q)
    u * D m q ^ 2 ≤ 2 * q * B m 0 ∧ 2 * q * B m 0 ≤ u := by
  let u := leading m * cubeRoot (load m q)
  have hu : 0 < u := mul_pos (leading_pos m) (cubeRoot_pos h.load_pos)
  have hd := h.2
  have hd2 : D m q ^ 2 ≤ 1 := by nlinarith [h.D_le_one]
  have he : u ^ 3 * D m q ^ 2 = (2 * q * B m 0) ^ 3 :=
    h.scaled_cube_identity
  have hz : 0 < 2 * q * B m 0 := by
    have hq := h.1
    have hb := B_zero_pos m
    positivity
  change u * D m q ^ 2 ≤ _ ∧ _ ≤ u
  constructor
  · apply le_of_cube_le hz.le
    rw [mul_pow, ← he]
    have hh : (D m q ^ 2) ^ 3 ≤ D m q ^ 2 := by
      have hn := sq_nonneg (D m q)
      have h₁ := mul_le_mul_of_nonneg_left hd2 hn
      have h₂ := mul_le_mul_of_nonneg_left hd2 (sq_nonneg (D m q ^ 2))
      nlinarith only [h₁, h₂]
    exact mul_le_mul_of_nonneg_left hh (pow_pos hu 3).le
  · apply le_of_cube_le hu.le
    rw [← he]
    simpa using mul_le_mul_of_nonneg_left hd2 (pow_pos hu 3).le

theorem scaled_cube_error (h : Valid m q) :
    0 ≤ leading m * cubeRoot (load m q) - 2 * q * B m 0 ∧
    leading m * cubeRoot (load m q) - 2 * q * B m 0 ≤
      24 * cubeRoot (load m q) ^ 2 := by
  let w := cubeRoot (load m q)
  let u := leading m * w
  have hw : 0 < w := cubeRoot_pos h.load_pos
  have hu : 0 < u := mul_pos (leading_pos m) hw
  have hq := h.1
  have hqw : q ≤ w := h.q_le_cubeRoot
  have hbounds := h.scaled_cube_bounds
  change u * D m q ^ 2 ≤ 2 * q * B m 0 ∧ 2 * q * B m 0 ≤ u at hbounds
  change 0 ≤ u - 2 * q * B m 0 ∧ u - 2 * q * B m 0 ≤ 24 * w ^ 2
  have hD : 1 - D m q ^ 2 ≤ 6 * q := by
    have hk := mul_le_mul_of_nonneg_right (k_bounds m).2 (sq_nonneg q)
    have hs := sq_nonneg (1 - D m q)
    have he : 1 - D m q ≤ 3 * q := by
      unfold D
      nlinarith [h.lt_one]
    nlinarith
  have hD0 : 0 ≤ 1 - D m q ^ 2 := by nlinarith [h.2, h.D_le_one]
  have hu' : u ≤ 4 * w :=
    mul_le_mul_of_nonneg_right (leading_bounds m).2 hw.le
  refine ⟨sub_nonneg.mpr hbounds.2, ?_⟩
  calc
    u - 2 * q * B m 0 ≤ u * (1 - D m q ^ 2) := by
      linarith [hbounds.1]
    _ ≤ (4 * w) * (6 * w) :=
      mul_le_mul hu' (by linarith) hD0 (by positivity)
    _ = 24 * w ^ 2 := by ring

theorem scaled_gap_error (h : Valid m q) (hq : q ≤ 1 / 3) :
    0 ≤ 2 * q * B m 0 - (1 - fraction m q) ∧
    2 * q * B m 0 - (1 - fraction m q) ≤ 38 * q ^ 2 := by
  have hr := h.R_pos
  have hr1 := h.R_lower_small hq
  have hb := B_zero_bounds m
  have hv := B_variation m h.1.le h.lt_one.le
  have hq0 := h.1
  have hbr : 0 ≤ B m 0 * R m q - B m q := by
    have hh := mul_le_mul_of_nonneg_left hr1 (B_zero_pos m).le
    linarith
  have hbr' : B m 0 * R m q - B m q ≤ 19 * q := by
    have hh := mul_le_mul hb.2
      (show R m q - 1 ≤ 6 * q by linarith [h.R_upper])
      (by linarith : 0 ≤ R m q - 1) (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [hv.2, h.lt_one]
  have he : 2 * q * B m 0 - (1 - fraction m q) =
      2 * q * (B m 0 * R m q - B m q) / R m q := by
    rw [h.gap]
    field_simp
  rw [he]
  constructor
  · positivity
  · apply (div_le_iff₀ hr).2
    have hh := mul_le_mul_of_nonneg_left hbr' (show 0 ≤ 2 * q by positivity)
    have hh' := mul_le_mul_of_nonneg_left hr1 (show 0 ≤ 38 * q ^ 2 by positivity)
    linarith

/-- An explicit uniform inverse remainder, simultaneously for both branches. -/
theorem inverse_small_bound (h : Valid m q) (hq : q ≤ 1 / 3) :
    0 ≤ fraction m q - (1 - leading m * cubeRoot (load m q)) ∧
    fraction m q - (1 - leading m * cubeRoot (load m q)) ≤
      64 * cubeRoot (load m q) ^ 2 := by
  have he := h.scaled_cube_error
  have hg := h.scaled_gap_error hq
  have hq2 := pow_le_pow_left₀ h.1.le h.q_le_cubeRoot 2
  constructor <;> linarith [sq_nonneg (cubeRoot (load m q))]

end Valid

theorem radius_le_cubeRoot (m : Wave) {T : ℝ} (hT : 0 < T) :
    radius m T ≤ cubeRoot T := by
  have hs := radius_spec m hT
  have he := hs.1.q_le_cubeRoot
  rw [hs.2] at he
  exact he

theorem radius_tendsto_small (m : Wave) :
    Tendsto (radius m) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_positive_right] with T hT
    exact lt_trans ha (radius_spec m hT).1.1
  · intro b hb
    filter_upwards [eventually_positive_right,
      cubeRoot_tendsto_zero.eventually (Iio_mem_nhds hb)] with T hT he
    exact lt_of_le_of_lt (radius_le_cubeRoot m hT) he

theorem lambdaMax_tendsto_small (m : Wave) :
    Tendsto (lambdaMax m) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  apply limit_via_chart (fraction m) (radius_tendsto_small m)
  · have hr : R m 0 ≠ 0 := by rw [R_zero]; norm_num
    unfold fraction
    exact ((continuous_D m).continuousAt.div
      (continuous_R m).continuousAt hr).pow 2
  · simp [fraction, D_zero, R_zero]
  · exact Eventually.of_forall fun _ => rfl

theorem lambdaMax_tendsto_small_left (m : Wave) :
    Tendsto (lambdaMax m) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨lambdaMax_tendsto_small m, ?_⟩
  filter_upwards [eventually_positive_right] with T hT
  exact (lambdaMax_mem m hT).2

theorem inverse_small_eventually (m : Wave) :
    ∀ᶠ T : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ lambdaMax m T - (1 - leading m * cubeRoot T) ∧
      lambdaMax m T - (1 - leading m * cubeRoot T) ≤ 64 * cubeRoot T ^ 2 := by
  filter_upwards [eventually_positive_right,
    (radius_tendsto_small m).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num))] with T hT hq
  have hs := radius_spec m hT
  have he := hs.1.inverse_small_bound (le_of_lt hq)
  rw [hs.2] at he
  exact he

theorem inverse_small_isBigO (m : Wave) :
    (fun T : ℝ => lambdaMax m T - (1 - leading m * T ^ (1 / 3 : ℝ)))
      =O[𝓝[>] (0 : ℝ)] (fun T : ℝ => T ^ (2 / 3 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 64 ?_
  filter_upwards [eventually_positive_right, inverse_small_eventually m] with T hT he
  change ‖lambdaMax m T - (1 - leading m * cubeRoot T)‖ ≤
    64 * ‖T ^ (2 / 3 : ℝ)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg he.1,
    ← cubeRoot_square hT.le, abs_of_nonneg (sq_nonneg _)]
  exact he.2

/-- The small-Theta asymptotic in the unrestricted phase class. -/
theorem lambdaMax_hybrid_small :
    (fun T : ℝ => lambdaMax hybrid T - (1 - 2 * √3 * T ^ (1 / 3 : ℝ)))
      =O[𝓝[>] (0 : ℝ)] (fun T : ℝ => T ^ (2 / 3 : ℝ)) := by
  simpa only [leading] using inverse_small_isBigO hybrid

/-- The strict pure traveling-wave asymptotic. -/
theorem lambdaMax_traveling_small :
    (fun T : ℝ => lambdaMax traveling T -
      (1 - (54 : ℝ) ^ (1 / 3 : ℝ) * T ^ (1 / 3 : ℝ)))
      =O[𝓝[>] (0 : ℝ)] (fun T : ℝ => T ^ (2 / 3 : ℝ)) := by
  simpa only [leading, cubeRoot] using inverse_small_isBigO traveling

theorem inverse_small_ratio (m : Wave) :
    Tendsto (fun T : ℝ => (1 - lambdaMax m T) / T ^ (1 / 3 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (leading m)) := by
  have hlow : Tendsto (fun T : ℝ => leading m - 64 * cubeRoot T)
      (𝓝[>] (0 : ℝ)) (𝓝 (leading m)) := by
    have h := (tendsto_const_nhds (x := leading m)).sub
      ((tendsto_const_nhds (x := (64 : ℝ))).mul cubeRoot_tendsto_zero)
    simpa using h
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_positive_right, inverse_small_eventually m,
      hlow.eventually (Ioi_mem_nhds ha)] with T hT he hh
    have hw := cubeRoot_pos hT
    change leading m - 64 * cubeRoot T > a at hh
    change a < (1 - lambdaMax m T) / cubeRoot T
    apply (lt_div_iff₀ hw).2
    have hm := mul_lt_mul_of_pos_right hh hw
    linarith [he.2]
  · intro b hb
    filter_upwards [eventually_positive_right, inverse_small_eventually m] with T hT he
    have hw := cubeRoot_pos hT
    change (1 - lambdaMax m T) / cubeRoot T < b
    apply (div_lt_iff₀ hw).2
    have hm := mul_lt_mul_of_pos_right hb hw
    linarith [he.1]

theorem inverse_phase_small :
    Tendsto (fun T : ℝ => phaseAngle (lambdaMax hybrid T))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 6)) :=
  phaseAngle_tendsto_one.comp (lambdaMax_tendsto_small_left hybrid)

theorem inverse_phase_ratio_small :
    Tendsto (fun T : ℝ => phaseRatio (lambdaMax hybrid T))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / √3)) :=
  phaseRatio_tendsto_one.comp (lambdaMax_tendsto_small_left hybrid)

theorem inverse_cOpt_small (m : Wave) :
    Tendsto (fun T : ℝ => cOpt m (lambdaMax m T))
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
  (cOpt_tendsto_one_right m).comp (lambdaMax_tendsto_small_left m)

theorem inverse_xOpt_small (m : Wave) :
    Tendsto (fun T : ℝ => xOpt m (lambdaMax m T))
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
  (xOpt_tendsto_one_right m).comp (lambdaMax_tendsto_small_left m)

/-! A forward fourth-order remainder, including the optimized TW envelope. -/

theorem forward_remainder_numeric {C w e : ℝ}
    (hC : 2 ≤ C) (hC' : C ≤ 4) (hw : 0 < w) (hw' : w ≤ 1 / 64)
    (he : 0 < e) (h₁ : e ≤ C * w) (h₂ : C * w - e ≤ 64 * w ^ 2) :
    0 ≤ w ^ 3 - e ^ 3 / C ^ 3 ∧
    w ^ 3 - e ^ 3 / C ^ 3 ≤ 3072 * e ^ 4 := by
  have hCp : 0 < C := by linarith
  have hwe : w ≤ e := by
    have hm := mul_le_mul_of_nonneg_left hw' hw.le
    have hh := mul_le_mul_of_nonneg_right hC hw.le
    nlinarith
  have hu : C * w ≤ 4 * e := by
    have hm := mul_le_mul_of_nonneg_right hC' hw.le
    linarith
  have hu0 := mul_pos hCp hw
  have hu2 : (C * w) ^ 2 ≤ 16 * e ^ 2 := by
    have hh := pow_le_pow_left₀ hu0.le hu 2
    nlinarith
  have hm : C * w * e ≤ 4 * e ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hu he.le]
  have hpoly : (C * w) ^ 2 + C * w * e + e ^ 2 ≤ 48 * e ^ 2 := by
    nlinarith [sq_nonneg e]
  have hdiff : C * w - e ≤ 64 * e ^ 2 := by
    have hs := pow_le_pow_left₀ hw.le hwe 2
    linarith
  have hd : (C * w) ^ 3 - e ^ 3 ≤ 3072 * e ^ 4 := by
    have hp := mul_le_mul hdiff hpoly
      (show 0 ≤ (C * w) ^ 2 + C * w * e + e ^ 2 by positivity)
      (show 0 ≤ 64 * e ^ 2 by positivity)
    linarith only [hp]
  have hc3 : 1 ≤ C ^ 3 := by
    have hh := cube_mono (by norm_num : (0 : ℝ) ≤ 1)
      (show 1 ≤ C by linarith)
    norm_num at hh
    exact hh
  have hid : w ^ 3 - e ^ 3 / C ^ 3 = ((C * w) ^ 3 - e ^ 3) / C ^ 3 := by
    field_simp
  rw [hid]
  constructor
  · exact div_nonneg (sub_nonneg.mpr (cube_mono he.le h₁)) (by positivity)
  · apply (div_le_iff₀ (by positivity)).2
    have hh := mul_le_mul_of_nonneg_left hc3
      (show 0 ≤ 3072 * e ^ 4 by positivity)
    linarith

theorem thetaMax_forward_isBigO (m : Wave) :
    (fun l : ℝ => thetaMax m l - (1 - l) ^ 3 / leading m ^ 3)
      =O[𝓝[<] (1 : ℝ)] (fun l : ℝ => (1 - l) ^ 4) := by
  have ht : Tendsto (thetaMax m) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨thetaMax_tendsto_one m, ?_⟩
    filter_upwards [eventually_unit_left] with l hl
    exact thetaMax_pos m hl
  have hw := cubeRoot_tendsto_zero.comp ht
  refine Asymptotics.IsBigO.of_bound 3072 ?_
  filter_upwards [eventually_unit_left,
    (xOpt_tendsto_one m).eventually (Iio_mem_nhds
      (show (0 : ℝ) < 1 / 3 by norm_num)),
    hw.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 64 by norm_num))]
      with l hl hq hsmall
  have hs := xOpt_spec m hl
  have he := hs.1.inverse_small_bound (le_of_lt hq)
  rw [hs.2] at he
  change 0 ≤ l - (1 - leading m * cubeRoot (thetaMax m l)) ∧
    l - (1 - leading m * cubeRoot (thetaMax m l)) ≤
      64 * cubeRoot (thetaMax m l) ^ 2 at he
  change cubeRoot (thetaMax m l) < 1 / 64 at hsmall
  have hp := thetaMax_pos m hl
  have hf := forward_remainder_numeric (leading_bounds m).1 (leading_bounds m).2
    (cubeRoot_pos hp) hsmall.le (sub_pos.mpr hl.2)
    (by linarith [he.1]) (by linarith [he.2])
  rw [cubeRoot_cube hp.le] at hf
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf.1,
    abs_of_nonneg (by positivity : 0 ≤ (1 - l) ^ 4)]
  exact hf.2

theorem thetaMax_traveling_forward :
    (fun l : ℝ => thetaMax traveling l - (1 - l) ^ 3 / 54)
      =O[𝓝[<] (1 : ℝ)] (fun l : ℝ => (1 - l) ^ 4) := by
  simpa only [traveling_leading_cube] using thetaMax_forward_isBigO traveling

theorem thetaMax_hybrid_forward :
    (fun l : ℝ => thetaMax hybrid l - (1 - l) ^ 3 / (24 * √3))
      =O[𝓝[<] (1 : ℝ)] (fun l : ℝ => (1 - l) ^ 4) := by
  simpa only [hybrid_leading_cube] using thetaMax_forward_isBigO hybrid

/-! The large-Theta endpoint, including its second term. -/

theorem hybrid_load_identity {q : ℝ} (h : Valid hybrid q) :
    load hybrid q * (1 - q ^ 2) ^ 2 = q ^ 3 := by
  simpa [D, k, K] using h.load_identity

theorem hybrid_load_fraction_identity {q : ℝ} (h : Valid hybrid q) :
    (3 - q ^ 2) * (8 * load hybrid q * fraction hybrid q) =
      2 * q * (1 - fraction hybrid q) ^ 2 := by
  have ht : 0 ≤ 3 - q ^ 2 := by nlinarith [h.1, h.lt_one]
  have hb : B hybrid q ^ 2 = 3 - q ^ 2 := Real.sq_sqrt ht
  have hr := h.R_pos
  calc
    (3 - q ^ 2) * (8 * load hybrid q * fraction hybrid q) =
        8 * (load hybrid q * fraction hybrid q) * B hybrid q ^ 2 := by
          rw [hb]
          ring
    _ = 2 * q * (1 - fraction hybrid q) ^ 2 := by
      rw [h.load_mul_fraction, h.gap]
      simp only [K, one_mul]
      field_simp
      ring

theorem hybrid_eight_le_one {q : ℝ} (h : Valid hybrid q) :
    8 * load hybrid q * fraction hybrid q ≤ 1 := by
  have hl := h.fraction_mem
  have hq := h.1
  have ht := h.load_pos
  have hl0 := hl.1
  have hl1 := hl.2
  have h₁ : (1 - fraction hybrid q) ^ 2 ≤ 1 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * q by positivity)
  have h₃ : 2 ≤ 3 - q ^ 2 := by nlinarith [h.lt_one]
  have h₄ := mul_le_mul_of_nonneg_right h₃
    (show 0 ≤ 8 * load hybrid q * fraction hybrid q by positivity)
  have he := hybrid_load_fraction_identity h
  linarith [h.lt_one]

theorem lambdaMax_hybrid_upper {T : ℝ} (hT : 0 < T) :
    lambdaMax hybrid T ≤ 1 / (8 * T) := by
  have hs := radius_spec hybrid hT
  have hu := hybrid_eight_le_one hs.1
  rw [hs.2] at hu
  unfold lambdaMax
  apply (le_div_iff₀ (by positivity)).2
  linarith

theorem lambdaMax_hybrid_tendsto_top :
    Tendsto (lambdaMax hybrid) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_positive_top] with T hT
    exact lt_trans ha (lambdaMax_mem hybrid hT).1
  · intro b hb
    filter_upwards [eventually_positive_top,
      eventually_gt_atTop (1 / (8 * b))] with T hT ht
    apply lt_of_le_of_lt (lambdaMax_hybrid_upper hT)
    apply (div_lt_iff₀ (by positivity)).2
    have hh := (div_lt_iff₀ (show 0 < 8 * b by positivity)).mp ht
    linarith

theorem lambdaMax_hybrid_tendsto_top_right :
    Tendsto (lambdaMax hybrid) atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨lambdaMax_hybrid_tendsto_top, ?_⟩
  filter_upwards [eventually_positive_top] with T hT
  exact (lambdaMax_mem hybrid hT).1

theorem xOpt_hybrid_large :
    Tendsto (fun T : ℝ => xOpt hybrid (lambdaMax hybrid T))
      atTop (𝓝[<] (1 : ℝ)) :=
  xOpt_hybrid_tendsto_zero_left.comp lambdaMax_hybrid_tendsto_top_right

theorem radius_hybrid_large :
    Tendsto (radius hybrid) atTop (𝓝 1) := by
  have h := xOpt_hybrid_tendsto_zero.comp lambdaMax_hybrid_tendsto_top_right
  refine h.congr' ?_
  filter_upwards [eventually_positive_top] with T hT
  exact xOpt_lambdaMax hybrid hT

theorem phaseRatio_hybrid_large :
    Tendsto (fun T : ℝ => phaseRatio (lambdaMax hybrid T)) atTop (𝓝 1) :=
  phaseRatio_tendsto_zero.comp lambdaMax_hybrid_tendsto_top_right

theorem phaseAngle_hybrid_large :
    Tendsto (fun T : ℝ => phaseAngle (lambdaMax hybrid T))
      atTop (𝓝 (Real.pi / 4)) :=
  phaseAngle_tendsto_zero.comp lambdaMax_hybrid_tendsto_top_right

theorem hybrid_sqrt_identity {q : ℝ} (h : Valid hybrid q) :
    √(load hybrid q) * (1 - q ^ 2) = q * √q := by
  have hd : 0 < 1 - q ^ 2 := by simpa [D, k] using h.2
  have hq := h.1
  have ht := h.load_pos
  have he : (√(load hybrid q) * (1 - q ^ 2)) ^ 2 = (q * √q) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hq.le,
      hybrid_load_identity h]
    ring
  have h₁ : 0 < √(load hybrid q) * (1 - q ^ 2) := by positivity
  have h₂ : 0 < q * √q := by positivity
  nlinarith

theorem hybrid_inverse_sqrt_identity {q : ℝ} (h : Valid hybrid q) :
    (1 / √(load hybrid q)) * (q * √q) = 1 - q ^ 2 := by
  have ht := h.load_pos
  have hs : 0 < √(load hybrid q) := by positivity
  rw [← hybrid_sqrt_identity h]
  field_simp

/-- The algebraic cancellation responsible for the coefficient -1. -/
theorem large_remainder_identity {q l T r : ℝ}
    (h₁ : (3 - q ^ 2) * (8 * T * l) = 2 * q * (1 - l) ^ 2)
    (h₂ : r * (q * √q) = 1 - q ^ 2) :
    (3 - q ^ 2) * (8 * T * l - (1 - r)) =
      2 * q * (l ^ 2 - 2 * l) +
      r * ((3 - q ^ 2) - 2 * q * √q) - (1 - q) ^ 2 := by
  linear_combination h₁ + 2 * h₂

theorem large_remainder_numeric {q l T r : ℝ}
    (hq : 0 < q) (hq' : q < 1) (hl : 0 < l) (hl' : l < 1)
    (hr : 0 < r) (hlr : l ≤ r ^ 2)
    (h₁ : (3 - q ^ 2) * (8 * T * l) = 2 * q * (1 - l) ^ 2)
    (h₂ : r * (q * √q) = 1 - q ^ 2) :
    |8 * T * l - (1 - r)| ≤ 5 * r ^ 2 := by
  have hs := Real.sq_sqrt hq.le
  have hs0 := Real.sqrt_nonneg q
  have hs1 : √q ≤ 1 := by nlinarith
  have hsq : q ≤ √q := by nlinarith
  have hu : q * √q ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hs1 hq.le
    nlinarith
  have hd : 1 - q ^ 2 ≤ r := by
    have hh := mul_le_mul_of_nonneg_left hu hr.le
    linarith
  have hd' : 1 - q ≤ r := by nlinarith
  have hpow : (1 - q) ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (by linarith) hd' 2
  have hm : q ^ 2 ≤ q * √q := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hq.le]
  have hg0 : 0 ≤ (3 - q ^ 2) - 2 * q * √q := by nlinarith
  have hg1 : (3 - q ^ 2) - 2 * q * √q ≤ 3 * r := by nlinarith
  have hg2 := mul_nonneg hr.le hg0
  have hg3 := mul_le_mul_of_nonneg_left hg1 hr.le
  have hneg : l ^ 2 - 2 * l ≤ 0 := by nlinarith
  have hneg' := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2 * q by positivity) hneg
  have hlow : -(4 * r ^ 2) ≤ 2 * q * (l ^ 2 - 2 * l) := by
    have ha := mul_le_mul_of_nonneg_right hq'.le hl.le
    have hb : 0 ≤ q * l ^ 2 := by positivity
    linarith
  have he := large_remainder_identity h₁ h₂
  have hp : 0 < 3 - q ^ 2 := by nlinarith
  have hp' : 1 ≤ 3 - q ^ 2 := by nlinarith
  have hmult := mul_le_mul_of_nonneg_right hp' (show 0 ≤ 5 * r ^ 2 by positivity)
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [he, hlow, hg2, hpow, hmult]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [he, hneg', hg3, sq_nonneg (1 - q), hmult, sq_nonneg r]

theorem lambdaMax_hybrid_large_bound {T : ℝ} (hT : 0 < T) :
    |8 * T * lambdaMax hybrid T - (1 - 1 / √T)| ≤ 5 * (1 / T) := by
  have hs := radius_spec hybrid hT
  have hl := lambdaMax_mem hybrid hT
  have he := hybrid_load_fraction_identity hs.1
  have hh := hybrid_inverse_sqrt_identity hs.1
  rw [hs.2] at he hh
  have hr : 0 < 1 / √T := by positivity
  have hr2 : (1 / √T) ^ 2 = 1 / T := by
    rw [div_pow, Real.sq_sqrt hT.le]
    norm_num
  have hu : lambdaMax hybrid T ≤ (1 / √T) ^ 2 := by
    rw [hr2]
    apply (lambdaMax_hybrid_upper hT).trans
    exact div_le_div_of_nonneg_left (by norm_num) hT (by linarith)
  have hb := large_remainder_numeric hs.1.1 hs.1.lt_one hl.1 hl.2 hr hu he hh
  rw [hr2] at hb
  exact hb

/-- The expansion inside the parenthesis multiplying 1/(8 Theta). -/
theorem lambdaMax_hybrid_large_normalized :
    (fun T : ℝ => 8 * T * lambdaMax hybrid T - (1 - 1 / √T))
      =O[atTop] (fun T : ℝ => 1 / T) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards [eventually_positive_top] with T hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / T)]
  exact lambdaMax_hybrid_large_bound hT

/-- Equivalently the absolute error in lambda is O(Theta^(-2)). -/
theorem lambdaMax_hybrid_large :
    (fun T : ℝ => lambdaMax hybrid T - 1 / (8 * T) * (1 - 1 / √T))
      =O[atTop] (fun T : ℝ => 1 / T ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (5 / 8) ?_
  filter_upwards [eventually_positive_top] with T hT
  have he :
      lambdaMax hybrid T - 1 / (8 * T) * (1 - 1 / √T) =
        (8 * T * lambdaMax hybrid T - (1 - 1 / √T)) / (8 * T) := by
    field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, he, abs_div,
    abs_of_pos (by positivity : 0 < 8 * T),
    abs_of_pos (by positivity : 0 < 1 / T ^ 2)]
  calc
    _ ≤ (5 * (1 / T)) / (8 * T) :=
      div_le_div_of_nonneg_right (lambdaMax_hybrid_large_bound hT) (by positivity)
    _ = 5 / 8 * (1 / T ^ 2) := by field_simp

theorem lambdaMax_hybrid_large_limit :
    Tendsto (fun T : ℝ => T * lambdaMax hybrid T) atTop (𝓝 (1 / 8)) := by
  have h := thetaMax_hybrid_tendsto_zero.comp lambdaMax_hybrid_tendsto_top_right
  refine h.congr' ?_
  filter_upwards [eventually_positive_top] with T hT
  change lambdaMax hybrid T * thetaMax hybrid (lambdaMax hybrid T) =
    T * lambdaMax hybrid T
  rw [thetaMax_lambdaMax hybrid hT, mul_comm]

theorem cOpt_hybrid_large_limit :
    Tendsto (fun T : ℝ =>
        cOpt hybrid (lambdaMax hybrid T) / √(√(lambdaMax hybrid T)))
      atTop (𝓝 (1 / √(2 * √2))) :=
  cOpt_hybrid_quarter_limit.comp lambdaMax_hybrid_tendsto_top_right

/-! Pure phases lose a uniform fraction of the large-Theta coefficient.
The rational bound 1/10 is sufficient for strict separation from 1/8. -/

theorem pure_traveling_work_identity {x : ℝ} (hx : 0 < x) (c a : ℝ) :
    x - 4 * (1 + x ^ 2) ^ 2 * (c ^ 2 * work c x a 0) =
      (2 * c ^ 2 * (1 + x ^ 2) * a - x) ^ 2 / x +
        4 * (1 + x ^ 2) * c ^ 2 * x := by
  have hd : 0 < 1 + x ^ 2 := by positivity
  unfold work
  field_simp
  ring

theorem pure_standing_work_identity {x : ℝ} (hx : 0 < x) (c b : ℝ) :
    x ^ 3 - 4 * (1 + x ^ 2) ^ 2 * (c ^ 2 * work c x 0 b) =
      (2 * c ^ 2 * (1 + x ^ 2) * b - x ^ 2) ^ 2 / x +
        4 * (1 + x ^ 2) * c ^ 2 * x := by
  have hd : 0 < 1 + x ^ 2 := by positivity
  unfold work
  field_simp
  ring

theorem pure_traveling_work_bound {x : ℝ} (hx : 0 < x) (c a : ℝ) :
    c ^ 2 * work c x a 0 ≤ 1 / 10 := by
  have he := pure_traveling_work_identity hx c a
  have hn : 0 ≤ (2 * c ^ 2 * (1 + x ^ 2) * a - x) ^ 2 / x +
      4 * (1 + x ^ 2) * c ^ 2 * x := by positivity
  have hp : 5 * x ≤ 2 * (1 + x ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (8 * x - 5), sq_nonneg (x ^ 2)]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * (1 + x ^ 2) ^ 2 by positivity)
  linarith

theorem pure_standing_work_bound {x : ℝ} (hx : 0 < x) (c b : ℝ) :
    c ^ 2 * work c x 0 b ≤ 1 / 10 := by
  have he := pure_standing_work_identity hx c b
  have hn : 0 ≤ (2 * c ^ 2 * (1 + x ^ 2) * b - x ^ 2) ^ 2 / x +
      4 * (1 + x ^ 2) * c ^ 2 * x := by positivity
  have hp : 5 * x ^ 3 ≤ 2 * (1 + x ^ 2) ^ 2 := by
    have hh : 0 ≤ 2 * x ^ 2 - 5 * x + 4 := by
      nlinarith [sq_nonneg (4 * x - 5)]
    have hm := mul_nonneg (sq_nonneg x) hh
    nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < 4 * (1 + x ^ 2) ^ 2 by positivity)
  linarith

theorem pure_phase_efficiency_bound {T c x a b : ℝ}
    (hT : 0 < T) (hx : 0 < x) (hw : 0 < work c x a b)
    (hp : a = 0 ∨ b = 0) :
    T * efficiency T c x a b ≤ 1 / 10 := by
  have hq := lt_of_lt_of_le hw (work_le_drive hx c a b)
  have hd : 0 < c ^ 2 * drive x a b + T := by positivity
  have hwork : c ^ 2 * work c x a b ≤ 1 / 10 := by
    rcases hp with ha | hb
    · subst a
      exact pure_standing_work_bound hx c b
    · subst b
      exact pure_traveling_work_bound hx c a
  have hmul := mul_le_mul_of_nonneg_left hwork hT.le
  have hn : 0 ≤ c ^ 2 * drive x a b := by positivity
  unfold efficiency
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hd).2
  linarith

theorem pure_phase_strict_gap {T c x a b : ℝ}
    (hT : 0 < T) (hx : 0 < x) (hw : 0 < work c x a b)
    (hp : a = 0 ∨ b = 0) :
    efficiency T c x a b < 1 / (8 * T) := by
  have h := pure_phase_efficiency_bound hT hx hw hp
  apply (lt_div_iff₀ (by positivity)).2
  linarith

theorem traveling_lambdaMax_uniform_gap {T : ℝ} (hT : 0 < T) :
    T * lambdaMax traveling T ≤ 1 / 10 := by
  obtain ⟨c, x, a, b, hc, hx, hb, hw, he⟩ := (lambdaMax_greatest traveling hT).1
  rw [← he]
  exact pure_phase_efficiency_bound hT hx hw (Or.inr hb)

/-!
Momentum-coupled concentration at a fixed target.

For one common pressure gradient the modal velocities are the response
functions above. Their normalized drive and work extend continuously to
x = 0. Thus the contribution of the remaining modes is bounded by their
total weight times a uniform bound on the compact frequency interval.
-/

section Concentration

def poleDrive (pr f g x : ℝ) : ℝ :=
  drive x (responseRe pr f g x) (responseIm pr f g x)

def poleWork (pr f g c x : ℝ) : ℝ :=
  (responseRe pr f g x + x * responseIm pr f g x - x) / (1 + x ^ 2) -
    c ^ 2 * x *
      (((pr * f + x * g) / (pr ^ 2 + x ^ 2)) ^ 2 +
       ((pr * g - x * f) / (pr ^ 2 + x ^ 2)) ^ 2)

theorem poleWork_eq {x : ℝ} (hx : 0 < x) (pr f g c : ℝ) :
    poleWork pr f g c x =
      work c x (responseRe pr f g x) (responseIm pr f g x) := by
  unfold poleWork work responseRe responseIm
  congr 1
  field_simp

theorem continuous_responseRe {pr : ℝ} (hp : 0 < pr) (f g : ℝ) :
    Continuous (responseRe pr f g) := by
  unfold responseRe
  fun_prop (disch := (intros; positivity))

theorem continuous_responseIm {pr : ℝ} (hp : 0 < pr) (f g : ℝ) :
    Continuous (responseIm pr f g) := by
  unfold responseIm
  fun_prop (disch := (intros; positivity))

theorem continuous_poleDrive {pr : ℝ} (hp : 0 < pr) (f g : ℝ) :
    Continuous (poleDrive pr f g) := by
  unfold poleDrive drive responseRe responseIm
  fun_prop (disch := (intros; positivity))

theorem continuous_poleWork {pr : ℝ} (hp : 0 < pr) (f g c : ℝ) :
    Continuous (poleWork pr f g c) := by
  unfold poleWork responseRe responseIm
  fun_prop (disch := (intros; positivity))

/-- The first pole has weight w. The tail has nonnegative weights with
sum 1-w and frequencies between zero and the first frequency q. -/
structure SpectralFamily (ι : Type*) (q : ℝ) where
  firstWeight : ι → ℝ
  tailWeight : ι → ℕ → ℝ
  tailFrequency : ι → ℕ → ℝ
  first_nonneg : ∀ i, 0 ≤ firstWeight i
  first_le_one : ∀ i, firstWeight i ≤ 1
  tail_nonneg : ∀ i n, 0 ≤ tailWeight i n
  tail_sum : ∀ i, HasSum (tailWeight i) (1 - firstWeight i)
  frequency_pos : ∀ i n, 0 < tailFrequency i n
  frequency_le : ∀ i n, tailFrequency i n ≤ q

namespace SpectralFamily

variable {ι : Type*} {q : ℝ}

def average (S : SpectralFamily ι q) (F : ℝ → ℝ) (i : ι) : ℝ :=
  S.firstWeight i * F q +
    ∑' n : ℕ, S.tailWeight i n * F (S.tailFrequency i n)

theorem tail_summable (S : SpectralFamily ι q) {F : ℝ → ℝ}
    (hF : Continuous F) (i : ι) :
    Summable (fun n : ℕ => S.tailWeight i n * F (S.tailFrequency i n)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := q)).exists_bound_of_continuousOn
    hF.continuousOn
  apply Summable.of_norm_bounded ((S.tail_sum i).mul_right C).summable
  intro n
  rw [norm_mul, Real.norm_of_nonneg (S.tail_nonneg i n)]
  exact mul_le_mul_of_nonneg_left
    (hC _ ⟨(S.frequency_pos i n).le, S.frequency_le i n⟩)
    (S.tail_nonneg i n)

theorem tail_bound (S : SpectralFamily ι q) {F : ℝ → ℝ}
    (hF : Continuous F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      |∑' n : ℕ, S.tailWeight i n * F (S.tailFrequency i n)| ≤
        (1 - S.firstWeight i) * C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := q)).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨|C|, abs_nonneg _, ?_⟩
  intro i
  have hs := (S.tail_summable hF i).hasSum
  have hm := (S.tail_sum i).mul_right |C|
  have hu : ∀ n, S.tailWeight i n * F (S.tailFrequency i n) ≤
      S.tailWeight i n * |C| := by
    intro n
    have hh := hC _ ⟨(S.frequency_pos i n).le, S.frequency_le i n⟩
    rw [Real.norm_eq_abs] at hh
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hh.trans (le_abs_self _))) (S.tail_nonneg i n)
  have hl : ∀ n, -(S.tailWeight i n * F (S.tailFrequency i n)) ≤
      S.tailWeight i n * |C| := by
    intro n
    have hh := hC _ ⟨(S.frequency_pos i n).le, S.frequency_le i n⟩
    rw [Real.norm_eq_abs] at hh
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left
      ((neg_le_abs _).trans (hh.trans (le_abs_self _))) (S.tail_nonneg i n)
  apply abs_le.mpr
  constructor
  · have hh := hasSum_le hl hs.neg hm
    linarith
  · exact hasSum_le hu hs hm

theorem tendsto_average (S : SpectralFamily ι q) {F : ℝ → ℝ}
    (hF : Continuous F) {L : Filter ι}
    (hw : Tendsto S.firstWeight L (𝓝 1)) :
    Tendsto (S.average F) L (𝓝 (F q)) := by
  obtain ⟨C, hC, hb⟩ := S.tail_bound hF
  let tail := fun i => ∑' n : ℕ, S.tailWeight i n * F (S.tailFrequency i n)
  have hz : Tendsto (fun i => (1 - S.firstWeight i) * C) L (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := (1 : ℝ))).sub hw).mul
      (tendsto_const_nhds (x := C))
    simpa using hh
  have ht : Tendsto tail L (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [hz.eventually (Iio_mem_nhds (show 0 < -a by linarith))]
        with i hi
      have hh := (abs_le.mp (hb i)).1
      change (1 - S.firstWeight i) * C < -a at hi
      unfold tail
      linarith
    · intro b hb'
      filter_upwards [hz.eventually (Iio_mem_nhds hb')] with i hi
      exact lt_of_le_of_lt (abs_le.mp (hb i)).2 hi
  have hh := (hw.mul (tendsto_const_nhds (x := F q))).add ht
  unfold average
  simpa [tail] using hh

def modalEfficiency (S : SpectralFamily ι q) (pr f g c T : ℝ) (i : ι) : ℝ :=
  c ^ 2 * S.average (poleWork pr f g c) i /
    (c ^ 2 * S.average (poleDrive pr f g) i + T)

theorem tendsto_modalEfficiency (S : SpectralFamily ι q)
    {pr f g c T : ℝ} (hp : 0 < pr) (hq : 0 < q) (hT : 0 < T)
    (hwk : 0 < work c q (responseRe pr f g q) (responseIm pr f g q))
    {L : Filter ι} (hw : Tendsto S.firstWeight L (𝓝 1)) :
    Tendsto (S.modalEfficiency pr f g c T) L
      (𝓝 (efficiency T c q (responseRe pr f g q) (responseIm pr f g q))) := by
  have hW := S.tendsto_average (continuous_poleWork hp f g c) hw
  have hQ := S.tendsto_average (continuous_poleDrive hp f g) hw
  have hd : 0 < poleDrive pr f g q :=
    lt_of_lt_of_le hwk (work_le_drive hq _ _ _)
  have hd' : 0 < c ^ 2 * poleDrive pr f g q + T := by positivity
  have hh := ((tendsto_const_nhds (x := c ^ 2)).mul hW).div
    (((tendsto_const_nhds (x := c ^ 2)).mul hQ).add
      (tendsto_const_nhds (x := T))) hd'.ne'
  rw [poleWork_eq hq] at hh
  exact hh

theorem tendsto_positive_work (S : SpectralFamily ι q)
    {pr f g c : ℝ} (hp : 0 < pr) (hq : 0 < q)
    (hwk : 0 < work c q (responseRe pr f g q) (responseIm pr f g q))
    {L : Filter ι} (hw : Tendsto S.firstWeight L (𝓝 1)) :
    ∀ᶠ i in L, 0 < S.average (poleWork pr f g c) i := by
  have ht := S.tendsto_average (continuous_poleWork hp f g c) hw
  rw [poleWork_eq hq] at ht
  exact ht.eventually (Ioi_mem_nhds hwk)

end SpectralFamily

/-- For any Prandtl number, the exact optimizer is realized by a single
pressure-gradient forcing. The same forcing drives every mode of each
concentrating spectral family. -/
theorem momentum_coupled_attainability {ι : Type*} {L : Filter ι}
    (m : Wave) {pr T : ℝ} (hp : 0 < pr) (hT : 0 < T)
    (S : SpectralFamily ι (radius m T))
    (hw : Tendsto S.firstWeight L (𝓝 1)) :
    ∃ c f g a b : ℝ,
      0 < c ∧ allowed m b ∧
      MomentumEquation pr (radius m T) f g a b ∧
      0 < work c (radius m T) a b ∧
      efficiency T c (radius m T) a b = lambdaMax m T ∧
      (∀ᶠ i in L, 0 < S.average (poleWork pr f g c) i) ∧
      Tendsto (S.modalEfficiency pr f g c T) L (𝓝 (lambdaMax m T)) := by
  let q := radius m T
  let l := fraction m q
  let c := coupling m q
  let a := optimalRe l c q
  let b := chosenIm m l c q
  have hs := radius_spec m hT
  have hq : Valid m q := hs.1
  have he : 0 < work c q a b ∧ efficiency T c q a b = lambdaMax m T := by
    have ht := hq.efficiency_exact
    change 0 < work c q a b ∧ efficiency (load m q) c q a b = l at ht
    have heq : load m q = T := hs.2
    rw [heq] at ht
    exact ht
  obtain ⟨f, g, hf, hg, hm⟩ := forcing_for_velocity hp hq.1 a b
  have hwk : 0 < work c q (responseRe pr f g q) (responseIm pr f g q) := by
    rw [hf, hg]
    exact he.1
  refine ⟨c, f, g, a, b, hq.coupling_pos, chosenIm_allowed _ _ _ _,
    hm, he.1, he.2, ?_, ?_⟩
  · exact S.tendsto_positive_work hp hq.1 hwk hw
  · have ht := S.tendsto_modalEfficiency hp hq.1 hT hwk hw
    change Tendsto (S.modalEfficiency pr f g c T) L
      (𝓝 (efficiency T c q (responseRe pr f g q) (responseIm pr f g q))) at ht
    rw [hf, hg, he.2] at ht
    exact ht

/-- In the hybrid class the realizing first-mode velocity has exactly
the phase used in the small-Theta limit. -/
theorem hybrid_optimal_momentum_phase {pr T : ℝ} (hp : 0 < pr) (hT : 0 < T) :
    ∃ c f g a b : ℝ,
      0 < c ∧ 0 < a ∧
      MomentumEquation pr (radius hybrid T) f g a b ∧
      0 < work c (radius hybrid T) a b ∧
      efficiency T c (radius hybrid T) a b = lambdaMax hybrid T ∧
      Real.arctan (b / a) = phaseAngle (lambdaMax hybrid T) := by
  let q := radius hybrid T
  let l := lambdaMax hybrid T
  let c := coupling hybrid q
  let a := optimalRe l c q
  let b := optimalIm l c q
  have hs := radius_spec hybrid hT
  have hq : Valid hybrid q := hs.1
  have hl : l ∈ Ioo (0 : ℝ) 1 := lambdaMax_mem hybrid hT
  have hc : 0 < c := hq.coupling_pos
  have ha : 0 < a := optimalRe_pos hl.1 hl.2 hc hq.1
  have he : 0 < work c q a b ∧ efficiency T c q a b = l := by
    have hh := hq.efficiency_exact
    change 0 < work c q a b ∧ efficiency (load hybrid q) c q a b = l at hh
    have heq : load hybrid q = T := hs.2
    rw [heq] at hh
    exact hh
  obtain ⟨f, g, hf, hg, hm⟩ := forcing_for_velocity hp hq.1 a b
  refine ⟨c, f, g, a, b, hc, ha, hm, he.1, he.2, ?_⟩
  have hx : xOpt hybrid l = q := xOpt_lambdaMax hybrid hT
  have hphase : b / a = (1 + l) * q / (1 - l) :=
    optimal_phase_ratio hl.1 hl.2 hc hq.1
  change Real.arctan (b / a) = phaseAngle l
  unfold phaseAngle phaseRatio
  rw [hx, hphase]

end Concentration

/-! Main asymptotic conclusions collected in the paper's notation. -/

theorem theorem_5_1_part_2 :
    ((fun T : ℝ => lambdaMax hybrid T -
        (1 - 2 * √3 * T ^ (1 / 3 : ℝ)))
      =O[𝓝[>] (0 : ℝ)] (fun T : ℝ => T ^ (2 / 3 : ℝ))) ∧
    ((fun T : ℝ => 8 * T * lambdaMax hybrid T - (1 - 1 / √T))
      =O[atTop] (fun T : ℝ => 1 / T)) ∧
    ((fun T : ℝ => lambdaMax traveling T -
        (1 - (54 : ℝ) ^ (1 / 3 : ℝ) * T ^ (1 / 3 : ℝ)))
      =O[𝓝[>] (0 : ℝ)] (fun T : ℝ => T ^ (2 / 3 : ℝ))) ∧
    Tendsto (fun T : ℝ => phaseAngle (lambdaMax hybrid T))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 6)) ∧
    Tendsto (fun T : ℝ => xOpt hybrid (lambdaMax hybrid T))
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) ∧
    Tendsto (fun T : ℝ => xOpt hybrid (lambdaMax hybrid T))
      atTop (𝓝[<] (1 : ℝ)) ∧
    2 * √3 < (54 : ℝ) ^ (1 / 3 : ℝ) := by
  exact ⟨lambdaMax_hybrid_small, lambdaMax_hybrid_large_normalized,
    lambdaMax_traveling_small, inverse_phase_small, inverse_xOpt_small hybrid,
    xOpt_hybrid_large, traveling_penalty_strict⟩

end Thermoviscous.Limits
