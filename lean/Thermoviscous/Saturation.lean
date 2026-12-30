-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Modes
@[expose] public section
noncomputable section
namespace Thermoviscous.Saturation

open Real Filter
open scoped Topology

/-!
Sharpness of the local ceilings in the normalized isothermal
single-relaxation-mode model with unit tortuosity.

The work and drive definitions agree with Thermoviscous.Modes.
Pressure is real and normalized to one. The velocity components are
u and v, with v = 0 for traveling waves.

The reduction to these modal equations, geometric realization of the
pole and conversion of x to hydraulic radius are outside this module.
No closed-resonator eigenmode existence is asserted.

-/

open Thermoviscous.Modes

def thermal (x u v : ℝ) : ℝ :=
  x * (u^2 + (1-v)^2) / (1+x^2)

def viscous (c x u v : ℝ) : ℝ :=
  c^2 * (u^2+v^2) / x

def efficiency (c x u : ℝ) : ℝ :=
  work c x u 0 / drive x u 0

def cop (c x u : ℝ) : ℝ :=
  (-drive x u 0) / (-work c x u 0)

theorem modal_balance {x : ℝ} (hx : 0 < x) (c u v : ℝ) :
    work c x u v = drive x u v - thermal x u v - viscous c x u v := by
  have hd : 0 < 1 + x^2 := by positivity
  unfold work drive thermal viscous
  field_simp
  ring

/-! The two signs of s give the engine and refrigerator inequalities. -/

theorem gap_identity {x : ℝ} (hx : 0 < x) (s u v : ℝ) :
    (1-2*s) * drive x u v - work s x u v =
      ((s*u - x + (1-s)*x*v)^2 + (s*v - (1-s)*x*u)^2) /
        (x * (1+x^2)) := by
  have hd : 0 < 1 + x^2 := by positivity
  unfold drive work
  field_simp
  ring

theorem modal_bound {x : ℝ} (hx : 0 < x) (s u v : ℝ) :
    work s x u v ≤ (1-2*s) * drive x u v := by
  rw [← sub_nonneg, gap_identity hx]
  positivity

theorem traveling_strict {s x : ℝ} (hx : 0 < x) (hs : s ≠ 1) (u : ℝ) :
    work s x u 0 < (1-2*s) * drive x u 0 := by
  rw [← sub_pos, gap_identity hx]
  simp only [mul_zero, add_zero, zero_sub, neg_sq]
  apply div_pos _ (by positivity)
  by_cases hu : u = 0
  · subst u
    simp only [mul_zero, zero_sub, neg_sq]
    positivity
  · have hn : (1-s)*x*u ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hs.symm) hx.ne') hu
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)

theorem engine_strict {c x u : ℝ} (hc : c < 1/2)
    (hx : 0 < x) (hq : 0 < drive x u 0) :
    efficiency c x u < 1-2*c := by
  unfold efficiency
  exact (div_lt_iff₀ hq).2
    (traveling_strict hx (show c ≠ 1 by linarith) u)

theorem refrigerator_strict {c x u : ℝ} (hc : 0 < c)
    (hx : 0 < x) (hw : work c x u 0 < 0) :
    cop c x u < 1/(1+2*c) := by
  have hg := traveling_strict hx (show -c ≠ 1 by linarith) u
  have he : work (-c) x u 0 = work c x u 0 := by
    simp only [work, neg_sq]
  rw [he] at hg
  unfold cop
  rw [div_lt_div_iff₀ (neg_pos.mpr hw) (by positivity)]
  linarith only [hg]

/-!
Write z = x/u for the signed scaled impedance.
The matched choices are z = c and z = -c.
The pressure-gradient forcing may vary along the sequence.
-/

theorem traveling_impedance {x z : ℝ} (hx : 0 < x) (hz : z ≠ 0)
    (pr : ℝ) :
    1 / (x/z) = z/x ∧
    ∃ f g : ℝ,
      pr * (x/z) - x * 0 = x*f ∧
      pr * 0 + x * (x/z) = x*g := by
  constructor
  · field_simp
  · refine ⟨pr/z, x/z, ?_, ?_⟩ <;> ring

theorem matched_drive {z : ℝ} (hz : z ≠ 0) (x : ℝ) :
    drive x (x/z) 0 = x * ((z+x^2) / (z^2 * (1+x^2))) := by
  have hd : 0 < 1 + x^2 := by positivity
  unfold drive
  field_simp
  ring

theorem matched_work {c x z : ℝ} (hx : 0 < x) (hz : z ≠ 0)
    (hcz : c^2 = z^2) :
    work c x (x/z) 0 = x * ((1/z - 2 - x^2) / (1+x^2)) := by
  have hd : 0 < 1 + x^2 := by positivity
  unfold work
  rw [hcz]
  field_simp
  ring

theorem matched_losses {c x z : ℝ} (hx : 0 < x) (hz : z ≠ 0)
    (hcz : c^2 = z^2) :
    0 < thermal x (x/z) 0 ∧ viscous c x (x/z) 0 = x := by
  constructor
  · unfold thermal
    simp only [sub_zero, one_pow]
    positivity
  · unfold viscous
    rw [hcz]
    field_simp
    ring

/-! Cancel the common vanishing scale before passing to the limit. -/

private theorem positive_right :
    ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x :=
  self_mem_nhdsWithin

private theorem right_limit (g : ℝ → ℝ) {f : ℝ → ℝ} {a : ℝ}
    (hg : ContinuousAt g 0) (h0 : g 0 = a)
    (he : ∀ x : ℝ, 0 < x → f x = g x) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  have ht : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
    hg.tendsto.mono_left nhdsWithin_le_nhds
  rw [h0] at ht
  refine ht.congr' ?_
  filter_upwards [positive_right] with x hx
  exact (he x hx).symm

theorem drive_rate_limit {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun x : ℝ => drive x (x/z) 0 / x)
      (𝓝[>] (0 : ℝ)) (𝓝 (1/z)) := by
  refine right_limit (fun x => (z+x^2) / (z^2 * (1+x^2))) ?_ ?_ ?_
  · have hp := sq_pos_of_ne_zero hz
    fun_prop (disch := positivity)
  · norm_num
    field_simp
  · intro x hx
    apply (div_eq_iff hx.ne').2
    rw [matched_drive hz]
    ring

theorem work_rate_limit {c z : ℝ} (hz : z ≠ 0) (hcz : c^2 = z^2) :
    Tendsto (fun x : ℝ => work c x (x/z) 0 / x)
      (𝓝[>] (0 : ℝ)) (𝓝 (1/z - 2)) := by
  refine right_limit (fun x => (1/z - 2 - x^2) / (1+x^2)) ?_ ?_ ?_
  · fun_prop (disch := positivity)
  · norm_num
  · intro x hx
    apply (div_eq_iff hx.ne').2
    rw [matched_work hx hz hcz]
    ring

theorem loss_rate_limits {c z : ℝ} (hz : z ≠ 0) (hcz : c^2 = z^2) :
    Tendsto (fun x : ℝ => thermal x (x/z) 0 / x)
      (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    Tendsto (fun x : ℝ => viscous c x (x/z) 0 / x)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  constructor
  · refine right_limit (fun x => ((x/z)^2 + 1) / (1+x^2)) ?_ ?_ ?_
    · fun_prop (disch := first | assumption | positivity)
    · simp
    · intro x hx
      have hd : 0 < 1 + x^2 := by positivity
      unfold thermal
      field_simp
      ring
  · refine right_limit (fun _ => 1) continuousAt_const rfl ?_
    intro x hx
    rw [(matched_losses hx hz hcz).2, div_self hx.ne']

private theorem cancel_scale {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    (a/x) / (b/x) = a/b := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp

theorem engine_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => efficiency c x (x/c))
      (𝓝[>] (0 : ℝ)) (𝓝 (1-2*c)) := by
  have hw := work_rate_limit (c := c) hc.ne' rfl
  have hq := drive_rate_limit hc.ne'
  have h := hw.div hq (by positivity)
  have he : (1/c - 2) / (1/c) = 1-2*c := by
    field_simp
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [positive_right] with x hx
  exact cancel_scale hx (work c x (x/c) 0) (drive x (x/c) 0)

theorem refrigerator_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => cop c x (x/(-c)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1/(1+2*c))) := by
  have hz : -c ≠ 0 := by linarith
  have hw := work_rate_limit (c := c) hz (by ring)
  have hq := drive_rate_limit hz
  have hi : 1/(-c) < 0 :=
    div_neg_of_pos_of_neg one_pos (neg_lt_zero.mpr hc)
  have hn : 1/(-c) - 2 ≠ 0 := by linarith
  have h := hq.div hw hn
  have he : (1/(-c)) / (1/(-c) - 2) = 1/(1+2*c) := by
    apply (div_eq_div_iff hn (by positivity)).2
    field_simp
    ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [positive_right] with x hx
  unfold cop
  rw [neg_div_neg_eq]
  exact cancel_scale hx (drive x (x/(-c)) 0) (work c x (x/(-c)) 0)

/-! An explicit sequence lying strictly inside the admissible window x² < b. -/

def scales (b : ℝ) (n : ℕ) : ℝ :=
  √b / ((n : ℝ) + 2)

theorem scales_spec {b : ℝ} (hb : 0 < b) (n : ℕ) :
    0 < scales b n ∧ scales b n ^ 2 < b := by
  have hr : 0 < √b := by positivity
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hd : 0 < (n : ℝ) + 2 := by positivity
  have hp : 0 < scales b n := div_pos hr hd
  have hlt : scales b n < √b := by
    unfold scales
    apply (div_lt_iff₀ hd).2
    have h := mul_lt_mul_of_pos_left
      (show (1 : ℝ) < (n : ℝ) + 2 by linarith) hr
    simpa only [mul_one] using h
  have hm := mul_pos (sub_pos.mpr hlt) (add_pos hr hp)
  exact ⟨hp, by nlinarith [Real.sq_sqrt hb.le]⟩

theorem scales_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (scales b) atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_order.2 ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans (scales_spec hb n).1
  · intro a ha
    obtain ⟨N, hN⟩ := exists_nat_gt (√b / a)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hl : √b / a < (n : ℝ) + 2 := by linarith
    unfold scales
    apply (div_lt_iff₀ (by positivity)).2
    rw [mul_comm a]
    exact (div_lt_iff₀ ha).mp hl
  · exact Eventually.of_forall fun n => (scales_spec hb n).1

/-- Every member produces positive work with positive drive. -/
theorem engine_sequence {c : ℝ} (hc : 0 < c) (hu : c < 1/2) :
    let x := scales (1/c - 2)
    let u := fun n => x n / c
    Tendsto x atTop (𝓝[>] (0 : ℝ)) ∧
    (∀ n, 0 < x n ∧ 0 < u n ∧
      0 < drive (x n) (u n) 0 ∧ 0 < work c (x n) (u n) 0 ∧
      0 < thermal (x n) (u n) 0 ∧ viscous c (x n) (u n) 0 = x n) ∧
    Tendsto (fun n => efficiency c (x n) (u n))
      atTop (𝓝 (1-2*c)) := by
  have hb : 0 < 1/c - 2 := by
    rw [sub_pos, lt_div_iff₀ hc]
    linarith
  have ht := scales_tendsto hb
  refine ⟨ht, ?_, (engine_limit hc).comp ht⟩
  intro n
  obtain ⟨hx, hs⟩ := scales_spec hb n
  refine ⟨hx, div_pos hx hc, ?_, ?_, matched_losses (c := c) hx hc.ne' rfl⟩
  · rw [matched_drive hc.ne']
    positivity
  · rw [matched_work (c := c) hx hc.ne' rfl]
    exact mul_pos hx (div_pos (sub_pos.mpr hs) (by positivity))

/-- Every member absorbs work and has negative drive. -/
theorem refrigerator_sequence {c : ℝ} (hc : 0 < c) :
    let x := scales c
    let u := fun n => x n / (-c)
    Tendsto x atTop (𝓝[>] (0 : ℝ)) ∧
    (∀ n, 0 < x n ∧ u n < 0 ∧
      drive (x n) (u n) 0 < 0 ∧ work c (x n) (u n) 0 < 0 ∧
      0 < thermal (x n) (u n) 0 ∧ viscous c (x n) (u n) 0 = x n) ∧
    Tendsto (fun n => cop c (x n) (u n))
      atTop (𝓝 (1/(1+2*c))) := by
  have hz : -c ≠ 0 := by linarith
  have hcz : c^2 = (-c)^2 := by ring
  have ht := scales_tendsto hc
  refine ⟨ht, ?_, (refrigerator_limit hc).comp ht⟩
  intro n
  obtain ⟨hx, hs⟩ := scales_spec hc n
  refine ⟨hx, div_neg_of_pos_of_neg hx (neg_lt_zero.mpr hc),
    ?_, ?_, matched_losses hx hz hcz⟩
  · rw [matched_drive hz, neg_sq]
    exact mul_neg_of_pos_of_neg hx
      (div_neg_of_neg_of_pos (by linarith) (by positivity))
  · rw [matched_work hx hz hcz]
    have hi : 1/(-c) < 0 :=
      div_neg_of_pos_of_neg one_pos (neg_lt_zero.mpr hc)
    exact mul_neg_of_pos_of_neg hx
      (div_neg_of_neg_of_pos (by linarith [sq_nonneg (scales c n)]) (by positivity))

/-! Least upper bounds over the admissible traveling modes. -/

def engineFractions (c : ℝ) : Set ℝ :=
  {y | ∃ x u : ℝ, 0 < x ∧ 0 < drive x u 0 ∧
    0 < work c x u 0 ∧ efficiency c x u = y}

def refrigeratorFractions (c : ℝ) : Set ℝ :=
  {y | ∃ x u : ℝ, 0 < x ∧ drive x u 0 < 0 ∧
    work c x u 0 < 0 ∧ cop c x u = y}

theorem engine_sharp {c : ℝ} (hc : 0 < c) (hu : c < 1/2) :
    IsLUB (engineFractions c) (1-2*c) := by
  constructor
  · rintro _ ⟨x, u, hx, hq, _, rfl⟩
    exact (engine_strict hu hx hq).le
  · intro b hb
    have hs := engine_sequence hc hu
    apply le_of_tendsto hs.2.2
    refine Eventually.of_forall fun n => ?_
    obtain ⟨hx, _, hq, hw, _, _⟩ := hs.2.1 n
    exact hb ⟨_, _, hx, hq, hw, rfl⟩

theorem refrigerator_sharp {c : ℝ} (hc : 0 < c) :
    IsLUB (refrigeratorFractions c) (1/(1+2*c)) := by
  constructor
  · rintro _ ⟨x, u, hx, _, hw, rfl⟩
    exact (refrigerator_strict hc hx hw).le
  · intro b hb
    have hs := refrigerator_sequence hc
    apply le_of_tendsto hs.2.2
    refine Eventually.of_forall fun n => ?_
    obtain ⟨hx, _, hq, hw, _, _⟩ := hs.2.1 n
    exact hb ⟨_, _, hx, hq, hw, rfl⟩

/-! Critical coupling. The work deficit is cubic in x. -/

theorem critical_work {x : ℝ} (hx : 0 < x) :
    work (1/2) x (x/(1/2)) 0 = -(x^3)/(1+x^2) := by
  rw [matched_work (c := 1/2) hx (show (1 : ℝ)/2 ≠ 0 by norm_num) rfl]
  ring

theorem critical_sequence :
    let x := scales 1
    let u := fun n => x n / (1/2)
    let W := fun n => work (1/2) (x n) (u n) 0
    Tendsto x atTop (𝓝[>] (0 : ℝ)) ∧
    (∀ n, 0 < x n ∧ 0 < drive (x n) (u n) 0 ∧
      0 < thermal (x n) (u n) 0 + viscous (1/2) (x n) (u n) 0 ∧
      W n < 0) ∧
    Tendsto W atTop (𝓝[<] (0 : ℝ)) ∧
    Tendsto (fun n => efficiency (1/2) (x n) (u n))
      atTop (𝓝[<] (0 : ℝ)) := by
  let x := scales 1
  let u := fun n => x n / (1/2)
  let W := fun n => work (1/2) (x n) (u n) 0
  have h1 : (0 : ℝ) < 1 := by norm_num
  have ht := scales_tendsto h1
  have hs : ∀ n, 0 < x n ∧ 0 < drive (x n) (u n) 0 ∧
      0 < thermal (x n) (u n) 0 + viscous (1/2) (x n) (u n) 0 ∧
      W n < 0 := by
    intro n
    have hx : 0 < x n := (scales_spec h1 n).1
    have hz : (1 : ℝ)/2 ≠ 0 := by norm_num
    have hq : 0 < drive (x n) (u n) 0 := by
      unfold u
      rw [matched_drive hz]
      positivity
    have hl := matched_losses (c := 1/2) hx hz rfl
    have hw : W n < 0 := by
      unfold W u
      rw [critical_work hx]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hx 3)) (by positivity)
    exact ⟨hx, hq, add_pos hl.1 (hl.2.symm ▸ hx), hw⟩
  have hw0 : Tendsto (fun t : ℝ => work (1/2) t (t/(1/2)) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine right_limit (fun t => -(t^3)/(1+t^2)) ?_ (by norm_num) ?_
    · fun_prop (disch := positivity)
    · intro t ht'
      exact critical_work ht'
  have he := engine_limit (show (0 : ℝ) < 1/2 by norm_num)
  rw [show (1 : ℝ) - 2*(1/2) = 0 by norm_num] at he
  refine ⟨ht, hs, tendsto_nhdsWithin_iff.mpr ⟨hw0.comp ht, ?_⟩,
    tendsto_nhdsWithin_iff.mpr ⟨he.comp ht, ?_⟩⟩
  · exact Eventually.of_forall fun n => (hs n).2.2.2
  · exact Eventually.of_forall fun n =>
      div_neg_of_neg_of_pos (hs n).2.2.2 (hs n).2.1

/-- Exact marginal modes with positive dissipation approach the onset
floor from the admissible side by varying c together with x. -/
theorem marginal_sequence :
    let x := scales 1
    let c := fun n => 1 / (2 + x n ^ 2)
    let u := fun n => x n / c n
    Tendsto x atTop (𝓝[>] (0 : ℝ)) ∧
    (∀ n, 0 < x n ∧ 0 < c n ∧ c n < 1/2 ∧
      0 < drive (x n) (u n) 0 ∧ work (c n) (x n) (u n) 0 = 0 ∧
      0 < thermal (x n) (u n) 0 + viscous (c n) (x n) (u n) 0) ∧
    Tendsto c atTop (𝓝[<] (1/2 : ℝ)) ∧
    Tendsto (fun n => 1 / c n) atTop (𝓝[>] (2 : ℝ)) := by
  let x := scales 1
  let c := fun n => 1 / (2 + x n ^ 2)
  have h1 : (0 : ℝ) < 1 := by norm_num
  have ht : Tendsto x atTop (𝓝[>] (0 : ℝ)) := scales_tendsto h1
  have h0 : Tendsto x atTop (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have hx (n : ℕ) : 0 < x n := (scales_spec h1 n).1
  have hc (n : ℕ) : 0 < c n ∧ c n < 1/2 := by
    unfold c
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [pow_pos (hx n) 2]
  have hi (n : ℕ) : 1 / c n = 2 + x n ^ 2 := by
    simp [c, one_div]
  have hg : Tendsto (fun n => 2 + x n ^ 2) atTop (𝓝 (2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (h0.pow 2)
  have hcl : Tendsto c atTop (𝓝 (1/2)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div hg (by norm_num)
  have hil : Tendsto (fun n => 1 / c n) atTop (𝓝 (2 : ℝ)) :=
    hg.congr' (Eventually.of_forall fun n => (hi n).symm)
  refine ⟨ht, ?_, tendsto_nhdsWithin_iff.mpr ⟨hcl, ?_⟩,
    tendsto_nhdsWithin_iff.mpr ⟨hil, ?_⟩⟩
  · intro n
    have hp := (hc n).1
    have hl := matched_losses (c := c n) (hx n) hp.ne' rfl
    refine ⟨hx n, hp, (hc n).2, ?_, ?_, ?_⟩
    · rw [matched_drive hp.ne']
      have := hx n
      positivity
    · rw [matched_work (c := c n) (hx n) hp.ne' rfl, hi n]
      ring
    · exact add_pos hl.1 (hl.2.symm ▸ hx n)
  · exact Eventually.of_forall fun n => (hc n).2
  · refine Eventually.of_forall fun n => ?_
    change 2 < 1 / c n
    rw [hi n]
    linarith [pow_pos (hx n) 2]

end Thermoviscous.Saturation
