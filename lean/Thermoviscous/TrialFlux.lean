-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Resistance
@[expose] public section
noncomputable section
namespace Thermoviscous.TrialFlux

open MeasureTheory
open scoped RealInnerProductSpace

/-!
Theorem 7.1(1). All phase integrals are unnormalized.

X and Y model the two periodic phase H¹ spaces, T the common interface
trace space, and E the joined energy space modulo constants. The outside
inputs are trace lifting, the identification of the quotient inner
product with the conductivity form, a nonzero-integral interior test,
and solutions of the stated weak Poisson equations.

The weak outward normal is constructed by lifting the trace. Its Green
identity follows from the Dirichlet equation. In particular no interface
residual or normalized Riesz pairing is supplied as input.

The planar specialization uses ordinary Green and integration formulas
for transverse profiles. The last section gives an independent finite
dimensional realization with a strict resistance gap.
-/

structure Phase (X T : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup T] [NormedSpace ℝ T] where
  V : ℝ
  k : ℝ
  V_pos : 0 < V
  k_pos : 0 < k
  /-- The unweighted form ∫ ∇u · ∇v. -/
  form : X →L[ℝ] (X →L[ℝ] ℝ)
  /-- The integral ∫ v. -/
  mass : X →L[ℝ] ℝ
  tr : X →L[ℝ] T
  liftTr : T →L[ℝ] X
  tr_lift : ∀ t, tr (liftTr t) = t
  bump : ∃ x, tr x = 0 ∧ mass x ≠ 0

variable {X Y T : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

namespace Phase

variable (P : Phase X T)

/-- The unit-source Dirichlet torsion equation. -/
structure Dirichlet (w : X) : Prop where
  wall : P.tr w = 0
  weak : ∀ x, P.tr x = 0 → P.form w x = P.mass x

/-- Weak outward derivative of a field with volume source q. -/
def normal (q : ℝ) (w : X) : T →L[ℝ] ℝ :=
  (P.form w - q • P.mass).comp P.liftTr

def outward (w : X) : T →L[ℝ] ℝ :=
  P.normal 1 w

theorem outward_apply (w : X) (t : T) :
    P.outward w t =
      P.form w (P.liftTr t) - P.mass (P.liftTr t) := by
  change P.form w (P.liftTr t) - (1 : ℝ) * P.mass (P.liftTr t) = _
  rw [one_mul]

theorem normal_smul (a : ℝ) (w : X) (t : T) :
    P.normal a (a • w) t = a * P.outward w t := by
  rw [P.outward_apply]
  change P.form (a • w) (P.liftTr t) - a * P.mass (P.liftTr t) = _
  rw [map_smul]
  change a * P.form w (P.liftTr t) - a * P.mass (P.liftTr t) = _
  ring

/-- The difference between a test and its lifted trace is a legitimate
Dirichlet test. This also establishes independence of the lifting. -/
theorem Dirichlet.green {P : Phase X T} {w : X}
    (hw : P.Dirichlet w) (x : X) :
    P.form w x = P.mass x + P.outward w (P.tr x) := by
  have hzero : P.tr (x - P.liftTr (P.tr x)) = 0 := by
    rw [map_sub, P.tr_lift, sub_self]
  have h := hw.weak _ hzero
  rw [map_sub, map_sub] at h
  rw [P.outward_apply]
  linarith only [h]

/-- The outward functional is characterized by Green's identity against
all tests, including tests with nonzero trace. -/
theorem Dirichlet.normal_unique {P : Phase X T} {w : X}
    (hw : P.Dirichlet w) (g : T →L[ℝ] ℝ)
    (hg : ∀ x, P.form w x = P.mass x + g (P.tr x)) :
    P.outward w = g := by
  apply ContinuousLinearMap.ext
  intro t
  have h₁ := hw.green (P.liftTr t)
  have h₂ := hg (P.liftTr t)
  rw [P.tr_lift] at h₁ h₂
  linarith only [h₁, h₂]

def coeff : ℝ := (P.k * P.V)⁻¹

/-- The internal thermal resistance in the paper's normalization. -/
def resistance (w : X) : ℝ :=
  (P.mass w / P.V) / (P.k * P.V)

theorem coeff_cancel (a : ℝ) :
    P.k * (P.coeff * a) = a / P.V := by
  have hk := P.k_pos.ne'
  have hv := P.V_pos.ne'
  unfold coeff
  field_simp

end Phase

variable {F : Phase X T} {S : Phase Y T}

/-- A joint test before passing to the quotient by common constants. -/
structure Test (F : Phase X T) (S : Phase Y T) where
  f : X
  s : Y
  agree : F.tr f = S.tr s

namespace Test

def energy (u v : Test F S) : ℝ :=
  F.k * F.form u.f v.f + S.k * S.form u.s v.s

def load (v : Test F S) : ℝ :=
  F.mass v.f / F.V - S.mass v.s / S.V

end Test

/-- The signed uniform-exchange Poisson equation on matching tests. -/
def Poisson (q : ℝ) (u : Test F S) : Prop :=
  ∀ v : Test F S, u.energy v = q * v.load

/-- Outside quotient geometry. No load or solution occurs in these data. -/
structure Cell (F : Phase X T) (S : Phase Y T) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  proj : Test F S → E
  onto : Function.Surjective proj
  inner_eq : ∀ u v, ⟪proj u, proj v⟫ = u.energy v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {wf : X} {ws : Y}

/-- The positive fluid trial, extended by zero to the solid. -/
def fluidTrial (S : Phase Y T) (hf : F.Dirichlet wf) : Test F S where
  f := F.coeff • wf
  s := 0
  agree := by rw [map_smul, hf.wall, smul_zero, map_zero]

/-- The negative solid trial, extended by zero to the fluid. -/
def solidTrial (F : Phase X T) (hs : S.Dirichlet ws) : Test F S where
  f := 0
  s := (-S.coeff) • ws
  agree := by rw [map_smul, hs.wall, smul_zero, map_zero]

/-- The paper's trial field v₀. -/
def trial (hf : F.Dirichlet wf) (hs : S.Dirichlet ws) : Test F S where
  f := F.coeff • wf
  s := (-S.coeff) • ws
  agree := by
    rw [map_smul, map_smul, hf.wall, hs.wall, smul_zero, smul_zero]

theorem fluid_energy (hf : F.Dirichlet wf) (v : Test F S) :
    (fluidTrial S hf).energy v = F.form wf v.f / F.V := by
  change F.k * F.form (F.coeff • wf) v.f + S.k * S.form 0 v.s = _
  rw [map_zero, map_smul]
  change F.k * (F.coeff * F.form wf v.f) + S.k * 0 = _
  rw [mul_zero, add_zero, F.coeff_cancel]

theorem solid_energy (hs : S.Dirichlet ws) (v : Test F S) :
    (solidTrial F hs).energy v = -(S.form ws v.s / S.V) := by
  change F.k * F.form 0 v.f + S.k * S.form ((-S.coeff) • ws) v.s = _
  rw [map_zero, map_smul]
  change F.k * 0 + S.k * ((-S.coeff) * S.form ws v.s) = _
  rw [mul_zero, zero_add, neg_mul, mul_neg, S.coeff_cancel]

theorem trial_energy (hf : F.Dirichlet wf) (hs : S.Dirichlet ws)
    (v : Test F S) :
    (trial hf hs).energy v =
      (fluidTrial S hf).energy v + (solidTrial F hs).energy v := by
  simp [trial, fluidTrial, solidTrial, Test.energy]

/-- Both derivatives use n = n_f. Thus the solid derivative is the
negative of its own outward derivative. The result belongs to T*. -/
def weightedNormal (F : Phase X T) (S : Phase Y T)
    (wf : X) (ws : Y) : T →L[ℝ] ℝ :=
  F.V⁻¹ • F.outward wf + S.V⁻¹ • (-(S.outward ws))

theorem weightedNormal_apply (F : Phase X T) (S : Phase Y T)
    (wf : X) (ws : Y) (t : T) :
    weightedNormal F S wf ws t =
      F.outward wf t / F.V - S.outward ws t / S.V := by
  change F.V⁻¹ * F.outward wf t + S.V⁻¹ * (-(S.outward ws t)) = _
  ring

/-- Physical heat-flux jump of the actual scaled trial. The signs inside
normal are the respective volume sources of the two trial restrictions. -/
theorem trial_heat_jump (hf : F.Dirichlet wf) (hs : S.Dirichlet ws)
    (t : T) :
    -(F.k * F.normal F.coeff (trial hf hs).f t) +
      S.k * (-(S.normal (-S.coeff) (trial hf hs).s t)) =
      -(weightedNormal F S wf ws t) := by
  change -(F.k * F.normal F.coeff (F.coeff • wf) t) +
      S.k * (-(S.normal (-S.coeff) ((-S.coeff) • ws) t)) = _
  rw [F.normal_smul, S.normal_smul, neg_mul, neg_neg,
    F.coeff_cancel, S.coeff_cancel, weightedNormal_apply]
  ring

/-- Subtract the two Dirichlet Green identities from the exchange load.
Matching traces are essential in this calculation. -/
theorem flux_residual (hf : F.Dirichlet wf) (hs : S.Dirichlet ws)
    (v : Test F S) :
    v.load - (fluidTrial S hf).energy v - (solidTrial F hs).energy v =
      -(weightedNormal F S wf ws (F.tr v.f)) := by
  rw [fluid_energy, solid_energy, hf.green v.f, hs.green v.s,
    ← v.agree, weightedNormal_apply, Test.load]
  ring

/-- Every trace can be tested by lifting it independently in both phases. -/
def traceTest (F : Phase X T) (S : Phase Y T) (t : T) : Test F S where
  f := F.liftTr t
  s := S.liftTr t
  agree := by rw [F.tr_lift, S.tr_lift]

theorem traceTest_trace (F : Phase X T) (S : Phase Y T) (t : T) :
    F.tr (traceTest F S t).f = t :=
  F.tr_lift t

theorem trace_separation (F : Phase X T) (S : Phase Y T)
    (g : T →L[ℝ] ℝ) :
    (∀ v : Test F S, -(g (F.tr v.f)) = 0) ↔ g = 0 := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro t
    have ht := h (traceTest F S t)
    rw [traceTest_trace, neg_eq_zero] at ht
    exact ht
  · intro h v
    simp [h]

/-- In the equality case the normalized trial itself solves the coupled
unit-source equation. No proportionality constant remains. -/
theorem trial_poisson_iff (hf : F.Dirichlet wf) (hs : S.Dirichlet ws) :
    Poisson 1 (trial hf hs) ↔ weightedNormal F S wf ws = 0 := by
  constructor
  · intro hp
    apply (trace_separation F S _).mp
    intro v
    have hv := hp v
    rw [trial_energy, one_mul] at hv
    rw [← flux_residual hf hs v]
    linarith only [hv]
  · intro h v
    have hr := flux_residual hf hs v
    rw [h] at hr
    simp at hr
    rw [trial_energy, one_mul]
    linarith only [hr]

/-- The quotient in the manuscript, expressed on representatives with
positive energy. Constants have been excluded by the denominator test. -/
def quotients (F : Phase X T) (S : Phase Y T) : Set ℝ :=
  {q | ∃ v : Test F S, 0 < v.energy v ∧ q = v.load ^ 2 / v.energy v}

namespace Cell

variable (C : Cell F S E)
variable {u : Test F S}

def rep (z : E) : Test F S :=
  (C.onto z).choose

theorem proj_rep (z : E) : C.proj (C.rep z) = z :=
  (C.onto z).choose_spec

def exchange (z : E) : ℝ := (C.rep z).load

def effective (u : Test F S) : ℝ := ‖C.proj u‖ ^ 2

theorem energy_eq (v : Test F S) :
    v.energy v = ‖C.proj v‖ ^ 2 := by
  rw [← C.inner_eq, real_inner_self_eq_norm_sq]

/-- The coupled equation supplies the Riesz pairing on raw tests. -/
theorem pairing (hu : Poisson 1 u) (v : Test F S) :
    ⟪C.proj u, C.proj v⟫ = v.load := by
  rw [C.inner_eq, hu v, one_mul]

theorem riesz (hu : Poisson 1 u) (z : E) :
    C.exchange z = ⟪C.proj u, z⟫ := by
  unfold exchange
  rw [← C.pairing hu, C.proj_rep]

/-- The difference of phase means descends to the quotient. -/
theorem exchange_proj (hu : Poisson 1 u) (v : Test F S) :
    C.exchange (C.proj v) = v.load := by
  rw [C.riesz hu, C.pairing hu]

theorem effective_load (hu : Poisson 1 u) :
    C.effective u = u.load := by
  rw [effective, ← real_inner_self_eq_norm_sq, C.pairing hu]

theorem effective_energy (u : Test F S) :
    C.effective u = u.energy u :=
  (C.energy_eq u).symm

/-- A single interior test rules out a zero exchange representative. -/
theorem solution_ne_zero (hu : Poisson 1 u) : C.proj u ≠ 0 := by
  obtain ⟨x, hx, hm⟩ := F.bump
  let v : Test F S := ⟨x, 0, by rw [hx, map_zero]⟩
  intro hz
  have h := C.pairing hu v
  rw [hz, inner_zero_left] at h
  change 0 = F.mass x / F.V - S.mass 0 / S.V at h
  rw [map_zero, zero_div, sub_zero] at h
  exact (div_ne_zero hm F.V_pos.ne') h.symm

theorem effective_pos (hu : Poisson 1 u) : 0 < C.effective u := by
  exact pow_pos (norm_pos_iff.mpr (C.solution_ne_zero hu)) 2

/-- Attainment and the upper bound on every admissible Rayleigh quotient. -/
theorem maximum (hu : Poisson 1 u) :
    IsGreatest (quotients F S) (C.effective u) := by
  have h := Resistance.rayleigh (C.proj u) (C.solution_ne_zero hu)
    C.exchange (C.riesz hu)
  unfold effective
  constructor
  · obtain ⟨z, hz, hq⟩ := h.1
    refine ⟨C.rep z, ?_, ?_⟩
    · rw [C.energy_eq, C.proj_rep]
      exact pow_pos (norm_pos_iff.mpr hz) 2
    · rw [C.energy_eq, C.proj_rep]
      exact hq
  · rintro q ⟨v, hv, hq⟩
    refine h.2 ⟨C.proj v, ?_, ?_⟩
    · intro hz
      rw [C.energy_eq, hz, norm_zero] at hv
      norm_num at hv
    · rw [C.exchange_proj hu, ← C.energy_eq]
      exact hq

/-- Both fluid pairings follow from the same Dirichlet self-test. -/
theorem fluid_pairings (hu : Poisson 1 u) (hf : F.Dirichlet wf) :
    ⟪C.proj u, C.proj (fluidTrial S hf)⟫ = F.resistance wf ∧
    ‖C.proj (fluidTrial S hf)‖ ^ 2 = F.resistance wf := by
  rw [C.pairing hu, ← C.energy_eq, fluid_energy]
  change F.mass (F.coeff • wf) / F.V - S.mass 0 / S.V =
      F.resistance wf ∧
    F.form wf (F.coeff • wf) / F.V = F.resistance wf
  constructor <;>
    simp only [map_smul, smul_eq_mul, map_zero, hf.weak wf hf.wall,
      Phase.resistance, Phase.coeff] <;> ring

/-- The negative source and the negative solid trial produce a positive
solid resistance in both pairings. -/
theorem solid_pairings (hu : Poisson 1 u) (hs : S.Dirichlet ws) :
    ⟪C.proj u, C.proj (solidTrial F hs)⟫ = S.resistance ws ∧
    ‖C.proj (solidTrial F hs)‖ ^ 2 = S.resistance ws := by
  rw [C.pairing hu, ← C.energy_eq, solid_energy]
  change F.mass 0 / F.V - S.mass ((-S.coeff) • ws) / S.V =
      S.resistance ws ∧
    -(S.form ws ((-S.coeff) • ws) / S.V) = S.resistance ws
  constructor <;>
    simp only [map_smul, smul_eq_mul, map_zero, hs.weak ws hs.wall,
      Phase.resistance, Phase.coeff] <;> ring

theorem split (hf : F.Dirichlet wf) (hs : S.Dirichlet ws) :
    ⟪C.proj (fluidTrial S hf), C.proj (solidTrial F hs)⟫ = 0 := by
  rw [C.inner_eq, fluid_energy]
  change F.form wf 0 / F.V = 0
  rw [map_zero, zero_div]

/-- The signed interface functional evaluated on a quotient representative. -/
def flux (wf : X) (ws : Y) (z : E) : ℝ :=
  -(weightedNormal F S wf ws (F.tr (C.rep z).f))

theorem residual (hu : Poisson 1 u)
    (hf : F.Dirichlet wf) (hs : S.Dirichlet ws) (v : Test F S) :
    ⟪C.proj u, C.proj v⟫ -
      ⟪C.proj (fluidTrial S hf), C.proj v⟫ -
      ⟪C.proj (solidTrial F hs), C.proj v⟫ =
      -(weightedNormal F S wf ws (F.tr v.f)) := by
  rw [C.pairing hu, C.inner_eq, C.inner_eq]
  exact flux_residual hf hs v

/-- This is the Green hypothesis required by Resistance.series_bound,
now deduced for every element of the energy quotient. -/
theorem green (hu : Poisson 1 u)
    (hf : F.Dirichlet wf) (hs : S.Dirichlet ws) (z : E) :
    ⟪C.proj u, z⟫ -
      ⟪C.proj (fluidTrial S hf), z⟫ -
      ⟪C.proj (solidTrial F hs), z⟫ = C.flux wf ws z := by
  have h := C.residual hu hf hs (C.rep z)
  rw [C.proj_rep] at h
  exact h

/-- A quotient representative may change the trace by a common constant.
The signed weighted functional is invariant under that change. -/
theorem flux_proj (hu : Poisson 1 u)
    (hf : F.Dirichlet wf) (hs : S.Dirichlet ws) (v : Test F S) :
    C.flux wf ws (C.proj v) =
      -(weightedNormal F S wf ws (F.tr v.f)) := by
  rw [← C.green hu hf hs, C.residual hu hf hs]

/-- There is no loss of trace information on passing to quotient tests. -/
theorem flux_iff (hu : Poisson 1 u)
    (hf : F.Dirichlet wf) (hs : S.Dirichlet ws) :
    (∀ z : E, C.flux wf ws z = 0) ↔
      weightedNormal F S wf ws = 0 := by
  constructor
  · intro h
    apply (trace_separation F S _).mp
    intro v
    rw [← C.flux_proj hu hf hs v]
    exact h (C.proj v)
  · intro h z
    simp [flux, h]

/-- Theorem 7.1(1), with equality in the full weak trace dual.
In particular the equality criterion contains neither conductivity. -/
theorem static_resistance (hu : Poisson 1 u)
    (hf : F.Dirichlet wf) (hs : S.Dirichlet ws) :
    IsGreatest (quotients F S) (C.effective u) ∧
    F.resistance wf + S.resistance ws ≤ C.effective u ∧
    (C.effective u = F.resistance wf + S.resistance ws ↔
      weightedNormal F S wf ws = 0) := by
  obtain ⟨hfu, hff⟩ := C.fluid_pairings hu hf
  obtain ⟨hsu, hss⟩ := C.solid_pairings hu hs
  have h := Resistance.series_bound
    (C.proj u) (C.proj (fluidTrial S hf)) (C.proj (solidTrial F hs))
    (C.flux wf ws)
    (C.split hf hs) (hfu.trans hff.symm) (hsu.trans hss.symm)
    (C.green hu hf hs)
  rw [hff, hss, C.flux_iff hu hf hs] at h
  exact ⟨C.maximum hu, h⟩

theorem equality_iff_trial_solves (hu : Poisson 1 u)
    (hf : F.Dirichlet wf) (hs : S.Dirichlet ws) :
    C.effective u = F.resistance wf + S.resistance ws ↔
      Poisson 1 (trial hf hs) := by
  exact (C.static_resistance hu hf hs).2.2.trans
    (trial_poisson_iff hf hs).symm

/-- A trace detecting nonzero weighted normal gives strict degradation. -/
theorem strict_of_trace (hu : Poisson 1 u)
    (hf : F.Dirichlet wf) (hs : S.Dirichlet ws)
    (t : T) (ht : weightedNormal F S wf ws t ≠ 0) :
    F.resistance wf + S.resistance ws < C.effective u := by
  obtain ⟨_, hle, heq⟩ := C.static_resistance hu hf hs
  refine lt_of_le_of_ne hle ?_
  intro h
  have hz := heq.mp h.symm
  apply ht
  rw [hz]
  rfl

/-- Dimensional dissipation for a real exchange amplitude. -/
theorem dissipation (hu : Poisson 1 u) {q : ℝ} {θ : Test F S}
    (hθ : Poisson q θ) (T₀ : ℝ) :
    θ.energy θ / (2 * T₀) =
      |q| ^ 2 / (2 * T₀) * C.effective u := by
  have hl : θ.load = q * C.effective u := by
    rw [← C.pairing hu θ, real_inner_comm, C.inner_eq,
      hθ u, C.effective_load hu]
  rw [hθ θ, hl, sq_abs]
  ring

/-- Complex amplitudes are represented by their two real weak equations. -/
theorem complex_dissipation (hu : Poisson 1 u)
    (Q : ℂ) {a b : Test F S}
    (ha : Poisson Q.re a) (hb : Poisson Q.im b) (T₀ : ℝ) :
    (a.energy a + b.energy b) / (2 * T₀) =
      ‖Q‖ ^ 2 / (2 * T₀) * C.effective u := by
  rw [add_div, C.dissipation hu ha T₀, C.dissipation hu hb T₀,
    sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
  ring

end Cell

/-! ### Periodic planar layers -/

/-- A transverse profile with constant second derivative. -/
structure Profile where
  val : ℝ → ℝ
  slope : ℝ → ℝ
  curvature : ℝ
  first : ∀ x, HasDerivAt val (slope x) x
  second : ∀ x, HasDerivAt slope curvature x

/-- The torsion parabola on a layer of thickness h. -/
def parabola (h : ℝ) : Profile where
  val := fun x => x * (h - x) / 2
  slope := fun x => h / 2 - x
  curvature := -1
  first := by
    intro x
    have hx := hasDerivAt_id' x
    convert (hx.mul (hx.const_sub h)).div_const (2 : ℝ) using 1
    ring
  second := by
    intro x
    exact (hasDerivAt_id' x).const_sub (h / 2)

theorem parabola_endpoints (h : ℝ) :
    (parabola h).val 0 = 0 ∧ (parabola h).val h = 0 ∧
    -((parabola h).slope 0) = -(h / 2) ∧
    (parabola h).slope h = -(h / 2) := by
  simp only [parabola]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem parabola_integral (h : ℝ) :
    (∫ x in (0 : ℝ)..h, (parabola h).val x) = h ^ 3 / 12 := by
  let g : ℝ → ℝ :=
    fun x => (h / 4) * (x * x) - (1 / 6) * (x * x * x)
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt g ((parabola h).val x) x := by
    intro x _
    have hx := hasDerivAt_id' x
    have h₂ : HasDerivAt (fun t : ℝ => t*t) (1*x+x*1) x := hx.mul hx
    change HasDerivAt g (x * (h - x) / 2) x
    unfold g
    convert (h₂.const_mul (h / 4)).sub
      ((h₂.mul hx).const_mul (1 / 6 : ℝ)) using 1
    ring
  have hc : Continuous (parabola h).val :=
    continuous_iff_continuousAt.mpr
      (fun x => ((parabola h).first x).continuousAt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable 0 h)]
  unfold g
  ring

/-- A product layer of face area A and thickness h.

L and R integrate a common trace over the two respective faces.
The Green identity is the standard one for any transverse profile
with constant second derivative, tested against arbitrary phase fields.
No torsion solution, endpoint slope, or flux cancellation is assumed. -/
structure Layer (P : Phase X T) (A h : ℝ)
    (L R : T →L[ℝ] ℝ) where
  area_pos : 0 < A
  height_pos : 0 < h
  volume_eq : P.V = A * h
  embed : Profile → X
  zero_trace : ∀ p : Profile,
    p.val 0 = 0 → p.val h = 0 → P.tr (embed p) = 0
  integral_eq : ∀ p : Profile,
    P.mass (embed p) = A * (∫ x in (0 : ℝ)..h, p.val x)
  green : ∀ (p : Profile) (v : X),
    P.form (embed p) v =
      -p.curvature * P.mass v +
        (p.slope h * R (P.tr v) - p.slope 0 * L (P.tr v))

namespace Layer

variable {P : Phase X T} {A h : ℝ} {L R : T →L[ℝ] ℝ}
variable (D : Layer P A h L R)

def torsion : X := D.embed (parabola h)

theorem torsion_green (v : X) :
    P.form D.torsion v =
      P.mass v - h / 2 * (L (P.tr v) + R (P.tr v)) := by
  rw [torsion, D.green]
  simp only [parabola]
  ring

/-- The parabola solves the separate Dirichlet problem on all
zero-trace tests, including tests varying tangentially. -/
theorem dirichlet : P.Dirichlet D.torsion := by
  obtain ⟨h₀, hh, _, _⟩ := parabola_endpoints h
  constructor
  · exact D.zero_trace (parabola h) h₀ hh
  · intro v hv
    rw [D.torsion_green, hv]
    simp

/-- Both outward slopes equal -h/2. The wall pairing retains both faces. -/
theorem outward_eq (t : T) :
    P.outward D.torsion t = -(h / 2) * (L t + R t) := by
  rw [P.outward_apply, D.torsion_green, P.tr_lift]
  ring

theorem normalized_outward (t : T) :
    P.outward D.torsion t / P.V =
      -(L t + R t) / (2 * A) := by
  rw [D.outward_eq, D.volume_eq]
  have ha := D.area_pos.ne'
  have hh := D.height_pos.ne'
  field_simp

theorem resistance_eq :
    P.resistance D.torsion = h / (12 * A * P.k) := by
  rw [Phase.resistance, torsion, D.integral_eq,
    parabola_integral, D.volume_eq]
  have ha := D.area_pos.ne'
  have hh := D.height_pos.ne'
  have hk := P.k_pos.ne'
  field_simp

end Layer

variable {A a b : ℝ} {L R : T →L[ℝ] ℝ}

/-- The right fluid face is the left solid face. Periodicity identifies
the other two faces. The two layer thicknesses can be unequal. -/
theorem planar_flux (Df : Layer F A a L R) (Ds : Layer S A b R L) :
    weightedNormal F S Df.torsion Ds.torsion = 0 := by
  apply ContinuousLinearMap.ext
  intro t
  rw [weightedNormal_apply, Df.normalized_outward,
    Ds.normalized_outward]
  change -(L t + R t) / (2 * A) - (-(R t + L t) / (2 * A)) = 0
  ring

/-- Explicit periodic planar solution and attained resistance. -/
theorem planar_layers (C : Cell F S E)
    (Df : Layer F A a L R) (Ds : Layer S A b R L) :
    Poisson 1 (trial Df.dirichlet Ds.dirichlet) ∧
    C.effective (trial Df.dirichlet Ds.dirichlet) =
      F.resistance Df.torsion + S.resistance Ds.torsion ∧
    IsGreatest (quotients F S)
      (a / (12 * A * F.k) + b / (12 * A * S.k)) := by
  have hz := planar_flux Df Ds
  have hp := (trial_poisson_iff Df.dirichlet Ds.dirichlet).mpr hz
  obtain ⟨hm, _, he⟩ := C.static_resistance hp Df.dirichlet Ds.dirichlet
  have heq := he.mpr hz
  refine ⟨hp, heq, ?_⟩
  rw [heq, Df.resistance_eq, Ds.resistance_eq] at hm
  exact hm

/-- Equality also holds for any supplied coupled solution, independently
of which additive constant was chosen. -/
theorem planar_equality (C : Cell F S E)
    (Df : Layer F A a L R) (Ds : Layer S A b R L)
    {u : Test F S} (hu : Poisson 1 u) :
    C.effective u = a / (12 * A * F.k) + b / (12 * A * S.k) := by
  have he := (C.static_resistance hu Df.dirichlet Ds.dirichlet).2.2
  rw [he.mpr (planar_flux Df Ds), Df.resistance_eq, Ds.resistance_eq]

/-! ### A strict three-mode witness

The trace has a common constant coordinate c and a varying coordinate t.
Each phase also has its own zero-trace coordinate z. In a phase indexed
by d the integral is c + d t + z and the form is
z z' + t t'/2. The quotient forgets precisely the common constant.

Taking d_f = 1 and d_s = 0 produces a nonzero residual on the varying
trace. All the phase, quotient and Poisson data are constructed below.
-/

namespace Witness

abbrev Boundary := ℝ × ℝ
abbrev Local := Boundary × ℝ
abbrev Energy := EuclideanSpace ℝ (Fin 3)

def boundary : Local →L[ℝ] Boundary :=
  ContinuousLinearMap.fst ℝ Boundary ℝ

def constantMode : Local →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp boundary

def traceMode : Local →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp boundary

def interiorMode : Local →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ Boundary ℝ

def phase (d : ℝ) : Phase Local Boundary where
  V := 1
  k := 1
  V_pos := by norm_num
  k_pos := by norm_num
  form := interiorMode.smulRight interiorMode +
    (1 / 2 : ℝ) • (traceMode.smulRight traceMode)
  mass := constantMode + d • traceMode + interiorMode
  tr := boundary
  liftTr := (ContinuousLinearMap.id ℝ Boundary).prod
    (0 : Boundary →L[ℝ] ℝ)
  tr_lift := fun _ => rfl
  bump := by
    refine ⟨((0, 0), 1), rfl, ?_⟩
    change (0 : ℝ) + d * 0 + 1 ≠ 0
    simp

theorem form_apply (d : ℝ) (x y : Local) :
    (phase d).form x y =
      x.2 * y.2 + (1 / 2 : ℝ) * (x.1.2 * y.1.2) := rfl

theorem mass_apply (d : ℝ) (x : Local) :
    (phase d).mass x = x.1.1 + d * x.1.2 + x.2 := rfl

theorem volume_eq (d : ℝ) : (phase d).V = 1 := rfl

theorem conductivity_eq (d : ℝ) : (phase d).k = 1 := rfl

theorem lift_apply (d : ℝ) (t : Boundary) :
    (phase d).liftTr t = (t, 0) := rfl

def w : Local := ((0, 0), 1)

theorem dirichlet (d : ℝ) : (phase d).Dirichlet w := by
  constructor
  · rfl
  · intro v hv
    change v.1 = 0 at hv
    rw [form_apply, mass_apply, hv]
    change 1 * v.2 + (1 / 2 : ℝ) * (0 * 0) = 0 + d * 0 + v.2
    ring

theorem outward_formula (d : ℝ) (t : Boundary) :
    (phase d).outward w t = -(t.1 + d * t.2) := by
  rw [Phase.outward_apply, lift_apply, form_apply, mass_apply]
  change 1 * 0 + (1 / 2 : ℝ) * (0 * t.2) -
      (t.1 + d * t.2 + 0) = _
  ring

abbrev Joined := Test (phase 1) (phase 0)

def coordinates (v : Joined) : Energy :=
  WithLp.toLp 2 ![v.f.2, v.s.2, v.f.1.2]

theorem coordinates_onto : Function.Surjective coordinates := by
  intro z
  let v : Joined :=
    ⟨((0, z 2), z 0), ((0, z 2), z 1), rfl⟩
  refine ⟨v, ?_⟩
  ext i
  fin_cases i <;> rfl

theorem coordinates_inner (v u : Joined) :
    ⟪coordinates v, coordinates u⟫ = v.energy u := by
  have hv : v.s.1 = v.f.1 := v.agree.symm
  have hu : u.s.1 = u.f.1 := u.agree.symm
  change (∑ i : Fin 3, ⟪coordinates v i, coordinates u i⟫) = _
  rw [Fin.sum_univ_three]
  change ⟪v.f.2, u.f.2⟫ + ⟪v.s.2, u.s.2⟫ +
      ⟪v.f.1.2, u.f.1.2⟫ = v.energy u
  change u.f.2*v.f.2 + u.s.2*v.s.2 + u.f.1.2*v.f.1.2 = v.energy u
  simp only [Test.energy, form_apply,
    conductivity_eq, hv, hu]
  ring

def model : Cell (phase 1) (phase 0) Energy where
  proj := coordinates
  onto := coordinates_onto
  inner_eq := coordinates_inner

def solution : Joined :=
  ⟨((0, 1), 1), ((0, 1), -1), rfl⟩

theorem coupled : Poisson 1 solution := by
  intro v
  have hv : v.s.1 = v.f.1 := v.agree.symm
  simp only [Test.energy, Test.load, form_apply, mass_apply,
    conductivity_eq, volume_eq, hv, solution]
  ring

theorem detected :
    weightedNormal (phase 1) (phase 0) w w (0, 1) = -1 := by
  rw [weightedNormal_apply, outward_formula, outward_formula,
    volume_eq, volume_eq]
  norm_num

theorem effective_three : model.effective solution = 3 := by
  rw [model.effective_load coupled]
  norm_num [Test.load, mass_apply, volume_eq, solution]

theorem series_two :
    (phase 1).resistance w + (phase 0).resistance w = 2 := by
  norm_num [Phase.resistance, mass_apply, volume_eq, conductivity_eq, w]

/-- A nonzero trace witness, a strict series gap, and the attained
Rayleigh maximum in one fully specified model. -/
theorem strict_witness :
    weightedNormal (phase 1) (phase 0) w w (0, 1) = -1 ∧
    (phase 1).resistance w + (phase 0).resistance w = 2 ∧
    model.effective solution = 3 ∧
    (phase 1).resistance w + (phase 0).resistance w <
      model.effective solution ∧
    IsGreatest (quotients (phase 1) (phase 0)) 3 := by
  have hn : weightedNormal (phase 1) (phase 0) w w (0, 1) ≠ 0 := by
    rw [detected]
    norm_num
  have hlt := model.strict_of_trace coupled
    (dirichlet 1) (dirichlet 0) (0, 1) hn
  have hm := (model.static_resistance coupled
    (dirichlet 1) (dirichlet 0)).1
  rw [effective_three] at hm
  exact ⟨detected, series_two, effective_three, hlt, hm⟩

end Witness

end Thermoviscous.TrialFlux
