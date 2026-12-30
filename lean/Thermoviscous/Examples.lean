-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.Power
public import Thermoviscous.Duct
public import Thermoviscous.Energy

@[expose] public section
noncomputable section
namespace Thermoviscous.Examples
open Real Filter Topology

open MeasureTheory
open Power Prism

def pulse (x : ℝ) (i : ℕ) := if i = 0 then x else 0

theorem pulse_sum (x : ℝ) : HasSum (pulse x) x := by
  convert hasSum_single (0 : ℕ) (f := pulse x) (fun i h => by simp [pulse,h]) using 1
  simp [pulse]

/-- Nonzero spectral data at X = 1 and the maximizing velocity (4,4).
The objective and conduction penalty are in common pressure units. -/
def active (l : ℝ) : Spectrum (1/4) l (3/2-16*l) where
  x := fun _ => 1
  a := pulse 1
  u := pulse 4
  v := pulse 4
  R := pulse (-7/2)
  J := pulse (1/2)
  hx := by intro i; norm_num
  entropy := by
    intro i
    by_cases hi : i = 0 <;> norm_num [projected,pulse,hi]
  parseval := by
    convert pulse_sum 1 using 1
    funext i
    by_cases hi : i = 0 <;> norm_num [pulse,hi]
  sum := by
    convert pulse_sum (3/2-16*l) using 1
    funext i
    by_cases hi : i = 0 <;> norm_num [objective,pulse,hi]
    ring

theorem positive_power_and_conduction :
    Nonempty (Spectrum (1/4) 0 (3/2)) ∧
    Nonempty (Spectrum (1/4) (1/16) (1/2)) ∧
    (0:ℝ) < 3/2 ∧ (1:ℝ)/16 * 8 = 1/2 := by
  refine ⟨?_,?_,by norm_num,by norm_num⟩
  · simpa using (show Nonempty (Spectrum (1/4) 0 (3/2-16*0)) from ⟨active 0⟩)
  · have h := active (1/16)
    norm_num at h
    exact ⟨h⟩

/-- One-pole common probability spectrum, testing all positive frequencies. -/
def single : Duct where
  t := fun _ => 1
  w := pulse 1
  A := fun y => 1/(1+y^2)
  B := fun y => 1/(1+y^2)
  C := fun y => 1/(1+y^2)
  m₁ := 1
  m₂ := 1
  hw := by intro i; unfold pulse; split <;> norm_num
  ht := fun _ => by norm_num
  mass := pulse_sum 1
  h₁ := by simpa using pulse_sum 1
  h₂ := by simpa using pulse_sum 1
  hresp := by
    intro y _
    have h := (pulse_sum 1).div_const (1+y^2)
    have he : integrand (pulse 1) (fun _ => 1) y =
        (fun i => pulse 1 i / (1+y^2)) := by
      funext i
      simp [integrand]
    constructor <;> simpa only [he,one_pow,one_mul] using h

theorem subcritical_single (y : ℝ) (hy : 0 < y) : 0 < single.test (7/5) (7/2) y := by
  have ha : ∀ a : ℝ, 1 < a → ∃ q ∈ ({single} : Set Duct), q.alpha < a := by
    intro a h
    exact ⟨single,rfl, by simpa [Duct.alpha,single] using h⟩
  exact (barrier_iff _ (γ := 7/5) (p := 7/2) (by norm_num) (by norm_num) ha).2
    (by norm_num) single rfl y hy

open Energy

/-- A single normalized weak degree of freedom, with nonzero acoustic
work, gradient, advection, fractional temperature and exterior flux.
This tests the weak identities only. -/
theorem weak_mode :
    let μ := Measure.dirac (0:ℝ)
    let unitGrad : Grad := fun i => if i = 0 then 1 else 0
    let zeroGrad : Vector := fun _ => 0
    let z : ℝ → ℂ := fun _ => 1
    let G : ℝ → Grad := fun _ => unitGrad
    let T : ℝ → ℝ := fun _ => 1
    let H : ℝ → ℝ := fun _ => 2
    let U : ℝ → Vector := fun _ => zeroGrad
    let ext : (ℝ → ℂ) → ℝ := fun f => pair (f 0) (2+Complex.I) + pair (f 0) (1:ℂ)
    let tests := fun (f : ℝ → ℂ) (df : ℝ → Grad) =>
      ∀ x i, df x i = if i = 0 then f x else 0
    tests z G ∧
    2*((-1:ℝ)/2+1) = (∫ x, pair (z x) (dilatation 1 1 (z x) (z x) (z x)) ∂μ) ∧
    (∀ f df, tests f df →
      (∫ x, pair (f x) (source 1 (H x) (z x) (z x) (z x)) ∂μ) =
        ext f - ∫ x, T x * dot (df x) (heatGrad (T x) (z x) (U x) (G x)) ∂μ) ∧
    (∀ b : ℝ → ℝ, ∀ db : ℝ → Vector,
      (∫ x, T x * dotR (U x) (db x) ∂μ) = 0 - ∫ x, b x * 0 ∂μ) ∧
    (∫ x, T x*T x*dot (G x) (G x) ∂μ) = 1 ∧ ext z = 3 := by
  intro μ unitGrad zeroGrad z G T H U ext tests
  refine ⟨by intro x i; rfl,?_,?_,?_,?_,?_⟩
  · norm_num [μ,z,dilatation,pair]
  · intro f df hf
    rw [show μ = Measure.dirac (0:ℝ) from rfl, integral_dirac,integral_dirac]
    unfold tests at hf
    norm_num [source,H,T,z,ext,dot,heatGrad,G,U,zeroGrad,unitGrad,Fin.sum_univ_succ,hf,pair]
  · intro b db
    simp [U,zeroGrad,dotR]
  · norm_num [T,dot,G,unitGrad,Fin.sum_univ_succ,pair,μ]
  · norm_num [ext,z,pair]

end Thermoviscous.Examples
