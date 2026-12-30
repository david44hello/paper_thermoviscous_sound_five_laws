-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Thermoviscous.TransferMatch
public import Thermoviscous.PureFlow
public import Thermoviscous.ModalEnergy

@[expose] public section
noncomputable section
namespace Thermoviscous.TunedDuct
open Filter Topology Limits TransferMatch
open scoped ComplexConjugate

/-- Strict separation for the *integrated* flow phase. The forcing
is a single pressure gradient, with no further phase restrictions on
the individual eigenfunction responses. -/
theorem pure_gap (S : Pin.Spectrum) (d : ChannelUnits.Data) {p x : ℝ}
    (hp : 0 < p) (hx : 0 < x) (c : ℝ) (U : ℂ)
    (hphase : (conj (d.p : ℂ)*U).re = 0 ∨ (conj (d.p : ℂ)*U).im = 0)
    {D : ℝ} (hd : 0 < D) (hw : 0 < powerDensity S d p c x U) :
    let θ := c^2 * (D/d.K)
    0 < PureFlow.gap p ∧ θ * (powerDensity S d p c x U /
      (driveDensity S d p x U + D)) ≤ 1/8-PureFlow.gap p := by
  obtain ⟨f,g,hf⟩ := forcing_exists S hp hx (d.z U)
  obtain ⟨hU,hV,hW,hQ⟩ := modal_identification S d hp hx c f g U hf
  rw [(d.phasing U).1,(d.phasing U).2] at hphase
  have hxn (i : ℕ) := mul_pos hx (S.tau_pos i)
  have h := PureFlow.aggregate S.weight (fun i => x*S.tau i) p c f g _ _ _
    hp hxn S.weight_nonneg S.mass hU hV hW hphase
  have hq : powerDensity S d p c x U /d.K ≤ driveDensity S d p x U / d.K := by
    refine hasSum_le ?_ hW hQ
    intro i
    rw [poleWork_eq (hxn i)]
    exact mul_le_mul_of_nonneg_left (work_le_drive (hxn i) _ _ _) (S.weight_nonneg i)
  have hpw := div_pos hw d.K_pos
  have hh := PureFlow.pure_conduction h hpw (hpw.le.trans hq) (div_pos hd d.K_pos)
  rw [← add_div, div_div_div_cancel_right₀ d.K_pos.ne'] at hh
  exact ⟨PureFlow.gap_pos hp,hh⟩

variable {ι : Type*} (S : ι → Pin.Spectrum) {q : ℝ}

def tuning (s : Pin.Spectrum) (q : ℝ) := q / s.tau 0

theorem tuned (s : Pin.Spectrum) (q : ℝ) :
    tuning s q * s.tau 0 = q := div_mul_cancel₀ _ (s.tau_pos 0).ne'

/-- The first eigenvalue sets the frequency. All other frequencies
come from the same spectrum, with the actual projection weights. -/
def family (hq : 0 < q) : SpectralFamily ι q where
  firstWeight i := (S i).weight 0
  tailWeight i n := (S i).weight (n+1)
  tailFrequency i n := tuning (S i) q * (S i).tau (n+1)
  first_nonneg i := (S i).weight_nonneg _
  first_le_one i := le_hasSum (S i).mass 0 (fun n _ => (S i).weight_nonneg n)
  tail_nonneg i n := (S i).weight_nonneg _
  tail_sum i := by
    simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr (S i).mass
  frequency_pos i n := mul_pos (div_pos hq ((S i).tau_pos 0)) ((S i).tau_pos _)
  frequency_le i n := (mul_le_mul_of_nonneg_left ((S i).tau_le _)
    (div_pos hq ((S i).tau_pos 0)).le).trans_eq (tuned _ _)

theorem average (hq : 0 < q) (i : ι) {F : ℝ → ℝ} {b : ℝ}
    (hs : HasSum (fun n => (S i).weight n * F (tuning (S i) q * (S i).tau n)) b) :
    (family S hq).average F i = b := by
  have ht := ((hasSum_nat_add_iff' 1).mpr hs).tsum_eq
  rw [Finset.sum_range_one, tuned] at ht
  change (S i).weight 0 * F q +
    ∑' n : ℕ, (S i).weight (n+1) * F (tuning (S i) q * (S i).tau (n+1)) = b
  rw [ht]
  ring

def volumeFlow (s : Pin.Spectrum) (d : ChannelUnits.Data) (q p f g : ℝ) : ℂ :=
  flow s p (tuning s q) f g / (d.scale : ℂ)

def powerAt (s : Pin.Spectrum) (d : ChannelUnits.Data) (q p c f g : ℝ) :=
  powerDensity s d p c (tuning s q) (volumeFlow s d q p f g)

def driveAt (s : Pin.Spectrum) (d : ChannelUnits.Data) (q p f g : ℝ) :=
  driveDensity s d p (tuning s q) (volumeFlow s d q p f g)

theorem dimensional (hq : 0 < q) (i : ι) (d : ChannelUnits.Data)
    {p : ℝ} (hp : 0 < p) (c f g : ℝ) :
    (family S hq).average (poleWork p f g c) i = powerAt (S i) d q p c f g / d.K ∧
    (family S hq).average (poleDrive p f g) i = driveAt (S i) d q p f g / d.K := by
  have hz : d.z (volumeFlow (S i) d q p f g) = flow (S i) p (tuning (S i) q) f g :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr d.scale_pos.ne')
  obtain ⟨_,_,hW,hQ⟩ := modal_identification (S i) d hp
    (div_pos hq ((S i).tau_pos 0)) c f g _ hz
  exact ⟨average S hq i hW, average S hq i hQ⟩

variable {L : Filter ι}

/-- Theorem 4.1 at fixed pressure scale K. The weight limit is the
small-hole spectral input. The common forcing and power limit follow. -/
theorem relaxed_sharp (d : ChannelUnits.Data) {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hu : c < 1/2) (hw : Tendsto (fun i => (S i).weight 0) L (𝓝 1)) :
    ∃ f g : ℝ, Tendsto (fun i => powerAt (S i) d 1 p c f g) L
      (𝓝 (d.K*((1-4*c^2)/(8*c^2)))) := by
  obtain ⟨f,g,_,hh⟩ := Power.peak_approach p c hp hc hu (family S one_pos) hw
  refine ⟨f,g,(hh.const_mul d.K).congr' (Eventually.of_forall fun i => ?_)⟩
  rw [(dimensional S one_pos i d hp c f g).1,mul_div_cancel₀ _ d.K_pos.ne']

theorem envelope_sharp (d : ChannelUnits.Data) {p T : ℝ} (hp : 0 < p) (hT : 0 < T)
    (hw : Tendsto (fun i => (S i).weight 0) L (𝓝 1)) :
    let q := radius Wave.hybrid T
    ∃ c f g : ℝ, 0 < c ∧
      (∀ᶠ i in L, 0 < powerAt (S i) d q p c f g) ∧
      Tendsto (fun i => powerAt (S i) d q p c f g /
        (driveAt (S i) d q p f g + T*d.K/c^2)) L (𝓝 (lambdaMax Wave.hybrid T)) := by
  intro q
  have hq : 0 < q := (radius_spec Wave.hybrid hT).1.1
  obtain ⟨c,f,g,_,_,hc,_,_,_,_,hpos,ht⟩ :=
    momentum_coupled_attainability Wave.hybrid hp hT (family S hq) hw
  refine ⟨c,f,g,hc,?_,ht.congr' (Eventually.of_forall fun i => ?_)⟩
  · filter_upwards [hpos] with i hi
    rw [(dimensional S hq i d hp c f g).1] at hi
    exact (div_pos_iff_of_pos_right d.K_pos).mp hi
  · obtain ⟨ha,hb⟩ := dimensional S hq i d hp c f g
    have hk := d.K_pos
    unfold SpectralFamily.modalEfficiency
    rw [ha,hb]
    field_simp

/-- Along a family tending to unit first weight, one can tune to
each positive Θ and choose a duct with error smaller than Θ, even
while requiring the first weight to be within Θ of one. -/
theorem joint_choice (d : ChannelUnits.Data) {p : ℝ} (hp : 0 < p)
    [L.NeBot] (hw : Tendsto (fun i => (S i).weight 0) L (𝓝 1))
    {T : ℝ} (hT : 0 < T) :
    let q := radius Wave.hybrid T
    ∃ (i : ι) (c f g : ℝ), 0 < c ∧ 1-T < (S i).weight 0 ∧
      0 < powerAt (S i) d q p c f g ∧
      |powerAt (S i) d q p c f g / (driveAt (S i) d q p f g + T*d.K/c^2) -
        lambdaMax Wave.hybrid T| < T := by
  obtain ⟨c,f,g,hc,hpos,he⟩ := envelope_sharp S d hp hT hw
  have h1 := hw.eventually (lt_mem_nhds (show 1-T < 1 by linarith))
  obtain ⟨i,hi,hp',hb⟩ := (h1.and (hpos.and (Metric.tendsto_nhds.mp he T hT))).exists
  exact ⟨i,c,f,g,hc,hi,hp',by simpa only [Real.dist_eq] using hb⟩

end Thermoviscous.TunedDuct
