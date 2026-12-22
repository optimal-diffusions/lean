import DiffusionLower.Revision20261203.PreprocessingFirstMomentHellinger
import DiffusionLower.Reduction.ConditionalHellinger
import SqrtDiffusion.Probability.TotalVariation

/-! Discrepancy of measurable history-dependent target and output
events, tested against either of the two literal conditional losses. -/

open MeasureTheory Set Real SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1600000

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]

theorem conditional_event_mass_integrable (ν : Measure S) [IsProbabilityMeasure ν]
    (P : S → Measure X) (hP : ∀ s, IsProbabilityMeasure (P s)) (E : S → Set X)
    (h : Measurable (fun s => P s (E s))) :
    Integrable (fun s => (P s).real (E s)) ν := by
  apply (integrable_const (1:ℝ)).mono' h.ennreal_toReal.aestronglyMeasurable
  filter_upwards [] with s
  let _ := hP s
  have h1 : P s (E s)≤1 := (measure_mono (subset_univ _)).trans_eq measure_univ
  rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa only [ENNReal.ofReal_one] using h1)

theorem conditional_event_mass_lintegral (ν : Measure S) [IsProbabilityMeasure ν]
    (P : S → Measure X) (hP : ∀ s, IsProbabilityMeasure (P s)) (E : S → Set X)
    (h : Measurable (fun s => P s (E s))) :
    ENNReal.ofReal (∫ s, (P s).real (E s) ∂ν) = ∫⁻ s, P s (E s) ∂ν := by
  rw [ofReal_integral_eq_lintegral_ofReal (conditional_event_mass_integrable ν P hP E h)
    (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
  apply lintegral_congr
  intro s
  let _ := hP s
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem conditional_recognition_TV_paid_rate (ν : Measure S) [IsProbabilityMeasure ν]
    (P Q : S → Measure X) (hP : ∀ s, IsProbabilityMeasure (P s)) (hQ : ∀ s, IsProbabilityMeasure (Q s))
    (E : S → Set X) (b : S → ℝ) (hE : ∀ s, MeasurableSet (E s))
    (hp : Measurable fun s => P s (E s)) (ha : Measurable fun s => Q s (E s))
    (hb : Integrable b ν) {α τ blind ρ : ℝ} {q : ℝ≥0∞}
    (hα : 0≤α) (hρ : 0<ρ) (hblind : 0≤blind) (hBlind : blind≤α/8) (hτ : τ≤α/4)
    (hTV : Integrable (fun s => totalVariationDistance (P s) (Q s)) ν)
    (hAcc : (∫ s, totalVariationDistance (P s) (Q s) ∂ν)≤τ)
    (hMass : ∀ s, α*(1-b s)≤(P s).real (E s)) (hSeen : (∫ s, b s ∂ν)≤1/4)
    (hCharge : (∫⁻ s, Q s (E s) ∂ν)≤6*ENNReal.ofReal ρ*q+ENNReal.ofReal blind) :
    ENNReal.ofReal (α/(48*ρ))≤q := by
  refine finite_average_TV_fresh_rate ν (fun s => (P s).real (E s)) (fun s => (Q s).real (E s))
    b (fun s => totalVariationDistance (P s) (Q s)) hα hρ hblind hBlind hτ
    (conditional_event_mass_integrable ν P hP E hp) (conditional_event_mass_integrable ν Q hQ E ha)
    hb hTV hMass ?_ hAcc hSeen ?_
  · intro s
    let _ := hP s
    let _ := hQ s
    exact (le_abs_self _).trans (abs_measureReal_sub_le_totalVariationDistance (P s) (Q s) (E s) (hE s))
  · rw [conditional_event_mass_lintegral ν Q hQ E ha]
    exact hCharge

theorem conditional_recognition_first_moment_Hellinger_paid_rate (ν : Measure S) [IsProbabilityMeasure ν]
    (P Q : S → Measure X) (hP : ∀ s, IsProbabilityMeasure (P s)) (hQ : ∀ s, IsProbabilityMeasure (Q s))
    (E : S → Set X) (b : S → ℝ) (hE : ∀ s, MeasurableSet (E s))
    (hp : Measurable fun s => P s (E s)) (ha : Measurable fun s => Q s (E s))
    (hb : Integrable b ν) (hb0 : ∀ s, 0≤b s) (hb1 : ∀ s, b s≤1)
    {α ε blind ρ : ℝ} {q : ℝ≥0∞}
    (hα : 0≤α) (hρ : 0<ρ) (hblind : 0≤blind) (hBlind : blind≤α/8) (hε : ε≤sqrt α/4)
    (hH : Integrable (fun s => sqrt (squaredHellinger (P s) (Q s))) ν)
    (hAcc : (∫ s, sqrt (squaredHellinger (P s) (Q s)) ∂ν)≤ε)
    (hMass : ∀ s, α*(1-b s)≤(P s).real (E s)) (hSeen : (∫ s, b s ∂ν)≤1/4)
    (hCharge : (∫⁻ s, Q s (E s) ∂ν)≤6*ENNReal.ofReal ρ*q+ENNReal.ofReal blind) :
    ENNReal.ofReal (α/(48*ρ))≤q := by
  refine finite_average_first_moment_Hellinger_fresh_rate ν (fun s => (P s).real (E s)) (fun s => (Q s).real (E s))
    b (fun s => sqrt (squaredHellinger (P s) (Q s))) hα hρ hblind hBlind hε
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) hb0 hb1
    (conditional_event_mass_integrable ν P hP E hp) (conditional_event_mass_integrable ν Q hQ E ha)
    hb hH hMass ?_ hAcc hSeen ?_
  · intro s
    let _ := hP s
    let _ := hQ s
    have H := ConditionalHellinger.event_root_gap_le (P s) (Q s) (hE s)
    rw [← sq_abs] at H
    have HL := (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).1
      (H.trans_eq (sq_sqrt (squaredHellinger_nonneg _ _)).symm)
    linarith only [(le_abs_self _).trans HL]
  · rw [conditional_event_mass_lintegral ν Q hQ E ha]
    exact hCharge

end
end DiffusionLower.Revision20261203
