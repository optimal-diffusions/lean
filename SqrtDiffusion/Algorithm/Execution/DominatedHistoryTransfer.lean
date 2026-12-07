import SqrtDiffusion.Algorithm.Execution.NominalMomentEvent

/-! # Unnormalized history transfer under literal pushforward domination

The multiplier bounds the entire pushforward measure. There is no additional
history-mass factor, no normalization and no independence of a retained event. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {H E : Type*} [MeasurableSpace H] [MeasurableSpace E]
variable (μ : Measure H) (ν : Measure E) (z : H → E) (hz : Measurable z)
include hz

theorem dominatedHistory_event_le (K : ℝ≥0∞) (hdom : μ.map z ≤ K • ν)
    {A : Set E} (hA : MeasurableSet A) : μ (z ⁻¹' A) ≤ K * ν A := by
  have h := Measure.le_iff'.mp hdom A
  simpa only [Measure.map_apply hz hA, Measure.smul_apply, smul_eq_mul] using h

theorem dominatedHistory_event_le_min (K b : ℝ≥0∞) (hdom : μ.map z ≤ K • ν)
    {A : Set E} (hA : MeasurableSet A) (hAν : ν A ≤ b) :
    μ (z ⁻¹' A) ≤ min (μ Set.univ) (K * b) :=
  le_min (measure_mono (Set.subset_univ _))
    ((dominatedHistory_event_le μ ν z hz K hdom hA).trans
      (by gcongr))

theorem dominatedHistory_lintegral_le (K : ℝ≥0∞) (hdom : μ.map z ≤ K • ν)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ h, f (z h) ∂μ) ≤ K * ∫⁻ x, f x ∂ν := by
  rw [← lintegral_map hf hz]
  exact (lintegral_mono' hdom le_rfl).trans_eq (lintegral_smul_measure K f)

theorem dominatedHistory_restrict (K : ℝ≥0∞) (hdom : μ.map z ≤ K • ν)
    (R : Set H) : (μ.restrict R).map z ≤ K • ν :=
  (Measure.map_mono Measure.restrict_le_self hz).trans hdom

theorem dominatedHistory_event_real_le [IsFiniteMeasure μ]
    {K b : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (hdom : μ.map z ≤ ENNReal.ofReal K • ν)
    {A : Set E} (hA : MeasurableSet A) (hAν : ν A ≤ ENNReal.ofReal b) :
    μ.real (z ⁻¹' A) ≤ min (μ.real Set.univ) (K * b) := by
  refine le_min (measureReal_mono (Set.subset_univ _)) ?_
  have h : μ (z ⁻¹' A) ≤ ENNReal.ofReal K * ENNReal.ofReal b :=
    (dominatedHistory_event_le μ ν z hz (ENNReal.ofReal K) hdom hA).trans (by gcongr)
  rw [← ENNReal.ofReal_mul hK] at h
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [Measure.real, ENNReal.toReal_ofReal (mul_nonneg hK hb)] using hr

theorem dominatedHistory_event_lintegral (A : Set E) (hA : MeasurableSet A) :
    (∫⁻ h, (z ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) h ∂μ) = μ (z ⁻¹' A) :=
  lintegral_indicator_one (hz hA)

theorem dominatedHistory_event_integral (A : Set E) (hA : MeasurableSet A) :
    (∫ h, (z ⁻¹' A).indicator (fun _ => (1 : ℝ)) h ∂μ) = μ.real (z ⁻¹' A) :=
  integral_indicator_one (hz hA)

end SqrtDiffusion.Algorithm.Execution
