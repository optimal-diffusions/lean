import SqrtDiffusion.Predictor.NovemberRetainedGeometricCaps
import SqrtDiffusion.Predictor.NovemberCausalPosteriorMargins
import SqrtDiffusion.Posterior.EulerTiltCovariance

/-! The source's starting exponential moment (P1) and the actual posterior
Frobenius gate supply the initial caps for the finite Picard iteration.
The trace and fourth-moment budgets are linear in the log-moment, not in
its exponential. Integrability of the P1 exponential is explicit: an
upper bound on the totalized Bochner integral alone cannot imply it. -/

noncomputable section
open MeasureTheory SqrtDiffusion.Posterior
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The finest step needs no independent covariance test. This specialization
of the positive weighted second-moment estimate has no dimension loss. -/
theorem startingFrobenius_le_trace (s : ℝ) (z : E) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤
      Matrix.trace (channelCovarianceMatrix prior s z) := by
  let U := Channel.posteriorFluctuation prior s z
  let μ := Channel.posterior prior s z
  have h2 : Integrable (fun x => ‖U x‖ ^ 2) μ :=
    (Channel.memLp_posteriorFluctuation prior s z 2).integrable_norm_pow'
  have hi : Integrable (fun x => (1 : ℝ) * ‖U x‖ ^ 2) μ := by simpa only [one_mul] using h2
  have h := weighted_frobenius_le_radial U (measurable_channelComplexTilt_signal prior s z)
    (r := fun _ => (1 : ℝ)) measurable_const (fun _ => zero_le_one) hi
  have hmat : realWeightedSecondMoment μ (fun _ => (1 : ℝ)) U =
      secondMomentMatrix (μ := μ) U := by
    funext i j
    simp only [realWeightedSecondMoment, secondMomentMatrix, one_mul]
  rw [hmat] at h
  rw [posteriorTrace_eq_centered_secondMoment, channelCovarianceMatrix_eq_secondMomentMatrix]
  simpa only [one_mul] using h

/-- A P1 log-budget at least one plus the start's Frobenius gate controls
all five fields simultaneously. The same P1 estimate is used for both
the trace and the fourth moment; neither is an independent gate. -/
theorem picardStartingCaps_of_sourceMoment (s : ℝ) (z : E)
    {c K₀ K F W : ℝ} (hc : 0 < c) (hK₀ : 1 ≤ K₀)
    (he : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hP1 : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K₀)
    (hF : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F)
    (hLog : K₀ ≤ K) (hTrace : K₀ / c ≤ K) (hFourth : 5 * (K₀ / c) ≤ W) :
    PicardStartingCaps prior s z c K F W := by
  obtain ⟨hi, hrad⟩ := radial_exp_moment_of_source prior s c K₀ hc.le z he hP1
  have htr := posteriorTrace_le_of_radial_exp prior s c K₀ hc z hi hrad
  have htr0 : 0 ≤ Matrix.trace (channelCovarianceMatrix prior s z) := by
    rw [posteriorTrace_eq_centered_secondMoment]
    exact integral_nonneg (fun y => sq_nonneg _)
  have h4 := integral_eulerTilt_signal_fourth_le
    (z - Channel.posteriorMean prior s z) (measurable_channelComplexTilt_signal prior s z)
    hK₀ hc he hP1
  have h4' : (∫ x, ‖Channel.posteriorFluctuation prior s z x‖ ^ 4
      ∂Channel.posterior prior s z) ≤ 20 * K₀ ^ 2 / c ^ 2 := by
    simpa only [← pow_mul, Nat.reduceMul] using h4
  have hsq : 20 * K₀ ^ 2 / c ^ 2 ≤ (5 * (K₀ / c)) ^ 2 := by
    calc
      20 * K₀ ^ 2 / c ^ 2 = 20 * (K₀ / c) ^ 2 := by ring
      _ ≤ 25 * (K₀ / c) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ = (5 * (K₀ / c)) ^ 2 := by ring
  have hK0 : 0 ≤ K₀ := le_trans zero_le_one hK₀
  refine ⟨?_, hF, ?_, he, hP1.trans (Real.exp_le_exp.mpr hLog)⟩
  · rw [abs_of_nonneg htr0]
    exact htr.trans hTrace
  · exact ((Real.sqrt_le_left (by positivity : 0 ≤ 5 * (K₀ / c))).2 (h4'.trans hsq)).trans hFourth

/-- Dimension-scaled source form. If the P1 log-budget is `κ * D`,
`κ,D ≥ 1`, the constants `max κ (κ/c)` and `5*(κ/c)` in the trace/log
and fourth-moment radii are independent of `D`. The Frobenius scale is
left intact, so e.g. a coarse gate of order `sqrt D` is not lost. -/
theorem picardStartingCaps_of_sourceMoment_scaled (s : ℝ) (z : E)
    {c κ D F : ℝ} (hc : 0 < c) (hκ : 1 ≤ κ) (hD : 1 ≤ D)
    (he : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hP1 : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp (κ * D))
    (hF : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F) :
    PicardStartingCaps prior s z c (max κ (κ/c) * D) F ((5 * (κ/c)) * D) := by
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  apply picardStartingCaps_of_sourceMoment prior s z hc
    (one_le_mul_of_one_le_of_one_le hκ hD) he hP1 hF
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hD0
  · calc
      κ * D / c = (κ/c) * D := by ring
      _ ≤ max κ (κ/c) * D := mul_le_mul_of_nonneg_right (le_max_right _ _) hD0
  · apply le_of_eq
    ring

/-- Fine-level source form: when the admissible Frobenius radius is at least
the P1 trace scale there is no separate Frobenius gate at all. -/
theorem picardStartingCaps_of_sourceMoment_fine (s : ℝ) (z : E)
    {c K₀ K F W : ℝ} (hc : 0 < c) (hK₀ : 1 ≤ K₀)
    (he : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hP1 : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K₀)
    (hFine : K₀ / c ≤ F)
    (hLog : K₀ ≤ K) (hTrace : K₀ / c ≤ K) (hFourth : 5 * (K₀ / c) ≤ W) :
    PicardStartingCaps prior s z c K F W := by
  obtain ⟨hi, hrad⟩ := radial_exp_moment_of_source prior s c K₀ hc.le z he hP1
  exact picardStartingCaps_of_sourceMoment prior s z hc hK₀ he hP1
    (((startingFrobenius_le_trace prior s z).trans
      (posteriorTrace_le_of_radial_exp prior s c K₀ hc z hi hrad)).trans hFine)
    hLog hTrace hFourth

end SqrtDiffusion.Predictor.NovemberCausal
