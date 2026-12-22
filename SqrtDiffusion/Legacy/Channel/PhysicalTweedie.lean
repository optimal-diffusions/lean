/-
# Physical-time density and Tweedie's formula

The explicit density below is proved to represent the literal law of
`X₀ + sqrt(t) G`. Its score is defined by the actual log Fréchet derivative,
and the derivative is proved to exist before deriving Tweedie's identity.
No prior density or higher prior moment is assumed.
-/
import SqrtDiffusion.Channel.PhysicalMMSE
import SqrtDiffusion.Channel.Score

open MeasureTheory ProbabilityTheory
open MeasureTheory.Measure

namespace SqrtDiffusion.Channel

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The physical observation density at logarithmic inverse-noise scale `u`.
The factor is the scalar Lebesgue Jacobian, including in dimension zero. -/
noncomputable def dataNoiseDensity (μ : Measure E) (u : ℝ) (y : E) : ℝ :=
  (Real.exp u) ^ Fintype.card ι * outputDensity μ u (Real.exp u • y)

lemma dataNoiseDensity_pos (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (y : E) :
    0 < dataNoiseDensity μ u y :=
  mul_pos (pow_pos (Real.exp_pos u) _) (outputDensity_pos μ u _)

lemma measurable_dataNoiseDensity (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) :
    Measurable (dataNoiseDensity μ u) := by
  have hg : Measurable (fun y : E => (u, Real.exp u • y)) :=
    measurable_const.prodMk (measurable_id.const_smul (Real.exp u))
  have hm := (measurable_outputDensity μ).comp hg
  exact hm.const_mul _

lemma map_volume_noiseScaleEquiv (u : ℝ) :
    (volume : Measure E).map (noiseScaleEquiv u) =
      ENNReal.ofReal ((Real.exp u) ^ Fintype.card ι) • volume := by
  change (volume : Measure E).map (fun y => Real.exp (-u) • y) = _
  rw [map_addHaar_smul volume (Real.exp_ne_zero _)]
  congr 2
  simp [finrank_euclideanSpace, Real.exp_neg, inv_pow, abs_of_pos (pow_pos (Real.exp_pos u) _)]

lemma dataNoiseOutputLaw_eq_withDensity (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : dataNoiseOutputLaw μ u =
      volume.withDensity (fun y => ENNReal.ofReal (dataNoiseDensity μ u y)) := by
  have hm : Measurable (fun z : E => ENNReal.ofReal (outputDensity μ u z)) :=
    ((measurable_outputDensity μ).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [dataNoiseOutputLaw_eq_map, outputLaw_eq_withDensity,
    map_withDensity_equiv _ _ _ hm,
    map_volume_noiseScaleEquiv, withDensity_smul_measure]
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, dataNoiseDensity,
    ENNReal.ofReal_mul (le_of_lt (pow_pos (Real.exp_pos u) _))]
  rfl

/-- An everywhere positive representative of the density of Gaussian smoothing.
Its probability-law interpretation is asserted below only for `t > 0`. -/
noncomputable def physicalDensity (μ : Measure E) (t : ℝ) (y : E) : ℝ :=
  dataNoiseDensity μ (varianceToLogSNR t) y

lemma physicalDensity_pos (μ : Measure E) [IsProbabilityMeasure μ] (t : ℝ) (y : E) :
    0 < physicalDensity μ t y :=
  dataNoiseDensity_pos μ _ _

lemma measurable_physicalDensity (μ : Measure E) [IsFiniteMeasure μ] (t : ℝ) :
    Measurable (physicalDensity μ t) :=
  measurable_dataNoiseDensity μ _

lemma physical_outputLaw_eq_withDensity (μ : Measure E) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    (μ.prod (stdGaussian E)).map (fun p => p.1 + Real.sqrt t • p.2) =
      volume.withDensity (fun y => ENNReal.ofReal (physicalDensity μ t y)) := by
  rw [← physical_outputLaw_eq μ ht]
  exact dataNoiseOutputLaw_eq_withDensity μ _

lemma hasFDerivAt_log_dataNoiseDensity (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (y : E) :
    HasFDerivAt (fun w => Real.log (dataNoiseDensity μ u w))
      (innerSL ℝ (Real.exp u •
        (posteriorMean μ u (Real.exp u • y) - Real.exp u • y))) y := by
  have he : (Real.exp u) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)
  have hlog : (fun w => Real.log (dataNoiseDensity μ u w)) =
      (fun w => Real.log ((Real.exp u) ^ Fintype.card ι) +
        Real.log (outputDensity μ u (Real.exp u • w))) := by
    funext w
    exact Real.log_mul he (outputDensity_pos μ u _).ne'
  rw [hlog]
  have h := (hasFDerivAt_log_outputDensity μ hμ u (Real.exp u • y)).comp y
    ((hasFDerivAt_id y).const_smul (Real.exp u))
  have hder : (innerSL ℝ (posteriorMean μ u (Real.exp u • y) - Real.exp u • y)).comp
        (Real.exp u • ContinuousLinearMap.id ℝ E) =
      innerSL ℝ (Real.exp u • (posteriorMean μ u (Real.exp u • y) - Real.exp u • y)) := by
    ext v
    change inner ℝ _ (Real.exp u • v) = inner ℝ (Real.exp u • _) v
    rw [real_inner_smul_left, inner_smul_right]
  rw [hder] at h
  exact h.const_add _

/-- The physical score is the Riesz representative of the log derivative.
The derivative is proved to exist, so this is not using its zero fallback. -/
noncomputable def physicalScore (μ : Measure E) (t : ℝ) (y : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    (fderiv ℝ (fun w => Real.log (physicalDensity μ t w)) y)

lemma hasFDerivAt_log_physicalDensity (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (t : ℝ) (y : E) :
    HasFDerivAt (fun w => Real.log (physicalDensity μ t w))
      (innerSL ℝ (Real.exp (varianceToLogSNR t) •
        (posteriorMean μ (varianceToLogSNR t) (Real.exp (varianceToLogSNR t) • y) -
          Real.exp (varianceToLogSNR t) • y))) y :=
  hasFDerivAt_log_dataNoiseDensity μ hμ _ _

lemma physicalScore_eq (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (t : ℝ) (y : E) :
    physicalScore μ t y = Real.exp (varianceToLogSNR t) •
      (posteriorMean μ (varianceToLogSNR t) (Real.exp (varianceToLogSNR t) • y) -
        Real.exp (varianceToLogSNR t) • y) := by
  rw [physicalScore, (hasFDerivAt_log_physicalDensity μ hμ t y).fderiv]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply _

lemma posteriorMean_eq_physicalScore (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) (z : E) :
    posteriorMean μ (varianceToLogSNR t) z =
      z + Real.sqrt t • physicalScore μ t (Real.sqrt t • z) := by
  have he : Real.exp (varianceToLogSNR t) * Real.sqrt t = 1 := by
    rw [← exp_neg_varianceToLogSNR ht, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [physicalScore_eq μ hμ]
  simp only [smul_smul, he, one_smul, mul_comm (Real.sqrt t), add_sub_cancel]

lemma varianceToLogSNR_exp_neg_two_mul (u : ℝ) :
    varianceToLogSNR (Real.exp (-2 * u)) = u := by
  rw [varianceToLogSNR, Real.log_exp]
  ring

/-- Tweedie's formula in the exact source convention `t = exp(-2u)`. -/
lemma posteriorMean_eq_physicalScore_exp (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    posteriorMean μ u z = z + Real.sqrt (Real.exp (-2 * u)) •
      physicalScore μ (Real.exp (-2 * u)) (Real.sqrt (Real.exp (-2 * u)) • z) := by
  simpa only [varianceToLogSNR_exp_neg_two_mul] using
    posteriorMean_eq_physicalScore μ hμ (Real.exp_pos (-2 * u)) z

end SqrtDiffusion.Channel
