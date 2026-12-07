import SqrtDiffusion.Tests.CovarianceProbe
import SqrtDiffusion.Posterior.TiltConditioningCoarsePrecision

/-! # Genuine normalized errors of actual covariance probes

The source posterior moment and actual computed-anchor bound discharge every
conditioning premise. No ideal-probe error or whole target estimate is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-- Explicit single-probe fine conditioning budget at the actual covariance. -/
def covarianceProbeFineBudget (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c C₀ rate D : ℝ) (x : E) : ℝ :=
  72 * Real.sqrt a * p * Posterior.conditioningChosenRadius c C₀ rate D p a *
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) + Real.exp (-rate * p)

/-- Explicit coarse budget retaining the precision floor's comparison radius. -/
def covarianceProbeCoarseBudget (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c C₀ rate D B : ℝ) (x : E) : ℝ :=
  72 * Real.sqrt a * p * Posterior.conditioningCoarseComparisonRadius c C₀ rate D p B *
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) + Real.exp (-rate * p)


/-- Actual normalized fine-probe error, with the direct divided exponential tail. -/
theorem normalizedCovarianceProbeError_fine_bound
    (prior : Measure E) [IsProbabilityMeasure prior]
  (u a p c K C₀ rate D : ℝ) (x anchor : E)
  (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
  (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
  (hexp : Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
    (Channel.posterior prior u x))
  (hK : (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
    ∂Channel.posterior prior u x) ≤ Real.exp K)
  (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
    (Posterior.conditioningRadiusCoefficient c C₀ rate))
    (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤
      Posterior.conditioningChosenRadius c C₀ rate D p a) :
    MemLp (normalizedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) γ ∧
      eLpNorm (normalizedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) γ ≤
        ENNReal.ofReal (covarianceProbeFineBudget prior u a p c C₀ rate D x) := by
  have hU : Measurable (Channel.posteriorFluctuation prior u x) := by
    unfold Channel.posteriorFluctuation
    fun_prop
  have ht := Posterior.gaussianTiltMean_conditioning_fine_normalized_linear
    a p c K C₀ rate D ha hp hc hrate hD hK1 hKD
    (anchor - Channel.posteriorMean prior u x) (x - Channel.posteriorMean prior u x)
    (Channel.posteriorFluctuation prior u x) hU hexp hK
    (Channel.integral_posteriorFluctuation prior u x) hprec hanchor
  rw [← Posterior.channelCovarianceMatrix_eq_secondMomentMatrix prior u x] at ht
  have heq : normalizedCovarianceProbeError prior u a x anchor =
      fun g => (Real.sqrt a)⁻¹ • Posterior.gaussianTiltMean (Channel.posterior prior u x)
        a (Real.sqrt a) (anchor - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x) g -
        Posterior.gaussianMatrixLinearMap (Posterior.channelCovarianceMatrix prior u x) g := by
    funext g
    unfold normalizedCovarianceProbeError
    rw [Oracle.exactEstimateAtAnchor_sub_eq_gaussianTiltMean prior u a ha]
  rw [heq]
  simpa only [covarianceProbeFineBudget] using ht

/-- Actual normalized coarse-probe error with every floor and radius premise preserved. -/
theorem normalizedCovarianceProbeError_coarse_bound
    (prior : Measure E) [IsProbabilityMeasure prior]
  (u a p c K C₀ rate D : ℝ) (x anchor : E)
  (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
  (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
  (hexp : Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
    (Channel.posterior prior u x))
  (hK : (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
    ∂Channel.posterior prior u x) ≤ Real.exp K)
  (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
    (Posterior.conditioningRadiusCoefficient c C₀ rate)) (B : ℝ) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p)) :
    MemLp (normalizedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) γ ∧
      eLpNorm (normalizedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) γ ≤
        ENNReal.ofReal (covarianceProbeCoarseBudget prior u a p c C₀ rate D B x) := by
  have hU : Measurable (Channel.posteriorFluctuation prior u x) := by
    unfold Channel.posteriorFluctuation
    fun_prop
  have ht := Posterior.gaussianTiltMean_conditioning_coarse_normalized_linear
    a p c K C₀ rate D B ha hp hc hrate hD hK1 hKD hB hfloor
    (anchor - Channel.posteriorMean prior u x) (x - Channel.posteriorMean prior u x)
    (Channel.posteriorFluctuation prior u x) hU hexp hK
    (Channel.integral_posteriorFluctuation prior u x) hprec hanchor
  rw [← Posterior.channelCovarianceMatrix_eq_secondMomentMatrix prior u x] at ht
  have heq : normalizedCovarianceProbeError prior u a x anchor =
      fun g => (Real.sqrt a)⁻¹ • Posterior.gaussianTiltMean (Channel.posterior prior u x)
        a (Real.sqrt a) (anchor - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x) g -
        Posterior.gaussianMatrixLinearMap (Posterior.channelCovarianceMatrix prior u x) g := by
    funext g
    unfold normalizedCovarianceProbeError
    rw [Oracle.exactEstimateAtAnchor_sub_eq_gaussianTiltMean prior u a ha]
  rw [heq]
  simpa only [covarianceProbeCoarseBudget] using ht


private theorem paired_error_bound_of_normalized (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p B : ℝ) (ha : 0 < a) (hp : 2 ≤ p) (hB : 0 ≤ B) (x anchor : E)
    (hm : MemLp (normalizedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) γ)
    (hbound : eLpNorm (normalizedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) γ ≤ ENNReal.ofReal B) :
    MemLp (pairedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) ((γ).prod γ) ∧
      eLpNorm (pairedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) ((γ).prod γ) ≤
        ENNReal.ofReal (Real.sqrt 2 * B) := by
  let e := normalizedCovarianceProbeError prior u a x anchor
  have hfst := hm.comp_measurePreserving (measurePreserving_fst (μ := γ) (ν := γ))
  have hsnd := hm.comp_measurePreserving (measurePreserving_snd (μ := γ) (ν := γ))
  have heq : pairedCovarianceProbeError prior u a x anchor =
      (Real.sqrt 2)⁻¹ • ((e ∘ Prod.fst) - (e ∘ Prod.snd)) := by
    funext g
    exact pairedCovarianceProbeError_eq prior u a ha x anchor g
  rw [heq]
  refine ⟨(hfst.sub hsnd).const_smul _, ?_⟩
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity : 0 ≤ (Real.sqrt 2)⁻¹)]
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  apply (mul_le_mul' le_rfl (eLpNorm_sub_le hp1)).trans
  rw [eLpNorm_comp_measurePreserving hm.aestronglyMeasurable measurePreserving_fst,
    eLpNorm_comp_measurePreserving hm.aestronglyMeasurable measurePreserving_snd]
  apply (mul_le_mul' le_rfl (add_le_add hbound hbound)).trans_eq
  rw [← ENNReal.ofReal_add hB hB, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.sqrt 2)⁻¹)]
  congr 1
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith


/-- Actual pair bound derived from the fine posterior conditions, not from an assumed pair error. -/
theorem pairedCovarianceProbeError_fine_bound
    (prior : Measure E) [IsProbabilityMeasure prior]
  (u a p c K C₀ rate D : ℝ) (x anchor : E)
  (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
  (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
  (hexp : Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
    (Channel.posterior prior u x))
  (hK : (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
    ∂Channel.posterior prior u x) ≤ Real.exp K)
  (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
    (Posterior.conditioningRadiusCoefficient c C₀ rate))
    (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤
      Posterior.conditioningChosenRadius c C₀ rate D p a) :
    MemLp (pairedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) ((γ).prod γ) ∧
      eLpNorm (pairedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) ((γ).prod γ) ≤
        ENNReal.ofReal (Real.sqrt 2 * covarianceProbeFineBudget prior u a p c C₀ rate D x) := by
  have ht := normalizedCovarianceProbeError_fine_bound prior u a p c K C₀ rate D x anchor
    ha hp hc hrate hD hK1 hKD hexp hK hprec hanchor
  apply paired_error_bound_of_normalized prior u a p _ ha hp _ x anchor ht.1 ht.2
  have hp0 : 0 ≤ p := by linarith
  unfold covarianceProbeFineBudget Posterior.conditioningChosenRadius
  positivity

/-- Actual pair bound derived from the coarse floor and posterior conditions. -/
theorem pairedCovarianceProbeError_coarse_bound
    (prior : Measure E) [IsProbabilityMeasure prior]
  (u a p c K C₀ rate D : ℝ) (x anchor : E)
  (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
  (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
  (hexp : Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
    (Channel.posterior prior u x))
  (hK : (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
    ∂Channel.posterior prior u x) ≤ Real.exp K)
  (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
    (Posterior.conditioningRadiusCoefficient c C₀ rate)) (B : ℝ) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p)) :
    MemLp (pairedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) ((γ).prod γ) ∧
      eLpNorm (pairedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) ((γ).prod γ) ≤
        ENNReal.ofReal (Real.sqrt 2 * covarianceProbeCoarseBudget prior u a p c C₀ rate D B x) := by
  have ht := normalizedCovarianceProbeError_coarse_bound prior u a p c K C₀ rate D x anchor
    ha hp hc hrate hD hK1 hKD hexp hK hprec B hB hfloor hanchor
  apply paired_error_bound_of_normalized prior u a p _ ha hp _ x anchor ht.1 ht.2
  have hp0 : 0 ≤ p := by linarith
  unfold covarianceProbeCoarseBudget Posterior.conditioningCoarseComparisonRadius
  positivity


/-- Coordinate lifting preserves the proved pair error on the full independent probe array. -/
theorem pairedCovarianceProbeError_array_lift (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p B : ℝ) (x anchor : E) (J : ℕ) (i : Fin J)
    (hm : MemLp (pairedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) ((γ).prod γ))
    (hbound : eLpNorm (pairedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) ((γ).prod γ) ≤ ENNReal.ofReal B) :
    MemLp (fun gs : Fin J → E × E => pairedCovarianceProbeError prior u a x anchor (gs i))
      (ENNReal.ofReal p) (Measure.pi (fun _ : Fin J => (γ).prod γ)) ∧
      eLpNorm (fun gs : Fin J → E × E => pairedCovarianceProbeError prior u a x anchor (gs i))
        (ENNReal.ofReal p) (Measure.pi (fun _ : Fin J => (γ).prod γ)) ≤ ENNReal.ofReal B := by
  have hmp := measurePreserving_eval (fun _ : Fin J => (γ).prod γ) i
  refine ⟨hm.comp_measurePreserving hmp, ?_⟩
  exact (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hmp).trans_le hbound

end SqrtDiffusion.Tests
