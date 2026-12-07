import SqrtDiffusion.Tests.CovarianceProbePrecision
import SqrtDiffusion.Tests.RootMeanSquare

/-! # Actual covariance-probe RMS and real-order tails

The actual node error bounds come from the posterior conditioning theorems.
Minkowski aggregation does not condition on successful current test decisions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-- Root mean square of the actual exact-minus-ideal paired probe errors. -/
def covarianceProbeErrorRMS (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (x anchor : E) (J : ℕ) : (Fin J → E × E) → ℝ :=
  rootMeanSquare J (fun i gs => pairedCovarianceProbeError prior u a x anchor (gs i))

private theorem covarianceProbeErrorRMS_bound_of_pair (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p B : ℝ) (x anchor : E) (J : ℕ) (hJ : 0 < J) (hp : 2 ≤ p) (hB : 0 ≤ B)
    (hm : MemLp (pairedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) ((γ).prod γ))
    (hbound : eLpNorm (pairedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) ((γ).prod γ) ≤ ENNReal.ofReal B) :
    MemLp (covarianceProbeErrorRMS prior u a x anchor J) (ENNReal.ofReal p)
      (Measure.pi (fun _ : Fin J => (γ).prod γ)) ∧
    eLpNorm (covarianceProbeErrorRMS prior u a x anchor J) (ENNReal.ofReal p)
      (Measure.pi (fun _ : Fin J => (γ).prod γ)) ≤ ENNReal.ofReal B := by
  have hnode (i : Fin J) := pairedCovarianceProbeError_array_lift prior u a p B x anchor J i hm hbound
  exact rootMeanSquare_memLp_bound_uniform _ J hJ p B hp hB _ (fun i => (hnode i).1) (fun i => (hnode i).2)

private theorem covarianceProbeErrorRMS_tail_of_pair (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p B κ : ℝ) (x anchor : E) (J : ℕ) (hJ : 0 < J) (hp : 2 ≤ p) (hB : 0 < B) (hκ : 0 < κ)
    (hm : MemLp (pairedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) ((γ).prod γ))
    (hbound : eLpNorm (pairedCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) ((γ).prod γ) ≤ ENNReal.ofReal B) :
    (Measure.pi (fun _ : Fin J => (γ).prod γ)) {gs | κ * B < covarianceProbeErrorRMS prior u a x anchor J gs} ≤
      ENNReal.ofReal (κ ^ (-p)) := by
  have hnode (i : Fin J) := pairedCovarianceProbeError_array_lift prior u a p B x anchor J i hm hbound
  exact rootMeanSquare_relative_tail_bound _ J hJ p B κ hp hB hκ _ (fun i => (hnode i).1) (fun i => (hnode i).2)

/-- Actual fine RMS norm bound with every node premise discharged to the posterior moments. -/
theorem covarianceProbeErrorRMS_fine_bound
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
      Posterior.conditioningChosenRadius c C₀ rate D p a)
    (J : ℕ) (hJ : 0 < J) :
    MemLp (covarianceProbeErrorRMS prior u a x anchor J) (ENNReal.ofReal p)
      (Measure.pi (fun _ : Fin J => (γ).prod γ)) ∧
    eLpNorm (covarianceProbeErrorRMS prior u a x anchor J) (ENNReal.ofReal p)
      (Measure.pi (fun _ : Fin J => (γ).prod γ)) ≤ ENNReal.ofReal (Real.sqrt 2 * covarianceProbeFineBudget prior u a p c C₀ rate D x) := by
  have ht := pairedCovarianceProbeError_fine_bound prior u a p c K C₀ rate D x anchor
    ha hp hc hrate hD hK1 hKD hexp hK hprec hanchor
  apply covarianceProbeErrorRMS_bound_of_pair prior u a p _ x anchor J hJ hp _ ht.1 ht.2
  have hp0 : 0 ≤ p := by linarith
  unfold covarianceProbeFineBudget Posterior.conditioningChosenRadius
  positivity

/-- Actual fine RMS tail with every node premise discharged to the posterior moments. -/
theorem covarianceProbeErrorRMS_fine_relative_tail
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
      Posterior.conditioningChosenRadius c C₀ rate D p a)
    (J : ℕ) (hJ : 0 < J) (κ : ℝ) (hκ : 0 < κ) :
    (Measure.pi (fun _ : Fin J => (γ).prod γ))
      {gs | κ * (Real.sqrt 2 * covarianceProbeFineBudget prior u a p c C₀ rate D x) < covarianceProbeErrorRMS prior u a x anchor J gs} ≤
      ENNReal.ofReal (κ ^ (-p)) := by
  have ht := pairedCovarianceProbeError_fine_bound prior u a p c K C₀ rate D x anchor
    ha hp hc hrate hD hK1 hKD hexp hK hprec hanchor
  apply covarianceProbeErrorRMS_tail_of_pair prior u a p _ κ x anchor J hJ hp _ hκ ht.1 ht.2
  have hp0 : 0 ≤ p := by linarith
  unfold covarianceProbeFineBudget Posterior.conditioningChosenRadius
  positivity

/-- Actual coarse RMS norm bound with every node premise discharged to the posterior moments. -/
theorem covarianceProbeErrorRMS_coarse_bound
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
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (J : ℕ) (hJ : 0 < J) :
    MemLp (covarianceProbeErrorRMS prior u a x anchor J) (ENNReal.ofReal p)
      (Measure.pi (fun _ : Fin J => (γ).prod γ)) ∧
    eLpNorm (covarianceProbeErrorRMS prior u a x anchor J) (ENNReal.ofReal p)
      (Measure.pi (fun _ : Fin J => (γ).prod γ)) ≤ ENNReal.ofReal (Real.sqrt 2 * covarianceProbeCoarseBudget prior u a p c C₀ rate D B x) := by
  have ht := pairedCovarianceProbeError_coarse_bound prior u a p c K C₀ rate D x anchor
    ha hp hc hrate hD hK1 hKD hexp hK hprec B hB hfloor hanchor
  apply covarianceProbeErrorRMS_bound_of_pair prior u a p _ x anchor J hJ hp _ ht.1 ht.2
  have hp0 : 0 ≤ p := by linarith
  unfold covarianceProbeCoarseBudget Posterior.conditioningCoarseComparisonRadius
  positivity

/-- Actual coarse RMS tail with every node premise discharged to the posterior moments. -/
theorem covarianceProbeErrorRMS_coarse_relative_tail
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
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (J : ℕ) (hJ : 0 < J) (κ : ℝ) (hκ : 0 < κ) :
    (Measure.pi (fun _ : Fin J => (γ).prod γ))
      {gs | κ * (Real.sqrt 2 * covarianceProbeCoarseBudget prior u a p c C₀ rate D B x) < covarianceProbeErrorRMS prior u a x anchor J gs} ≤
      ENNReal.ofReal (κ ^ (-p)) := by
  have ht := pairedCovarianceProbeError_coarse_bound prior u a p c K C₀ rate D x anchor
    ha hp hc hrate hD hK1 hKD hexp hK hprec B hB hfloor hanchor
  apply covarianceProbeErrorRMS_tail_of_pair prior u a p _ κ x anchor J hJ hp _ hκ ht.1 ht.2
  have hp0 : 0 ≤ p := by linarith
  unfold covarianceProbeCoarseBudget Posterior.conditioningCoarseComparisonRadius
  positivity

end SqrtDiffusion.Tests
