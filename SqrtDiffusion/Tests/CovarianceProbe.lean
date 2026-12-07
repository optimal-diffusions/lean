import SqrtDiffusion.Oracle.EstimateLikelihood
import SqrtDiffusion.Posterior.GaussianLinearMoments

/-! # Actual shared-anchor paired covariance probes

The exact counterpart retains the computed anchor and both query points.
Independent Gaussian-array law is proved jointly by the product-map theorem.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-- The Gaussian direction associated with a pair of independent probes. -/
def covarianceProbeDirection (g : E × E) : E := (Real.sqrt 2)⁻¹ • (g.1 - g.2)

/-- Entire independent probe-direction array law, including an empty array. -/
theorem measurePreserving_covarianceProbeDirections (J : ℕ) :
    MeasurePreserving (fun gs : Fin J → E × E => fun i => covarianceProbeDirection (gs i))
      (Measure.pi (fun _ : Fin J => (γ).prod γ)) (Measure.pi (fun _ : Fin J => γ)) := by
  have hrot : ((Real.sqrt 2)⁻¹) ^ 2 + (-(Real.sqrt 2)⁻¹) ^ 2 = 1 := by
    rw [neg_sq, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  have hm : MeasurePreserving
      (fun g : E × E => (Real.sqrt 2)⁻¹ • g.1 + (-(Real.sqrt 2)⁻¹) • g.2) ((γ).prod γ) γ :=
    Posterior.measurePreserving_gaussianMix _ _ hrot
  have heq : covarianceProbeDirection (ι := ι) =
      (fun g : E × E => (Real.sqrt 2)⁻¹ • g.1 + (-(Real.sqrt 2)⁻¹) • g.2) := by
    funext g
    unfold covarianceProbeDirection
    module
  rw [heq]
  exact measurePreserving_pi _ _ (fun _ => hm)

/-- Returned posterior mean estimate at the actual query, with a fixed computed anchor. -/
def covarianceProbeEstimate (field : ℝ → E → E) (u a : ℝ) (x anchor g : E) : E :=
  (Oracle.queryScale a)⁻¹ • field (u + Real.log (Oracle.queryScale a)) (Oracle.estimateQuery a x anchor g)

/-- Actual paired derivative, dividing the two returned estimates by `sqrt(2a)`. -/
def pairedCovarianceProbe (field : ℝ → E → E) (u a : ℝ) (x anchor : E) (g : E × E) : E :=
  (Real.sqrt (2 * a))⁻¹ • (covarianceProbeEstimate field u a x anchor g.1 -
    covarianceProbeEstimate field u a x anchor g.2)

/-- The exact counterpart changes only the field values at the same two queries. -/
def exactPairedCovarianceProbe (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (x anchor : E) (g : E × E) : E :=
  pairedCovarianceProbe (Channel.posteriorMean prior) u a x anchor g

/-- The pair cancels the same normalized posterior mean, retaining the unscaled anchor offset. -/
theorem exactPairedCovarianceProbe_eq_tilt (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) (x anchor : E) (g : E × E) :
    exactPairedCovarianceProbe prior u a x anchor g = (Real.sqrt (2 * a))⁻¹ •
      (Posterior.gaussianTiltMean (Channel.posterior prior u x) a (Real.sqrt a)
        (anchor - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x) g.1 -
      Posterior.gaussianTiltMean (Channel.posterior prior u x) a (Real.sqrt a)
        (anchor - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x) g.2) := by
  have hp := Oracle.exactEstimateAtAnchor_sub_eq_gaussianTiltMean prior u a ha x anchor g.1
  have hm := Oracle.exactEstimateAtAnchor_sub_eq_gaussianTiltMean prior u a ha x anchor g.2
  unfold exactPairedCovarianceProbe pairedCovarianceProbe covarianceProbeEstimate
  change (Real.sqrt (2 * a))⁻¹ • (Oracle.exactEstimateAtAnchor prior u a x anchor g.1 -
    Oracle.exactEstimateAtAnchor prior u a x anchor g.2) = _
  congr 1
  rw [← hp, ← hm]
  module

/-- The matrix used by Gaussian linearization is the actual normalized posterior covariance map. -/
theorem gaussianMatrixLinearMap_channelCovariance (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x g : E) :
    Posterior.gaussianMatrixLinearMap (Posterior.channelCovarianceMatrix prior u x) g =
      Channel.posteriorCovariance prior u x g := by
  ext i
  rw [Posterior.gaussianMatrixLinearMap_apply]
  have hrow : WithLp.toLp 2 (Posterior.channelCovarianceMatrix prior u x i) =
      Channel.posteriorCovariance prior u x (EuclideanSpace.basisFun ι ℝ i) := by
    ext j
    change ⟪Channel.posteriorCovariance prior u x (EuclideanSpace.basisFun ι ℝ i),
      EuclideanSpace.basisFun ι ℝ j⟫ = _
    rw [real_inner_comm, EuclideanSpace.basisFun_inner]
  rw [hrow, Posterior.posteriorCovariance_inner_eq_fluctuation]
  have hg := Posterior.posteriorCovariance_inner_eq_fluctuation prior u x g (EuclideanSpace.basisFun ι ℝ i)
  have hcoord (t : E) : ⟪t, EuclideanSpace.basisFun ι ℝ i⟫ = t i := by
    calc
      _ = ⟪EuclideanSpace.basisFun ι ℝ i, t⟫ := real_inner_comm _ _
      _ = _ := by simp only [EuclideanSpace.basisFun_inner]
  rw [hcoord] at hg
  rw [hg]
  apply integral_congr_ae
  filter_upwards [] with y
  ring

/-- Normalized error at one actual exact-score estimate, with no target-error premise. -/
def normalizedCovarianceProbeError (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (x anchor g : E) : E :=
  (Real.sqrt a)⁻¹ • (Oracle.exactEstimateAtAnchor prior u a x anchor g - Channel.posteriorMean prior u x) -
    Posterior.gaussianMatrixLinearMap (Posterior.channelCovarianceMatrix prior u x) g

/-- Actual paired error relative to the covariance applied to the Gaussian difference. -/
def pairedCovarianceProbeError (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (x anchor : E) (g : E × E) : E :=
  exactPairedCovarianceProbe prior u a x anchor g -
    Posterior.gaussianMatrixLinearMap (Posterior.channelCovarianceMatrix prior u x) (covarianceProbeDirection g)

/-- Exact normalized-error cancellation; the two square roots are both retained. -/
theorem pairedCovarianceProbeError_eq (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (_ha : 0 < a) (x anchor : E) (g : E × E) :
    pairedCovarianceProbeError prior u a x anchor g = (Real.sqrt 2)⁻¹ •
      (normalizedCovarianceProbeError prior u a x anchor g.1 -
        normalizedCovarianceProbeError prior u a x anchor g.2) := by
  have hs : Real.sqrt (2 * a) = Real.sqrt 2 * Real.sqrt a :=
    Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)) a
  unfold pairedCovarianceProbeError normalizedCovarianceProbeError exactPairedCovarianceProbe
    pairedCovarianceProbe covarianceProbeEstimate covarianceProbeDirection
  rw [hs, mul_inv]
  change _ = _
  simp only [map_smul, map_sub]
  unfold Oracle.exactEstimateAtAnchor
  module

end SqrtDiffusion.Tests
