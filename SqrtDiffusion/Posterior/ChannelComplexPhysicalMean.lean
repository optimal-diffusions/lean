import SqrtDiffusion.Posterior.ChannelSpatialAffine
import SqrtDiffusion.Posterior.ComplexCovarianceAction

/-! Actual complex mean as a genuinely integrable physical-coordinate moment. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem channelComplexTiltMean_eq_physical_integral (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι)
    (hH : Integrable (channelComplexTiltDensity prior s z p) (Channel.posterior prior s z))
    (h1 : (∫ y, channelComplexTiltDensity prior s z p y ∂Channel.posterior prior s z)=1)
    (hY : Integrable (fun y => channelComplexTiltDensity prior s z p y •
      realEuclideanComplexification (Real.exp s • y)) (Channel.posterior prior s z)) :
    channelComplexTiltMean prior s z p = Complex.exp p.1 •
      ∫ y, channelComplexTiltDensity prior s z p y •
        realEuclideanComplexification (Real.exp s • y) ∂Channel.posterior prior s z := by
  rw [channelComplexTiltMean,channelComplexTiltCenteredMean_algebraic_integral]
  have he (y : EuclideanSpace ℝ ι) :
      channelComplexTiltDensity prior s z p y •
        realEuclideanComplexification (Channel.posteriorFluctuation prior s z y) =
      channelComplexTiltDensity prior s z p y • realEuclideanComplexification (Real.exp s • y)-
        channelComplexTiltDensity prior s z p y •
          realEuclideanComplexification (Channel.posteriorMean prior s z) := by
    rw [Channel.posteriorFluctuation,map_sub,smul_sub]
  simp_rw [he]
  rw [integral_sub hY (hH.smul_const _),integral_smul_const,h1,one_smul]
  congr 1
  abel

end SqrtDiffusion.Posterior
