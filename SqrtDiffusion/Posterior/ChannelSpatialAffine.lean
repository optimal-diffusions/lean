import SqrtDiffusion.Posterior.NormalizedAffineDifferentiation
import SqrtDiffusion.Posterior.ChannelComplexTiltMean
import SqrtDiffusion.Posterior.HullInterpolation

/-! # Literal local affine representation of the existing channel mean
Algebraic integral equalities below do not assert integrability; their differential consumers
separately derive genuine weighted integrability from exponential moments.
-/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- A complex affine spatial perturbation at fixed channel time. -/
def spatialAffineParameter (p : EulerTiltParameter ι) (A : EuclideanSpace ℂ ι) (ζ : ℂ) :
    EulerTiltParameter ι := (p.1,p.2+ζ • A)

/-- Exact affine dependence of the full existing Euler exponent, including its original terms. -/
theorem channelComplexTiltExponent_spatialAffine (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) (A : EuclideanSpace ℂ ι) (ζ : ℂ) (y : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s z (spatialAffineParameter p A ζ) y =
      channelComplexTiltExponent prior s z p y + ζ*complexBilinearRealDot
        (Complex.exp p.1 • A) (Channel.posteriorFluctuation prior s z y) := by
  simp only [channelComplexTiltExponent,spatialAffineParameter,eulerTiltExponent_eq_bilinear,
    smul_add,complexBilinearRealDot_add,complexBilinearRealDot_smul]
  ring

/-- Definition-level normalized integral identity. No analytic or integrability claim is hidden. -/
theorem channelComplexTiltCenteredMean_algebraic_integral (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) :
    channelComplexTiltCenteredMean prior s z p =
      ∫ y,channelComplexTiltDensity prior s z p y •
        realEuclideanComplexification (Channel.posteriorFluctuation prior s z y)
        ∂Channel.posterior prior s z := by
  unfold channelComplexTiltCenteredMean eulerTiltNormalizedMoment eulerTiltWeightedIntegral
    eulerTiltPartitionIntegral channelComplexTiltDensity normalizedDensity partition
  rw [←integral_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [channelComplexTiltExponent,smul_smul,div_eq_mul_inv]
    rw [mul_comm]

/-- Nonzero original raw partition identifies the local normalized affine density exactly. -/
theorem channelComplexTiltDensity_spatialAffine (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) (A : EuclideanSpace ℂ ι)
    (hZ : channelComplexTiltPartition prior s z p≠0) (ζ : ℂ) :
    channelComplexTiltDensity prior s z (spatialAffineParameter p A ζ)=
      normalizedDensity (Channel.posterior prior s z)
        (fun y => channelComplexTiltDensity prior s z p y * Complex.exp
          (ζ*complexBilinearRealDot (Complex.exp p.1 • A)
            (Channel.posteriorFluctuation prior s z y))) := by
  have he : (fun y => Complex.exp
      (channelComplexTiltExponent prior s z (spatialAffineParameter p A ζ) y))=
      (fun y => channelComplexTiltPartition prior s z p *
        (channelComplexTiltDensity prior s z p y * Complex.exp
          (ζ*complexBilinearRealDot (Complex.exp p.1 • A)
            (Channel.posteriorFluctuation prior s z y)))) := by
    funext y
    rw [channelComplexTiltExponent_spatialAffine,Complex.exp_add]
    change _ = channelComplexTiltPartition prior s z p *
      ((Complex.exp (channelComplexTiltExponent prior s z p y)/channelComplexTiltPartition prior s z p)*_)
    field_simp
  unfold channelComplexTiltDensity
  rw [he,normalizedDensity_const_mul _ hZ]
  rfl

/-- Exact equality to the existing channel mean, before invoking weighted differentiation. -/
theorem channelComplexTiltMean_spatialAffine (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) (A : EuclideanSpace ℂ ι)
    (hZ : channelComplexTiltPartition prior s z p≠0) (ζ : ℂ) :
    channelComplexTiltMean prior s z (spatialAffineParameter p A ζ)=
      Complex.exp p.1 • (realEuclideanComplexification (Channel.posteriorMean prior s z)+
        normalizedAffineMean (Channel.posterior prior s z)
          (channelComplexTiltDensity prior s z p)
          (fun y => complexBilinearRealDot (Complex.exp p.1 • A)
            (Channel.posteriorFluctuation prior s z y))
          (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y)) ζ) := by
  rw [channelComplexTiltMean,channelComplexTiltCenteredMean_algebraic_integral,
    channelComplexTiltDensity_spatialAffine prior s z p A hZ,
    ←normalizedAffineMean_eq_integral]
  rfl

end SqrtDiffusion.Posterior
