import SqrtDiffusion.Posterior.HullInterpolation
import SqrtDiffusion.Posterior.HullExponent
import SqrtDiffusion.Posterior.ChannelComplexTilt

/-! # Exact common-reference natural exponents
All pairings are complex bilinear in the natural parameter, with a real signal.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]

/-- Natural exponent relative to the fixed observation and fixed posterior mean. -/
def commonReferenceNaturalExponent (z m U : EuclideanSpace ℝ ι)
    (V : EuclideanSpace ℂ ι) (Q : ℂ) : ℂ :=
  complexBilinearRealDot
    (V-realEuclideanComplexification z-(Q-1) • realEuclideanComplexification m) U -
      (Q-1)/2*(‖U‖^2 : ℝ)

theorem commonReferenceNaturalExponent_linear (z m U : EuclideanSpace ℝ ι)
    (V : EuclideanSpace ℂ ι) (Q : ℂ) :
    commonReferenceNaturalExponent z m U V Q =
      complexBilinearRealDot V U-complexBilinearRealDot (realEuclideanComplexification z) U-
        (Q-1)*(complexBilinearRealDot (realEuclideanComplexification m) U+(‖U‖^2 : ℝ)/2) := by
  have hdot : complexBilinearRealDot
      (V-realEuclideanComplexification z-(Q-1) • realEuclideanComplexification m) U =
      complexBilinearRealDot V U-complexBilinearRealDot (realEuclideanComplexification z) U-
        (Q-1)*complexBilinearRealDot (realEuclideanComplexification m) U := by
    change (complexBilinearRealDotCLM U) (_-_-_) = _
    rw [map_sub,map_sub,map_smul]
    rfl
  rw [commonReferenceNaturalExponent,hdot]
  ring

/-- The literal Euler-relative displacement has exactly the common-reference natural exponent. -/
theorem eulerTiltExponent_eq_commonReference (τ : ℂ) (X : EuclideanSpace ℂ ι)
    (z m U : EuclideanSpace ℝ ι) :
    eulerTiltExponent τ
      (X-realEuclideanComplexification z-(Complex.exp τ-1) • realEuclideanComplexification m)
      (z-m) U = commonReferenceNaturalExponent z m U (Complex.exp τ • X) (Complex.exp τ^2) := by
  have hvec : (Complex.exp τ-1) • realEuclideanComplexification (z-m) +
      Complex.exp τ • (X-realEuclideanComplexification z-
        (Complex.exp τ-1) • realEuclideanComplexification m) =
      Complex.exp τ • X-realEuclideanComplexification z-
        (Complex.exp τ^2-1) • realEuclideanComplexification m := by
    rw [map_sub]
    module
  rw [eulerTiltExponent_eq_bilinear,hvec]
  rfl

/-- Exact finite affine combination, including the additional Euler vector term. -/
theorem commonReferenceNaturalExponent_sum {κ : Type*} [Fintype κ]
    (w : κ → ℂ) (V : κ → EuclideanSpace ℂ ι) (Q : κ → ℂ)
    (hw : ∑ i, w i=1) (R : EuclideanSpace ℂ ι) (z m U : EuclideanSpace ℝ ι) :
    commonReferenceNaturalExponent z m U (∑ i, w i • V i + R) (∑ i, w i*Q i) =
      (∑ i, w i*commonReferenceNaturalExponent z m U (V i) (Q i)) +
        complexBilinearRealDot R U := by
  simp_rw [commonReferenceNaturalExponent_linear]
  rw [complexBilinearRealDot_add,complexBilinearRealDot_sum]
  simp only [mul_sub,←mul_assoc,Finset.sum_sub_distrib,←Finset.sum_mul,hw,one_mul,mul_one]
  ring

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem channelComplexTiltExponent_eq_commonReference (s : ℝ) (z : EuclideanSpace ℝ ι)
    (τ : ℂ) (X : EuclideanSpace ℂ ι) (y : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s z (τ,X-realEuclideanComplexification z-
      (Complex.exp τ-1) • realEuclideanComplexification (Channel.posteriorMean prior s z)) y =
    commonReferenceNaturalExponent z (Channel.posteriorMean prior s z)
      (Channel.posteriorFluctuation prior s z y) (Complex.exp τ • X) (Complex.exp τ^2) :=
  eulerTiltExponent_eq_commonReference τ X z (Channel.posteriorMean prior s z) _

/-- Every real tested likelihood is expressed in the same first-start coordinates. -/
theorem channelTestedExponent_eq_commonReference (s t : ℝ) (z x y : EuclideanSpace ℝ ι) :
    (channelTestedExponent prior s z t x y : ℂ) =
      commonReferenceNaturalExponent z (Channel.posteriorMean prior s z)
        (Channel.posteriorFluctuation prior s z y)
        (Complex.exp ((t-s:ℝ):ℂ) • realEuclideanComplexification x)
        (Complex.exp ((t-s:ℝ):ℂ)^2) := by
  rw [channelTestedExponent,←channelComplexTiltExponent_real]
  have hd : realEuclideanComplexification (channelPosteriorPairDisplacement prior s t z x)=
      realEuclideanComplexification x-realEuclideanComplexification z-
        (Complex.exp ((t-s:ℝ):ℂ)-1) • realEuclideanComplexification (Channel.posteriorMean prior s z) := by
    unfold channelPosteriorPairDisplacement
    rw [map_sub,map_sub,map_smul]
    simp only [←Complex.ofReal_exp,←Complex.ofReal_sub,←Complex.ofReal_one,Complex.coe_smul]
  change channelComplexTiltExponent prior s z (((t-s:ℝ):ℂ),_) y=_
  rw [hd]
  exact channelComplexTiltExponent_eq_commonReference prior s z _ _ y

end SqrtDiffusion.Posterior
