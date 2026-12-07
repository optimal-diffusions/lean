import SqrtDiffusion.Posterior.ChannelSpatialAffine
import SqrtDiffusion.Posterior.ComplexCovarianceAction

/-! # Dominated differentiation of the actual spatial channel family -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The spatial derivative of the actual mean follows from a genuine weighted exponential
moment and actual normalized covariance. The literal time scaling is retained. -/
theorem hasDerivAt_channelComplexTiltMean_spatialAffine
    (s : ℝ) (z r : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι)
    (A : EuclideanSpace ℂ ι) {M C c : ℝ} (hc : 0<c)
    (hZ : channelComplexTiltPartition prior s z p≠0)
    (hcov : WeightedCovarianceControl (Channel.posterior prior s z)
      (channelComplexTiltDensity prior s z p) (Channel.posteriorFluctuation prior s z) M C)
    (hexp : Integrable (fun y => ‖channelComplexTiltDensity prior s z p y‖ *
      Real.exp (c*eulerTiltStatistic r (Channel.posteriorFluctuation prior s z y)))
      (Channel.posterior prior s z)) :
    HasDerivAt (fun ζ : ℂ => channelComplexTiltMean prior s z (spatialAffineParameter p A ζ))
      ((Complex.exp p.1)^2 • complexMatrixAction
        (complexCenteredSecondMoment (Channel.posterior prior s z)
          (channelComplexTiltDensity prior s z p) (Channel.posteriorFluctuation prior s z)) A) 0 := by
  let U := Channel.posteriorFluctuation prior s z
  let H := channelComplexTiltDensity prior s z p
  let B := Complex.exp p.1 • A
  have hU : Measurable U := measurable_posteriorFluctuation (prior := prior) s z
  have hD : Measurable (fun y => complexBilinearRealDot B (U y)) := by
    unfold complexBilinearRealDot
    fun_prop
  have hV : AEStronglyMeasurable (fun y => realEuclideanComplexification (U y))
      (Channel.posterior prior s z) :=
    (realEuclideanComplexification.continuous.measurable.comp hU).aestronglyMeasurable
  have hK : 0<‖B‖+1 := by positivity
  have hDbound (y) : ‖complexBilinearRealDot B (U y)‖ ≤
      (‖B‖+1)*(1+eulerTiltStatistic r (U y)) := by
    have hg := eulerTilt_complexified_signal_growth r (U y)
    rw [realEuclideanComplexification.norm_map] at hg
    calc
      _ ≤ ‖B‖*‖U y‖ := norm_complexBilinearRealDot_le _ _
      _ ≤ ‖B‖*(1+eulerTiltStatistic r (U y)) := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
      _ ≤ _ := by nlinarith [eulerTiltStatistic_nonneg r (U y)]
  have hd := hasDerivAt_normalizedAffineMean_zero (Channel.posterior prior s z)
    hcov.measurable hD hV (fun y => eulerTiltStatistic_nonneg r (U y)) hc hK
    (a := 1) (by norm_num) hDbound
    (fun y => by simpa using eulerTilt_complexified_signal_growth r (U y)) hexp hcov.normalized
  rw [hcov.integral_covariance_eq_matrixAction B] at hd
  have hd' := (hd.const_add (realEuclideanComplexification (Channel.posteriorMean prior s z))).const_smul
    (Complex.exp p.1)
  have hf : (Complex.exp p.1 • (fun ζ : ℂ =>
      realEuclideanComplexification (Channel.posteriorMean prior s z)+
        normalizedAffineMean (Channel.posterior prior s z) H
          (fun y => complexBilinearRealDot B (U y))
          (fun y => realEuclideanComplexification (U y)) ζ)) =
      (fun ζ : ℂ => channelComplexTiltMean prior s z (spatialAffineParameter p A ζ)) := by
    funext ζ
    exact (channelComplexTiltMean_spatialAffine prior s z p A hZ ζ).symm
  rw [hf] at hd'
  simpa only [B,complexMatrixAction_smul,smul_smul,pow_two] using hd'


/-- The same derivative in physical coordinates, using proved translation invariance. -/
theorem hasDerivAt_channelComplexTiltMean_spatialAffine_physical
    (s : ℝ) (z r : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι)
    (A : EuclideanSpace ℂ ι) {M C c : ℝ} (hc : 0<c)
    (hZ : channelComplexTiltPartition prior s z p≠0)
    (hcov : WeightedCovarianceControl (Channel.posterior prior s z)
      (channelComplexTiltDensity prior s z p) (fun y => Real.exp s • y) M C)
    (hexp : Integrable (fun y => ‖channelComplexTiltDensity prior s z p y‖ *
      Real.exp (c*eulerTiltStatistic r (Channel.posteriorFluctuation prior s z y)))
      (Channel.posterior prior s z)) :
    HasDerivAt (fun ζ : ℂ => channelComplexTiltMean prior s z (spatialAffineParameter p A ζ))
      ((Complex.exp p.1)^2 • complexMatrixAction
        (complexCenteredSecondMoment (Channel.posterior prior s z)
          (channelComplexTiltDensity prior s z p) (fun y => Real.exp s • y)) A) 0 := by
  have hU : WeightedCovarianceControl (Channel.posterior prior s z)
      (channelComplexTiltDensity prior s z p) (Channel.posteriorFluctuation prior s z) M C := by
    change WeightedCovarianceControl _ _ (fun y => Real.exp s • y - Channel.posteriorMean prior s z) M C
    simpa only [sub_eq_add_neg] using
      weightedCovarianceControl_add_const (channelComplexTiltDensity prior s z p)
        (fun y => Real.exp s • y) hcov.measurable (by fun_prop) hcov.abs_integrable
        hcov.normalized hcov.abs_mass hcov.abs_second hcov.covariance
        (-Channel.posteriorMean prior s z)
  have hd := hasDerivAt_channelComplexTiltMean_spatialAffine prior s z r p A hc hZ hU hexp
  have he : Channel.posteriorFluctuation prior s z =
      (fun y => Real.exp s • y - Channel.posteriorMean prior s z) := rfl
  rw [he,complexCenteredSecondMoment_sub_const _ _ _ hcov.integrable hcov.first hcov.normalized] at hd
  exact hd

end SqrtDiffusion.Posterior
