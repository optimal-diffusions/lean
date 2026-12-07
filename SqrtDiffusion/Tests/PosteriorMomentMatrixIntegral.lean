import SqrtDiffusion.Tests.PosteriorMomentMatrix
import SqrtDiffusion.Tests.MixedTimeJeffreys

/-! # Actual cached-signal integral and trace representations

These adapters identify the shared tested matrix with the actual fixed-base
signal moment under its tested posterior; Gaussian damping supplies all moments.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def testedSignalOffset (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) : E → E := cachedSignal s (Channel.posteriorMean prior s z)

theorem testedBaseCovariance_eq_zeroCache (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : 0 < v) (x : E) :
    testedBaseCovariance prior s v x = mixedTimeCovarianceMatrix prior s x 0 v := by
  rw [mixedTimeCovarianceMatrix_eq_scaled prior s x 0 hv]
  simp only [testedBaseCovariance, cachedEulerPoint, smul_zero, add_zero]
  ext i j
  rfl

theorem testedSignalOffset_eq_centered_add (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (z x y : E) :
    testedSignalOffset prior s z y = baseSignalFluctuation prior s x 0 v y + testedMeanOffset prior s v z x := by
  unfold testedSignalOffset cachedSignal baseSignalFluctuation testedMeanOffset testedBaseMean cachedEulerPoint
  simp only [smul_zero, add_zero]
  module

theorem memLp_testedSignalOffset (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (z x : E) :
    MemLp (testedSignalOffset prior s z) 2 (Channel.posterior prior (s + Real.log v) x) :=
  memLp_cachedSignal prior s (s + Real.log v) x (Channel.posteriorMean prior s z) 2

theorem integral_testedSignalOffset (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : 0 < v) (z x : E) :
    (∫ y, testedSignalOffset prior s z y ∂Channel.posterior prior (s + Real.log v) x) =
      testedMeanOffset prior s v z x := by
  have hi : Integrable (baseSignalFluctuation prior s x 0 v) (Channel.posterior prior (s + Real.log v) x) := by
    simpa only [cachedEulerPoint, smul_zero, add_zero] using
      (memLp_baseSignalFluctuation prior s x 0 v 2).integrable (by norm_num)
  have hzero : (∫ y, baseSignalFluctuation prior s x 0 v y
      ∂Channel.posterior prior (s + Real.log v) x) = 0 := by
    simpa only [cachedEulerPoint, smul_zero, add_zero] using integral_baseSignalFluctuation prior s x 0 hv
  simp_rw [testedSignalOffset_eq_centered_add prior s v z x]
  rw [integral_add hi (integrable_const _), hzero]
  simp

/-- Exact centering and rank-one decomposition of the actual cached-signal moment. -/
theorem testedSecondMomentMatrix_eq_secondMomentMatrix (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : 0 < v) (z x : E) :
    testedSecondMomentMatrix prior s v z x =
      Posterior.secondMomentMatrix (μ := Channel.posterior prior (s + Real.log v) x) (testedSignalOffset prior s z) := by
  let ν := Channel.posterior prior (s + Real.log v) x
  let V := testedSignalOffset prior s z
  let ζ := testedMeanOffset prior s v z x
  have hV := memLp_testedSignalOffset prior s v z x
  have hi (i : ι) : Integrable (fun y => V y i) ν := by
    simpa only [EuclideanSpace.basisFun_inner] using
      ((hV.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)).integrable (by norm_num))
  have hij (i j : ι) : Integrable (fun y => V y i * V y j) ν := by
    have hp :=
      (hV.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)).integrable_mul
        (hV.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ j))
    change Integrable (fun y => ⟪EuclideanSpace.basisFun ι ℝ i, V y⟫ *
      ⟪EuclideanSpace.basisFun ι ℝ j, V y⟫) ν at hp
    simpa only [EuclideanSpace.basisFun_inner] using hp
  have hmean : Posterior.realCoordinateMean ν V = ζ := by
    ext i
    change (∫ y, V y i ∂ν) = ζ i
    have he := congrArg (fun t : E => t i) (integral_testedSignalOffset prior s v hv z x)
    have hint := integral_inner (𝕜 := ℝ) (hV.integrable (by norm_num)) (EuclideanSpace.basisFun ι ℝ i)
    have hint' : (∫ y, V y i ∂ν) = (∫ y, V y ∂ν) i := by
      simpa only [EuclideanSpace.basisFun_inner] using hint
    exact hint'.trans he
  have hcenter : Posterior.realCenteredSecondMoment ν V = testedBaseCovariance prior s v x := by
    unfold Posterior.realCenteredSecondMoment
    rw [hmean, testedBaseCovariance_eq_zeroCache prior s v hv]
    unfold mixedTimeCovarianceMatrix
    simp only [cachedEulerPoint, smul_zero, add_zero]
    change Posterior.secondMomentMatrix (μ := ν) (fun y => V y - ζ) =
      Posterior.secondMomentMatrix (μ := ν) (baseSignalFluctuation prior s x 0 v)
    congr 1
    funext y
    dsimp [V, ζ]
    rw [testedSignalOffset_eq_centered_add prior s v z x, add_sub_cancel_right]
  have h := Posterior.realCenteredSecondMoment_eq_sub_rank_one (μ := ν) V hi hij
  rw [hmean, hcenter] at h
  ext i j
  have he := congrArg (fun M => M i j) h
  change testedBaseCovariance prior s v x i j + ζ i * ζ j = _
  change testedBaseCovariance prior s v x i j = Posterior.secondMomentMatrix (μ := ν) V i j - ζ i * ζ j at he
  linarith

theorem trace_testedSecondMomentMatrix (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (z x : E) :
    Matrix.trace (testedSecondMomentMatrix prior s v z x) =
      Matrix.trace (testedBaseCovariance prior s v x) + ‖testedMeanOffset prior s v z x‖ ^ 2 := by
  unfold testedSecondMomentMatrix
  rw [Matrix.trace_add]
  congr 1
  change (∑ i, testedMeanOffset prior s v z x i * testedMeanOffset prior s v z x i) = _
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [pow_two]

/-- Actual posterior quadratic integral, with no supplied moment decomposition. -/
theorem trace_testedSecondMomentMatrix_eq_integral (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : 0 < v) (z x : E) :
    Matrix.trace (testedSecondMomentMatrix prior s v z x) =
      ∫ y, ‖testedSignalOffset prior s z y‖ ^ 2 ∂Channel.posterior prior (s + Real.log v) x := by
  rw [testedSecondMomentMatrix_eq_secondMomentMatrix prior s v hv]
  have hV := memLp_testedSignalOffset prior s v z x
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum]
  · change (∑ i, ∫ y, testedSignalOffset prior s z y i * testedSignalOffset prior s z y i
        ∂Channel.posterior prior (s + Real.log v) x) = _
    simp only [pow_two]
  · intro i _
    have hp :=
      (hV.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)).integrable_mul
        (hV.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i))
    change Integrable (fun y => ⟪EuclideanSpace.basisFun ι ℝ i, testedSignalOffset prior s z y⟫ *
      ⟪EuclideanSpace.basisFun ι ℝ i, testedSignalOffset prior s z y⟫) _ at hp
    simpa only [pow_two, EuclideanSpace.basisFun_inner] using hp

theorem testedMeanOffset_at_euler (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (z : E) :
    testedMeanOffset prior s v z (cachedEulerPoint z (Channel.posteriorMean prior s z) v) =
      mixedTimeMeanOffset prior s z (Channel.posteriorMean prior s z) v := rfl

theorem testedBaseCovariance_at_euler (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : 0 < v) (z : E) :
    testedBaseCovariance prior s v (cachedEulerPoint z (Channel.posteriorMean prior s z) v) =
      mixedTimeCovarianceMatrix prior s z (Channel.posteriorMean prior s z) v :=
  (mixedTimeCovarianceMatrix_eq_scaled prior s z (Channel.posteriorMean prior s z) hv).symm

end SqrtDiffusion.Tests
