import SqrtDiffusion.Posterior.ChannelEulerCovariance

/-! # Actual shared-cache geometry and fixed-signal posterior moments -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]

def cachedEulerPoint (z cache : EuclideanSpace ℝ ι) (v : ℝ) : EuclideanSpace ℝ ι := z + (v - 1) • cache

def cachedResidual (z cache : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := z - cache

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def mixedTimeMeanOffset (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v : ℝ) : EuclideanSpace ℝ ι :=
  v⁻¹ • Channel.posteriorMean prior (s + Real.log v) (cachedEulerPoint z cache v) - cache

def mixedTimeResidual (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v : ℝ) : EuclideanSpace ℝ ι :=
  cachedEulerPoint z cache v -
    Channel.posteriorMean prior (s + Real.log v) (cachedEulerPoint z cache v)

/-- The actual centered signal at the fixed starting scale exp(s). -/
def baseSignalFluctuation (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Real.exp s • x -
    v⁻¹ • Channel.posteriorMean prior (s + Real.log v) (cachedEulerPoint z cache v)

theorem cachedResidual_eq_mixedTime (s : ℝ) (z cache : EuclideanSpace ℝ ι) {v : ℝ} (hv : v ≠ 0) :
    cachedResidual z cache = mixedTimeResidual prior s z cache v +
      v • mixedTimeMeanOffset prior s z cache v := by
  unfold cachedResidual mixedTimeResidual mixedTimeMeanOffset cachedEulerPoint
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hv, one_smul]
  module

theorem baseSignalFluctuation_eq_inv_smul (s : ℝ) (z cache x : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) :
    baseSignalFluctuation prior s z cache v x =
      v⁻¹ • Channel.posteriorFluctuation prior (s + Real.log v)
        (cachedEulerPoint z cache v) x := by
  unfold baseSignalFluctuation Channel.posteriorFluctuation
  rw [smul_sub, smul_smul, Real.exp_add, Real.exp_log hv]
  have he : v⁻¹ * (Real.exp s * v) = Real.exp s := by field_simp
  rw [he]

theorem posteriorFluctuation_eq_smul_baseSignal (s : ℝ) (z cache x : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) :
    Channel.posteriorFluctuation prior (s + Real.log v) (cachedEulerPoint z cache v) x =
      v • baseSignalFluctuation prior s z cache v x := by
  rw [baseSignalFluctuation_eq_inv_smul prior s z cache x hv, smul_smul,
    mul_inv_cancel₀ hv.ne', one_smul]

theorem measurable_baseSignalFluctuation (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v : ℝ) :
    Measurable (baseSignalFluctuation prior s z cache v) := by
  unfold baseSignalFluctuation
  fun_prop

theorem memLp_baseSignalFluctuation (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v : ℝ) (n : ℕ) :
    MemLp (baseSignalFluctuation prior s z cache v) n
      (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) := by
  exact ((Channel.memLp_posterior_nat prior (s + Real.log v)
    (cachedEulerPoint z cache v) n).const_smul (Real.exp s)).sub (memLp_const _)

theorem integrable_norm_pow_baseSignalFluctuation (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v : ℝ)
    (n : ℕ) : Integrable (fun x => ‖baseSignalFluctuation prior s z cache v x‖ ^ n)
      (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) :=
  (memLp_baseSignalFluctuation prior s z cache v n).integrable_norm_pow'

theorem integral_baseSignalFluctuation (s : ℝ) (z cache : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) :
    (∫ x, baseSignalFluctuation prior s z cache v x
      ∂Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) = 0 := by
  simp_rw [baseSignalFluctuation_eq_inv_smul prior s z cache _ hv]
  rw [integral_smul, Channel.integral_posteriorFluctuation, smul_zero]

/-- Sigma_v is the covariance matrix of the actual centered fixed-scale signal. -/
def mixedTimeCovarianceMatrix (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v : ℝ) : Matrix ι ι ℝ :=
  Posterior.secondMomentMatrix
    (μ := Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v))
    (baseSignalFluctuation prior s z cache v)

theorem mixedTimeCovarianceMatrix_eq_scaled (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) :
    mixedTimeCovarianceMatrix prior s z cache v =
      (v⁻¹) ^ 2 • Posterior.channelCovarianceMatrix prior (s + Real.log v)
        (cachedEulerPoint z cache v) := by
  rw [Posterior.channelCovarianceMatrix_eq_secondMomentMatrix]
  ext i j
  unfold mixedTimeCovarianceMatrix Posterior.secondMomentMatrix
  simp_rw [baseSignalFluctuation_eq_inv_smul prior s z cache _ hv]
  simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
  have he (x : EuclideanSpace ℝ ι) :
      (v⁻¹ * Channel.posteriorFluctuation prior (s + Real.log v)
        (cachedEulerPoint z cache v) x i) *
      (v⁻¹ * Channel.posteriorFluctuation prior (s + Real.log v)
        (cachedEulerPoint z cache v) x j) =
      (v⁻¹)^2 * (Channel.posteriorFluctuation prior (s + Real.log v)
        (cachedEulerPoint z cache v) x i *
      Channel.posteriorFluctuation prior (s + Real.log v)
        (cachedEulerPoint z cache v) x j) := by ring
  simp_rw [he]
  exact integral_const_mul _ _

end SqrtDiffusion.Tests
