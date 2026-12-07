import SqrtDiffusion.Predictor.NovemberCausalGaussianTransfer
import SqrtDiffusion.Posterior.ChannelComplexTilt
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The source centered posterior moment gives the actual trace budget used
by the Gaussian dominance theorem, with logarithmic rather than exponential
dependence on the moment exponent. -/

open MeasureTheory Set SqrtDiffusion.Posterior
open scoped ENNReal BigOperators
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Oracle

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem posteriorTrace_eq_centered_secondMoment (u : ℝ) (x : E) :
    Matrix.trace (channelCovarianceMatrix prior u x) =
      ∫ y, ‖Channel.posteriorFluctuation prior u x y‖^2 ∂Channel.posterior prior u x := by
  let U := Channel.posteriorFluctuation prior u x
  let ν := Channel.posterior prior u x
  rw [channelCovarianceMatrix_eq_secondMomentMatrix]
  unfold Matrix.trace Matrix.diag
  change ∑ i, (∫ y, U y i * U y i ∂ν) = _
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [] with y
    change ∑ i, U y i * U y i = ‖U y‖^2
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [pow_two]
  · intro i _
    have hU : MemLp U 2 ν := Channel.memLp_posteriorFluctuation prior u x 2
    have hu :=
      (hU.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)).integrable_mul
        (hU.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i))
    change Integrable (fun y => inner ℝ (EuclideanSpace.basisFun ι ℝ i) (U y) *
      inner ℝ (EuclideanSpace.basisFun ι ℝ i) (U y)) ν at hu
    simpa only [EuclideanSpace.basisFun_inner] using hu

theorem radial_exp_moment_of_source (u c K : ℝ) (hc : 0 ≤ c) (x : E)
    (he : Integrable (fun y => Real.exp (c * channelComplexTiltStatistic prior u x y))
      (Channel.posterior prior u x))
    (hK : (∫ y, Real.exp (c * channelComplexTiltStatistic prior u x y)
      ∂Channel.posterior prior u x) ≤ Real.exp K) :
    Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖^2))
      (Channel.posterior prior u x) ∧
    (∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖^2)
      ∂Channel.posterior prior u x) ≤ Real.exp K := by
  have ht (y) : Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖^2) ≤
      Real.exp (c * channelComplexTiltStatistic prior u x y) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hc
    unfold channelComplexTiltStatistic eulerTiltStatistic
    linarith [abs_nonneg (inner ℝ (x - Channel.posteriorMean prior u x)
      (Channel.posteriorFluctuation prior u x y))]
  have hi : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖^2))
      (Channel.posterior prior u x) :=
    he.mono' (by unfold Channel.posteriorFluctuation; fun_prop)
      (.of_forall fun y => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact ht y)
  exact ⟨hi, (integral_mono hi he ht).trans hK⟩

theorem posteriorTrace_le_of_radial_exp (u c K : ℝ) (hc : 0 < c) (x : E)
    (he : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖^2))
      (Channel.posterior prior u x))
    (hK : (∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖^2)
      ∂Channel.posterior prior u x) ≤ Real.exp K) :
    Matrix.trace (channelCovarianceMatrix prior u x) ≤ K/c := by
  let f := fun y => c * ‖Channel.posteriorFluctuation prior u x y‖^2
  have hf : Integrable f (Channel.posterior prior u x) :=
    (Channel.memLp_posteriorFluctuation prior u x 2).integrable_norm_pow'.const_mul c
  have hj := convexOn_exp.map_integral_le (f := f) Real.continuous_exp.continuousOn
    isClosed_univ (Filter.Eventually.of_forall (fun _ => mem_univ _)) hf he
  have hz := Real.exp_le_exp.mp (hj.trans hK)
  rw [show (∫ y, f y ∂Channel.posterior prior u x) =
      c * ∫ y, ‖Channel.posteriorFluctuation prior u x y‖^2 ∂Channel.posterior prior u x from
      integral_const_mul _ _] at hz
  rw [posteriorTrace_eq_centered_secondMoment, le_div_iff₀ hc]
  simpa [mul_comm] using hz

/-- Separate pre-draw displacement and anchor margins give a squared shift
on the log-order scale p; p is not the posterior Frobenius scale. -/
theorem query_shift_of_log_margins (a p : ℝ) (ha : 0 < a) (hp : 0 < p)
    (Δ β m : E) (P A : ℝ)
    (hΔ : p*(‖Δ‖^2/a) ≤ P) (hβ : p*(a*‖β-m‖^2) ≤ A) :
    ‖queryComparisonShift a Δ β m‖^2 ≤ (2*(P+A))/p := by
  apply (le_div_iff₀ hp).mpr
  have h := mul_le_mul_of_nonneg_right (query_shift_from_separate_margins a ha Δ β m) hp.le
  linarith only [h, hΔ, hβ]

end SqrtDiffusion.Predictor.NovemberCausal
