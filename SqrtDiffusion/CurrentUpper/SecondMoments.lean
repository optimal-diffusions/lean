import SqrtDiffusion.Posterior.WeightedSecondMomentLogConvex

/-! Current `lem:tilt2`. The exponential moment is a genuine finite
nonnegative expectation; integrability is derived before using Bochner
integrals. The complex comparison is independent of the tilt assumptions. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory SqrtDiffusion.Posterior
open scoped ENNReal
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

def smallTiltGrowthConstant (c C : ℝ) : ℝ :=
  weightedSecondMomentGrowthConstant c * (max 1 C + 1)

/-- The source constant depends only on the two exponential-moment constants. -/
theorem smallTiltGrowthConstant_pos {c C : ℝ} (hc : 0 < c) :
    0 < smallTiltGrowthConstant c C := by
  have hl : 0 ≤ Real.log (max 1 (2/c)) := Real.log_nonneg (le_max_left _ _)
  have hm : 1 ≤ max 1 C := le_max_left _ _
  unfold smallTiltGrowthConstant weightedSecondMomentGrowthConstant
  positivity

/-- The small-real-tilt conclusion of current `lem:tilt2`, at the original
Frobenius scale L. The bound holds for arbitrary probability measures. -/
theorem second_moments_under_small_tilt (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Θ : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hΘ : Measurable Θ) (hU : Measurable U) (hUΘ : ∀ x, ‖U x‖^2 ≤ Θ x)
    {c C K L a : ℝ} (hc : 0 < c) (_hC : 0 < C) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (ha0 : 0 ≤ a) (ha : a ≤ c/2)
    (hexp : (∫⁻ x, ENNReal.ofReal (Real.exp (c*Θ x)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (C*K)))
    (hinit : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => Real.exp (a*Θ x)) U)) ≤
      L*Real.exp (smallTiltGrowthConstant c C*a*K) := by
  have he : Integrable (fun x => Real.exp (c*Θ x)) μ := by
    refine ⟨(hΘ.const_mul c).exp.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (Real.exp_pos _).le)).2
      (hexp.trans_lt ENNReal.ofReal_lt_top)
  have hb : (∫ x, Real.exp (c*Θ x) ∂μ) ≤ Real.exp (C*K) := by
    rw [← ofReal_integral_eq_lintegral_ofReal he (.of_forall fun _ => (Real.exp_pos _).le)] at hexp
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).1 hexp
  let K' := max 1 C*K
  have hK' : 1 ≤ K' := by
    have hh := mul_le_mul_of_nonneg_right (le_max_left 1 C) (by linarith : 0 ≤ K)
    dsimp [K']
    linarith
  have hbudget : (∫ x, Real.exp (c*Θ x) ∂μ) ≤ Real.exp K' :=
    hb.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by linarith)))
  have hraw := weighted_second_moment_log_bound Θ U hΘ hU hUΘ hc hK'
    (zero_lt_one.trans_le hL) ha0 ha he hbudget hinit
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [max_eq_left (neg_nonpos.2 hlog), add_zero] at hraw
  have hg : 0 ≤ weightedSecondMomentGrowthConstant c := by
    unfold weightedSecondMomentGrowthConstant
    have hl : 0 ≤ Real.log (max 1 (2/c)) := Real.log_nonneg (le_max_left _ _)
    positivity
  have hb' : K'+1 ≤ (max 1 C+1)*K := by dsimp [K']; nlinarith
  have hpow : weightedSecondMomentGrowthConstant c*a*(K'+1) ≤
      smallTiltGrowthConstant c C*a*K := by
    have hh := mul_le_mul_of_nonneg_left hb' (mul_nonneg hg ha0)
    simpa only [smallTiltGrowthConstant, mul_assoc, mul_left_comm, mul_comm] using hh
  exact hraw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hpow) (by linarith))

/-- The independent complex comparison `eq:abs` of current `lem:tilt2`.
The integrability assumptions state precisely that the ordinary weighted
matrix expectations exist; no smallness, positivity of a tilt, or probability
normalization is used. -/
theorem complex_second_moment_le_absolute_weight (μ : Measure Ω)
    (z : Ω → ℂ) (U : Ω → EuclideanSpace ℝ ι)
    (hz : Measurable z) (hU : Measurable U)
    (habs : ∀ i j, Integrable (fun x => ‖z x‖*(U x i*U x j)) μ) :
    complexFrobeniusNorm (complexSecondMoment μ z U) ≤
      Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => ‖z x‖) U)) := by
  exact complexFrobeniusNorm_le_absolute_weighted z U hz
    (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hU) habs

end SqrtDiffusion.CurrentUpper
