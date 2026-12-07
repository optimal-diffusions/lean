import SqrtDiffusion.Posterior.ChannelPosteriorKL
import SqrtDiffusion.Probability.Jeffreys
import SqrtDiffusion.Oracle.ApproximateEstimates
import SqrtDiffusion.Tests.TolerantDecision

/-! # Actual equal-time Jeffreys divergence and estimate statistic

Finiteness precedes the real identity. Returned estimates keep their actual
computed anchors and raw-field rescalings. Decision results are conditional
on the explicit estimate-error and tolerance margins.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Both actual equal-time posterior KL terms are finite without prior moments. -/
theorem jeffreys_equalTime_ne_top (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x y : E) : jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u y) ≠ ∞ :=
  (jeffreysDiv_ne_top_iff _ _).mpr
    ⟨Posterior.klDiv_posterior_pair_ne_top prior u u x y,
      Posterior.klDiv_posterior_pair_ne_top prior u u y x⟩

/-- Actual equal-time Jeffreys identity, after proving finite divergence and genuine integrals. -/
theorem toReal_jeffreys_equalTime (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x y : E) :
    (jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u y)).toReal =
      ⟪x - y, Channel.posteriorMean prior u x - Channel.posteriorMean prior u y⟫ := by
  let A := Real.log (∫ z, Real.exp ⟪y - x, Channel.posteriorFluctuation prior u x z⟫
    ∂Channel.posterior prior u x)
  have hllr : llr (Channel.posterior prior u x) (Channel.posterior prior u y) =ᵐ[
      Channel.posterior prior u x] fun z => -⟪y - x, Channel.posteriorFluctuation prior u x z⟫ + A := by
    have h := Posterior.llr_posterior_pair prior u u x y
    simpa only [sub_self, Real.exp_zero, sub_zero, sub_self, zero_smul, one_smul, add_zero,
      one_pow, zero_mul, zero_div, Posterior.channelPosteriorPairDisplacement,
      Posterior.channelEulerTiltExponent, Posterior.channelEulerExponent, zero_add, A] using h
  have hllrQ := (Posterior.posterior_pair_absolutelyContinuous prior u u y x).ae_eq hllr
  have hInt (w : E) :
      (∫ z, -⟪y - x, Channel.posteriorFluctuation prior u x z⟫ + A
        ∂Channel.posterior prior u w) =
      -⟪y - x, Channel.posteriorMean prior u w - Channel.posteriorMean prior u x⟫ + A := by
    have hi : Integrable (Channel.posteriorFluctuation prior u x) (Channel.posterior prior u w) :=
      (((Channel.memLp_posterior_nat prior u w 2).const_smul (Real.exp u)).sub
        (memLp_const _)).integrable (by norm_num)
    rw [integral_add (f := fun z => -⟪y - x, Channel.posteriorFluctuation prior u x z⟫)
      (g := fun _ => A) (hi.const_inner (𝕜 := ℝ) (y - x) |>.neg) (integrable_const _), integral_neg,
      integral_inner hi, Posterior.integral_posteriorFluctuation_other prior u u w x]
    simp only [sub_self, Real.exp_zero, one_smul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [toReal_jeffreysDiv_eq_integral_llr_sub _ _ (jeffreys_equalTime_ne_top prior u x y),
    integral_congr_ae hllr, integral_congr_ae hllrQ, hInt, hInt]
  simp only [sub_self, inner_zero_right, neg_zero, zero_add]
  simp only [inner_sub_left, inner_sub_right]
  ring

/-- Statistic built from the two returned posterior mean estimates. -/
def equalTimeEstimateStatistic (x y mx my : E) : ℝ := ⟪x - y, mx - my⟫

/-- Pointwise estimate perturbation with the actual finite tested divergence. -/
theorem equalTimeEstimateStatistic_error_le (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x y mx my : E) :
    |equalTimeEstimateStatistic x y mx my -
      (jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u y)).toReal| ≤
      ‖x - y‖ * (‖mx - Channel.posteriorMean prior u x‖ + ‖my - Channel.posteriorMean prior u y‖) := by
  rw [toReal_jeffreys_equalTime]
  have heq : equalTimeEstimateStatistic x y mx my -
      ⟪x - y, Channel.posteriorMean prior u x - Channel.posteriorMean prior u y⟫ =
      ⟪x - y, (mx - Channel.posteriorMean prior u x) - (my - Channel.posteriorMean prior u y)⟫ := by
    unfold equalTimeEstimateStatistic
    simp only [inner_sub_right]
    ring
  rw [heq]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))

/-- The actual coarse returned estimates at the two tested points. -/
def coarseEqualTimeStatistic (field : ℝ → E → E) (u a : ℝ) (x y : E)
    (gx gy : E × E) : ℝ :=
  equalTimeEstimateStatistic x y (Oracle.coarseEstimate field u a x gx.1 gx.2)
    (Oracle.coarseEstimate field u a y gy.1 gy.2)

/-- The actual fine returned estimates use the anchor evaluation. -/
def fineEqualTimeStatistic (field : ℝ → E → E) (u a : ℝ) (x y : E) (gx gy : E) : ℝ :=
  equalTimeEstimateStatistic x y (Oracle.anchorEstimate field u a x gx) (Oracle.anchorEstimate field u a y gy)

/-- Coarse estimate errors retain the inverse scale on the raw later-query score errors. -/
theorem coarseEqualTimeStatistic_error_le (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x y : E) (gx gy : E × E) :
    |coarseEqualTimeStatistic field u a x y gx gy -
      (jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u y)).toReal| ≤
      ‖x - y‖ *
        (‖Oracle.exactEstimateAtAnchor prior u a x (Oracle.anchorEstimate field u a x gx.1) gx.2 -
          Channel.posteriorMean prior u x‖ +
        ‖Oracle.exactEstimateAtAnchor prior u a y (Oracle.anchorEstimate field u a y gy.1) gy.2 -
          Channel.posteriorMean prior u y‖ +
        (Oracle.queryScale a)⁻¹ * (Oracle.estimateScoreError prior field u a x gx.1 gx.2 +
          Oracle.estimateScoreError prior field u a y gy.1 gy.2)) := by
  have h := equalTimeEstimateStatistic_error_le prior u x y
    (Oracle.coarseEstimate field u a x gx.1 gx.2) (Oracle.coarseEstimate field u a y gy.1 gy.2)
  apply h.trans
  have hx := Oracle.norm_coarseEstimate_error_le prior field u a ha x gx.1 gx.2
  have hy := Oracle.norm_coarseEstimate_error_le prior field u a ha y gy.1 gy.2
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  linarith

/-- Fine estimate errors retain the scale on the raw earlier-query score errors. -/
theorem fineEqualTimeStatistic_error_le (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x y gx gy : E) :
    |fineEqualTimeStatistic field u a x y gx gy -
      (jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u y)).toReal| ≤
      ‖x - y‖ *
        (‖Oracle.anchorEstimate (Channel.posteriorMean prior) u a x gx - Channel.posteriorMean prior u x‖ +
        ‖Oracle.anchorEstimate (Channel.posteriorMean prior) u a y gy - Channel.posteriorMean prior u y‖ +
        Oracle.queryScale a * (Oracle.anchorScoreError prior field u a x gx +
          Oracle.anchorScoreError prior field u a y gy)) := by
  have h := equalTimeEstimateStatistic_error_le prior u x y
    (Oracle.anchorEstimate field u a x gx) (Oracle.anchorEstimate field u a y gy)
  apply h.trans
  have hx := Oracle.norm_anchorEstimate_error_le prior field u a ha x gx
  have hy := Oracle.norm_anchorEstimate_error_le prior field u a ha y gy
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  linarith

/-- Prescribed estimate errors and an explicit geometric margin imply statistic accuracy. -/
theorem equalTimeEstimateStatistic_error_le_of_bounds (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x y mx my : E) (Ex Ey θ ℓ : ℝ)
    (hx : ‖mx - Channel.posteriorMean prior u x‖ ≤ Ex)
    (hy : ‖my - Channel.posteriorMean prior u y‖ ≤ Ey)
    (hmargin : ‖x - y‖ * (Ex + Ey) ≤ θ * ℓ) :
    |equalTimeEstimateStatistic x y mx my -
      (jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u y)).toReal| ≤ θ * ℓ :=
  (equalTimeEstimateStatistic_error_le prior u x y mx my).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hx hy) (norm_nonneg _)).trans hmargin)

/-- Conditional tolerant decisions; the nonnegative tolerance guard is explicit. -/
theorem equalTimeEstimateStatistic_soundness_completeness (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x y mx my : E) (Ex Ey θ ℓ κ c : ℝ) (hℓ : 0 ≤ ℓ)
    (hx : ‖mx - Channel.posteriorMean prior u x‖ ≤ Ex)
    (hy : ‖my - Channel.posteriorMean prior u y‖ ≤ Ey)
    (hmargin : ‖x - y‖ * (Ex + Ey) ≤ θ * ℓ) (hc : c + θ ≤ κ) :
    (equalTimeEstimateStatistic x y mx my ≤ κ * ℓ →
      (jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u y)).toReal ≤ (κ + θ) * ℓ) ∧
    ((jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u y)).toReal ≤ c * ℓ →
      equalTimeEstimateStatistic x y mx my ≤ κ * ℓ) := by
  apply soundness_completeness_of_error _ _ κ ℓ c (κ + θ) (θ * ℓ)
    (equalTimeEstimateStatistic_error_le_of_bounds prior u x y mx my Ex Ey θ ℓ hx hy hmargin)
  · ring_nf
    exact le_rfl
  · nlinarith [mul_le_mul_of_nonneg_right hc hℓ]

end SqrtDiffusion.Tests
