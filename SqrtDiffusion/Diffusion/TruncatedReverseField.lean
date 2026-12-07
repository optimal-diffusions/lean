import SqrtDiffusion.Diffusion.CoordinateClamp
import SqrtDiffusion.Diffusion.ForcingPath
import SqrtDiffusion.Diffusion.ReverseDriftGrowth
import SqrtDiffusion.Diffusion.ReverseDriftLocalLipschitz

/-! # Actual bounded reverse field with a proof-only coordinate truncation -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set
open scoped ENNReal NNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

 omit [IsProbabilityMeasure prior] in
 theorem memLp_prior_of_nn_moment {D : ℝ}
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D) :
    MemLp id 2 prior := by
  exact (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
    (integrable_prior_norm_sq prior hm)

/-- The same actual growth constant is used for every truncation radius. -/
def reverseGrowthConstant (eta U D : ℝ) : ℝ :=
  (6+7*eta)*(signalGrowthRadius U D+1)

 theorem reverseGrowthConstant_pos {eta D : ℝ} (heta : 0 ≤ eta) (hD : 0 ≤ D) (U : ℝ) :
    0 < reverseGrowthConstant eta U D := by
  have hR := signalGrowthRadius_pos U hD
  unfold reverseGrowthConstant
  positivity

 def truncatedReverseField (eta : ℝ) {a b : ℝ} (hab : a ≤ b)
    (w : ForcingPath a b (EuclideanSpace ℝ ι)) (R : ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  reverseDrift prior eta t (coordinateClamp R y + forcingIncrement hab w t)

 theorem truncatedReverseField_continuous (hprior : MemLp id 2 prior)
    (eta : ℝ) {a b : ℝ} (hab : a ≤ b) (w : ForcingPath a b (EuclideanSpace ℝ ι))
    (R : ℝ) (y : EuclideanSpace ℝ ι) :
    Continuous (fun t => truncatedReverseField prior eta hab w R t y) := by
  exact (continuous_reverseDrift_joint prior hprior eta).comp
    (continuous_id.prodMk (continuous_const.add (forcingIncrement hab w).continuous))

 theorem truncatedReverseField_argument_bound {a b : ℝ} (hab : a ≤ b)
    (w : ForcingPath a b (EuclideanSpace ℝ ι)) {R : ℝ} (hR : 0 ≤ R)
    (t : ℝ) (y : EuclideanSpace ℝ ι) :
    ‖coordinateClamp R y + forcingIncrement hab w t‖ ≤
      Real.sqrt (Fintype.card ι)*R + 2*‖w‖ :=
  (norm_add_le _ _).trans (add_le_add (coordinateClamp_norm_bound hR y)
    (forcingIncrement_norm_le hab w t))

 theorem exists_truncatedReverseField_lipschitz (hprior : MemLp id 2 prior)
    (eta : ℝ) {a b : ℝ} (hab : a ≤ b) (w : ForcingPath a b (EuclideanSpace ℝ ι))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith K (truncatedReverseField prior eta hab w R t) := by
  obtain ⟨K, hK⟩ := exists_reverseDrift_uniform_lipschitz prior hprior eta a b
    (Real.sqrt (Fintype.card ι)*R + 2*‖w‖)
  refine ⟨K, fun t ht => ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have hy : coordinateClamp R y + forcingIncrement hab w t ∈
      Metric.closedBall 0 (Real.sqrt (Fintype.card ι)*R + 2*‖w‖) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      truncatedReverseField_argument_bound hab w hR t y
  have hz : coordinateClamp R z + forcingIncrement hab w t ∈
      Metric.closedBall 0 (Real.sqrt (Fintype.card ι)*R + 2*‖w‖) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      truncatedReverseField_argument_bound hab w hR t z
  have h := (hK t ht).dist_le_mul _ hy _ hz
  have hc := (coordinateClamp_lipschitz R).dist_le_mul y z
  simp only [NNReal.coe_one, one_mul] at hc
  exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_add_right] using hc) K.coe_nonneg)

 theorem truncatedReverseField_norm_le {D eta : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (heta : 0 ≤ eta) {a b : ℝ} (hab : a ≤ b)
    (w : ForcingPath a b (EuclideanSpace ℝ ι)) {R : ℝ} (hR : 0 ≤ R)
    {t : ℝ} (ht : t ≤ b) (y : EuclideanSpace ℝ ι) :
    ‖truncatedReverseField prior eta hab w R t y‖ ≤
      reverseGrowthConstant eta b D * (1 + Real.sqrt (Fintype.card ι)*R + 2*‖w‖) := by
  refine (reverseDrift_linear_growth prior hD hm heta b ht _).trans ?_
  change reverseGrowthConstant eta b D * (1 + ‖_‖) ≤ _
  have hC := (reverseGrowthConstant_pos heta hD b).le
  apply mul_le_mul_of_nonneg_left _ hC
  have h := truncatedReverseField_argument_bound hab w hR t y
  linarith

 theorem truncatedReverseField_linear_growth {D eta : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (heta : 0 ≤ eta) {a b : ℝ} (hab : a ≤ b)
    (w : ForcingPath a b (EuclideanSpace ℝ ι)) {R : ℝ} (hR : 0 ≤ R)
    {t : ℝ} (ht : t ≤ b) (y : EuclideanSpace ℝ ι) :
    ‖truncatedReverseField prior eta hab w R t y‖ ≤
      reverseGrowthConstant eta b D * ‖y‖ + reverseGrowthConstant eta b D * (1+2*‖w‖) := by
  have hC := (reverseGrowthConstant_pos heta hD b).le
  refine (reverseDrift_linear_growth prior hD hm heta b ht _).trans ?_
  change reverseGrowthConstant eta b D * (1 + ‖_‖) ≤ _
  have harg := (norm_add_le (coordinateClamp R y) (forcingIncrement hab w t)).trans
    (add_le_add (coordinateClamp_norm_le hR y) (forcingIncrement_norm_le hab w t))
  nlinarith

end SqrtDiffusion.Diffusion
