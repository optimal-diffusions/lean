import SqrtDiffusion.Channel.PosteriorCentering
import SqrtDiffusion.Channel.ExponentialMeanBound
import SqrtDiffusion.Channel.IntegratedEnergy
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma integrable_joint_posteriorTheta (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    Integrable (fun p : E × E => posteriorTheta μ u p.1 p.2) (jointLaw μ u) := by
  apply integrable_of_integrable_exp_div (jointLaw μ u) _ (measurable_posteriorTheta_fixed μ u)
    (fun p => posteriorTheta_nonneg μ u p.1 p.2) (by norm_num : (0:ℝ)<32)
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using (joint_theta_exp_integrable_and_bound μ u).1
lemma integral_joint_posteriorTheta_le_intrinsic (μ : Measure E) [IsProbabilityMeasure μ]
    {u δ : ℝ} (hδ : 0 < δ) (hu : u ≤ -Real.log δ/2) :
    (∫ p : E × E, posteriorTheta μ u p.1 p.2 ∂jointLaw μ u) ≤
      512*intrinsicDimension (Fintype.card ι) δ μ.support := by
  have he : Integrable (fun p : E × E => Real.exp (posteriorTheta μ u p.1 p.2/32)) (jointLaw μ u) := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using (joint_theta_exp_integrable_and_bound μ u).1
  have hb : (∫ p : E × E, Real.exp (posteriorTheta μ u p.1 p.2/32) ∂jointLaw μ u) ≤
      Real.exp (16*intrinsicDimension (Fintype.card ι) δ μ.support) := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using joint_theta_exp_le_intrinsic μ hδ hu
  have h := integral_le_of_exp_integral_le (jointLaw μ u) _ (measurable_posteriorTheta_fixed μ u)
    (fun p => posteriorTheta_nonneg μ u p.1 p.2) (by norm_num : (0:ℝ)<32) he hb
  linarith
lemma averagedCovarianceTrace_le_intrinsic (μ : Measure E) [IsProbabilityMeasure μ]
    {u δ : ℝ} (hδ : 0 < δ) (hu : u ≤ -Real.log δ/2) :
    averagedCovarianceTrace μ u ≤ 512*intrinsicDimension (Fintype.card ι) δ μ.support := by
  have hi := integrable_joint_fluctuation_moment μ u 2
  have hm := integral_mono hi (integrable_joint_posteriorTheta μ u) (fun p =>
    show ‖posteriorFluctuation μ u p.1 p.2‖^2 ≤ posteriorTheta μ u p.1 p.2 from
      le_add_of_nonneg_right (abs_nonneg _))
  have he : (∫ p : E × E, ‖posteriorFluctuation μ u p.1 p.2‖^2 ∂jointLaw μ u) =
      averagedCovarianceTrace μ u := by
    rw [← posterior_disintegration] at hi ⊢
    rw [Measure.integral_compProd hi]
    simp only [integral_posteriorFluctuation_norm_sq, averagedCovarianceTrace]
  rw [he] at hm
  exact hm.trans (integral_joint_posteriorTheta_le_intrinsic μ hδ hu)
lemma integral_averaged_totalEnergy_le_intrinsic (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {a b δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b) (hb : b ≤ -Real.log δ/2) :
    (∫ u in a..b, averagedCovarianceEnergy μ u + averagedFisherInformation μ u) ≤
      (512*intrinsicDimension (Fintype.card ι) δ μ.support)*(3*(b-a)+1) := by
  exact integral_averaged_totalEnergy_le_of_trace_bound μ hμ hab
    (fun u hu => averagedCovarianceTrace_le_intrinsic μ hδ (hu.2.trans hb))
end SqrtDiffusion.Channel
