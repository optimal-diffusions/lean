import SqrtDiffusion.CurrentUpper.CovariancePersistence

/-! The covariance-path field is jointly continuous; the common occupation
exception is a Borel event on the path itself. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.November SqrtDiffusion.Posterior
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

theorem continuous_pathCovarianceField {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {a b D : ℝ} (hab : a≤b)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D) :
    Continuous (fun p : ℝ×VectorPath a b (Fin d) => pathCovarianceAt prior hab p.1 p.2) := by
  have hx : Continuous (fun p : ℝ×VectorPath a b (Fin d) => forcingExtension hab p.2 p.1) := by
    change Continuous (fun p : ℝ×VectorPath a b (Fin d) => p.2 (projIcc a b hab p.1))
    exact continuous_snd.eval (continuous_projIcc.comp continuous_fst)
  have hp : Continuous (fun p : ℝ×VectorPath a b (Fin d) => (p.1,forcingExtension hab p.2 p.1)) :=
    continuous_fst.prodMk hx
  have h := (occupation_continuous_F prior (memLp_prior_of_nn_moment prior hm)).comp hp
  unfold pathCovarianceAt
  simp_rw [current_covarianceEnergy_eq]
  convert h using 1
  funext w
  rfl

theorem occupation_eq_pathCovarianceOccupation {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {a b : ℝ} (hab : a≤b) (w : VectorPath a b (Fin d)) :
    occupation a b (fun t w => pathCovarianceAt prior hab t w) w=pathCovarianceOccupation prior hab w := by
  unfold occupation pathCovarianceOccupation pathCovarianceAt
  rw [intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc]

end SqrtDiffusion.CurrentUpper
