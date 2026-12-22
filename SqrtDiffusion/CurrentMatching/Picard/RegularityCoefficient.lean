import SqrtDiffusion.CurrentUpper.PredictorCalibration
import SqrtDiffusion.CurrentMatching.Picard.VelocityCaps

/-! One common complex-velocity constant also gives the manuscript form
of the already installed regularity coefficient. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath

theorem sourceCovarianceCoefficient_value : sourceCovarianceCoefficient=44064 := by
  norm_num [sourceCovarianceCoefficient,velCoeff]

theorem complexVelocityConstant_le_source : complexVelocityConstant≤sourceCovarianceCoefficient := by
  rw [sourceCovarianceCoefficient_value]
  norm_num [complexVelocityConstant]

/-- The additional maximum in the previous regularity construction is
redundant at the same Cv; no analytic or mesh constant is enlarged. -/
theorem sourceRegularityCoefficient_eq {amp : ℝ} (hamp : 0≤amp) :
    sourceRegularityCoefficient amp=
      max ((2+amp*paperFixedSpacing)/(1/48:ℝ)) (2*sourceCovarianceCoefficient) := by
  unfold sourceRegularityCoefficient
  apply max_eq_right
  have hA:=le_max_left ((2+amp*paperFixedSpacing)/(1/48:ℝ)) (2*sourceCovarianceCoefficient)
  have hB:=le_max_right ((2+amp*paperFixedSpacing)/(1/48:ℝ)) (2*sourceCovarianceCoefficient)
  have hId : (2+amp*paperFixedSpacing)/(1/48:ℝ)=96+388800000*amp := by norm_num [paperFixedSpacing]; ring
  rw [hId] at hA hB ⊢
  nlinarith

end SqrtDiffusion.CurrentMatching.Picard
