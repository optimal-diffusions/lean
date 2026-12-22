import SqrtDiffusion.CurrentMatching.Constants.Closeout
import SqrtDiffusion.CurrentUpper.SourcePartitionCount

/-! The history/local numerical root and the timeout numerical root share
one final reserve. In particular their sum, rather than each root separately,
is at most epsilon/4. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding.SinglePath
open MeasureTheory

theorem source_count_coefficient_le_grid (S : SourceProbabilityCalibration) :
    sourceCountFailureCoefficient S.source≤sourceGridCoefficient S := by
  have hσ := S.source.source.tuning.sigmaScale_pos
  have hNode := sourceSiteNodeCoefficient_pos S
  have hNodes := sourceNodesConstant_pos
  have hTerm : 0≤sourceNodesConstant*sourceSiteNodeCoefficient S*(48:ℝ)^3 := by positivity
  have hNum : sourceSiteNumericalCoefficient S≤sourceSiteCoefficient S := le_max_left _ _
  have hA : 52≤sourceSiteCoefficient S := by
    unfold sourceSiteNumericalCoefficient at hNum
    linarith only [hNum,hTerm]
  have hF : 0≤1+1/S.source.source.tuning.sigmaScale := by positivity
  have hExp := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
    (show 0≤36*(1+1/S.source.source.tuning.sigmaScale) by positivity)
  have hA' := mul_le_mul_of_nonneg_right hA
    (show 0≤3*(2+1/S.source.source.tuning.sigmaScale) by positivity)
  unfold sourceCountFailureCoefficient sourceGridCoefficient
  change 6*(1+1/S.source.source.tuning.sigmaScale)*(2+6*(Real.exp 1+1))≤_
  nlinarith only [hExp,hA',hF]

theorem exists_simultaneousCalibration : Nonempty (FinalCalibration 4) := by
  obtain ⟨S,_⟩ := exists_finalCalibration_above 4 (by norm_num) (fun _ => 0)
  exact ⟨S⟩

variable {d : ℕ} {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]

theorem FinalCalibration.source_combined_numerical (S : FinalCalibration 4)
    (P : SourceSiteProblem S.common.source.source d prior) :
    let ell := P.parameters.ell d
    let gridNum := sourceGridCoefficient S.common.source.source*ell^3*P.config.D*Real.exp (-ell/1024)
    let countNum := sourceCountFailureCoefficient S.common.source.source.source*
      ell^3*P.config.D*Real.exp (-(4*ell))
    Real.sqrt (4*gridNum+2*(P.parameters.gridCount d:ℝ)*(2:ℝ)^(1-ell))+
      Real.sqrt (2*gridNum+2*countNum)≤P.epsilon/4 := by
  intro ell gridNum countNum
  let Q := gridNum+(P.parameters.gridCount d:ℝ)*(2:ℝ)^(-ell)
  have he : 0≤ell := zero_le_one.trans P.gridSetup.confidence
  have hD : 0≤P.config.D := zero_le_one.trans P.gridSetup.dimension
  have hGrid : 0≤sourceGridCoefficient S.common.source.source := by
    have hs := S.common.tuning.source.tuning.sigmaScale_pos
    have hA := (sourceSiteCoefficient_pos S.common.source.source).le
    unfold sourceGridCoefficient
    positivity
  have hExp : Real.exp (-(4*ell))≤Real.exp (-ell/1024) := Real.exp_le_exp.mpr (by linarith only [he])
  have hCountGrid : countNum≤gridNum := by
    have H := mul_le_mul (source_count_coefficient_le_grid S.common.source.source) hExp
      (Real.exp_nonneg _) hGrid
    have H' := mul_le_mul_of_nonneg_right H (show 0≤ell^3*P.config.D by positivity)
    dsimp only [countNum,gridNum]
    nlinarith only [H']
  have hQGrid : gridNum≤Q := by
    dsimp [Q]
    exact le_add_of_nonneg_right (by positivity)
  have hFirst : Real.sqrt (4*gridNum+2*(P.parameters.gridCount d:ℝ)*(2:ℝ)^(1-ell))=
      2*Real.sqrt Q := by
    have hPow : (2:ℝ)^(1-ell)=2*(2:ℝ)^(-ell) := by
      rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
    rw [hPow]
    have H : 4*gridNum+2*(P.parameters.gridCount d:ℝ)*(2*(2:ℝ)^(-ell))=4*Q := by dsimp [Q]; ring
    rw [H,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
      show Real.sqrt 4=(2:ℝ) by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]]
  have hSecond : Real.sqrt (2*gridNum+2*countNum)≤2*Real.sqrt Q := by
    have H := Real.sqrt_le_sqrt (show 2*gridNum+2*countNum≤4*Q by linarith only [hCountGrid,hQGrid])
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
      show Real.sqrt 4=(2:ℝ) by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]] at H
    exact H
  have H := S.source_numerical 4 P
  change 4*Real.sqrt Q≤P.epsilon/4 at H
  rw [hFirst]
  linarith only [H,hSecond]

/-- The final capped-readout receiver includes both the history/local root and
the timeout root. They consume one combined epsilon/4 numerical allowance. -/
theorem FinalCalibration.source_simultaneous_error_closeout (S : FinalCalibration 4)
    (P : SourceSiteProblem S.common.source.source d prior) (hsc : 0≤P.esc)
    {loss : ℝ}
    (hLoss : let ell := P.parameters.ell d
      let T := P.config.b-P.config.a
      let j := (P.parameters.scaleCount d:ℝ)+1
      let gridNum := sourceGridCoefficient S.common.source.source*ell^3*P.config.D*Real.exp (-ell/1024)
      let countNum := sourceCountFailureCoefficient S.common.source.source.source*
        ell^3*P.config.D*Real.exp (-(4*ell))
      loss≤P.epsilon/Real.sqrt 8+P.epsilon^2/Real.sqrt 8+
        Real.sqrt (4*gridNum+2*(P.parameters.gridCount d:ℝ)*(2:ℝ)^(1-ell))+
        Real.sqrt (2*gridNum+2*countNum)+
        3*Real.sqrt T*P.esc/Real.sqrt P.eta+
        4*Real.sqrt (sourceSiteCoefficient S.common.source.source*ell^4*P.esc^2/P.eta*(j*T))) :
    loss≤P.epsilon+(P.parameters.ell d)^3*P.esc/Real.sqrt P.eta := by
  have hN := S.source_combined_numerical P
  have hScore := source_score_loss S.common P hsc
  have hTriangle := accuracy_triangle_margin P.hepsilon.le P.hepsilon_one
  dsimp only at hLoss hN hScore
  linarith only [hLoss,hN,hScore,hTriangle]

end SqrtDiffusion.CurrentMatching.Constants
