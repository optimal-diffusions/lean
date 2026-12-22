import SqrtDiffusion.CurrentMatching.Constants.FinalCalibration
import SqrtDiffusion.CurrentMatching.Constants.Grid
import SqrtDiffusion.CurrentMatching.Constants.InstalledPicard

/-! Final numerical and score arithmetic at one installed table. The sampler
comparison supplies the distance decomposition; no uncapped law is used here. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open MeasureTheory

theorem exists_sourceFinalCalibration : Nonempty (FinalCalibration 2) := by
  obtain ⟨S,_⟩ := exists_finalCalibration_above 2 (by norm_num) (fun _ => 0)
  exact ⟨S⟩

theorem accuracy_triangle_margin {ε : ℝ} (hε : 0≤ε) (hε1 : ε≤1) :
    ε/Real.sqrt 8+ε^2/Real.sqrt 8+ε/4≤ε := by
  have hroot : (8/3:ℝ)≤Real.sqrt 8 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hroot0 : 0<Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hFirst : ε/Real.sqrt 8≤3*ε/8 := by
    apply (div_le_iff₀ hroot0).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hroot hε]
  have hSecond : ε^2/Real.sqrt 8≤ε/Real.sqrt 8 := div_le_div_of_nonneg_right
    (by nlinarith only [mul_le_mul_of_nonneg_left hε1 hε]) hroot0.le
  linarith only [hFirst,hSecond]

variable {d : ℕ} {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]

/-- The exact numerical profile supplied by the local Q/B comparison and the
simultaneous exceptional set is absorbed by this same fixed calibration. -/
theorem FinalCalibration.source_numerical_four (S : FinalCalibration 2)
    (P : SourceSiteProblem S.common.source.source d prior) :
    let ell := P.parameters.ell d
    Real.sqrt (4*sourceGridCoefficient S.common.source.source*ell^3*P.config.D*
        Real.exp (-ell/1024)+2*(P.parameters.gridCount d:ℝ)*(2:ℝ)^(1-ell))≤P.epsilon/4 := by
  intro ell
  have H := S.source_numerical 2 P
  have hPow : (2:ℝ)^(1-ell)=2*(2:ℝ)^(-ell) := by
    rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  rw [hPow]
  have he : 4*sourceGridCoefficient S.common.source.source*ell^3*P.config.D*
      Real.exp (-ell/1024)+2*(P.parameters.gridCount d:ℝ)*(2*(2:ℝ)^(-ell))=
      4*(sourceGridCoefficient S.common.source.source*ell^3*P.config.D*
        Real.exp (-ell/1024)+(P.parameters.gridCount d:ℝ)*(2:ℝ)^(-ell)) := by ring
  have h4 : Real.sqrt 4=(2:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
  rw [he,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),h4]
  exact H

/-- Scalar receiver for the literal capped-readout distance decomposition at
the common installed table. Its numerical and score suppliers are derived. -/
theorem FinalCalibration.source_error_closeout (S : FinalCalibration 2)
    (P : SourceSiteProblem S.common.source.source d prior) (hsc : 0≤P.esc)
    {loss : ℝ}
    (hLoss : let ell := P.parameters.ell d
      let T := P.config.b-P.config.a
      let j := (P.parameters.scaleCount d:ℝ)+1
      loss≤P.epsilon/Real.sqrt 8+P.epsilon^2/Real.sqrt 8+
        Real.sqrt (4*sourceGridCoefficient S.common.source.source*ell^3*P.config.D*
          Real.exp (-ell/1024)+2*(P.parameters.gridCount d:ℝ)*(2:ℝ)^(1-ell))+
        3*Real.sqrt T*P.esc/Real.sqrt P.eta+
        4*Real.sqrt (sourceSiteCoefficient S.common.source.source*ell^4*P.esc^2/P.eta*(j*T))) :
    loss≤P.epsilon+(P.parameters.ell d)^3*P.esc/Real.sqrt P.eta := by
  have hN := S.source_numerical_four P
  have hScore := source_score_loss S.common P hsc
  have hTriangle := accuracy_triangle_margin P.hepsilon.le P.hepsilon_one
  dsimp only at hLoss hN hScore
  linarith only [hLoss,hN,hScore,hTriangle]

end SqrtDiffusion.CurrentMatching.Constants
