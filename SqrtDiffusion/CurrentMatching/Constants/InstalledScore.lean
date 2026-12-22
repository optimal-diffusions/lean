import SqrtDiffusion.CurrentMatching.Constants.InstalledDepth
import SqrtDiffusion.CurrentMatching.Constants.ScoreScalar

/-! The sharp union score summand of the actual installed source grid has
coefficient one after adding the auxiliary score contribution. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open MeasureTheory
variable {d : ℕ} {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]

theorem source_score_loss (S : CommonCalibration)
    (P : SourceSiteProblem S.source.source d prior) (hsc : 0≤P.esc) :
    let ell := P.parameters.ell d
    let T := P.config.b-P.config.a
    let j := (P.parameters.scaleCount d:ℝ)+1
    3*Real.sqrt T*P.esc/Real.sqrt P.eta+
      4*Real.sqrt (sourceSiteCoefficient S.source.source*ell^4*P.esc^2/P.eta*(j*T))≤
        ell^3*P.esc/Real.sqrt P.eta := by
  intro ell T j
  have hC : 64≤P.parameters.Cstar := S.confidence.large
  have hC1 : 1≤P.parameters.Cstar := by linarith only [hC]
  obtain ⟨hL,_,_,_,hTL,_,_,_⟩ := P.parameters.literal_log_geometry P.hd P.heta P.heta_one
    P.hdelta P.hdelta_one P.hepsilon P.hepsilon_one
  have hL0 : 0≤P.parameters.baseLog d := by linarith only [hL]
  have hell : 3≤P.parameters.Cstar*P.parameters.baseLog d := by
    have H := mul_le_mul_of_nonneg_left hL (zero_le_one.trans hC1)
    linarith only [H,hC]
  have hA : 0≤sourceSiteCoefficient S.source.source := (sourceSiteCoefficient_pos _).le
  have hT : 0≤T := sub_nonneg.mpr P.gridSetup.time.le
  have hj : 0≤j := by dsimp [j]; positivity
  have hScore : 0≤sourceSiteCoefficient S.source.source*ell^4*P.esc^2/P.eta*(j*T) := by
    have he := P.heta
    positivity
  exact sharp_score_loss hA hC1 hL0 hell hj hT hTL (source_depth_bounds P).2
    S.score_margin P.heta hsc hScore le_rfl

end SqrtDiffusion.CurrentMatching.Constants
