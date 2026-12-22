import SqrtDiffusion.CurrentUpper.SourceSiteRate

/-! Raising only the global confidence constant preserves every sharp
site-probability coefficient when the installed local tuning is unchanged. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper

theorem sourceSiteCoefficient_congr_tuning (S T : SourceProbabilityCalibration)
    (h : S.source.source.tuning=T.source.source.tuning) : sourceSiteCoefficient S=sourceSiteCoefficient T := by
  unfold sourceSiteCoefficient sourceSiteNumericalCoefficient sourceSiteScoreCoefficient sourceSiteNodeCoefficient
  rw [h]

theorem sourceSiteNumericalCoefficient_congr_tuning (S T : SourceProbabilityCalibration)
    (h : S.source.source.tuning=T.source.source.tuning) : sourceSiteNumericalCoefficient S=sourceSiteNumericalCoefficient T := by
  unfold sourceSiteNumericalCoefficient sourceSiteNodeCoefficient
  rw [h]

theorem sourceSiteScoreCoefficient_congr_tuning (S T : SourceProbabilityCalibration)
    (h : S.source.source.tuning=T.source.source.tuning) : sourceSiteScoreCoefficient S=sourceSiteScoreCoefficient T := by
  unfold sourceSiteScoreCoefficient sourceSiteNodeCoefficient
  rw [h]

end SqrtDiffusion.CurrentUpper
