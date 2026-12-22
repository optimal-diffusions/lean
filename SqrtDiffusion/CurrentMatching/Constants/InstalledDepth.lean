import SqrtDiffusion.CurrentMatching.Constants.Depth

/-! Both depth estimates concern the literal current source grid at its
installed confidence, with no change of the logarithmic parameter. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding.SinglePath
open MeasureTheory
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]

theorem source_depth_bounds (P : SourceSiteProblem S d prior) :
    (P.parameters.scaleCount d:ℝ)≤P.parameters.ell d ∧
      (P.parameters.scaleCount d:ℝ)+1≤
        9*(1+Real.log P.parameters.Cstar)*P.parameters.baseLog d := by
  let p := P.parameters
  let c := P.config
  have g := P.gridSetup
  obtain ⟨hL,_,_,hT,_,_,_,_⟩ := p.literal_log_geometry P.hd P.heta P.heta_one
    P.hdelta P.hdelta_one P.hepsilon P.hepsilon_one
  have hC : 64≤p.Cstar := S.source.confidence.large
  have hC1 : 1≤p.Cstar := by linarith only [hC]
  have hell : 2≤p.ell d := by
    have H := mul_le_mul_of_nonneg_left hL (zero_le_one.trans hC1)
    change p.Cstar*(1/2)≤p.ell d at H
    linarith only [H,hC]
  have hσhalf : c.sigma≤1/2 :=
    (div_le_self S.source.source.tuning.sigmaScale_pos.le g.confidence).trans
      S.source.source.tuning.sigmaScale_le_half
  have hTime : (1/2:ℝ)≤c.b-c.a :=
    (by linarith only [Real.log_two_gt_d9] : (1/2:ℝ)≤Real.log 2).trans hT
  have hStart : c.sigma≤(c.b-c.a)*c.D := hσhalf.trans
    (hTime.trans (le_mul_of_one_le_right (sub_nonneg.mpr g.time.le) g.dimension))
  have hJ := (p.nativeGridGeometry d g.time g.dimension g.step P.heta P.heta_one hStart).2.2.2.2.2.2.2.2
  have hlog : Real.log c.D≤2*(p.ell d/paperFixedSpacing) := by
    apply le_trans (Real.log_le_log (zero_lt_one.trans_le g.dimension) ?_)
      P.ledgerSizes.retainedLog
    nlinarith only [g.dimension]
  exact ⟨installed_depth g.dimension hell (by norm_num [paperFixedSpacing]) hlog hJ,
    sharp_depth_base g.dimension hC1 hL P.ledgerSizes.dimensionGrowth hJ⟩

end SqrtDiffusion.CurrentMatching.Constants
