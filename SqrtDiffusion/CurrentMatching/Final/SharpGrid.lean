import SqrtDiffusion.CurrentUpper.SourcePhysicalHistoryLaw
import SqrtDiffusion.CurrentUpper.Count.ComparisonTimeout

/-! Coarsen only the numerical part of the sharp source union bound. The
geometric score sum remains literal through the full-history and timeout laws. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Final
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.CurrentUpper.SourceSiteProblem
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SqrtDiffusion.CurrentUpper.SourceSiteProblem S d prior)

theorem grid_numeric_le : P.comparisonGridNumeric≤sourceGridCoefficient S*
    (P.parameters.ell d)^3*P.config.D*Real.exp (-(P.parameters.ell d)/1024) := by
  let ell := P.parameters.ell d
  let F := 2+1/S.source.source.tuning.sigmaScale
  have he : 1≤ell := P.gridSetup.confidence
  have hD := P.gridSetup.dimension
  have hσ := S.source.source.tuning.sigmaScale_pos
  have hA := (sourceSiteCoefficient_pos S).le
  have hPow : 1≤P.config.D*ell^2 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ he)
  have hN : ((P.parameters.gridCount d+1:ℕ):ℝ)≤F*P.config.D*ell^2 := by
    have H := P.ledgerSizes.fineCount
    change (P.parameters.gridCount d:ℝ)≤
      (1+1/S.source.source.tuning.sigmaScale)*P.config.D*ell^2 at H
    dsimp only [F]
    push_cast
    nlinarith only [H,hPow]
  have hJ : ((P.parameters.scaleCount d+1:ℕ):ℝ)≤3*ell := by
    simpa only [Nat.cast_add,Nat.cast_one] using P.ledgerSizes.depth
  have hNJ := mul_le_mul hN hJ (Nat.cast_nonneg (P.parameters.scaleCount d+1))
    (show 0≤F*P.config.D*ell^2 by positivity)
  have H := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hNJ (Real.exp_nonneg (-ell/1024))) hA
  dsimp only [comparisonGridNumeric,sourceGridCoefficient,F,ell] at H ⊢
  nlinarith only [H]

theorem exact_history_bad_sharp (n : ℕ) :
    let H := sourceAugmentedHistoryLaw (q:=P.parameters.selectorCount d) P.config
      P.comparisonTime P.gridSetup.count P.score P.score_measurable P.exactEndpointFamily
      ((SqrtDiffusion.Channel.outputLaw prior P.config.a).map
        (SqrtDiffusion.NovemberGridPadding.startTag (N:=P.parameters.gridCount d))) n
    H.real {h | ¬RetainedAllGood P.augmentedGood h}≤
      sourceGridCoefficient S*(P.parameters.ell d)^3*P.config.D*
        Real.exp (-(P.parameters.ell d)/1024)+P.comparisonGridScore := by
  intro H
  have hRaw := P.exactHistory_bad_union_bound n
  have hRaw' : H.real {h | ¬RetainedAllGood P.augmentedGood h}≤
      P.comparisonGridNumeric+P.comparisonGridScore := by
    convert hRaw using 1
    dsimp only [comparisonGridNumeric,comparisonGridScore]
    ring
  exact hRaw'.trans (add_le_add (grid_numeric_le P) le_rfl)

theorem timeout_sharp (pad : P.ComparisonPad) :
    P.physicalLaw.real (P.comparisonTimeout pad)≤
      sourceGridCoefficient S*(P.parameters.ell d)^3*P.config.D*
        Real.exp (-(P.parameters.ell d)/1024)+P.comparisonGridScore+
        P.comparisonCountNumeric+P.epsilon^4/16 := by
  have hTime := Count.source_time_tail P.parameters P.hd P.hdelta P.hdelta_one P.hepsilon
  exact (P.comparison_timeout_sharp pad).trans
    (add_le_add (add_le_add (add_le_add (grid_numeric_le P) le_rfl) le_rfl) hTime)

end SourceSiteProblem
end SqrtDiffusion.CurrentMatching.Final
