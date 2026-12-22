import SqrtDiffusion.CurrentMatching.Constants.Table
import SqrtDiffusion.CurrentMatching.Picard.SourceRegularity

/-! The common witness feeds the standalone complex Picard results at the
unchanged installed logarithm and physical scale. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open Real MeasureTheory Set
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding.SinglePath

theorem CommonCalibration.regularity_coefficient (S : CommonCalibration) :
    sourceRegularityCoefficient S.tuning.source.tuning.analytic.amp=
      max ((2+S.tuning.source.tuning.analytic.amp*paperFixedSpacing)/(1/48:ℝ)) (2*44064) := by
  rw [Picard.sourceRegularityCoefficient_eq S.tuning.source.tuning.analytic.amp_pos.le,
    Picard.sourceCovarianceCoefficient_value]

theorem CommonCalibration.picard_parameters (S : CommonCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    {h γ : ℝ} (hh : 0<h) (hγ : 0<γ) (hγ1 : γ≤1/16) :
    let p := S.parameters ds ε δ η
    let c := S.config d ds ε δ η
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (sqrt c.D) (η*c.D) →
    ∃ P : Picard.Parameters, P.D=c.D ∧ P.L=4*c.sigma/h ∧ P.h=h ∧ P.γ=γ ∧
      P.p=S.tuning.source.tuning.analytic.amp*(paperFixedSpacing*p.ell d) ∧
      P.κ=paperFixedSpacing*p.ell d ∧ P.τ=min h (1/(P.p*P.D)) ∧ P.cA=1/128 ∧
      P.p*P.h*P.L≤Picard.transportReserve ∧ P.p*P.h*sqrt P.D≤Picard.transportReserve :=
  Picard.calibrated_parameters S.source.source.source.selector hd hds hdsd
    hε hε1 hδ hδ1 hη hη1 S.picard hh hγ hγ1

end SqrtDiffusion.CurrentMatching.Constants
