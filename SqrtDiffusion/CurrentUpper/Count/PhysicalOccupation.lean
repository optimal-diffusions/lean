import SqrtDiffusion.CurrentUpper.Count.PhysicalSetup
import SqrtDiffusion.CurrentUpper.Count.OccupationReserve
import SqrtDiffusion.CurrentUpper.SourceGridBadUnion
import SqrtDiffusion.CurrentUpper.OccupationLaw

/-! The exact current G47 tail on the same physical path and independent site arrays. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open DiffusionLower.CurrentManuscript
open scoped ENNReal
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

def comparisonOccupation (w : P.PhysicalSpace) : ℝ :=
  pathCovarianceOccupation prior P.comparisonTime.le
    (reverseSolutionPath (a:=P.config.a) (b:=P.config.b) prior P.hDprior P.moment P.heta.le P.comparisonTime.le w.1)

theorem measurable_comparisonOccupation : Measurable P.comparisonOccupation :=
  (measurable_pathCovarianceOccupation prior P.comparisonTime.le P.moment).comp
    ((measurable_reverseSolutionPath (a:=P.config.a) (b:=P.config.b) prior P.hDprior P.moment P.heta.le P.comparisonTime.le).comp measurable_fst)

theorem comparison_occupation_tail
    (hT : 1≤P.config.b-P.config.a) (hds : 8*(P.config.b-P.config.a)^2≤P.ds) :
    P.physicalLaw.real {w | 5*nativeOccupationCoefficient*(P.parameters.ell d)*sqrt P.config.D≤
      P.comparisonOccupation w}≤exp (-4*(P.config.b-P.config.a)) := by
  let T:=P.config.b-P.config.a
  have ht0 : 0≤T:=zero_le_one.trans hT
  have hBal : (2*T)^3≤T*P.ds := by
    have H:=mul_le_mul_of_nonneg_left hds ht0
    nlinarith only [H]
  have hIntr : SqrtDiffusion.Channel.intrinsicDimension (Fintype.card (Fin d)) P.delta prior.support≤P.ds := by
    simpa only [Fintype.card_fin] using P.intrinsic
  have hTail:=occupation_canonical_literal_tail (a:=P.config.a) (b:=P.config.b) prior P.hDprior P.moment P.heta P.heta_one
    P.comparisonTime P.hdelta (by exact le_rfl) hIntr (by linarith only [hT] : 2≤2*T) hBal
  dsimp only at hTail
  have hExp : -2*(2*T)= -4*T := by ring
  rw [hExp] at hTail
  let f:=fun w : EuclideanSpace ℝ (Fin d) × VectorPath P.config.a P.config.b (Fin d) =>
    pathCovarianceOccupation prior P.comparisonTime.le
      (reverseSolutionPath (a:=P.config.a) (b:=P.config.b) prior P.hDprior P.moment P.heta.le P.comparisonTime.le w)
  have mf : Measurable f := (measurable_pathCovarianceOccupation prior P.comparisonTime.le P.moment).comp
    (measurable_reverseSolutionPath (a:=P.config.a) (b:=P.config.b) prior P.hDprior P.moment P.heta.le P.comparisonTime.le)
  have hBound : occupationSourceTailConstant*(sqrt (T*(2*T+T)*(P.ds+2*T))+2*T)≤
      5*nativeOccupationCoefficient*(P.parameters.ell d)*sqrt P.config.D :=
    Count.occupation_source_cap_reserve hT hds P.gridSetup.horizon
      (le_add_of_nonneg_right (zero_le_one.trans P.gridSetup.confidence))
  have hRaw : (analyticPanelBase prior P.comparisonTime.le).real
      {w | occupationSourceTailConstant*(sqrt (T*(2*T+T)*(P.ds+2*T))+2*T)≤f w}≤exp (-4*T) := by
    simpa only [analyticPanelBase,f,pathCovarianceOccupation,current_covarianceEnergy_eq,T] using hTail
  have hBase : (analyticPanelBase prior P.comparisonTime.le).real
      {w | 5*nativeOccupationCoefficient*(P.parameters.ell d)*sqrt P.config.D≤f w}≤exp (-4*T) := by
    exact (measureReal_mono (μ:=analyticPanelBase prior P.comparisonTime.le)
      (s₂:={w | occupationSourceTailConstant*(sqrt (T*(2*T+T)*(P.ds+2*T))+2*T)≤f w})
      (fun w hw => hBound.trans hw)).trans hRaw
  let E:={w | 5*nativeOccupationCoefficient*(P.parameters.ell d)*sqrt P.config.D≤f w}
  have mE : MeasurableSet E:=measurableSet_le measurable_const mf
  have hMass : P.physicalLaw.real (Prod.fst ⁻¹' E)=(analyticPanelBase prior P.comparisonTime.le).real E := by
    rw [←map_measureReal_apply measurable_fst mE]
    change (((analyticPanelBase prior P.comparisonTime.le).prod P.fullNoiseLaw).map Prod.fst).real E=_
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  change P.physicalLaw.real (Prod.fst ⁻¹' E)≤_
  rw [hMass]
  exact hBase

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
