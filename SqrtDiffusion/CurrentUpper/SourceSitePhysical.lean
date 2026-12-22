import SqrtDiffusion.CurrentUpper.SourceSiteRate
import SqrtDiffusion.CurrentUpper.SourceSiteRealization

/-! Every live deterministic site has the same unconditional four-test
bound on the actual one-path × site-array product. The terminal index is
readout/padding only, as in the source convention 0≤i<Ngrid. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

def rowNoiseLaw : Measure ((Fin (P.parameters.selectorCount d) → EuclideanSpace ℝ (Fin d)) ×
    SourceGridNoise d (P.parameters.scaleCount d) (P.config.Jp*P.config.m)):=
  (probeLaw (ι:=Fin d) (P.parameters.selectorCount d)).prod
    (sourceGridNoiseLaw d (P.parameters.scaleCount d) (P.config.Jp*P.config.m))

instance : IsProbabilityMeasure P.rowNoiseLaw:=by unfold rowNoiseLaw; infer_instance

def fullNoiseLaw:=Measure.infinitePi (fun _ : ℕ => P.rowNoiseLaw)
instance : IsProbabilityMeasure P.fullNoiseLaw:=by unfold fullNoiseLaw; infer_instance

abbrev PhysicalSpace := (EuclideanSpace ℝ (Fin d) × VectorPath P.config.a P.config.b (Fin d)) ×
  (ℕ → (Fin (P.parameters.selectorCount d) → EuclideanSpace ℝ (Fin d)) ×
    SourceGridNoise d (P.parameters.scaleCount d) (P.config.Jp*P.config.m))

def physicalLaw : Measure P.PhysicalSpace:=(analyticPanelBase prior (a:=P.config.a) (b:=P.config.b) P.gridSetup.time.le).prod P.fullNoiseLaw

instance : IsProbabilityMeasure P.physicalLaw:=by
  let : IsProbabilityMeasure (analyticPanelBase prior (a:=P.config.a) (b:=P.config.b) P.gridSetup.time.le):=
    analyticPanelBase_probability prior P.gridSetup.time.le
  exact Measure.prod.instIsProbabilityMeasure _ _

def physicalObservation (w : EuclideanSpace ℝ (Fin d) × VectorPath P.config.a P.config.b (Fin d)) :
    EuclideanSpace ℝ (Fin d):=
  reverseSolutionPath prior P.hDprior P.moment P.heta.le P.gridSetup.time.le w
    ⟨P.time,uniformClock_mem P.gridSetup.count P.gridSetup.time.le P.site⟩

def physicalSiteData (w : P.PhysicalSpace) : P.Data:=(P.physicalObservation w.1,w.2 P.site.val)

theorem physicalSiteData_measurePreserving : MeasurePreserving P.physicalSiteData P.physicalLaw P.law := by
  let : IsProbabilityMeasure (analyticPanelBase prior (a:=P.config.a) (b:=P.config.b) P.gridSetup.time.le):=by
    exact analyticPanelBase_probability prior P.gridSetup.time.le
  have hz : MeasurePreserving P.physicalObservation (analyticPanelBase prior (a:=P.config.a) (b:=P.config.b) P.gridSetup.time.le)
      (Channel.outputLaw prior P.time):=
    ⟨measurable_reverseSolutionPath_eval prior P.hDprior P.moment P.heta.le P.gridSetup.time.le _,
      reverseSolutionPath_eval_law prior P.hDprior P.moment P.heta.le P.gridSetup.time.le _⟩
  have ht : MeasurePreserving (fun tape : ℕ → (Fin (P.parameters.selectorCount d) → EuclideanSpace ℝ (Fin d)) ×
      SourceGridNoise d (P.parameters.scaleCount d) (P.config.Jp*P.config.m) => tape P.site.val)
      P.fullNoiseLaw P.rowNoiseLaw:=⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ _⟩
  exact hz.prod ht

theorem physical_good_failure_probability :
    let ell:=P.parameters.ell d
    let J:=P.parameters.scaleCount d
    let H:=availableWeight J (P.config.hf (P.parameters.gridCount d)) P.site
    P.physicalLaw.real {w : P.PhysicalSpace | ¬P.Good (P.physicalSiteData w)}≤sourceSiteCoefficient S*
      (((J+1:ℕ):ℝ)*Real.exp (-ell/1024)+ell^4*H*P.esc^2/P.eta) := by
  intro ell J H
  have hm:=P.physicalSiteData_measurePreserving
  have he:=Measure.map_apply (μ:=P.physicalLaw) hm.measurable P.good_measurable.compl
  rw [hm.map_eq] at he
  have hr:=congrArg ENNReal.toReal he.symm
  exact hr.trans_le P.good_failure_rate_single

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
