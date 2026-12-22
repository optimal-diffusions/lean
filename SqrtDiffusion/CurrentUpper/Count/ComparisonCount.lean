import SqrtDiffusion.CurrentUpper.Count.PhysicalSetup
import SqrtDiffusion.CurrentUpper.Count.PhysicalComparison
import SqrtDiffusion.CurrentUpper.Count.PhysicalOccupation

/-! One Borel count event controls the actual comparison partition on its original physical law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

theorem comparison_count_event (pad : P.ComparisonPad) :
    ∃bad : Set P.PhysicalSpace,MeasurableSet bad ∧
      P.physicalLaw.real bad≤sourceCountFailureCoefficient S.source*(P.parameters.ell d)^3*
        P.config.D*Real.exp (-4*(P.parameters.ell d)) ∧
      ∀w,w∉bad → w∉⋃s,P.siteFailure s →
        (P.comparisonCount pad w:ℝ)≤sourceCountConstant*
          ((P.config.b-P.config.a)/P.config.hc (P.parameters.gridCount d) (P.parameters.scaleCount d)+
            P.parameters.scaleCount d+P.comparisonOccupation w/P.config.sigma) := by
  let X:=fun w : P.PhysicalSpace => reverseSolutionPath (a:=P.config.a) (b:=P.config.b)
    prior P.hDprior P.moment P.heta.le P.comparisonTime.le w.1
  have mX : Measurable X:=
    (measurable_reverseSolutionPath (a:=P.config.a) (b:=P.config.b)
      prior P.hDprior P.moment P.heta.le P.comparisonTime.le).comp measurable_fst
  have hSeed : P.physicalLaw.map (fun w => (w.1.1,w.1.2))=
      analyticPanelBase prior P.comparisonTime.le := by
    change (((analyticPanelBase prior P.comparisonTime.le).prod P.fullNoiseLaw).map Prod.fst)=_
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hEq : ∀ᵐw ∂P.physicalLaw,∀u : Icc P.config.a P.config.b,
      X w u=w.1.1+Real.sqrt (2*P.eta) • (w.1.2 u-w.1.2 ⟨P.config.a,le_rfl,P.comparisonTime.le⟩)+
        ∫r in P.config.a..u.val,reverseDrift prior P.eta r (forcingExtension P.comparisonTime.le (X w) r) := by
    apply ae_of_all
    intro w u
    exact reverseSolutionPath_equation prior P.hDprior P.moment P.heta.le P.comparisonTime.le w.1 u
  obtain ⟨bad,mbad,hMass,hCount⟩:=source_partition_count_solution S.source P.hd P.hds P.hdsd
    P.hepsilon P.hepsilon_one P.hdelta P.hdelta_one P.heta P.heta_one prior P.intrinsic P.hDprior P.moment
    P.comparisonTime.le P.physicalLaw (fun w => w.1.1) (fun w => w.1.2) X measurable_fst hSeed hEq
  refine ⟨X ⁻¹' bad,mbad.preimage mX,?_,?_⟩
  · simpa only [parameters,config,sourceProblemParameters,neg_mul] using hMass
  intro w hn hg
  exact hCount w hn (P.comparisonCount pad w) (P.comparisonPartition pad w) (P.comparison_good_lower pad w hg)

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
