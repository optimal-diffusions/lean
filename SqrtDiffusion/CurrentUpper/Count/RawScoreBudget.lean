import SqrtDiffusion.CurrentUpper.Count.PhysicalComparison
import SqrtDiffusion.CurrentUpper.SourceRawRecording
import SqrtDiffusion.Algorithm.DigestionCutoffCalibration
import SqrtDiffusion.Algorithm.NovemberGridExactScoreBound

/-! Actual raw adaptive-history score energy from unconditional deterministic-time heat-score risk. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

abbrev ScoreRawData := SourceAugmentedNoise d (P.parameters.scaleCount d) (P.parameters.selectorCount d)
  (P.config.Jp*P.config.m)
abbrev ScoreRawHistory (n : ℕ) := History (P.parameters.gridCount d) (P.parameters.scaleCount d)
  (EuclideanSpace ℝ (Fin d)) P.ScoreRawData n

def scoreRawRow:=sourceRawRecording (N:=P.parameters.gridCount d) (J:=P.parameters.scaleCount d)
  (q:=P.parameters.selectorCount d) (NP:=P.config.Jp*P.config.m) P.config P.comparisonTime P.gridSetup.count
  P.score P.score_measurable

instance scoreRawRow_markov : IsMarkovKernel P.scoreRawRow := by
  unfold scoreRawRow
  infer_instance

def scoreRawExactLaw (n : ℕ) : Measure (P.ScoreRawHistory n):=
  exactLaw P.scoreRawRow.fst P.scoreRawRow.condKernel 0
    (pairRows (analyticPanelGridKernel prior (a:=P.config.a) (b:=P.config.b) P.hDprior P.moment P.heta.le
      (P.parameters.gridCount d)))
    (initialMarginal (analyticPanelGridLaw prior P.hDprior P.moment P.heta.le P.comparisonTime.le
      (P.parameters.gridCount d))) n

def scoreObserved (i : ℕ) :=observedRowScore (N:=P.parameters.gridCount d) (J:=P.parameters.scaleCount d) (A:=P.ScoreRawData)
  (panelTrAll prior P.hDprior P.moment P.heta.le P.config.b)
  (posteriorScoreError prior (SqrtDiffusion.Oracle.normalizedField P.score))
  (uniformClock P.config.a P.config.b) i

def scoreRawPhysicalHistory (n : ℕ) (w : P.PhysicalSpace) : P.ScoreRawHistory n:=
  siteIndexedRecorded (sourceRawDraw P.config P.score) 0 (P.comparisonSample w) n

theorem scoreRawExactLaw_realization (n : ℕ) :
    MeasurePreserving (P.scoreRawPhysicalHistory n) P.physicalLaw (P.scoreRawExactLaw n) :=
  sourceRaw_site_physical_law (N:=P.parameters.gridCount d) (J:=P.parameters.scaleCount d)
    (q:=P.parameters.selectorCount d) (NP:=P.config.Jp*P.config.m) P.config P.comparisonTime P.gridSetup.count prior P.hDprior P.moment
    P.heta.le P.score P.score_measurable n

theorem scoreObserved_measurable (i : ℕ) : Measurable (P.scoreObserved i) := by
  let : ∀t,IsMarkovKernel (panelTrAll prior P.hDprior P.moment P.heta.le P.config.b t):=
    panelTrAll_markov_supplier prior P.hDprior P.moment P.heta.le
  exact measurable_observedRowScore _
    (measurable_posteriorScoreError prior (SqrtDiffusion.Oracle.measurable_normalizedField P.score_measurable)) _ i

theorem raw_exact_score_budget (n : ℕ) :
    (∫⁻h,∑i : Fin n,P.scoreObserved i.val (recordedAugmentation i.val n i.isLt h) ∂P.scoreRawExactLaw n)≤
      ENNReal.ofReal ((P.config.b-P.config.a)*P.esc^2) := by
  have hRisk : ∀t∈Ioc P.config.a P.config.b,
      (∫⁻z,posteriorScoreError prior (SqrtDiffusion.Oracle.normalizedField P.score) (t,z)
        ∂Channel.outputLaw prior t)≤ENNReal.ofReal (P.esc^2) := by
    intro t ht
    exact posteriorScoreError_le_of_heatScoreRisk P.hdelta ht.2 P.risk
  have hh:=analyticPanel_exactLaw_gatedScore_le_length_mul_mse
    (sourceRawDraw (N:=P.parameters.gridCount d) (J:=P.parameters.scaleCount d)
      (q:=P.parameters.selectorCount d) (NP:=P.config.Jp*P.config.m) P.config P.score)
    0 (measurable_sourceRawDraw P.config P.comparisonTime P.gridSetup.count P.score P.score_measurable)
    P.fullNoiseLaw P.rowNoiseLaw (freshCuts_infinitePi P.rowNoiseLaw)
    P.scoreRawRow.fst P.scoreRawRow.condKernel
    (fun x _ => sourceRawDraw_row P.config P.comparisonTime P.gridSetup.count P.score P.score_measurable x)
    prior P.hDprior P.moment P.heta.le P.comparisonTime.le P.gridSetup.count n (fun _ => Set.univ)
    (SqrtDiffusion.Oracle.normalizedField P.score) (SqrtDiffusion.Oracle.measurable_normalizedField P.score_measurable) hRisk
  simpa only [Set.indicator_univ,scoreObserved,scoreRawExactLaw] using hh

theorem raw_physical_score_budget (n : ℕ) :
    (∫⁻w,∑i : Fin n,P.scoreObserved i.val
      (recordedAugmentation i.val n i.isLt (P.scoreRawPhysicalHistory n w)) ∂P.physicalLaw)≤
      ENNReal.ofReal ((P.config.b-P.config.a)*P.esc^2) := by
  let F:=fun h : P.ScoreRawHistory n => ∑i : Fin n,P.scoreObserved i.val (recordedAugmentation i.val n i.isLt h)
  have mF : Measurable F:=Finset.measurable_sum _ (fun i _ =>
    (P.scoreObserved_measurable i.val).comp (measurable_recordedAugmentation i.val n i.isLt))
  have hh:=P.scoreRawExactLaw_realization n
  have he:=lintegral_map (μ:=P.physicalLaw) mF hh.measurable
  rw [hh.map_eq] at he
  exact he.symm.le.trans (P.raw_exact_score_budget n)

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
