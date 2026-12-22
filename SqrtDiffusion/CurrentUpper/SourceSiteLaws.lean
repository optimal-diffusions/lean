import SqrtDiffusion.CurrentUpper.SourceSiteEvents
import SqrtDiffusion.CurrentUpper.SourceNodes

/-! Literal product marginals of the state, selector bank and every
length-specific predictor tape, before any selected-step restriction. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

def law : Measure P.Data := (Channel.outputLaw prior P.time).prod
  ((probeLaw (ι:=Fin d) (P.parameters.selectorCount d)).prod
    (sourceGridNoiseLaw d (P.parameters.scaleCount d) (P.config.Jp*P.config.m)))

instance : IsProbabilityMeasure P.law := by
  unfold law
  infer_instance

theorem state_measurePreserving : MeasurePreserving (fun v : P.Data => v.1) P.law
    (Channel.outputLaw prior P.time) := measurePreserving_fst

theorem selector_measurePreserving : MeasurePreserving (fun v : P.Data => (v.1,v.2.1)) P.law
    ((Channel.outputLaw prior P.time).prod (probeLaw (ι:=Fin d) (P.parameters.selectorCount d))) :=
  (MeasurePreserving.id _).prod measurePreserving_fst

theorem predictor_measurePreserving (j : Level (P.parameters.scaleCount d))
    (hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val) :
    MeasurePreserving (fun v : P.Data => (v.1,v.2.2 j)) P.law (P.atLength j hj).law := by
  have he:=measurePreserving_eval (fun _ : Level (P.parameters.scaleCount d) =>
    Measure.pi (fun _ : Fin (P.config.Jp*P.config.m) => stdGaussian (EuclideanSpace ℝ (Fin d)))) j
  exact (MeasurePreserving.id _).prod (he.comp measurePreserving_snd)

theorem predictor_failure_measure (j : Level (P.parameters.scaleCount d))
    (hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val) :
    P.law {v : P.Data | v.1∈(P.atLength j hj).regular ∧ ¬(P.atLength j hj).accurate (v.1,v.2.2 j)}=
      (P.atLength j hj).law (P.atLength j hj).failure := by
  have hm:=P.predictor_measurePreserving j hj
  have H:=Measure.map_apply (μ:=P.law) hm.measurable (P.atLength j hj).failure_measurable
  rw [hm.map_eq] at H
  exact H.symm

theorem predictor_failure_probability (j : Level (P.parameters.scaleCount d))
    (hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val) :
    P.law.real {v : P.Data | v.1∈(P.atLength j hj).regular ∧ ¬(P.atLength j hj).accurate (v.1,v.2.2 j)}≤
      sourceNodesConstant*(((P.config.Jp+1)*P.config.m:ℕ):ℝ)*
        (Real.exp (-(P.parameters.ell d)/8)+P.esc^2/(P.atLength j hj).tolerance^2) := by
  have he:=congrArg ENNReal.toReal (P.predictor_failure_measure j hj)
  change P.law.real {v : P.Data | v.1∈(P.atLength j hj).regular ∧ ¬(P.atLength j hj).accurate (v.1,v.2.2 j)}=
    (P.atLength j hj).law.real (P.atLength j hj).failure at he
  exact he.trans_le (P.atLength j hj).queries_accurate

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
