import SqrtDiffusion.CurrentUpper.SourceSiteEvents
import SqrtDiffusion.CurrentUpper.SelectedStep

/-! On the literal four-test event, the actual chosen step is regular and
its own finite predictor tape is accurate, including forced-fine selection. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

def selectedLevel (v : P.Data) : Level (P.parameters.scaleCount d):=
  P.config.nativeSelector P.score ((P.site,v.1),v.2.1)

theorem selectedLevel_allowed (v : P.Data) :
    Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val (P.selectedLevel v).val :=
  ⟨Nat.le_of_lt_succ (P.selectedLevel v).isLt,
    fixedSelector_admissible (uniformClock P.config.a P.config.b) (P.config.hf (P.parameters.gridCount d))
      P.config.precision P.config.sigma (Function.uncurry (SqrtDiffusion.Oracle.normalizedField P.score))
      (P.site,v.1) v.2.1 P.live⟩

theorem selectedLevel_eq_choose (v : P.Data) :
    (P.selectedLevel v).val=chooseLevel (P.parameters.scaleCount d) P.site.val P.live
      (P.config.hf (P.parameters.gridCount d)) P.config.sigma
      (estimate (Function.uncurry (SqrtDiffusion.Oracle.normalizedField P.score))
        P.time P.config.precision v.1 v.2.1) := by
  simp only [selectedLevel,ProgramConfig.nativeSelector,fixedSelector,dite_eq_left P.live,fixedSelectAt]
  by_cases hc : capacity (P.parameters.scaleCount d) P.site.val P.live=0
  · simp only [hc,ite_true,chooseLevel_forced P.live _ _ _ hc]
    rfl
  · simp only [hc,ite_false]
    rfl

theorem good_selected (v : P.Data) (hv : P.Good v) :
    let j:=P.selectedLevel v
    let hj:=P.selectedLevel_allowed v
    v.1∈(P.atLength j hj).regular ∧ (P.atLength j hj).accurate (v.1,v.2.2 j) ∧
      (P.config.stepAt (P.parameters.gridCount d) j<
        availableWeight (P.parameters.scaleCount d) (P.config.hf (P.parameters.gridCount d)) P.site →
        (P.atLength j hj).level/16<P.covariance v.1) := by
  intro j hj
  let est:=estimate (Function.uncurry (SqrtDiffusion.Oracle.normalizedField P.score))
    P.time P.config.precision v.1 v.2.1
  have hbank : P.config.hf (P.parameters.gridCount d)<
      step (P.config.hf (P.parameters.gridCount d)) (capacity (P.parameters.scaleCount d) P.site.val P.live) →
      (3/4:ℝ)*P.covariance v.1-P.config.sigma/(8*step (P.config.hf (P.parameters.gridCount d))
        (capacity (P.parameters.scaleCount d) P.site.val P.live))≤est ∧
      est≤(5/4:ℝ)*P.covariance v.1+P.config.sigma/(8*step (P.config.hf (P.parameters.gridCount d))
        (capacity (P.parameters.scaleCount d) P.site.val P.live)) := by
    intro hmax
    have hc : capacity (P.parameters.scaleCount d) P.site.val P.live≠0:=by
      intro hc
      exact (lt_irrefl _ (by simpa only [hc,step_zero] using hmax))
    have hnot:=hv.selector.resolve_left hc
    have H:=notMem_fixedBankBad_sandwich prior P.config.a P.config.b P.config.precision P.config.sigma
      (Function.uncurry (SqrtDiffusion.Oracle.normalizedField P.score)) P.site P.live hc
      P.gridSetup.fine_pos v.1 v.2.1 hnot
    simpa only [parameters,covariance,time,ProgramConfig.hf,est,←selector_frobeniusSq_eq_covarianceEnergy] using H
  have H:=selected_step_covariance P.live P.gridSetup.fine_pos P.gridSetup.step hv.finest hbank
  dsimp only at H
  have hchoice : j.val=chooseLevel (P.parameters.scaleCount d) P.site.val P.live
      (P.config.hf (P.parameters.gridCount d)) P.config.sigma est:=P.selectedLevel_eq_choose v
  change P.covariance v.1≤128*(4*P.config.sigma/step (P.config.hf (P.parameters.gridCount d))
    (chooseLevel (P.parameters.scaleCount d) P.site.val P.live (P.config.hf (P.parameters.gridCount d)) P.config.sigma est)) ∧
    (step (P.config.hf (P.parameters.gridCount d))
      (chooseLevel (P.parameters.scaleCount d) P.site.val P.live (P.config.hf (P.parameters.gridCount d)) P.config.sigma est)<
      step (P.config.hf (P.parameters.gridCount d)) (capacity (P.parameters.scaleCount d) P.site.val P.live) →
      4*P.config.sigma/step (P.config.hf (P.parameters.gridCount d))
        (chooseLevel (P.parameters.scaleCount d) P.site.val P.live (P.config.hf (P.parameters.gridCount d)) P.config.sigma est)/16<P.covariance v.1) at H
  rw [←hchoice] at H
  have hreg:=hv.regularity j hj H.1
  refine ⟨hreg,hv.accuracy j hj hreg,?_⟩
  intro hshort
  apply H.2
  simpa only [ProgramConfig.stepAt,availableWeight,dite_eq_left P.live] using hshort

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
